"""Independently rebuild the local import closure of GraphAudit and replay each original module."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import tempfile


SOURCE = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packages", type=Path, help="Reuse independently prepared, locked dependency checkouts and their compiled artifacts.")
    args = parser.parse_args()
    deps = args.packages.resolve(strict=True) if args.packages else None
    env = {k: v for k, v in os.environ.items() if k not in {"LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"}}
    audit = (SOURCE / "GraphAudit.lean").read_text()
    targets = re.findall(r"^#print axioms (\S+)\s*$", audit, re.M)
    if not targets or len(targets) != len(set(targets)):
        raise ValueError("Missing or repeated audit declarations")
    with tempfile.TemporaryDirectory(prefix="spark-graph-clean-") as folder:
        dest = Path(folder)

        def run(*cmd, capture=False):
            return subprocess.run(cmd, cwd=dest, env=env, text=True, check=True,
                                  stdout=subprocess.PIPE if capture else None).stdout

        sources = set()

        def copy_module(module):
            if module in sources:
                return
            file = Path(*module.split(".")).with_suffix(".lean")
            (dest / file).parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(SOURCE / file, dest / file)
            sources.add(module)
            for dep in re.findall(r"^import\s+(\S+)", (dest / file).read_text(), re.M):
                if dep == "Statement" or dep.startswith("Cluster."):
                    copy_module(dep)
                elif dep != "Mathlib" and not dep.startswith("Mathlib."):
                    raise ValueError(f"Unrecognized import {dep} in {file}")

        copy_module("GraphAudit")
        initial = {}
        for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
            shutil.copy2(SOURCE / name, dest / name)
            initial[name] = (dest / name).read_bytes()
        print(platform.machine(), platform.node(), flush=True)
        run("lean", "--version")
        for file in sorted(p for p in dest.rglob("*") if p.is_file()):
            print(hashlib.sha256(file.read_bytes()).hexdigest(), file.relative_to(dest))
        if deps:
            (dest / ".lake").mkdir()
            (dest / ".lake/packages").symlink_to(deps, target_is_directory=True)
        else:
            run("lake", "exe", "cache", "get")
        for pkg in json.loads(initial["lake-manifest.json"])["packages"]:
            repo = dest / ".lake/packages" / pkg["name"]
            rev = run("git", "-C", repo, "rev-parse", "HEAD", capture=True).strip()
            if rev != pkg["rev"] or run("git", "-C", repo, "status", "--porcelain", "--untracked-files=no", capture=True).strip():
                raise ValueError(f"Dependency source mismatch for {pkg['name']}")
            print(pkg["name"], rev, flush=True)
        modules = sorted(sources - {"GraphAudit"})
        run("lake", "--wfail", "build", *("+" + module for module in modules))
        raw = run("lake", "env", "lean", "-DwarningAsError=true", "GraphAudit.lean", capture=True)
        print(raw, end="", flush=True)
        entries = re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])\s*$", raw, re.M)
        reports = dict(entries)
        if len(entries) != len(targets) or set(targets) != set(reports):
            raise ValueError("The names of the audited results differ from the requested theorems")
        for name, axioms in reports.items():
            if {axiom.strip() for axiom in axioms.split(",") if axiom.strip()} - ALLOWED:
                raise ValueError(f"Unexpected transitive axioms for {name}: {axioms}")
        for module in modules:
            run("lake", "env", "leanchecker", "--verbose", module)
        if any((dest / name).read_bytes() != data for name, data in initial.items()):
            raise ValueError("Dependencies changed during verification")
        print(f"PASS: {len(modules)} project modules replayed; {len(reports)} declarations audited.", flush=True)


if __name__ == "__main__":
    main()
