import Cluster.Seeds
/-! Finite reduction for lists of component sizes at least three. -/

namespace ClusterGraphAudit.CoreCases
open Seeds
abbrev five : Size := ⟨5, by decide⟩
abbrev six : Size := ⟨6, by decide⟩

/-- These short cores are handled directly. A fifth triangle starts a propagating seed. -/
inductive Short : List Size → Prop
  | empty : Short []
  | triangle : Short [three]
  | triangle2 : Short [three,three]
  | triangle3 : Short [three,three,three]
  | triangle4 : Short [three,three,three,three]
  | fourOnly : Short [four]
  | fourThree : Short [four,three]
  | mid {m : Size} (hm : 5 ≤ m.val) (hm' : m.val ≤ 6) : Short [m]

inductive Seed : List Size → Prop
  | big {m : Size} (hm : 7 ≤ m.val) : Seed [m]
  | midPair {m j : Size} (hm : 5 ≤ m.val) (hm' : m.val ≤ 6) (hj : 3 ≤ j.val) : Seed [m,j]
  | fourPair : Seed [four,four]
  | mixed : Seed [four,three,three]
  | triangles : Seed [three,three,three,three,three]

/-- An arbitrary ordering of a short core, or some extra components and a seed. -/
def Classified (xs : List Size) : Prop :=
  (∃ ys, xs.Perm ys ∧ Short ys) ∨
    ∃ extra seed, xs.Perm (extra++seed) ∧ Seed seed

private theorem short {s : List Size} (h : Short s) : Classified s :=
  Or.inl ⟨s, List.Perm.refl _, h⟩

private theorem ready {s : List Size} (h : Seed s) : Classified s :=
  Or.inr ⟨[], s, List.Perm.refl _, h⟩

private theorem perm_back {s t : List Size} (hst : s.Perm t) : Classified t → Classified s := by
  rintro (⟨x, hx, h⟩ | ⟨r, x, hx, h⟩)
  · exact Or.inl ⟨x,hst.trans hx,h⟩
  · exact Or.inr ⟨r,x,hst.trans hx,h⟩

private theorem extra {m : Size} {xs : List Size} (h : ∃ r s, xs.Perm (r++s) ∧ Seed s) :
    Classified (m::xs) := by
  obtain ⟨r,s,hp,hs⟩ := h
  exact Or.inr ⟨m::r,s,hp.cons m,hs⟩

private theorem seed_tail {s r : List Size} (hs : Seed s) : Classified (s++r) :=
  Or.inr ⟨r,s,List.perm_append_comm,hs⟩

private theorem add_three {s : List Size} (h : Short s) : Classified (three::s) := by
  cases h with
  | empty => exact short .triangle
  | triangle => exact short .triangle2
  | triangle2 => exact short .triangle3
  | triangle3 => exact short .triangle4
  | triangle4 => exact ready .triangles
  | fourOnly => exact perm_back (.swap _ _ _) (short .fourThree)
  | fourThree => exact perm_back (.swap _ _ _) (ready .mixed)
  | mid hm hm' => exact perm_back (.swap _ _ _) (ready (.midPair hm hm' (by decide)))

private theorem add_four {s : List Size} (h : Short s) : Classified (four::s) := by
  cases h with
  | empty => exact short .fourOnly
  | triangle => exact short .fourThree
  | triangle2 => exact ready .mixed
  | triangle3 => exact seed_tail (r:=[three]) .mixed
  | triangle4 => exact seed_tail (r:=[three,three]) .mixed
  | fourOnly => exact ready .fourPair
  | fourThree => exact seed_tail (r:=[three]) .fourPair
  | mid hm hm' => exact perm_back (.swap _ _ _) (ready (.midPair hm hm' (by decide)))

/-- This covers every finite multiset, not just sorted lists. -/
theorem classify (xs : List Size) (hall : ∀ j ∈ xs, 3 ≤ j.val) : Classified xs := by
  induction xs with
  | nil => exact short .empty
  | cons m xs ih =>
    have hm := hall m (by simp)
    have htail (j) (hj : j ∈ xs) := hall j (List.mem_cons_of_mem _ hj)
    by_cases hbig : 7 ≤ m.val
    · exact seed_tail (r:=xs) (.big hbig)
    by_cases hmid : 5 ≤ m.val
    · cases xs with
      | nil => exact short (.mid hmid (by omega))
      | cons j rest => exact seed_tail (r:=rest) (.midPair hmid (by omega) (htail j (by simp)))
    obtain (⟨s,hp,hs⟩ | h) := ih htail
    · apply perm_back (hp.cons m)
      have : m = three ∨ m = four := by
        by_cases h3 : m.val = 3
        · exact Or.inl (Subtype.ext h3)
        · exact Or.inr (Subtype.ext (show m.val=4 by omega))
      rcases this with rfl | rfl
      · exact add_three hs
      · exact add_four hs
    · exact extra h

#print axioms classify
end ClusterGraphAudit.CoreCases
