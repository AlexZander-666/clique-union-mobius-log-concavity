import Cluster.GeometryH

/-! Coordinate relabelling of the actual Minkowski summands, exposed faces, and geometric h. -/
noncomputable section
open scoped Pointwise BigOperators
namespace ClusterGraphAudit.Geometry.GeometricIso

section Transport
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

abbrev FacesOf (A : Set E) := {S : Set E // IsExposed ℝ A S ∧ S.Nonempty}

theorem image_exposed (e : E ≃L[ℝ] F) (l : StrongDual ℝ E) (A : Set E) :
    e '' l.toExposed A = (l.comp e.symm.toContinuousLinearMap).toExposed (e '' A) := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  constructor
  · rintro ⟨x', ⟨hx, hm⟩, he⟩
    obtain rfl := e.injective he
    refine ⟨⟨x', hx, rfl⟩, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply] using hm v hv
  · rintro ⟨⟨x', hx, he⟩, hm⟩
    obtain rfl := e.injective he
    refine ⟨x', ⟨hx, fun v hv ↦ ?_⟩, rfl⟩
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply] using hm (e v) ⟨v, hv, rfl⟩

private def mapFace (e : E ≃L[ℝ] F) {A : Set E} {B : Set F} (h : e '' A = B)
    (p : FacesOf A) : FacesOf B := by
  refine ⟨e '' p.val, ?_, p.property.2.image _⟩
  obtain ⟨l, hl⟩ := p.property.1 p.property.2
  intro _
  refine ⟨l.comp e.symm.toContinuousLinearMap, ?_⟩
  change e '' p.val = (l.comp e.symm.toContinuousLinearMap).toExposed B
  rw [← h, hl]
  exact image_exposed e l A

def facesEquiv (e : E ≃L[ℝ] F) {A : Set E} {B : Set F} (h : e '' A = B) :
    FacesOf A ≃ FacesOf B where
  toFun := mapFace e h
  invFun := mapFace e.symm (by rw [← h]; exact e.toEquiv.symm_image_image A)
  left_inv := fun p ↦ Subtype.ext (e.toEquiv.symm_image_image p.val)
  right_inv := fun p ↦ Subtype.ext (e.toEquiv.image_symm_image p.val)

@[simp] theorem facesEquiv_val (e : E ≃L[ℝ] F) {A : Set E} {B : Set F} (h : e '' A = B)
    (p : FacesOf A) : (facesEquiv e h p).val = e '' p.val := rfl

theorem finrank_image (e : E ≃L[ℝ] F) (S : Set E) :
    Module.finrank ℝ (vectorSpan ℝ (e '' S)) = Module.finrank ℝ (vectorSpan ℝ S) := by
  let a := e.toLinearEquiv.toAffineEquiv.toAffineMap
  change Module.finrank ℝ (vectorSpan ℝ (a '' S)) = _
  rw [← a.map_vectorSpan]
  exact (Submodule.equivMapOfInjective a.linear e.injective (vectorSpan ℝ S)).finrank_eq.symm

end Transport

section Graph
variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
  {G : SimpleGraph V} {H : SimpleGraph W}

def coordinates (e : G ≃g H) : (V → ℝ) ≃L[ℝ] (W → ℝ) :=
  ContinuousLinearEquiv.piCongrLeft ℝ (fun _ ↦ ℝ) e.toEquiv

omit [Fintype V] [Fintype W] in
theorem coordinates_unit (e : G ≃g H) (v : V) :
    coordinates e (unitVertex v) = unitVertex (e v) := by
  ext y
  obtain ⟨w, rfl⟩ := e.surjective y
  change Equiv.piCongrLeft (fun _ : W ↦ ℝ) e.toEquiv (unitVertex v) (e.toEquiv w) = _
  rw [Equiv.piCongrLeft_apply_apply]
  unfold unitVertex
  by_cases hvw : w = v
  · subst w
    simp
  · simp [Pi.single_eq_of_ne hvw, Pi.single_eq_of_ne (e.injective.ne hvw)]

omit [Fintype V] [Fintype W] in
theorem image_simplex (e : G ≃g H) (B : Finset V) :
    coordinates e '' simplex B = simplex (B.map e.toEquiv.toEmbedding) := by
  unfold simplex
  rw [show coordinates e '' convexHull ℝ (unitVertex '' (B : Set V)) =
      convexHull ℝ (coordinates e '' (unitVertex '' (B : Set V))) from
    (coordinates e).toLinearEquiv.toLinearMap.image_convexHull _]
  congr 1
  rw [Finset.coe_map, Set.image_image, Set.image_image]
  exact Set.image_congr fun v _ ↦ coordinates_unit e v

omit [DecidableEq V] [DecidableEq W] in
theorem mem_buildingSet_map (e : G ≃g H) (B : Finset V) :
    e.toEquiv.finsetCongr B ∈ buildingSet H ↔ B ∈ buildingSet G := by
  classical
  simp only [buildingSet, Finset.mem_filter, Finset.mem_univ, true_and]
  change (H.induce ((B.map e.toEquiv.toEmbedding : Finset W) : Set W)).Connected ↔ _
  rw [Finset.coe_map]
  let i : G.induce (B : Set V) ≃g H.induce (e.toEquiv '' (B : Set V)) :=
    ⟨e.toEquiv.image _, e.map_rel_iff⟩
  exact i.connected_iff.symm

theorem image_graphAssociahedron (e : G ≃g H) :
    coordinates e '' graphAssociahedron G = graphAssociahedron H := by
  unfold graphAssociahedron
  change (coordinates e).toLinearEquiv '' _ = _
  rw [Set.image_finsetSum (coordinates e).toLinearEquiv]
  apply Finset.sum_equiv e.toEquiv.finsetCongr
  · intro B
    exact (mem_buildingSet_map e B).symm
  · intro B _
    exact image_simplex e B

def graphFacesEquiv (e : G ≃g H) : NonemptyFaces G ≃ NonemptyFaces H :=
  facesEquiv (coordinates e) (image_graphAssociahedron e)

theorem faceDimension_iso (e : G ≃g H) (p : NonemptyFaces G) :
    faceDimension H (graphFacesEquiv e p) = faceDimension G p :=
  finrank_image (coordinates e) p.val

theorem geometricH_iso (e : G ≃g H) : geometricH G = geometricH H := by
  unfold geometricH
  exact Fintype.sum_equiv (graphFacesEquiv e) _ _ fun p ↦ by rw [faceDimension_iso]

end Graph
#print axioms facesEquiv
#print axioms finrank_image
#print axioms image_graphAssociahedron
#print axioms faceDimension_iso
#print axioms geometricH_iso
end ClusterGraphAudit.Geometry.GeometricIso
