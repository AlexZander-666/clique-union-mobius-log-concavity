import Cluster.FaceDirections

/-! Actual affine dimensions computed from the fibers of the exposing functional. -/
noncomputable section
open scoped Classical
namespace ClusterGraphAudit.Geometry
open CliqueFaces

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

private def pushCoordinates (q : V → C) : (V → ℝ) →ₗ[ℝ] (C → ℝ) where
  toFun x := ∑ i, x i • unitVertex (q i)
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum, smul_smul]

omit [Fintype C] in
private theorem push_unit (q : V → C) (i : V) :
    pushCoordinates q (unitVertex i) = unitVertex (q i) := by
  classical
  change (∑ j, unitVertex i j • unitVertex (q j)) = _
  simp [unitVertex, Pi.single_apply, ite_smul]

private theorem coordinates (x : V → ℝ) : (∑ i, x i • unitVertex i) = x := by
  classical
  ext j
  simp [Finset.sum_apply, unitVertex, Pi.single_apply, mul_ite]

omit [DecidableEq V] [Fintype C] in
private theorem push_coordinates (q : V → C) (x : V → ℝ) :
    pushCoordinates q x = ∑ i, x i • unitVertex (q i) := rfl

theorem finrank_tieSpan (q : V → C) (hq : Function.Surjective q) :
    Module.finrank ℝ (tieSpan q) + Fintype.card C = Fintype.card V := by
  classical
  let s : C → V := Function.surjInv hq
  have hs : ∀ c, q (s c) = c := Function.rightInverse_surjInv hq
  have hker : tieSpan q = LinearMap.ker (pushCoordinates q) := by
    apply le_antisymm
    · rw [tieSpan, Submodule.span_le]
      rintro _ ⟨i,j,he,rfl⟩
      change pushCoordinates q (unitVertex i - unitVertex j) = 0
      rw [map_sub, push_unit, push_unit, he, sub_self]
    · intro x hx
      have he : pushCoordinates q x = 0 := hx
      have hz := congrArg (pushCoordinates s) he
      rw [push_coordinates q, map_sum, map_zero] at hz
      simp only [map_smul, push_unit] at hz
      have hd : (∑ i, x i • (unitVertex i - unitVertex (s (q i)))) = x := by
        simp only [smul_sub, Finset.sum_sub_distrib, coordinates, hz, sub_zero]
      rw [← hd]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨i,s (q i),(hs (q i)).symm,rfl⟩)
  have hsurj : Function.Surjective (pushCoordinates q) := by
    intro y
    refine ⟨pushCoordinates s y, ?_⟩
    rw [push_coordinates s, map_sum]
    simp only [map_smul, push_unit, hs, coordinates]
  have hr := (pushCoordinates q).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, ← hker,
    Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at hr
  omega

/-- Each distinct coordinate value of the exposing linear functional gives one
independent affine constraint. -/
theorem clique_face_finrank (u : StrongDual ℝ (V → ℝ)) :
    Module.finrank ℝ (vectorSpan ℝ (face u).val) +
      (Finset.univ.image fun i ↦ u (unitVertex i)).card = Fintype.card V := by
  let f := fun i ↦ u (unitVertex i)
  let L := Finset.univ.image f
  let q (i : V) : L := ⟨f i,Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have hq : Function.Surjective q := by
    intro c
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp c.property
    exact ⟨i,Subtype.ext hi⟩
  have span_eq : tieSpan q = tieSpan f := by
    unfold tieSpan
    simp [q, Subtype.ext_iff]
  rw [clique_face_direction]
  change Module.finrank ℝ (tieSpan f) + L.card = _
  rw [← span_eq]
  simpa only [Fintype.card_coe] using finrank_tieSpan q hq

theorem clique_face_dimension [Nonempty V] (F : NonemptyFaces (⊤ : SimpleGraph V)) :
    Module.finrank ℝ (vectorSpan ℝ F.val) =
      Fintype.card V - 1 - (cliqueFaceTubingEquiv F).val.card := by
  obtain ⟨u,hu⟩ := F.property.1 F.property.2
  have hF : F = face u := Subtype.ext hu
  subst F
  have hd := clique_face_finrank u
  have hc := card_cuts (fun i ↦ u (unitVertex i))
  have hk := card_tubingEquiv V (cliqueFaceTubingEquiv (face u))
  change ((tubingEquiv V) ((tubingEquiv V).symm (cliqueFaceEquiv (face u)))).val.card = _ at hk
  rw [Equiv.apply_symm_apply, cliqueFaceEquiv_face] at hk
  omega

#print axioms finrank_tieSpan
#print axioms clique_face_finrank
#print axioms clique_face_dimension
end ClusterGraphAudit.Geometry
