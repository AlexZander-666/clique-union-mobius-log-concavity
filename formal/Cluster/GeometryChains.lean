import Cluster.Geometry
import Cluster.CliqueFaces

/-! Nonempty exposed faces of the literal complete-graph nestohedron and
chains of nonempty proper vertex subsets. -/
noncomputable section
open scoped Classical Pointwise
namespace ClusterGraphAudit.Geometry
open CliqueFaces

variable {V : Type*} [Fintype V] [DecidableEq V]

private def IsCut (f : V → ℝ) (S : ProperSubset V) : Prop :=
  ∀ x ∈ S.val, ∀ y ∉ S.val, f x < f y

def cuts (f : V → ℝ) : ProperChain V := by
  refine ⟨Finset.univ.filter (IsCut f), ?_⟩
  intro S hs T ht _
  have hS := (Finset.mem_filter.mp hs).2
  have hT := (Finset.mem_filter.mp ht).2
  by_contra! hn
  obtain ⟨x,hxs,hxt⟩ := Finset.not_subset.mp hn.1
  obtain ⟨y,hyt,hys⟩ := Finset.not_subset.mp hn.2
  exact (hS x hxs y hys).asymm (hT y hyt x hxt)

private theorem mem_cuts {f : V → ℝ} {S : ProperSubset V} :
    S ∈ (cuts f).val ↔ IsCut f S := by simp [cuts]

private theorem eq_cuts_iff {f g : V → ℝ} :
    cuts f = cuts g ↔ ∀ x y, f x < f y ↔ g x < g y := by
  have sep (w : V → ℝ) (x y : V) :
      w x < w y ↔ ∃ S ∈ (cuts w).val, x ∈ S.val ∧ y ∉ S.val := by
    constructor
    · intro h
      let L := Finset.univ.filter fun i ↦ w i ≤ w x
      have hx : x ∈ L := by simp [L]
      have hy : y ∉ L := by simp [L,h.not_ge]
      let S : ProperSubset V := ⟨L, ⟨x,hx⟩, fun e ↦ hy (e ▸ Finset.mem_univ y)⟩
      refine ⟨S,mem_cuts.mpr ?_,hx,hy⟩
      intro i hi j hj
      exact ((Finset.mem_filter.mp hi).2).trans_lt
        (lt_of_not_ge fun hl ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩))
    · rintro ⟨S,hs,hx,hy⟩
      exact mem_cuts.mp hs x hx y hy
  constructor
  · intro h x y
    rw [sep f, sep g, h]
  · intro h
    apply Subtype.ext
    ext S
    simp only [mem_cuts, IsCut, h]

private theorem cuts_level (C : ProperChain V) :
    cuts (fun i ↦ (level C i : ℝ)) = C := by
  apply Subtype.ext
  ext S
  rw [mem_cuts]
  constructor
  · intro h
    obtain ⟨x,hx,hmax⟩ := S.val.exists_max_image (level C) S.property.1
    have hn : (Finset.univ \ S.val).Nonempty := by
      obtain ⟨y,_,hy⟩ := Finset.not_subset.mp
        (show ¬Finset.univ ⊆ S.val from fun e ↦ S.property.2 (Finset.Subset.antisymm (Finset.subset_univ _) e))
      exact ⟨y,by simp [hy]⟩
    obtain ⟨y,hy,hmin⟩ := (Finset.univ \ S.val).exists_min_image (level C) hn
    have hxy := h x hx y (Finset.mem_sdiff.mp hy).2
    change (level C x : ℝ) < level C y at hxy
    obtain ⟨T,hT,hxT,hyT⟩ := (level_lt_iff C x y).mp (by exact_mod_cast hxy)
    have e : T = S := by
      apply Subtype.ext
      ext z
      constructor
      · intro hz
        by_contra hzs
        exact ((level_lt_iff C z y).mpr ⟨T,hT,hz,hyT⟩).not_ge (hmin z (by simp [hzs]))
      · intro hz
        by_contra hzt
        exact ((level_lt_iff C x z).mpr ⟨T,hT,hxT,hzt⟩).not_ge (hmax z hz)
    exact e ▸ hT
  · intro hS x hx y hy
    change (level C x : ℝ) < level C y
    exact_mod_cast (level_lt_iff C x y).mpr ⟨S,hS,hx,hy⟩

private def form (f : V → ℝ) : StrongDual ℝ (V → ℝ) :=
  ∑ i, f i • ContinuousLinearMap.proj i

private theorem form_unit (f : V → ℝ) (i : V) : form f (unitVertex i) = f i := by
  simp [form, unitVertex, sum_apply, Pi.single_apply]

/-- A face is a nonempty exposed subset of the actual subset of ℝ^V. -/
def NonemptyFaces (G : SimpleGraph V) :=
  {F : Set (V → ℝ) // IsExposed ℝ (graphAssociahedron G) F ∧ F.Nonempty}

theorem exposed_nonempty (G : SimpleGraph V) (u : StrongDual ℝ (V → ℝ)) :
    (u.toExposed (graphAssociahedron G)).Nonempty := by
  rw [graphAssociahedron, exposed_sum]
  classical
  apply sum_nonempty
  intro B hB
  apply exposed_simplex_nonempty
  simp only [buildingSet, Finset.mem_filter, Finset.mem_univ, true_and] at hB
  obtain ⟨v⟩ := hB.nonempty
  exact ⟨v.val,v.property⟩

def face (u : StrongDual ℝ (V → ℝ)) : NonemptyFaces (⊤ : SimpleGraph V) :=
  ⟨_,ContinuousLinearMap.toExposed.isExposed (l := u),exposed_nonempty _ u⟩

private theorem same_face_iff (u r : StrongDual ℝ (V → ℝ)) :
    face u = face r ↔ cuts (fun i ↦ u (unitVertex i)) = cuts (fun i ↦ r (unitVertex i)) := by
  rw [eq_cuts_iff]
  constructor
  · intro he x y
    have he' := congrArg Subtype.val he
    rw [lt_iff_not_ge, lt_iff_not_ge]
    exact not_congr ⟨(clique_face_subset_iff u r).mp he'.le y x,
      (clique_face_subset_iff r u).mp he'.ge y x⟩
  · intro h
    apply Subtype.ext
    apply Set.Subset.antisymm
    · exact (clique_face_subset_iff u r).mpr fun i j hij ↦
        le_of_not_gt fun hji ↦ hij.not_gt ((h j i).mpr hji)
    · exact (clique_face_subset_iff r u).mpr fun i j hij ↦
        le_of_not_gt fun hji ↦ hij.not_gt ((h j i).mp hji)

/-- A genuine face-to-chain equivalence for the original Minkowski sum. -/
def cliqueFaceEquiv : NonemptyFaces (⊤ : SimpleGraph V) ≃ ProperChain V := by
  let expose (F : NonemptyFaces (⊤ : SimpleGraph V)) := (F.property.1 F.property.2).choose
  have rep (F : NonemptyFaces (⊤ : SimpleGraph V)) : F = face (expose F) :=
    Subtype.ext (F.property.1 F.property.2).choose_spec
  let toFace (C : ProperChain V) := face (form fun i ↦ (level C i : ℝ))
  refine ⟨fun F ↦ cuts (fun i ↦ expose F (unitVertex i)), toFace, ?_, ?_⟩
  · intro F
    apply Eq.trans _ (rep F).symm
    apply (same_face_iff _ _).mpr
    simp only [form_unit, cuts_level]
  · intro C
    have hh := (same_face_iff _ _).mp (rep (toFace C)).symm
    simpa only [toFace, form_unit, cuts_level] using hh

#print axioms cliqueFaceEquiv

theorem cliqueFaceEquiv_face (u : StrongDual ℝ (V → ℝ)) :
    cliqueFaceEquiv (face u) = cuts (fun i ↦ u (unitVertex i)) := by
  let r := ((face u).property.1 (face u).property.2).choose
  have h : face u = face r := Subtype.ext ((face u).property.1 (face u).property.2).choose_spec
  exact (same_face_iff r u).mp h.symm

def cliqueFaceTubingEquiv : NonemptyFaces (⊤ : SimpleGraph V) ≃ Tubings.Tubing (⊤ : SimpleGraph V) :=
  cliqueFaceEquiv.trans (tubingEquiv V).symm

#print axioms cliqueFaceTubingEquiv

/-- Each nonmaximum score is the last score in exactly one proper lower cut. -/
theorem card_cuts [Nonempty V] (f : V → ℝ) :
    (cuts f).val.card + 1 = (Finset.univ.image f).card := by
  classical
  obtain ⟨top,_,htop⟩ := Finset.univ.exists_max_image f Finset.univ_nonempty
  let val (S : ProperSubset V) := (S.val.image f).max' (S.property.1.image f)
  have mem (S : ProperSubset V) : val S ∈ S.val.image f := Finset.max'_mem _ _
  have leval (S : ProperSubset V) (i : V) (hi : i ∈ S.val) : f i ≤ val S :=
    Finset.le_max' _ _ (Finset.mem_image_of_mem _ hi)
  have initial {S : ProperSubset V} (hs : S ∈ (cuts f).val) (i : V) :
      i ∈ S.val ↔ f i ≤ val S := by
    refine ⟨leval S i, fun h ↦ ?_⟩
    by_contra hi
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp (mem S)
    exact h.not_gt (he ▸ mem_cuts.mp hs j hj i hi)
  let L := Finset.univ.image f
  have topin : f top ∈ L := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have card : (cuts f).val.card = (L.erase (f top)).card := by
    apply Finset.card_bij (fun S _ ↦ val S)
    · intro S hS
      obtain ⟨i,_,he⟩ := Finset.mem_image.mp (mem S)
      apply Finset.mem_erase.mpr
      refine ⟨?_,he ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      intro heq
      apply S.property.2
      apply Finset.eq_univ_of_forall
      exact fun j ↦ (initial hS j).mpr ((htop j (Finset.mem_univ j)).trans_eq heq.symm)
    · intro S hS T hT he
      apply Subtype.ext
      ext i
      rw [initial hS, initial hT, he]
    · intro v hv
      obtain ⟨hne,hL⟩ := Finset.mem_erase.mp hv
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hL
      let low := Finset.univ.filter fun j ↦ f j ≤ v
      have hil : i ∈ low := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi.le⟩
      have ht : top ∉ low := fun h ↦ hne ((Finset.mem_filter.mp h).2.antisymm
        (hi ▸ htop i (Finset.mem_univ _))).symm
      let S : ProperSubset V := ⟨low,⟨i,hil⟩,fun e ↦ ht (e ▸ Finset.mem_univ _)⟩
      refine ⟨S,mem_cuts.mpr ?_, ?_⟩
      · intro x hx y hy
        exact ((Finset.mem_filter.mp hx).2).trans_lt (lt_of_not_ge fun hl ↦
          hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩))
      · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp (mem S)
        exact ((he ▸ (Finset.mem_filter.mp hj).2 : val S ≤ v)).antisymm (hi ▸ leval S i hil)
  rw [card, Finset.card_erase_add_one topin]

#print axioms card_cuts
end ClusterGraphAudit.Geometry
