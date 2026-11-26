import Mathlib

/-! Exposed faces of the Minkowski sum in §3.4 of González D'León and Wachs. -/

noncomputable section
open scoped Pointwise
namespace ClusterGraphAudit.Geometry

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
variable (l : StrongDual ℝ E)

/-- Maximizers of a linear functional add under Minkowski addition, even for
empty summands. The forward direction varies one summand at a time. -/
theorem exposed_add (A B : Set E) :
    l.toExposed (A + B) = l.toExposed A + l.toExposed B := by
  ext z
  constructor
  · rintro ⟨⟨x,hx,y,hy,rfl⟩, h⟩
    refine ⟨x, ⟨hx, ?_⟩, y, ⟨hy, ?_⟩, rfl⟩
    · intro u hu
      simpa using h (u+y) ⟨u,hu,y,hy,rfl⟩
    · intro v hv
      simpa using h (x+v) ⟨x,hx,v,hv,rfl⟩
  · rintro ⟨x,hx,y,hy,rfl⟩
    refine ⟨⟨x,hx.1,y,hy.1,rfl⟩, ?_⟩
    rintro _ ⟨u,hu,v,hv,rfl⟩
    simpa using add_le_add (hx.2 u hu) (hy.2 v hv)

theorem exposed_sum {ι : Type*} (s : Finset ι) (A : ι → Set E) :
    l.toExposed (∑ i ∈ s, A i) = ∑ i ∈ s, l.toExposed (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    ext x
    simp [ContinuousLinearMap.toExposed, Set.mem_zero]
    rintro rfl
    simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, exposed_add, ih]

/-- The exposed face of a convex hull consists of the convex hull of the
maximizing generators, provided a generator attains the supplied bound. -/
theorem exposed_hull (S : Set E) (M : ℝ)
    (hbound : ∀ x ∈ S, l x ≤ M) (hmax : ∃ x ∈ S, l x = M) :
    l.toExposed (convexHull ℝ S) = convexHull ℝ {x ∈ S | l x = M} := by
  let F := convexHull ℝ {x ∈ S | l x = M}
  let C : Set E := {x | l x ≤ M ∧ (l x = M → x ∈ F)}
  have hC : Convex ℝ C := by
    apply convex_iff_forall_pos.mpr
    intro x hx y hy a b ha hb hab
    change l x ≤ M ∧ _ at hx
    change l y ≤ M ∧ _ at hy
    change l (a • x + b • y) ≤ M ∧ _
    rw [map_add, map_smul, map_smul]
    simp only [smul_eq_mul]
    have hM : a*M + b*M = M := by linear_combination M * hab
    refine ⟨(add_le_add (mul_le_mul_of_nonneg_left hx.1 ha.le)
      (mul_le_mul_of_nonneg_left hy.1 hb.le)).trans_eq hM, ?_⟩
    intro he
    have hxe : l x = M := hx.1.eq_of_not_lt fun hlt ↦ by
      linarith only [he, hM, add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hlt ha)
        (mul_le_mul_of_nonneg_left hy.1 hb.le)]
    have hye : l y = M := hy.1.eq_of_not_lt fun hlt ↦ by
      linarith only [he, hM, add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hx.1 ha.le)
        (mul_lt_mul_of_pos_left hlt hb)]
    exact (convex_convexHull ℝ _) (hx.2 hxe) (hy.2 hye) ha.le hb.le hab
  have hHull : convexHull ℝ S ⊆ C := convexHull_min (fun x hx ↦
    ⟨hbound x hx, fun he ↦ subset_convexHull ℝ _ ⟨hx,he⟩⟩) hC
  obtain ⟨u,hu,huM⟩ := hmax
  ext x
  constructor
  · rintro ⟨hx,hh⟩
    exact (hHull hx).2 ((hHull hx).1.antisymm (huM ▸ hh u (subset_convexHull ℝ S hu)))
  · intro hx
    have hxS : x ∈ convexHull ℝ S := convexHull_mono (fun _ h ↦ h.1) hx
    have hxM : M ≤ l x :=
      convexHull_min (fun y (h : y ∈ {z ∈ S | l z = M}) ↦ h.2.ge)
        (convex_halfSpace_ge l.toLinearMap.isLinear M) hx
    exact ⟨hxS, fun y hy ↦ (hHull hy).1.trans hxM⟩

/-- The connected nonempty vertex sets, including the maximal components. -/
def buildingSet {V : Type*} [Fintype V] (G : SimpleGraph V) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter fun B ↦ (G.induce (B : Set V)).Connected

variable {V : Type*} [Fintype V] [DecidableEq V]

def unitVertex (v : V) : V → ℝ := Pi.single v 1

def simplex (B : Finset V) : Set (V → ℝ) :=
  convexHull ℝ (unitVertex '' (B : Set V))

/-- The original polytope as the Minkowski sum of the vertex simplices. -/
def graphAssociahedron (G : SimpleGraph V) : Set (V → ℝ) :=
  ∑ B ∈ buildingSet G, simplex B

variable (u : StrongDual ℝ (V → ℝ))

def maximizingVertices (B : Finset V) : Finset V := by
  classical
  exact B.filter fun i ↦ ∀ j ∈ B, u (unitVertex j) ≤ u (unitVertex i)

theorem exposed_simplex (B : Finset V) (hB : B.Nonempty) :
    u.toExposed (simplex B) = simplex (maximizingVertices u B) := by
  classical
  obtain ⟨v,hv,hm⟩ := B.exists_max_image (fun i ↦ u (unitVertex i)) hB
  unfold simplex
  rw [exposed_hull u (unitVertex '' (B : Set V)) (u (unitVertex v)) (by rintro _ ⟨i,hi,rfl⟩; exact hm i hi)
    ⟨unitVertex v, ⟨v,hv,rfl⟩,rfl⟩]
  congr 1
  ext x
  constructor
  · rintro ⟨⟨i,hi,rfl⟩,he⟩
    exact ⟨i,Finset.mem_filter.mpr ⟨hi,fun j hj ↦ (hm j hj).trans_eq he.symm⟩,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨hib,hh⟩ := Finset.mem_filter.mp hi
    exact ⟨⟨i,hib,rfl⟩, (hm i hib).antisymm (hh v hv)⟩

/-- Every exposed face of the original Minkowski sum comes from retaining the
maximizing vertices in each connected simplex, for the same functional. -/
theorem exposed_graphAssociahedron (G : SimpleGraph V) :
    u.toExposed (graphAssociahedron G) =
      ∑ B ∈ buildingSet G, simplex (maximizingVertices u B) := by
  classical
  rw [graphAssociahedron, exposed_sum]
  refine Finset.sum_congr rfl fun B hB ↦ exposed_simplex u B ?_
  simp only [buildingSet, Finset.mem_filter, Finset.mem_univ, true_and] at hB
  obtain ⟨x⟩ := hB.nonempty
  exact ⟨x.val,x.property⟩

omit [Module ℝ E] [TopologicalSpace E] in
theorem sum_nonempty {ι : Type*} (s : Finset ι) (A : ι → Set E)
    (hn : ∀ i ∈ s, (A i).Nonempty) : (∑ i ∈ s, A i).Nonempty := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hn i (by simp)).add (ih fun j hj ↦ hn j (Finset.mem_insert_of_mem hj))

/-- An exposed face of a Minkowski sum determines each summand's exposed face.
Only attainment of the two functionals on the factors is required. -/
theorem exposed_factor_subset {ι : Type*} (s : Finset ι) (A : ι → Set E)
    (r : StrongDual ℝ E) (hn : ∀ i ∈ s, (l.toExposed (A i)).Nonempty)
    (h : l.toExposed (∑ i ∈ s, A i) ⊆ r.toExposed (∑ i ∈ s, A i)) {i : ι}
    (hi : i ∈ s) : l.toExposed (A i) ⊆ r.toExposed (A i) := by
  classical
  let B := ∑ j ∈ s.erase i, A j
  have hsum : A i + B = ∑ j ∈ s, A j := Finset.add_sum_erase _ _ hi
  have hb : (l.toExposed B).Nonempty := by
    rw [show B = ∑ j ∈ s.erase i, A j from rfl, exposed_sum]
    exact sum_nonempty _ _ fun j hj ↦ hn j (Finset.mem_of_mem_erase hj)
  obtain ⟨b,hb⟩ := hb
  rw [← hsum] at h
  intro a ha
  have hab : a+b ∈ l.toExposed (A i + B) := by
    rw [exposed_add]
    exact ⟨a,ha,b,hb,rfl⟩
  refine ⟨ha.1, fun x hx ↦ ?_⟩
  simpa using (h hab).2 (x+b) ⟨x,hx,b,hb.1,rfl⟩

omit [Fintype V] in
theorem unitVertex_mem_simplex (B : Finset V) (i : V) :
    unitVertex i ∈ simplex B ↔ i ∈ B := by
  constructor
  · intro hi
    by_contra hni
    let p : (V → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
    have hbound : simplex B ⊆ {x | p x ≤ 0} := by
      apply convexHull_min _ (convex_halfSpace_le p.isLinear 0)
      rintro _ ⟨j,hj,rfl⟩
      have hne : i ≠ j := fun e ↦ hni (e ▸ hj)
      simp [p, unitVertex, Pi.single_eq_of_ne hne]
    have he : p (unitVertex i) ≤ 0 := hbound hi
    norm_num [p, unitVertex] at he
  · exact fun hi ↦ subset_convexHull ℝ _ ⟨i,hi,rfl⟩

theorem exposed_simplex_nonempty (B : Finset V) (hB : B.Nonempty) :
    (u.toExposed (simplex B)).Nonempty := by
  classical
  obtain ⟨i,hi,hm⟩ := B.exists_max_image (fun j ↦ u (unitVertex j)) hB
  rw [exposed_simplex u B hB]
  exact ⟨unitVertex i, (unitVertex_mem_simplex _ _).2 (Finset.mem_filter.mpr ⟨hi,hm⟩)⟩

/-- Inclusion of exposed faces is precisely inclusion of their maximizing
vertex sets on every connected induced subgraph. -/
theorem graph_face_subset_iff (r : StrongDual ℝ (V → ℝ)) (G : SimpleGraph V) :
    u.toExposed (graphAssociahedron G) ⊆ r.toExposed (graphAssociahedron G) ↔
      ∀ B ∈ buildingSet G, maximizingVertices u B ⊆ maximizingVertices r B := by
  classical
  have ne (B : Finset V) (hB : B ∈ buildingSet G) : B.Nonempty := by
    simp only [buildingSet, Finset.mem_filter, Finset.mem_univ, true_and] at hB
    obtain ⟨x⟩ := hB.nonempty
    exact ⟨x.val,x.property⟩
  constructor
  · intro h B hB i hi
    have hsub := exposed_factor_subset u (buildingSet G) simplex r
      (fun C hC ↦ exposed_simplex_nonempty u C (ne C hC)) h hB
    rw [exposed_simplex u B (ne B hB), exposed_simplex r B (ne B hB)] at hsub
    exact (unitVertex_mem_simplex _ _).1 (hsub ((unitVertex_mem_simplex _ _).2 hi))
  · intro h
    rw [exposed_graphAssociahedron, exposed_graphAssociahedron]
    exact Finset.sum_le_sum fun B hB ↦
      convexHull_mono (Set.image_mono (show (maximizingVertices u B : Set V) ⊆ _ from h B hB))

/-- The normal fan of this explicitly defined complete-graph nestohedron is
the braid fan: inclusion of geometric faces is refinement of the weak orders. -/
theorem clique_face_subset_iff (r : StrongDual ℝ (V → ℝ)) :
    u.toExposed (graphAssociahedron (⊤ : SimpleGraph V)) ⊆
        r.toExposed (graphAssociahedron (⊤ : SimpleGraph V)) ↔
      ∀ i j : V, u (unitVertex i) ≤ u (unitVertex j) →
        r (unitVertex i) ≤ r (unitVertex j) := by
  classical
  rw [graph_face_subset_iff]
  constructor
  · intro h i j hu
    let B : Finset V := {i,j}
    have hi : i ∈ B := by simp [B]
    have hj : j ∈ B := by simp [B]
    have hB : B ∈ buildingSet (⊤ : SimpleGraph V) := by
      let : Nonempty (B : Set V) := ⟨⟨i,hi⟩⟩
      simp [buildingSet, SimpleGraph.induce_top, SimpleGraph.connected_top]
    have hjm : j ∈ maximizingVertices u B := by
      apply Finset.mem_filter.mpr
      refine ⟨hj, fun k hk ↦ ?_⟩
      rcases (show k = i ∨ k = j by simpa [B] using hk) with rfl | rfl
      · exact hu
      · exact le_rfl
    exact (Finset.mem_filter.mp (h B hB hjm)).2 i hi
  · intro h B _ i hi
    obtain ⟨hib,hm⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hib,fun j hj ↦ h j i (hm j hj)⟩

#print axioms exposed_graphAssociahedron
#print axioms graph_face_subset_iff
#print axioms clique_face_subset_iff
end ClusterGraphAudit.Geometry
