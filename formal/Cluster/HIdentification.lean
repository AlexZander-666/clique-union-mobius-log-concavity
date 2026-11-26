import Cluster.CliqueFaces
import Cluster.Decomposition

/-!
# The tubing h-polynomial of a disjoint union of cliques

This works with the reduced tubing model in `Cluster.Tubings`. The geometric bridge in `Cluster.Geometry`
identifies clique faces with tubings via `cliqueFaceTubingEquiv` and proves the dimension
formula in `clique_face_dimension`. This module's `faceSum_of_iso_union` states the
corresponding sum for the entire disjoint union, including the whole face.
-/

noncomputable section
open scoped Classical BigOperators

namespace ClusterGraphAudit.HIdentification

open SimpleGraph Tubings

section Iso

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)

private def induceImageIso (S : Set V) : G.induce S ≃g H.induce (e.toEquiv '' S) where
  toEquiv := e.toEquiv.image S
  map_rel_iff' := e.map_rel_iff

private theorem component_image (c : G.ConnectedComponent) :
    e.toEquiv '' c.supp = (e.connectedComponentEquiv c).supp := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (ConnectedComponent.isoEquivSupp e c ⟨x, hx⟩).property
  · intro hy
    let E := ConnectedComponent.isoEquivSupp e c
    let x := E.symm ⟨y, hy⟩
    exact ⟨x.val, x.property, congrArg Subtype.val (E.apply_symm_apply ⟨y, hy⟩)⟩

private def mapTube (S : Tube G) : Tube H := by
  refine ⟨e.toEquiv '' S.val, (induceImageIso e S.val).connected_iff.mp S.property.1, ?_⟩
  obtain ⟨c, hc⟩ := S.property.2
  refine ⟨e.connectedComponentEquiv c, ?_⟩
  rw [← component_image e c, Set.ssubset_iff_subset_ne]
  exact ⟨Set.image_mono hc.le, fun he ↦
    (Set.ssubset_iff_subset_ne.mp hc).2 (e.toEquiv.injective.image_injective he)⟩

/-- The image of the vertex set gives a bijection on the original proper tubes. -/
def tubeIso : Tube G ≃ Tube H where
  toFun := mapTube e
  invFun := mapTube e.symm
  left_inv S := Subtype.ext (e.toEquiv.symm_image_image S.val)
  right_inv S := Subtype.ext (e.toEquiv.image_symm_image S.val)

private theorem map_compatible_iff (S T : Set V) :
    Compatible H (e.toEquiv '' S) (e.toEquiv '' T) ↔ Compatible G S T := by
  have hadj :
      (∀ ⦃v w : W⦄, v ∈ e.toEquiv '' S → w ∈ e.toEquiv '' T → ¬ H.Adj v w) ↔
        (∀ ⦃v w : V⦄, v ∈ S → w ∈ T → ¬ G.Adj v w) := by
    constructor
    · intro h v w hv hw hG
      exact h ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩ (e.map_rel_iff.mpr hG)
    · rintro h _ _ ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩ hH
      exact h hv hw (e.map_rel_iff.mp hH)
  simp only [Compatible, Set.image_subset_image_iff e.toEquiv.injective,
    Set.disjoint_image_iff e.toEquiv.injective, hadj]

private def mapTubing (T : Tubing G) : Tubing H := by
  refine ⟨T.val.map (tubeIso e).toEmbedding, ?_⟩
  intro S hS U hU hne
  change S ∈ T.val.map (tubeIso e).toEmbedding at hS
  change U ∈ T.val.map (tubeIso e).toEmbedding at hU
  obtain ⟨A, hA, rfl⟩ := Finset.mem_map.mp hS
  obtain ⟨B, hB, rfl⟩ := Finset.mem_map.mp hU
  exact (map_compatible_iff e A.val B.val).mpr
    (T.property hA hB (fun he ↦ hne (congrArg _ he)))

/-- Relabelling sends compatible families of proper tubes to compatible families. -/
def tubingIso : Tubing G ≃ Tubing H where
  toFun := mapTubing e
  invFun := mapTubing e.symm
  left_inv T := by
    apply Subtype.ext
    change (T.val.map (tubeIso e).toEmbedding).map (tubeIso e.symm).toEmbedding = T.val
    have he : tubeIso e.symm = (tubeIso e).symm := rfl
    rw [he]
    ext S
    simp
  right_inv T := by
    apply Subtype.ext
    change (T.val.map (tubeIso e.symm).toEmbedding).map (tubeIso e).toEmbedding = T.val
    have he : tubeIso e.symm = (tubeIso e).symm := rfl
    rw [he]
    ext S
    simp

theorem card_tubingIso (T : Tubing G) : (tubingIso e T).val.card = T.val.card :=
  Finset.card_map ..

include e

theorem dimension_iso : dimension G = dimension H := by
  unfold dimension
  rw [Nat.card_congr e.toEquiv, Nat.card_congr e.connectedComponentEquiv]

/-- The original face enumerator is invariant under graph isomorphism. -/
theorem faceSum_iso [Finite V] [Finite W] {R : Type*} [CommSemiring R] (z : R) :
    faceSum G z = faceSum H z := by
  apply Fintype.sum_equiv (tubingIso e)
  intro T
  rw [card_tubingIso e, dimension_iso e]

theorem hPolynomial_iso [Finite V] [Finite W] : hPolynomial G = hPolynomial H :=
  faceSum_iso e _

end Iso

section CliqueUnion

variable (s : List Size)

private theorem first_eq_of_walk {v w : Vertex s} (p : (unionOfCliques s).Walk v w) :
    v.1 = w.1 := by
  induction p with
  | nil => rfl
  | cons h _ ih => exact h.1.trans ih

private theorem reachable_iff_first {v w : Vertex s} :
    (unionOfCliques s).Reachable v w ↔ v.1 = w.1 := by
  constructor
  · rintro ⟨p⟩
    exact first_eq_of_walk s p
  · intro h
    by_cases he : v = w
    · subst w
      exact Reachable.refl _
    · have ha : (unionOfCliques s).Adj v w := ⟨h, he⟩
      exact ha.reachable

private def componentAt (j : Fin s.length) : (unionOfCliques s).ConnectedComponent :=
  (unionOfCliques s).connectedComponentMk ⟨j, ⟨0, (s.get j).property⟩⟩

private theorem mem_componentAt (j : Fin s.length) (v : Vertex s) :
    v ∈ (componentAt s j).supp ↔ v.1 = j := by
  change (unionOfCliques s).connectedComponentMk v =
    (unionOfCliques s).connectedComponentMk ⟨j, ⟨0, (s.get j).property⟩⟩ ↔ _
  rw [ConnectedComponent.eq, reachable_iff_first s]

/-- Components of the labelled disjoint union are exactly the list positions. -/
def cliqueComponents : Fin s.length ≃ (unionOfCliques s).ConnectedComponent :=
  Equiv.ofBijective (componentAt s) ⟨by
    intro j k h
    let v : Vertex s := ⟨j, ⟨0, (s.get j).property⟩⟩
    have hv : v ∈ (componentAt s j).supp := (mem_componentAt s j v).mpr rfl
    exact (mem_componentAt s k v).mp (h ▸ hv), by
    intro c
    obtain ⟨v, rfl⟩ := c.exists_rep
    have hv : v ∈ (componentAt s v.1).supp := (mem_componentAt s v.1 v).mpr rfl
    exact ⟨v.1, (ConnectedComponent.mem_supp_iff _ _).mp hv |>.symm⟩⟩

private def vertexAt (j : Fin s.length) (i : Fin (s.get j).val) : componentAt s j :=
  ⟨⟨j, i⟩, (mem_componentAt s j ⟨j, i⟩).mpr rfl⟩

private theorem vertexAt_injective (j : Fin s.length) : Function.Injective (vertexAt s j) := by
  intro x y h
  exact Sigma.mk.inj_iff.mp (congrArg Subtype.val h) |>.2 |> eq_of_heq

private def vertexAtEquiv (j : Fin s.length) : Fin (s.get j).val ≃ componentAt s j :=
  Equiv.ofBijective (vertexAt s j) ⟨vertexAt_injective s j, by
    rintro ⟨⟨k, i⟩, hv⟩
    have he : k = j := (mem_componentAt s j ⟨k, i⟩).mp hv
    subst k
    exact ⟨i, rfl⟩⟩

/-- Each connected component is the complete graph labelled by its positions in the input. -/
def cliqueComponentIso (j : Fin s.length) :
    (⊤ : SimpleGraph (Fin (s.get j).val)) ≃g (cliqueComponents s j).toSimpleGraph where
  toEquiv := vertexAtEquiv s j
  map_rel_iff' := by
    intro x y
    change (j = j ∧ (⟨j, x⟩ : Vertex s) ≠ ⟨j, y⟩) ↔ x ≠ y
    simp only [true_and]
    constructor
    · intro h he
      subst y
      exact h rfl
    · intro h he
      exact h (Sigma.mk.inj_iff.mp he |>.2 |> eq_of_heq)

/-- The face sum of the disjoint union is the product of the genuine Eulerian factors. -/
theorem hPolynomial_unionOfCliques :
    hPolynomial (unionOfCliques s) = (s.map eulerian).prod := by
  let : Fintype (unionOfCliques s).ConnectedComponent := Fintype.ofFinite _
  rw [hPolynomial_mul, ← List.ofFn_getElem_eq_map s eulerian, List.prod_ofFn]
  symm
  apply Fintype.prod_equiv (cliqueComponents s)
  intro j
  rw [← hPolynomial_iso (cliqueComponentIso s j), CliqueFaces.hPolynomial_top]
  rfl

/-- The same formula works on any vertex type carrying the disjoint union up to isomorphism. -/
theorem hPolynomial_of_iso_union {V : Type*} [Finite V] {G : SimpleGraph V}
    (e : G ≃g unionOfCliques s) : hPolynomial G = (s.map eulerian).prod :=
  (hPolynomial_iso e).trans (hPolynomial_unionOfCliques s)

/-- The decomposition, degree bound and product formula use the same list of components. -/
theorem hPolynomial_of_cluster {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCluster G) :
    ∃ sizes : List Size, Nonempty (G ≃g unionOfCliques sizes) ∧
      n - componentCount G = degreeBound sizes ∧
      hPolynomial G = (sizes.map eulerian).prod := by
  obtain ⟨sizes, ⟨e⟩, hd⟩ := exists_clique_decomposition G hG
  exact ⟨sizes, ⟨e⟩, hd, hPolynomial_of_iso_union sizes e⟩

/-- The decomposition and product formula also hold on an arbitrary finite vertex type. -/
theorem hPolynomial_of_finite_cluster {V : Type*} [Finite V] (G : SimpleGraph V)
    (hG : ∀ x y, x ≠ y → G.Reachable x y → G.Adj x y) :
    ∃ sizes : List Size, Nonempty (G ≃g unionOfCliques sizes) ∧
      dimension G = degreeBound sizes ∧ hPolynomial G = (sizes.map eulerian).prod := by
  let : Fintype V := Fintype.ofFinite V
  let label := Fintype.equivFin V
  let H := G.map label.toEmbedding
  let e : G ≃g H := SimpleGraph.Iso.map label G
  have hH : IsCluster H := by
    intro x y hne hr
    apply e.symm.map_rel_iff.mp
    exact hG _ _ (e.symm.injective.ne hne) ((Iso.reachable_iff (φ := e.symm)).mpr hr)
  obtain ⟨sizes, ⟨f⟩, hd, hp⟩ := hPolynomial_of_cluster H hH
  refine ⟨sizes, ⟨e.trans f⟩, ?_, (hPolynomial_iso e).trans hp⟩
  rw [dimension_iso e, dimension, Nat.card_fin]
  exact hd

/-- The geometric face description transfers as soon as its tubing equivalence preserves the
    stated dimensions. `Faces` must represent all nonempty faces, including the whole polytope. -/
theorem faceSum_of_iso_union {V : Type*} [Finite V] {G : SimpleGraph V}
    (e : G ≃g unionOfCliques s) {Faces : Type*} [Fintype Faces] (faces : Faces ≃ Tubing G)
    (faceDim : Faces → ℕ) (hd : ∀ F, faceDim F = dimension G - (faces F).val.card) :
    (∑ F : Faces, (Polynomial.X - 1 : Polynomial ℤ) ^ faceDim F) = (s.map eulerian).prod :=
  (hPolynomial_of_face_equiv G faces faceDim hd).trans (hPolynomial_of_iso_union s e)

end CliqueUnion

#print axioms tubeIso
#print axioms tubingIso
#print axioms dimension_iso
#print axioms faceSum_iso
#print axioms hPolynomial_iso
#print axioms cliqueComponents
#print axioms cliqueComponentIso
#print axioms hPolynomial_unionOfCliques
#print axioms hPolynomial_of_iso_union
#print axioms hPolynomial_of_cluster
#print axioms hPolynomial_of_finite_cluster
#print axioms faceSum_of_iso_union

end ClusterGraphAudit.HIdentification
