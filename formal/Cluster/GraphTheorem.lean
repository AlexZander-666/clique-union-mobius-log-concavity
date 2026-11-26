import Cluster.GeometryComponents
import Cluster.GeometricClique
import Cluster.GraphTubingTheorem

/-! Conjecture 4.16 for all cluster graphs, using the weighted bond poset and
the actual real Minkowski sum of the connected vertex simplices. -/
noncomputable section
namespace ClusterGraphAudit.GraphTheorem
open Polynomial WeightedBond ClusterGraphAudit.Geometry

def difference {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Polynomial ℤ :=
  C ((-1 : ℤ) ^ Tubings.dimension G) * mobiusPolynomial G - geometricH G

theorem geometric_product {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {s : List Size} (e : G ≃g unionOfCliques s) : geometricH G = (s.map eulerian).prod := by
  rw [geometricH_of_iso_union e]
  simp only [geometricH_eulerian]

theorem difference_of_decomposition {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {s : List Size} (e : G ≃g unionOfCliques s)
    (hd : Tubings.dimension G = degreeBound s) : difference G = productDifference s := by
  rw [difference, hd, GraphTubingTheorem.normalized_mobius_of_iso_union e, geometric_product e]
  rfl

/-- All finite simple graphs whose connected components are cliques, including
empty graphs, graphed directly by the two original invariants. -/
theorem logConcave {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : ∀ x y, x ≠ y → G.Reachable x y → G.Adj x y) :
    CoefficientLC (difference G) (Tubings.dimension G) := by
  obtain ⟨s,⟨e⟩,hd,_⟩ := HIdentification.hPolynomial_of_finite_cluster G hG
  rw [difference_of_decomposition e hd, hd]
  exact verifiedProductClaim s

/-- This form spells out the original sign and degree using n and the actual
number of connected components on a labelled finite vertex set. -/
theorem originalGraphTarget : GraphTarget (fun {_} G ↦ mobiusPolynomial G)
    (fun {_} G ↦ geometricH G) := by
  intro n G hG
  simpa [difference, Tubings.dimension, componentCount] using logConcave G hG

/-- On the same decomposition, the identically zero cases, every positive
coefficient and all internal equalities of the published inequality. -/
theorem equalityCases {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hc : ∀ x y, x ≠ y → G.Reachable x y → G.Adj x y) :
    ∃ s : List Size, Nonempty (G ≃g unionOfCliques s) ∧ Tubings.dimension G = degreeBound s ∧
      (difference G = 0 ↔ ∀ m ∈ s, m.val ≤ 2) ∧
      (∀ i, 0 < (difference G).coeff i ↔ (∃ m ∈ s, 3 ≤ m.val) ∧ i ≤ Tubings.dimension G) ∧
      (∀ i, 0 < i → i < Tubings.dimension G →
        ((difference G).coeff (i - 1) * (difference G).coeff (i + 1) =
          (difference G).coeff i ^ 2 ↔
          (∀ m ∈ s, m.val ≤ 2) ∨ (Equalities.nonSingletons s = [Seeds.three] ∧ i = 1))) := by
  obtain ⟨s,⟨e⟩,hd,_⟩ := HIdentification.hPolynomial_of_finite_cluster G hc
  refine ⟨s,⟨e⟩,hd,?_⟩
  rw [difference_of_decomposition e hd, hd]
  exact ⟨Equalities.productDifference_eq_zero_iff s, Equalities.coeff_pos_iff s,
    fun _ hi hi' ↦ Equalities.interior_lc_eq_iff s hi hi'⟩

#print axioms originalGraphTarget
#print axioms logConcave
#print axioms equalityCases
end ClusterGraphAudit.GraphTheorem
