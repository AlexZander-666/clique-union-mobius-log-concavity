import Cluster.BondTriangular
import Cluster.ProductTheorem
import Cluster.Equalities

/-! The signed weighted-bond-poset difference with the proper-tubing face sum. -/
noncomputable section
open scoped Classical BigOperators

namespace ClusterGraphAudit.GraphTubingTheorem
open Polynomial WeightedBond

private theorem mobius_clique (m : Size) :
    mobiusPolynomial (⊤ : SimpleGraph (Fin m.val)) =
      (-1 : Polynomial ℤ) ^ (m.val - 1) * mobiusRow m := by
  obtain ⟨n, hn⟩ := m
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  simpa only [WeightFibers.completeMu, DeltaInverse.signedMobiusRow, dif_pos hn] using
    WeightFibers.completeMu_eq_signedMobiusRow r

private theorem signed_product (s : List Size) :
    (s.map (fun m ↦ mobiusPolynomial (⊤ : SimpleGraph (Fin m.val)))).prod =
      (-1 : Polynomial ℤ) ^ degreeBound s * (s.map mobiusRow).prod := by
  induction s with
  | nil => simp [degreeBound]
  | cons a s ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [ih, mobius_clique]
    change _ = (-1 : Polynomial ℤ) ^ (a.val - 1 + degreeBound s) * _
    rw [pow_add]
    ring

/-- Both sign factors are determined by the sum of the component dimensions. -/
theorem normalized_mobius_of_iso_union {V : Type*} [Fintype V] {G : SimpleGraph V}
    {s : List Size} (e : G ≃g unionOfCliques s) :
    C ((-1 : ℤ) ^ degreeBound s) * mobiusPolynomial G = (s.map mobiusRow).prod := by
  rw [BondComponents.mobiusPolynomial_of_iso_union e, signed_product, map_pow, map_neg, map_one,
    ← mul_assoc, ← mul_pow]
  simp

/-- Difference on the actual graph with the sign, the incidence-algebra Möbius function,
and the polynomial counting tubings by complementary dimension. -/
def difference {V : Type*} [Fintype V] (G : SimpleGraph V) : Polynomial ℤ :=
  C ((-1 : ℤ) ^ Tubings.dimension G) * mobiusPolynomial G - Tubings.hPolynomial G

theorem difference_of_decomposition {V : Type*} [Fintype V] {G : SimpleGraph V}
    {s : List Size} (e : G ≃g unionOfCliques s) (hd : Tubings.dimension G = degreeBound s) :
    difference G = productDifference s := by
  rw [difference, hd, normalized_mobius_of_iso_union e, HIdentification.hPolynomial_of_iso_union s e]
  rfl

/-- Native weighted Möbius and tubing polynomials on the very same labelled graph. -/
theorem graphBridges : GraphBridges (fun {_} G ↦ mobiusPolynomial G)
    (fun {_} G ↦ Tubings.hPolynomial G) := by
  intro n G hG
  obtain ⟨s, ⟨e⟩, hd, hh⟩ := HIdentification.hPolynomial_of_cluster G hG
  exact ⟨s, ⟨e⟩, hd, hd ▸ normalized_mobius_of_iso_union e, hh⟩

theorem graphTarget : GraphTarget (fun {_} G ↦ mobiusPolynomial G)
    (fun {_} G ↦ Tubings.hPolynomial G) :=
  graphTarget_of_bridges verifiedProductClaim graphBridges

/-- The same coefficient inequalities for every finite vertex type, including the empty graph. -/
theorem logConcave {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hc : ∀ x y, x ≠ y → G.Reachable x y → G.Adj x y) :
    CoefficientLC (difference G) (Tubings.dimension G) := by
  obtain ⟨s, ⟨e⟩, hd, _⟩ := HIdentification.hPolynomial_of_finite_cluster G hc
  rw [difference_of_decomposition e hd, hd]
  exact verifiedProductClaim s

/-- A clique decomposition records the zero cases, positive support and interior equalities. -/
theorem equalityCases {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hc : ∀ x y, x ≠ y → G.Reachable x y → G.Adj x y) :
    ∃ s : List Size, Nonempty (G ≃g unionOfCliques s) ∧ Tubings.dimension G = degreeBound s ∧
      (difference G = 0 ↔ ∀ m ∈ s, m.val ≤ 2) ∧
      (∀ i, 0 < (difference G).coeff i ↔ (∃ m ∈ s, 3 ≤ m.val) ∧ i ≤ Tubings.dimension G) ∧
      (∀ i, 0 < i → i < Tubings.dimension G →
        ((difference G).coeff (i - 1) * (difference G).coeff (i + 1) =
          (difference G).coeff i ^ 2 ↔
        (∀ m ∈ s, m.val ≤ 2) ∨ (Equalities.nonSingletons s = [Seeds.three] ∧ i = 1))) := by
  obtain ⟨s, ⟨e⟩, hd, _⟩ := HIdentification.hPolynomial_of_finite_cluster G hc
  refine ⟨s, ⟨e⟩, hd, ?_⟩
  rw [difference_of_decomposition e hd, hd]
  exact ⟨Equalities.productDifference_eq_zero_iff s, Equalities.coeff_pos_iff s,
    fun _ hi hd ↦ Equalities.interior_lc_eq_iff s hi hd⟩

#print axioms normalized_mobius_of_iso_union
#print axioms graphBridges
#print axioms graphTarget
#print axioms logConcave
#print axioms equalityCases

end ClusterGraphAudit.GraphTubingTheorem
