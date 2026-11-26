import Cluster.GeometryH
import Cluster.FaceDimension
import Cluster.BondTriangular
import Cluster.ProductTheorem

/-! Unconditional geometric and weighted-poset conclusions for a single clique. -/
noncomputable section
namespace ClusterGraphAudit.Geometry
open WeightedBond WeightFibers Polynomial

theorem geometricH_top {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] :
    geometricH (⊤ : SimpleGraph V) = Tubings.hPolynomial (⊤ : SimpleGraph V) := by
  apply Tubings.hPolynomial_of_face_equiv _ cliqueFaceTubingEquiv _ 
  intro F
  rw [Tubings.dimension_connected _ SimpleGraph.connected_top, Nat.card_eq_fintype_card]
  exact clique_face_dimension F

theorem geometricH_eulerian (m : Size) :
    geometricH (⊤ : SimpleGraph (Fin m.val)) = eulerian m := by
  let : Nonempty (Fin m.val) := ⟨⟨0,m.property⟩⟩
  rw [geometricH_top, CliqueFaces.hPolynomial_top m]

theorem signed_mobius_top (m : Size) :
    C ((-1 : ℤ)^(m.val - 1)) * mobiusPolynomial (⊤ : SimpleGraph (Fin m.val)) = mobiusRow m := by
  obtain ⟨n,hn⟩ := m
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h := completeMu_eq_signedMobiusRow k
  simp only [completeMu, DeltaInverse.signedMobiusRow, Nat.zero_lt_succ, dite_true] at h
  rw [h, map_pow, map_neg, map_one, ← mul_assoc, ← mul_pow]
  simp

/-- Original geometric face polynomial and Möbius sum, with the paper's sign. -/
theorem complete_graph_lc (m : Size) :
    CoefficientLC (C ((-1 : ℤ)^(m.val-1)) * mobiusPolynomial (⊤ : SimpleGraph (Fin m.val))
      - geometricH (⊤ : SimpleGraph (Fin m.val))) (m.val-1) := by
  rw [signed_mobius_top, geometricH_eulerian]
  simpa [productDifference,degreeBound] using verifiedProductClaim [m]

#print axioms geometricH_eulerian
#print axioms complete_graph_lc
end ClusterGraphAudit.Geometry
