import Cluster.MarkedShapes
import Cluster.BondComponents
import Cluster.DeltaInverse

/-! Triangular recurrence of the actual complete-graph Möbius polynomial. -/
noncomputable section
open scoped Classical BigOperators
namespace ClusterGraphAudit.WeightedBond.WeightFibers
open Contraction

def completeMu (n : ℕ) : Polynomial ℤ := mobiusPolynomial (K (Fin n))

theorem completeMu_one : completeMu 1 = 1 := by
  unfold completeMu
  rw [show K (Fin 1) = (⊥ : SimpleGraph (Fin 1)) from Subsingleton.elim _ _]
  exact mobiusPolynomial_edgeless

theorem W_zero (n : ℕ) : W n 0 = if n = 0 then 1 else 0 := by
  simp [W, partSum_zero]

private theorem partSum_above {V : Type*} [Fintype V] (s : Finset V) (k : ℕ) (h : s.card < k) :
    partSum s k = 0 := by
  unfold partSum
  apply Finset.sum_eq_zero
  intro P _
  have hle := P.card_parts_le_card
  simp [show P.parts.card ≠ k by omega]

theorem W_above {n k : ℕ} (h : n < k) : W n k = 0 :=
  partSum_above _ _ (by simpa using h)

@[simp] theorem bracket_one : bracket 1 = 1 := by
  simp [bracket]

theorem W_diag (n : ℕ) : W n n = 1 := by
  induction n with
  | zero => simp [W_zero]
  | succ n ih =>
    apply (nsmul_right_inj (show n + 1 ≠ 0 by omega)).mp
    rw [marked_recurrence, Finset.sum_range_succ]
    have hzero : (∑ q ∈ Finset.range n, (n + 1).choose q •
        (bracket (n + 1 - q) * W q n)) = 0 := by
      apply Finset.sum_eq_zero
      intro q hq
      rw [W_above (Finset.mem_range.mp hq), mul_zero, smul_zero]
    rw [hzero, zero_add]
    simp [ih, Nat.choose_succ_self_right]

theorem completeMu_shape {V : Type*} [Fintype V] (hV : 1 < Fintype.card V) :
    (∑ S : Shape V, shapeWeight S * completeMu S.parts.card) = 0 := by
  let : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rw [← sum_by_shape]
  have h := weighted_partition_recurrence (V := V) SimpleGraph.connected_top hV
  refine Eq.trans (Finset.sum_congr rfl (fun P _ ↦ ?_)) h
  have e := Fintype.equivFinOfCardEq (show Fintype.card (Atom P) = P.partition.val.card by simp)
  exact congrArg (Polynomial.X ^ totalWeight P * ·)
    (BondComponents.mobiusPolynomial_iso (SimpleGraph.Iso.completeGraph e)).symm

theorem sum_by_count {V : Type*} [Fintype V] (f : ℕ → Polynomial ℤ) :
    (∑ k ∈ Finset.range (Fintype.card V + 1), W (Fintype.card V) k * f k) =
      ∑ S : Shape V, shapeWeight S * f S.parts.card := by
  let s := (Finset.univ : Finset V)
  have hc : Fintype.card V = s.card := Finset.card_univ.symm
  simp_rw [hc, ← partSum_card, partSum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  have hs : S.parts.card ≤ s.card := S.card_parts_le_card
  rw [Finset.sum_eq_single S.parts.card]
  · simp [shapeWeight, partWeight]
  · intro k _ h
    simp [Ne.symm h]
  · intro h
    exact (h (Finset.mem_range.mpr (by omega))).elim

theorem completeMu_triangular (n : ℕ) (hn : 1 < n) :
    (∑ k ∈ Finset.range (n + 1), W n k * completeMu k) = 0 := by
  have h := (sum_by_count (V := Fin n) completeMu).trans
    (completeMu_shape (V := Fin n) (by simpa using hn))
  simpa only [Fintype.card_fin] using h

theorem bracket_eq_geometric (n : ℕ) :
    bracket n = DeltaInverse.geometric (Polynomial.X - 1 : Polynomial ℤ) n := by
  rw [DeltaInverse.geometric_X_sub_one, bracket, Fin.sum_univ_eq_sum_range]

theorem W_marked : DeltaInverse.MarkedRecurrence (Polynomial.X - 1 : Polynomial ℤ) W := by
  intro n k
  simpa only [nsmul_eq_mul, bracket_eq_geometric, mul_assoc] using marked_recurrence (n + 1) k

theorem completeMu_solves : DeltaInverse.Solves W completeMu := by
  intro n
  cases n with
  | zero => simp [W_diag, completeMu_one]
  | succ n =>
    have hh := completeMu_triangular (n + 1 + 1) (by omega)
    rw [Finset.sum_range_succ'] at hh
    simpa only [W_zero, Nat.add_one_ne_zero, if_false, zero_mul, add_zero] using hh

/-- The original weighted bond polynomial recovers the signed product for every nonempty clique. -/
theorem completeMu_eq_signedMobiusRow (n : ℕ) :
    completeMu (n + 1) = DeltaInverse.signedMobiusRow (n + 1) :=
  DeltaInverse.eq_signedMobiusRow_of_solves W_marked (by simp [W_zero])
    (fun n ↦ by simp [W_zero]) (fun _ _ ↦ W_above) (fun n ↦ W_diag _) completeMu_solves n

#print axioms packEquiv
#print axioms sum_by_shape
#print axioms markedEquiv
#print axioms marked_recurrence
#print axioms completeMu_one
#print axioms completeMu_triangular
#print axioms completeMu_eq_signedMobiusRow

end ClusterGraphAudit.WeightedBond.WeightFibers
