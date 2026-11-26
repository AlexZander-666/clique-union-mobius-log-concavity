import Cluster.RowBounds
import Cluster.RowComparison

/-! Coefficient comparisons multiply under convolution and imply a strict Newton margin. -/

noncomputable section
namespace ClusterGraphAudit.ProductBound
open Polynomial RowComparison

/-- A rational upper bound on the ratio of two coefficient sequences, without division. -/
def Bound (a b : ℤ) (q p : Polynomial ℤ) : Prop :=
  ∀ i, b*q.coeff i ≤ a*p.coeff i

theorem convolve {a b c e : ℤ} {q p v w : Polynomial ℤ}
    (ha : 0 ≤ a) (he : 0 ≤ e)
    (hp : Nonnegative p) (hv : Nonnegative v)
    (h₁ : Bound a b q p) (h₂ : Bound c e v w) :
    Bound (a*c) (b*e) (q*v) (p*w) := by
  intro i
  simp only [coeff_mul, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  have h := mul_le_mul (h₁ x.1) (h₂ x.2) (mul_nonneg he (hv _)) (mul_nonneg ha (hp _))
  calc
    _ = (b*q.coeff x.1)*(e*v.coeff x.2) := by ring
    _ ≤ (a*p.coeff x.1)*(c*w.coeff x.2) := h
    _ = _ := by ring

theorem eulerian_nonnegative (s : Size) : Nonnegative (eulerian s) := by
  intro i
  rw [eulerian, finsetSum_coeff]
  apply Finset.sum_nonneg
  intro π _
  rw [coeff_X_pow]
  split <;> decide

theorem eulerianProduct_nonnegative (s : List Size) :
    Nonnegative ((s.map eulerian).prod) := by
  induction s with
  | nil =>
    intro i
    simp [coeff_one, apply_ite]
  | cons m s ih => exact (eulerian_nonnegative m).mul ih

theorem linearProduct_nonnegative {d p} (h : PositiveLinearProduct d p) : Nonnegative p := by
  intro i
  by_cases hi : i ≤ d
  · exact (h.coeff_support.1 i hi).le
  · rw [h.coeff_support.2 i (by omega)]

/-- Check just the coefficient ratio and one scalar inequality for any genuine product
of positive linear factors. A zero coefficient in the subtrahend is allowed. -/
theorem strict_of_bound {d : ℕ} {q p : Polynomial ℤ} {a b : ℤ}
    (hp : PositiveLinearProduct d p) (hq : Nonnegative q) (hab : a ≤ b) (hb : 0 < b)
    (h : Bound a b q p) (hcut : ((d : ℤ)+2)*a < 2*b)
    (i : ℕ) (hi : 0 < i) (hi' : i < d) :
    (p-q).coeff (i-1)*(p-q).coeff (i+1) < (p-q).coeff i^2 := by
  apply coeff_sub_strict_of_newton hi hi'
  · intro j hj
    refine ⟨hq j, ?_⟩
    exact le_of_mul_le_mul_left ((h j).trans (mul_le_mul_of_nonneg_right hab
      (hp.coeff_support.1 j hj).le)) hb
  · exact hp.coeff_support.1 i hi'.le
  · have hm := mul_le_mul_of_nonneg_left (h i) (show 0 ≤ (d : ℤ)+2 by positivity)
    have hc := mul_lt_mul_of_pos_right hcut (hp.coeff_support.1 i hi'.le)
    apply lt_of_mul_lt_mul_left (a := b)
    · nlinarith only [hm,hc]
    · omega
  · exact newton_of_positiveLinearProduct hp hi hi'

private def scale (s : List Size) : ℕ := (s.map Subtype.val).prod

private theorem scale_pos (s : List Size) : 0 < scale s := by
  induction s with
  | nil => decide +revert
  | cons m s ih => exact Nat.mul_pos m.property ih

private theorem degree_le_scale (s : List Size) : degreeBound s+1 ≤ scale s := by
  induction s with
  | nil => decide +revert
  | cons m s ih =>
    change (m.val-1 + degreeBound s)+1 ≤ m.val*scale s
    have hscale := scale_pos s
    have hm := m.property
    have h' : (m.val-1)*1 ≤ (m.val-1)*scale s := Nat.mul_le_mul_left _ hscale
    have he : m.val = (m.val-1)+1 := by omega
    rw [he, Nat.add_mul, Nat.one_mul]
    omega

private theorem bound_large_product (s : List Size) (hs : ∀ m ∈ s, 6 ≤ m.val) :
    Bound 1 (scale s) ((s.map eulerian).prod) ((s.map mobiusRow).prod) := by
  induction s with
  | nil => intro i; simp [scale]
  | cons m s ih =>
    have hm := hs m (by simp)
    have hrow : Bound 1 (m.val : ℤ) (eulerian m) (mobiusRow m) := by
      intro i
      simpa using RowBounds.bound_large m.val hm i
    have htail := ih (fun j hj ↦ hs j (by simp [hj]))
    have h := convolve (by decide : (0 : ℤ) ≤ 1) (Int.natCast_nonneg (scale s))
      (linearProduct_nonnegative (mobiusRow_positiveLinearProduct m))
      (eulerianProduct_nonnegative s) hrow htail
    simpa [scale] using h

/-- On the product side of the graph formulas, all clique unions with every component
of order at least six satisfy strict log-concavity at all interior indices. -/
theorem strict_large_components (s : List Size) (hs : ∀ m ∈ s, 6 ≤ m.val)
    (i : ℕ) (hi : 0 < i) (hi' : i < degreeBound s) :
    (productDifference s).coeff (i-1)*(productDifference s).coeff (i+1) <
      (productDifference s).coeff i ^ 2 := by
  have hp := mobiusProduct_positiveLinearProduct s
  have hr := bound_large_product s hs
  have hn := scale_pos s
  have hd := degree_le_scale s
  apply strict_of_bound hp (eulerianProduct_nonnegative s) (a:=1) (b:=(scale s : ℤ))
    (by omega) (by omega) hr _ i hi hi'
  simp only [mul_one]
  omega

#print axioms strict_of_bound
#print axioms strict_large_components
end ClusterGraphAudit.ProductBound
