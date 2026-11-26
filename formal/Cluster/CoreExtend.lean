import Cluster.ProductBound

/-! The coefficient-ratio criterion for extending a cluster by more nontrivial cliques. -/

namespace ClusterGraphAudit.CoreExtend

open Polynomial ProductBound

/-- A coefficient ratio and the strict Newton cutoff for the two genuine products. -/
def Good (s : List Size) : Prop :=
  ∃ a b : ℤ, 0 ≤ a ∧ 0 < b ∧
    Bound a b (s.map eulerian).prod (s.map mobiusRow).prod ∧
      ((degreeBound s : ℤ) + 2) * a < 2 * b

private theorem numerator_lt_denominator {s : List Size} {a b : ℤ} (ha : 0 ≤ a)
    (hcut : ((degreeBound s : ℤ) + 2) * a < 2 * b) : a < b := by
  have hda : 0 ≤ (degreeBound s : ℤ) * a := mul_nonneg (by positivity) ha
  nlinarith only [hcut, hda]

theorem Good.strict {s : List Size} (h : Good s) (i : ℕ)
    (hi : 0 < i) (hi' : i < degreeBound s) :
    (productDifference s).coeff (i - 1) * (productDifference s).coeff (i + 1) <
      (productDifference s).coeff i ^ 2 := by
  obtain ⟨a, b, ha, hb, hbound, hcut⟩ := h
  exact strict_of_bound (mobiusProduct_positiveLinearProduct s) (eulerianProduct_nonnegative s)
    (numerator_lt_denominator ha hcut).le hb hbound hcut i hi hi'

theorem Good.positive {s : List Size} (h : Good s) {i : ℕ} (hi : i ≤ degreeBound s) :
    0 < (productDifference s).coeff i := by
  obtain ⟨a, b, ha, hb, hbound, hcut⟩ := h
  have hp := (mobiusProduct_positiveLinearProduct s).coeff_support.1 i hi
  have hcmp := (hbound i).trans_lt (mul_lt_mul_of_pos_right
    (numerator_lt_denominator ha hcut) hp)
  simpa only [productDifference, coeff_sub, sub_pos] using
    (lt_of_mul_lt_mul_left hcmp hb.le)

theorem Good.outside {s : List Size} (h : Good s) {i : ℕ} (hi : degreeBound s < i) :
    (productDifference s).coeff i = 0 := by
  obtain ⟨a, b, _, hb, hbound, _⟩ := h
  have hp := (mobiusProduct_positiveLinearProduct s).coeff_support.2 i hi
  have hcmp := hbound i
  rw [hp, mul_zero, ← mul_zero b] at hcmp
  have hq := (le_of_mul_le_mul_left hcmp hb).antisymm (eulerianProduct_nonnegative s i)
  simp only [productDifference, coeff_sub, hp, hq, sub_self]

theorem Good.coefficientLC {s : List Size} (h : Good s) :
    CoefficientLC (productDifference s) (degreeBound s) := by
  intro i hi hi'
  exact (h.strict i hi hi').le

theorem Good.perm {s t : List Size} (h : Good s) (hperm : s.Perm t) : Good t := by
  obtain ⟨a, b, ha, hb, hbound, hcut⟩ := h
  have hd : degreeBound s = degreeBound t :=
    (hperm.map (fun m : Size ↦ m.val - 1)).sum_eq
  refine ⟨a, b, ha, hb, ?_, ?_⟩
  · simpa only [(hperm.map eulerian).prod_eq, (hperm.map mobiusRow).prod_eq] using hbound
  · simpa only [hd] using hcut

/-- One convolution step preserves the strict cutoff whenever the new factor
compensates for the increase in the degree bound. -/
theorem prepend_of_row {s : List Size} {m : Size} {c e : ℤ}
    (h : Good s) (hc : 0 ≤ c) (he : 0 < e)
    (hrow : Bound c e (eulerian m) (mobiusRow m))
    (hkeep : ((degreeBound (m :: s) : ℤ) + 2) * c ≤ ((degreeBound s : ℤ) + 2) * e) :
    Good (m :: s) := by
  obtain ⟨a, b, ha, hb, hbound, hcut⟩ := h
  refine ⟨c * a, e * b, mul_nonneg hc ha, mul_pos he hb, ?_, ?_⟩
  · exact convolve hc hb.le (linearProduct_nonnegative (mobiusRow_positiveLinearProduct m))
      (eulerianProduct_nonnegative s) hrow hbound
  · have hle := mul_le_mul_of_nonneg_right hkeep ha
    have hlt := mul_lt_mul_of_pos_right hcut he
    nlinarith only [hle, hlt]

private theorem cast_degreeBound_cons (m : Size) (s : List Size) :
    (degreeBound (m :: s) : ℤ) = (degreeBound s : ℤ) + m.val - 1 := by
  change ((m.val - 1 + degreeBound s : ℕ) : ℤ) = _
  push_cast [Nat.cast_sub (Nat.succ_le_of_lt m.property)]
  ring

/-- Every component of order at least three preserves a good ratio once the
current degree is at least six. -/
theorem prepend {s : List Size} (h : Good s) (hd : 6 ≤ degreeBound s) (m : Size)
    (hm : 3 ≤ m.val) : Good (m :: s) := by
  rcases m with ⟨m, hm_pos⟩
  change 3 ≤ m at hm
  by_cases hthree : m = 3
  · subst m
    refine prepend_of_row h (c := 4) (e := 5) (by decide) (by decide) RowBounds.bound_three ?_
    rw [cast_degreeBound_cons]
    change ((degreeBound s : ℤ) + 3 - 1 + 2) * 4 ≤ ((degreeBound s : ℤ) + 2) * 5
    omega
  by_cases hfour : m = 4
  · subst m
    refine prepend_of_row h (c := 3) (e := 7) (by decide) (by decide) RowBounds.bound_four ?_
    rw [cast_degreeBound_cons]
    change ((degreeBound s : ℤ) + 4 - 1 + 2) * 3 ≤ ((degreeBound s : ℤ) + 2) * 7
    omega
  by_cases hfive : m = 5
  · subst m
    have hrow : Bound 1 4 (eulerian ⟨5, hm_pos⟩) (mobiusRow ⟨5, hm_pos⟩) := by
      intro i
      simpa using RowBounds.bound_five i
    refine prepend_of_row h (by decide) (by decide) hrow ?_
    rw [cast_degreeBound_cons]
    change ((degreeBound s : ℤ) + 5 - 1 + 2) * 1 ≤ ((degreeBound s : ℤ) + 2) * 4
    omega
  have hlarge : 6 ≤ m := by omega
  have hrow : Bound 1 (m : ℤ) (eulerian ⟨m, hm_pos⟩) (mobiusRow ⟨m, hm_pos⟩) := by
    intro i
    simpa using RowBounds.bound_large m hlarge i
  refine prepend_of_row h (by decide) (by exact_mod_cast hm_pos) hrow ?_
  rw [cast_degreeBound_cons]
  change ((degreeBound s : ℤ) + m - 1 + 2) * 1 ≤ ((degreeBound s : ℤ) + 2) * m
  have hmZ : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hmul : 0 ≤ (degreeBound s : ℤ) * ((m : ℤ) - 1) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hmZ)
  nlinarith only [hmZ, hmul]

private theorem degreeBound_append (t s : List Size) :
    degreeBound (t ++ s) = degreeBound t + degreeBound s := by
  simp [degreeBound]

/-- A good base of degree at least six can be extended by any finite list of
components of order at least three. -/
theorem prepend_list {s : List Size} (h : Good s) (hd : 6 ≤ degreeBound s) (t : List Size)
    (ht : ∀ m ∈ t, 3 ≤ m.val) : Good (t ++ s) := by
  induction t with
  | nil => exact h
  | cons m t ih =>
    have htail := ih (fun j hj ↦ ht j (List.mem_cons_of_mem m hj))
    have hdeg : 6 ≤ degreeBound (t ++ s) := by
      rw [degreeBound_append]
      omega
    exact prepend htail hdeg m (ht m (by simp))

/-- The bound by `1/m` gives a good ratio for a single component of order six or more. -/
theorem seed_large (m : Size) (hm : 6 ≤ m.val) : Good [m] := by
  refine ⟨1, (m.val : ℤ), by decide, by exact_mod_cast m.property, ?_, ?_⟩
  · intro i
    simpa using RowBounds.bound_large m.val hm i
  · change (((m.val - 1 : ℕ) : ℤ) + 2) * 1 < 2 * (m.val : ℤ)
    rw [Nat.cast_sub (Nat.succ_le_of_lt m.property)]
    omega

/-- One component of order at least seven supports any further components of
order at least three. -/
theorem prepend_large_seed (m : Size) (hm : 7 ≤ m.val) (t : List Size)
    (ht : ∀ j ∈ t, 3 ≤ j.val) : Good (t ++ [m]) := by
  apply prepend_list (seed_large m (by omega)) _ t ht
  change 6 ≤ m.val - 1 + 0
  omega

#print axioms Good.strict
#print axioms Good.positive
#print axioms Good.outside
#print axioms Good.coefficientLC
#print axioms Good.perm
#print axioms prepend_of_row
#print axioms prepend
#print axioms prepend_list
#print axioms seed_large
#print axioms prepend_large_seed

end ClusterGraphAudit.CoreExtend
