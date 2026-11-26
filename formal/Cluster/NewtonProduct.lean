import Cluster.NewtonMargin

/-! Newton inequalities for products of linear factors with positive coefficients. -/

namespace ClusterGraphAudit

open Polynomial

/-- A factorization into linear polynomials with strictly positive coefficients.
The index counts the linear factors. -/
inductive PositiveLinearProduct : ℕ → Polynomial ℤ → Prop
  | one : PositiveLinearProduct 0 1
  | step {d : ℕ} {P : Polynomial ℤ} {a b : ℤ} (ha : 0 < a) (hb : 0 < b)
      (hP : PositiveLinearProduct d P) :
      PositiveLinearProduct (d + 1) ((C a + C b * X) * P)

namespace PositiveLinearProduct

theorem mul {d e : ℕ} {P Q : Polynomial ℤ} (hP : PositiveLinearProduct d P)
    (hQ : PositiveLinearProduct e Q) : PositiveLinearProduct (d + e) (P * Q) := by
  induction hP with
  | one => simpa using hQ
  | @step d P a b ha hb _ ih =>
    simpa only [mul_assoc, Nat.add_right_comm d 1 e] using step ha hb ih

private theorem coeff_linear_mul (P : Polynomial ℤ) (a b : ℤ) (i : ℕ) :
    ((C a + C b * X) * P).coeff i =
      a * P.coeff i + b * (if i = 0 then 0 else P.coeff (i - 1)) := by
  cases i <;> simp [add_mul, mul_assoc]

/-- Each coefficient up to the number of factors is positive, and all further coefficients vanish. -/
theorem coeff_support {d : ℕ} {P : Polynomial ℤ} (hP : PositiveLinearProduct d P) :
    (∀ i ≤ d, 0 < P.coeff i) ∧ (∀ i > d, P.coeff i = 0) := by
  induction hP with
  | one =>
    constructor
    · intro i hi
      have : i = 0 := by omega
      simp [this]
    · intro i hi
      simp [coeff_one, Nat.ne_of_gt hi]
  | @step d P a b ha hb _ ih =>
    obtain ⟨hpos, hzero⟩ := ih
    constructor
    · intro i hi
      rw [coeff_linear_mul]
      by_cases hid : i ≤ d
      · have htail : 0 ≤ (if i = 0 then 0 else P.coeff (i - 1)) := by
          split
          · exact le_rfl
          · exact (hpos _ (by omega)).le
        exact add_pos_of_pos_of_nonneg (mul_pos ha (hpos i hid)) (mul_nonneg hb.le htail)
      · have hi' : i = d + 1 := by omega
        subst i
        simpa [hzero (d + 1) (by omega)] using mul_pos hb (hpos d le_rfl)
    · intro i hi
      rw [coeff_linear_mul]
      simp [hzero i (by omega), hzero (i - 1) (by omega), show i ≠ 0 by omega]

/-- The binomially normalized coefficient sequence is extended by zero on negative indices.
On indices above the degree, the binomial coefficient vanishes, so the quotient is zero. -/
private def normalized (d : ℕ) (P : Polynomial ℤ) (i : ℤ) : ℚ :=
  if 0 ≤ i then (P.coeff i.toNat : ℚ) / (d.choose i.toNat : ℚ) else 0

private theorem normalized_nat (d : ℕ) (P : Polynomial ℤ) (i : ℕ) :
    normalized d P (i : ℤ) = (P.coeff i : ℚ) / (d.choose i : ℚ) := by
  simp [normalized]

private theorem normalized_eq_zero_of_lt {d : ℕ} {P : Polynomial ℤ} {i : ℤ} (h : i < 0) :
    normalized d P i = 0 := by
  simp [normalized, not_le_of_gt h]

private theorem normalized_eq_zero_of_gt {d : ℕ} {P : Polynomial ℤ} {i : ℤ} (h : (d : ℤ) < i) :
    normalized d P i = 0 := by
  have h0 : 0 ≤ i := by omega
  have hi : d < i.toNat := by omega
  simp [normalized, h0, Nat.choose_eq_zero_of_lt hi]

private theorem normalized_pos {d : ℕ} {P : Polynomial ℤ} {i : ℤ}
    (hpos : ∀ j ≤ d, 0 < P.coeff j) (h0 : 0 ≤ i) (hi : i ≤ (d : ℤ)) :
    0 < normalized d P i := by
  simp only [normalized, h0, if_true]
  exact div_pos (by exact_mod_cast hpos i.toNat (by omega))
    (by exact_mod_cast Nat.choose_pos (show i.toNat ≤ d by omega))

private theorem normalized_nonneg {d : ℕ} {P : Polynomial ℤ}
    (hpos : ∀ j ≤ d, 0 < P.coeff j) (i : ℤ) : 0 ≤ normalized d P i := by
  by_cases h0 : 0 ≤ i
  · by_cases hi : i ≤ (d : ℤ)
    · exact (normalized_pos hpos h0 hi).le
    · simp [normalized_eq_zero_of_gt (P := P) (not_le.mp hi)]
  · simp [normalized_eq_zero_of_lt (d := d) (P := P) (not_le.mp h0)]

private theorem coeff_eq_binomial_mul_normalized {d i : ℕ} (P : Polynomial ℤ)
    (h : i ≤ d ∨ P.coeff i = 0) :
    (P.coeff i : ℚ) = (d.choose i : ℚ) * normalized d P (i : ℤ) := by
  rw [normalized_nat]
  rcases h with hi | hzero
  · have hc : (d.choose i : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos hi).ne'
    field_simp
  · simp [hzero]

/-- The scalar quadratic inequality used when a positive linear factor is appended. -/
private theorem step_scalar {a b k l x y z w : ℚ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hx : y * w ≤ x ^ 2) (hy : z * x ≤ y ^ 2) (hxy : z * w ≤ x * y) :
    ((l + 1) * a * y + (k - 1) * b * z) *
      ((l - 1) * a * w + (k + 1) * b * x) ≤ (l * a * x + k * b * y) ^ 2 := by
  have hxl : 0 ≤ (l - 1) * (l + 1) * a ^ 2 * (x ^ 2 - y * w) := by
    have : 0 ≤ l - 1 := sub_nonneg.mpr hl
    have : 0 ≤ l + 1 := by linarith
    have : 0 ≤ x ^ 2 - y * w := sub_nonneg.mpr hx
    positivity
  have hyk : 0 ≤ (k - 1) * (k + 1) * b ^ 2 * (y ^ 2 - z * x) := by
    have : 0 ≤ k - 1 := sub_nonneg.mpr hk
    have : 0 ≤ k + 1 := by linarith
    have : 0 ≤ y ^ 2 - z * x := sub_nonneg.mpr hy
    positivity
  have hkl : 0 ≤ (l - 1) * (k - 1) * a * b * (x * y - z * w) := by
    have : 0 ≤ l - 1 := sub_nonneg.mpr hl
    have : 0 ≤ k - 1 := sub_nonneg.mpr hk
    have : 0 ≤ x * y - z * w := sub_nonneg.mpr hxy
    positivity
  nlinarith only [hxl, hyk, hkl, sq_nonneg (a * x - b * y)]

private def AdjacentLC (u : ℤ → ℚ) : Prop :=
  ∀ k : ℤ, u (k - 1) * u (k + 1) ≤ u k ^ 2

private theorem AdjacentLC.prev {u : ℤ → ℚ} (h : AdjacentLC u) (k : ℤ) :
    u (k - 2) * u k ≤ u (k - 1)^2 := by
  simpa only [show k - 1 - 1 = k - 2 by omega, show k - 1 + 1 = k by omega] using h (k - 1)

private theorem normalized_cross {d : ℕ} {P : Polynomial ℤ}
    (hpos : ∀ j ≤ d, 0 < P.coeff j)
    (hlc : AdjacentLC (normalized d P)) (k : ℤ) :
    normalized d P (k - 2) * normalized d P (k + 1) ≤
      normalized d P k * normalized d P (k - 1) := by
  have hn : ∀ j : ℤ, 0 ≤ normalized d P j := normalized_nonneg hpos
  by_cases hz : k - 2 < 0
  · rw [normalized_eq_zero_of_lt hz, zero_mul]
    exact mul_nonneg (hn k) (hn (k - 1))
  by_cases hw : (d : ℤ) < k + 1
  · rw [normalized_eq_zero_of_gt hw, mul_zero]
    exact mul_nonneg (hn k) (hn (k - 1))
  have hx := normalized_pos hpos (i := k) (by omega) (by omega)
  have hy := normalized_pos hpos (i := k - 1) (by omega) (by omega)
  have hmul := mul_le_mul (hlc.prev k) (hlc k) (mul_nonneg (hn (k - 1)) (hn (k + 1)))
    (sq_nonneg (normalized d P (k - 1)))
  apply (mul_le_mul_iff_right₀ (mul_pos hx hy)).mp
  nlinarith only [hmul]

private theorem normalized_step_nat {d : ℕ} {P : Polynomial ℤ} {a b : ℤ}
    (hzero : ∀ j > d, P.coeff j = 0) (j : ℕ) (hj : j ≤ d + 1) :
    ((d : ℚ) + 1) * normalized (d + 1) ((C a + C b * X) * P) (j : ℤ) =
      ((d : ℚ) + 1 - (j : ℚ)) * (a : ℚ) * normalized d P (j : ℤ) +
        (j : ℚ) * (b : ℚ) * normalized d P ((j : ℤ) - 1) := by
  cases j with
  | zero =>
    simp [normalized]
    ring
  | succ j =>
    have hj' : j + 1 ≤ d + 1 := hj
    have hjd : j ≤ d := by omega
    have hC : 0 < ((d + 1).choose (j + 1) : ℚ) := by
      exact_mod_cast Nat.choose_pos hj'
    have hold := coeff_eq_binomial_mul_normalized (d := d) (i := j + 1) P (by
      by_cases h : j + 1 ≤ d
      · exact Or.inl h
      · exact Or.inr (hzero _ (by omega)))
    have hprev := coeff_eq_binomial_mul_normalized (d := d) (i := j) P (Or.inl (by omega))
    have hnew :
        (a : ℚ) * (P.coeff (j + 1) : ℚ) + (b : ℚ) * (P.coeff j : ℚ) =
          ((d + 1).choose (j + 1) : ℚ) *
            normalized (d + 1) ((C a + C b * X) * P) ((j + 1 : ℕ) : ℤ) := by
      have h := coeff_eq_binomial_mul_normalized (d := d + 1) (i := j + 1)
        ((C a + C b * X) * P) (Or.inl hj')
      rw [coeff_linear_mul, if_neg (by omega : j + 1 ≠ 0), Nat.add_sub_cancel_right] at h
      push_cast at h
      exact h
    have hleft := congrArg (fun r : ℕ ↦ (r : ℚ)) (Nat.choose_mul_succ_eq d (j + 1))
    push_cast [Nat.cast_sub hj'] at hleft
    rw [Nat.cast_sub hjd] at hleft
    have hright := congrArg (fun r : ℕ ↦ (r : ℚ)) (Nat.add_one_mul_choose_eq d j)
    push_cast at hright
    rw [show ((j.succ : ℕ) : ℤ) - 1 = (j : ℤ) by omega]
    apply (mul_right_cancel₀ hC.ne')
    push_cast [Nat.succ_eq_add_one]
    push_cast at hold hprev hnew
    linear_combination -((d : ℚ) + 1) * hnew + ((d : ℚ) + 1) * (a : ℚ) * hold +
      ((d : ℚ) + 1) * (b : ℚ) * hprev +
        (a : ℚ) * normalized d P ((j : ℤ) + 1) * hleft +
        (b : ℚ) * normalized d P (j : ℤ) * hright

private theorem normalized_step {d : ℕ} {P : Polynomial ℤ} {a b : ℤ}
    (hzero : ∀ j > d, P.coeff j = 0) (j : ℤ) (h0 : 0 ≤ j) (hj : j ≤ (d : ℤ) + 1) :
    ((d : ℚ) + 1) * normalized (d + 1) ((C a + C b * X) * P) j =
      ((d : ℚ) + 1 - (j : ℚ)) * (a : ℚ) * normalized d P j +
        (j : ℚ) * (b : ℚ) * normalized d P (j - 1) := by
  lift j to ℕ using h0
  simpa using normalized_step_nat hzero j (by omega)

private theorem lc_of_interior {d : ℕ} {P : Polynomial ℤ}
    (h : ∀ k : ℤ, 0 < k → k < (d : ℤ) →
      normalized d P (k - 1) * normalized d P (k + 1) ≤ normalized d P k ^ 2) :
    AdjacentLC (normalized d P) := by
  intro k
  by_cases h0 : 0 < k
  · by_cases hd : k < d
    · exact h k h0 hd
    · rw [normalized_eq_zero_of_gt (i := k + 1) (by omega), mul_zero]
      exact sq_nonneg _
  · rw [normalized_eq_zero_of_lt (i := k - 1) (by omega), zero_mul]
    exact sq_nonneg _

private theorem normalized_lc {d : ℕ} {P : Polynomial ℤ} (hP : PositiveLinearProduct d P) :
    AdjacentLC (normalized d P) := by
  induction hP with
  | one =>
    apply lc_of_interior
    intro k hk hk'
    omega
  | @step d P a b ha hb hP ih =>
    obtain ⟨hpos, hzero⟩ := hP.coeff_support
    apply lc_of_interior
    intro k hk hk'
    let u := normalized d P
    let v := normalized (d + 1) ((C a + C b * X) * P)
    let N : ℚ := (d : ℚ) + 1
    let l : ℚ := N - (k : ℚ)
    have hkQ : 1 ≤ (k : ℚ) := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
    have hkD : (k : ℚ) ≤ (d : ℚ) := by exact_mod_cast (show k ≤ (d : ℤ) by omega)
    have hl : 1 ≤ l := by
      dsimp only [l, N]
      linarith only [hkD]
    have eleft : N * v (k - 1) =
        (l + 1) * (a : ℚ) * u (k - 1) + ((k : ℚ) - 1) * (b : ℚ) * u (k - 2) := by
      have e := normalized_step (a := a) (b := b) hzero (k - 1) (by omega) (by omega)
      rw [show k - 1 - 1 = k - 2 by omega] at e
      push_cast at e
      dsimp only [N, v, u, l]
      rw [e]
      ring
    have emiddle : N * v k = l * (a : ℚ) * u k + (k : ℚ) * (b : ℚ) * u (k - 1) :=
      normalized_step hzero k (by omega) (by omega)
    have eright : N * v (k + 1) =
        (l - 1) * (a : ℚ) * u (k + 1) + ((k : ℚ) + 1) * (b : ℚ) * u k := by
      have e := normalized_step (a := a) (b := b) hzero (k + 1) (by omega) (by omega)
      rw [show k + 1 - 1 = k by omega] at e
      push_cast at e
      dsimp only [N, v, u, l]
      rw [e]
      ring
    have hs := step_scalar (a := (a : ℚ)) (b := (b : ℚ)) (k := (k : ℚ)) (l := l)
      (x := u k) (y := u (k - 1)) (z := u (k - 2)) (w := u (k + 1))
      (by exact_mod_cast ha.le) (by exact_mod_cast hb.le) hkQ hl
      (ih k) (ih.prev k) (normalized_cross hpos ih k)
    rw [← eleft, ← eright, ← emiddle] at hs
    have hN : 0 < N ^ 2 := by
      dsimp only [N]
      positivity
    change v (k - 1) * v (k + 1) ≤ v k ^ 2
    apply (mul_le_mul_iff_right₀ hN).mp
    nlinarith only [hs]

private theorem binomial_factor {d i : ℕ} (hi : 0 < i) (hid : i < d) :
    (i + 1) * (d - i + 1) * (d.choose (i - 1) * d.choose (i + 1)) =
      i * (d - i) * (d.choose i)^2 := by
  have hprev := Nat.choose_succ_right_eq d (i - 1)
  rw [show i - 1 + 1 = i by omega, show d - (i - 1) = d - i + 1 by omega] at hprev
  calc
    (i + 1) * (d - i + 1) * (d.choose (i - 1) * d.choose (i + 1)) =
        (d.choose (i + 1) * (i + 1)) * (d.choose (i - 1) * (d - i + 1)) := by ring
    _ = (d.choose i * (d - i)) * (d.choose i * i) := by
      rw [Nat.choose_succ_right_eq d i, ← hprev]
    _ = _ := by ring

/-- Newton's adjacent-coefficient inequality, with its binomial normalization
cleared, for the original integer coefficients. -/
theorem _root_.ClusterGraphAudit.newton_of_positiveLinearProduct
    {P : Polynomial ℤ} {d i : ℕ} (hP : PositiveLinearProduct d P) (hi : 0 < i) (hid : i < d) :
    ((i : ℤ) + 1) * ((d : ℤ) - i + 1) * (P.coeff (i - 1) * P.coeff (i + 1)) ≤
      (i : ℤ) * ((d : ℤ) - i) * (P.coeff i)^2 := by
  suffices hr : ((i : ℚ) + 1) * ((d : ℚ) - i + 1) *
      ((P.coeff (i - 1) : ℚ) * (P.coeff (i + 1) : ℚ)) ≤
        (i : ℚ) * ((d : ℚ) - i) * (P.coeff i : ℚ)^2 by
    exact_mod_cast hr
  have h := normalized_lc hP (i : ℤ)
  have hpred : (i : ℤ) - 1 = ((i - 1 : ℕ) : ℤ) := by omega
  have hsucc : (i : ℤ) + 1 = ((i + 1 : ℕ) : ℤ) := by omega
  rw [hpred, hsucc] at h
  have hchoose := congrArg (fun n : ℕ ↦ (n : ℚ)) (binomial_factor hi hid)
  push_cast [Nat.cast_sub hid.le] at hchoose
  have hminus := coeff_eq_binomial_mul_normalized (d := d) (i := i - 1) P (Or.inl (by omega))
  have hmiddle := coeff_eq_binomial_mul_normalized (d := d) (i := i) P (Or.inl hid.le)
  have hplus := coeff_eq_binomial_mul_normalized (d := d) (i := i + 1) P (Or.inl hid)
  rw [hminus, hmiddle, hplus]
  let scale : ℚ := (i : ℚ) * ((d : ℚ) - i) * (d.choose i : ℚ)^2
  have hiQ : (i : ℚ) ≤ (d : ℚ) := by exact_mod_cast hid.le
  have hs : 0 ≤ scale := by
    dsimp only [scale]
    have : 0 ≤ (d : ℚ) - i := sub_nonneg.mpr hiQ
    positivity
  calc
    _ = scale * (normalized d P ((i - 1 : ℕ) : ℤ) * normalized d P ((i + 1 : ℕ) : ℤ)) := by
      dsimp only [scale]
      linear_combination (normalized d P ((i - 1 : ℕ) : ℤ) *
        normalized d P ((i + 1 : ℕ) : ℤ)) * hchoose
    _ ≤ scale * normalized d P (i : ℤ)^2 := mul_le_mul_of_nonneg_left h hs
    _ = _ := by dsimp only [scale]; ring

theorem of_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (a b : ι → ℤ)
    (hpos : ∀ j ∈ s, 0 < a j ∧ 0 < b j) :
    PositiveLinearProduct s.card (∏ j ∈ s, (C (a j) + C (b j) * X)) := by
  induction s using Finset.induction_on with
  | empty => simpa using (PositiveLinearProduct.one)
  | @insert j s hn ih =>
    rw [Finset.card_insert_of_notMem hn, Finset.prod_insert hn]
    obtain ⟨ha, hb⟩ := hpos j (Finset.mem_insert_self j s)
    exact step ha hb (ih (fun k hk ↦ hpos k (Finset.mem_insert_of_mem hk)))

end PositiveLinearProduct

/-- The exact count of linear factors in the signed Möbius row is the clique size minus one. -/
theorem mobiusRow_positiveLinearProduct (m : Size) :
    PositiveLinearProduct (m.val - 1) (mobiusRow m) := by
  have hpos : ∀ j ∈ Finset.Ico 1 m.val, 0 < ((m.val - j : ℕ) : ℤ) ∧ (0 : ℤ) < (j : ℤ) := by
    intro j hj
    have ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hj
    constructor
    · exact_mod_cast Nat.sub_pos_of_lt hhi
    · exact_mod_cast (show 0 < j by omega)
  simpa [mobiusRow, Nat.card_Ico] using PositiveLinearProduct.of_finset_prod _
    (fun j ↦ ((m.val - j : ℕ) : ℤ)) (fun j ↦ (j : ℤ)) hpos

/-- A signed product of clique Möbius rows has the exact degree bound of the cluster. -/
theorem mobiusProduct_positiveLinearProduct (sizes : List Size) :
    PositiveLinearProduct (degreeBound sizes) (sizes.map mobiusRow).prod := by
  induction sizes with
  | nil => exact PositiveLinearProduct.one
  | cons m sizes ih => exact (mobiusRow_positiveLinearProduct m).mul ih

#print axioms PositiveLinearProduct.coeff_support
#print axioms PositiveLinearProduct.mul
#print axioms PositiveLinearProduct.of_finset_prod
#print axioms newton_of_positiveLinearProduct
#print axioms mobiusRow_positiveLinearProduct
#print axioms mobiusProduct_positiveLinearProduct

end ClusterGraphAudit
