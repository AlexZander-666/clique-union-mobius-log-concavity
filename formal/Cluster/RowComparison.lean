import Statement

/-! A coefficientwise comparison of adjacent signed complete-graph Möbius rows
with the Eulerian insertion operator. -/

noncomputable section
namespace ClusterGraphAudit.RowComparison
open Polynomial

def Nonnegative (p : Polynomial ℤ) : Prop := ∀ i, 0 ≤ p.coeff i

theorem Nonnegative.add {p q : Polynomial ℤ} (hp : Nonnegative p) (hq : Nonnegative q) :
    Nonnegative (p+q) := fun i ↦ by simpa using add_nonneg (hp i) (hq i)

theorem Nonnegative.mul {p q : Polynomial ℤ} (hp : Nonnegative p) (hq : Nonnegative q) :
    Nonnegative (p*q) := fun i ↦ by
  rw [coeff_mul]
  exact Finset.sum_nonneg fun ab _ ↦ mul_nonneg (hp ab.1) (hq ab.2)

private theorem posC {a : ℤ} (h : 0 ≤ a) : Nonnegative (C a) := by
  intro i
  rw [coeff_C]
  split <;> omega

private theorem posX : Nonnegative (X : Polynomial ℤ) := by
  intro i
  simp [coeff_X, apply_ite]

private theorem pos1 : Nonnegative 1 := by simpa using posC (a:=1) (by decide)

def insertStep (m : ℤ) (p : Polynomial ℤ) :=
  (1+C m*X)*p + X*(1-X)*derivative p

private def L (m j : ℤ) : Polynomial ℤ := C (m-j) + C j*X

private def part (m : ℤ) : ℕ → Polynomial ℤ
  | 0 => 1
  | n+1 => part m n * L m (n+1)

private def margin (m : ℤ) (u v : Polynomial ℤ) :=
  C m*(1+C m*X)*v - C (m+1)*insertStep m u

private theorem shift_L (m j : ℤ) : L (m+1) j = L m j + 1 := by
  unfold L
  simp only [map_sub, map_add, map_one]
  ring

private theorem shift_pos {m : ℤ} {n : ℕ} (hm : (n : ℤ) ≤ m) :
    Nonnegative (part m n) ∧ Nonnegative (part (m+1) n-part m n) := by
  induction n with
  | zero => exact ⟨pos1, by simp [part, Nonnegative]⟩
  | succ n ih =>
    obtain ⟨hu, hd⟩ := ih (by omega)
    let j : ℤ := n+1
    have hl : Nonnegative (L m j) := (posC (by dsimp [j]; omega)).add ((posC (by dsimp [j]; omega)).mul posX)
    have hv : Nonnegative (part (m+1) n) := by
      simpa using hd.add hu
    refine ⟨hu.mul hl, ?_⟩
    simp only [part, shift_L]
    convert (hd.mul hl).add hv using 1
    dsimp [j]
    ring

private theorem extend_margin (m j : ℤ) (u v : Polynomial ℤ) :
    margin m (u * L m j) (v * L (m+1) j) =
      L m j * margin m u v + C m * (1+C m*X) * (v-u) +
      (C m + C (m^2-(m+1)*j)*X + C ((m+1)*j)*X^2)*u := by
  have hd : derivative (L m j) = C j := by
    rw [L, derivative_add, derivative_C, derivative_C_mul_X, zero_add]
  unfold margin insertStep
  rw [derivative_mul, hd, shift_L]
  simp only [L, map_sub, map_pow, map_mul, map_add, map_one]
  ring

private theorem base_margin (m : ℤ) (hm : 3 ≤ m) :
    Nonnegative (margin m (part m 2) (part (m+1) 2)) := by
  let k := m-3
  have hk : 0 ≤ k := by dsimp [k]; omega
  let a := k^2 + 7*k + 10
  let b := k^3 + 7*k^2 + 14*k + 14
  let c := 3*k^2 + 17*k + 14
  let d := 2*k + 10
  have heq : margin m (part m 2) (part (m+1) 2) =
      C a + X*(C b + X*(C c + X*C d)) := by
    norm_num [margin, part, insertStep, L, a, b, c, d, k, derivative_mul,
      derivative_add, derivative_sub, map_add, map_sub, map_mul, map_pow]
    ring
  rw [heq]
  exact (posC (by dsimp [a]; positivity)).add (posX.mul ((posC (by dsimp [b]; positivity)).add
    (posX.mul ((posC (by dsimp [c]; positivity)).add (posX.mul (posC (by dsimp [d]; positivity)))))))

private theorem partial_margin (m : ℤ) (hm : 3 ≤ m) (n : ℕ)
    (hn : (n : ℤ)+2 < m) : Nonnegative (margin m (part m (n+2)) (part (m+1) (n+2))) := by
  induction n with
  | zero => exact base_margin m hm
  | succ n ih =>
    let j : ℤ := (n : ℤ)+3
    have hj : 0 ≤ j := by dsimp [j]; omega
    have hjm : j ≤ m-1 := by dsimp [j]; omega
    have hmid : 0 ≤ m^2-(m+1)*j := by
      nlinarith only [mul_nonneg (show 0 ≤ m+1 by omega) (sub_nonneg.mpr hjm)]
    obtain ⟨hu,hvu⟩ := shift_pos (m:=m) (n:=n+2) (by omega)
    have hl : Nonnegative (L m j) := (posC (by omega)).add ((posC hj).mul posX)
    have hm0 : 0 ≤ m := by omega
    have hfac := (posC hm0).mul (pos1.add ((posC hm0).mul posX))
    have htail := ((posC hm0).add ((posC hmid).mul posX)).add
      ((posC (mul_nonneg (show 0 ≤ m+1 by omega) hj)).mul (show Nonnegative (X^2) by
        simpa [pow_two] using posX.mul posX))
    change Nonnegative (margin m (part m (n+2)*L m (↑(n+2 : ℕ)+1))
      (part (m+1) (n+2)*L (m+1) (↑(n+2 : ℕ)+1)))
    rw [extend_margin]
    have hj' : ((n+2 : ℕ) : ℤ)+1 = j := by dsimp [j]; ring
    rw [hj']
    exact ((hl.mul (ih (by omega))).add (hfac.mul hvu)).add (htail.mul hu)

private theorem part_prod (m : ℤ) (n : ℕ) :
    part m n = ∏ i ∈ Finset.range n, L m (↑i+1) := by
  induction n with
  | zero => simp [part]
  | succ n ih => rw [part, Finset.prod_range_succ, ih]

private theorem original_row (m : Size) : mobiusRow m = part m.val (m.val-1) := by
  rw [mobiusRow, Finset.prod_Ico_eq_prod_range, part_prod]
  apply Finset.prod_congr rfl
  intro i hi
  have hle : 1+i ≤ m.val := by simp only [Finset.mem_range] at hi; omega
  simp only [L, Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
  rw [add_comm (1 : ℤ)]

/-- Increasing the complete component size dominates scaled Eulerian insertion. -/
theorem mobiusRow_dominates_insert (m : ℕ) (hm : 3 ≤ m) :
    Nonnegative (C (m : ℤ) * mobiusRow ⟨m+1, by omega⟩ -
      C ((m : ℤ)+1) * insertStep m (mobiusRow ⟨m, by omega⟩)) := by
  have hh := partial_margin (m : ℤ) (by exact_mod_cast hm) (m-3) (by omega)
  have hi : m-3+2 = m-1 := by omega
  rw [hi] at hh
  rw [original_row, original_row]
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  have hlast : part ((m : ℤ)+1) m =
      (1+C (m : ℤ)*X)*part ((m : ℤ)+1) (m-1) := by
    obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    subst m
    simp [part, L, Nat.cast_succ, mul_comm]
  rw [hlast, ← mul_assoc]
  exact hh

theorem insertStep_coeff_zero (m : ℤ) (p : Polynomial ℤ) :
    (insertStep m p).coeff 0 = p.coeff 0 := by
  simp [insertStep, add_mul, mul_assoc]

theorem insertStep_coeff_succ (m : ℤ) (p : Polynomial ℤ) (i : ℕ) :
    (insertStep m p).coeff (i+1) = ((i : ℤ)+2)*p.coeff (i+1) + (m-i)*p.coeff i := by
  rw [insertStep]
  simp only [add_mul, one_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_mul]
  rw [sub_mul, one_mul, coeff_sub, coeff_derivative]
  cases i with
  | zero => simp
            ring
  | succ i =>
    rw [coeff_X_mul, coeff_derivative]
    push_cast
    ring

/-- Propagate an established row comparison through one insertion. Only the coefficient
of index i−1 can receive a negative formal multiplier, and it vanishes above the degree. -/
theorem insertStep_preserves_scaled {m : ℕ} {p q : Polynomial ℤ}
    (h : ∀ i, (m : ℤ)*p.coeff i ≤ q.coeff i)
    (hp : ∀ i, m ≤ i → p.coeff i = 0) (hq : ∀ i, m ≤ i → q.coeff i = 0) (i : ℕ) :
    (m : ℤ)*(insertStep m p).coeff i ≤ (insertStep m q).coeff i := by
  cases i with
  | zero => simpa only [insertStep_coeff_zero] using h 0
  | succ i =>
    rw [insertStep_coeff_succ, insertStep_coeff_succ]
    by_cases hi : i ≤ m
    · have ha := mul_le_mul_of_nonneg_left (h (i+1)) (show (0 : ℤ) ≤ i+2 by positivity)
      have hb := mul_le_mul_of_nonneg_left (h i) (show (0 : ℤ) ≤ (m : ℤ)-i by omega)
      nlinarith only [ha, hb]
    · simp [hp i (by omega), hq i (by omega), hp (i+1) (by omega), hq (i+1) (by omega)]

#print axioms insertStep_preserves_scaled
#print axioms mobiusRow_dominates_insert

end ClusterGraphAudit.RowComparison
