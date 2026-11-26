import Cluster.CompleteBond
import Statement

/-! The finite polynomial calculation behind the complete-graph Möbius product. -/

noncomputable section

namespace ClusterGraphAudit.DeltaInverse

open Polynomial Finset CompleteProduct
open scoped BigOperators

variable {R : Type*} [CommRing R]

/-- The basic polynomial in a second variable, with shift difference `h` in the coefficient ring. -/
def basis (h : R) (n : ℕ) : R[X] :=
  deltaBasis (C h) n X

@[simp] theorem basis_zero (h : R) : basis h 0 = 1 := rfl

@[simp] theorem basis_coeff_zero_succ (h : R) (n : ℕ) : (basis h (n + 1)).coeff 0 = 0 := by
  simp [basis, deltaBasis]

theorem basis_coeff_one_succ (h : R) (n : ℕ) :
    (basis h (n + 1)).coeff 1 =
      ∏ j ∈ range n, (-(↑(n + 1 : ℕ) : R) - (↑(j + 1 : ℕ) : R) * h) := by
  rw [basis, deltaBasis]
  change (X * _).coeff (0 + 1) = _
  rw [coeff_X_mul, coeff_zero_eq_eval_zero, eval_prod]
  refine prod_congr rfl ?_
  intro j _
  simp [sub_eq_add_neg, add_comm]

/-- Over the coefficient ring `ℤ[t]`, the linear term gives the signed product. -/
theorem basis_coeff_one_mobius (m : Size) :
    (basis (X - 1 : ℤ[X]) m.val).coeff 1 = (-1) ^ (m.val - 1) * mobiusRow m := by
  obtain ⟨m, hm⟩ := m
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  change (basis (X - 1 : ℤ[X]) (n + 1)).coeff 1 =
    (-1) ^ n * (∏ j ∈ Ico 1 (n + 1), (C ((n + 1 - j : ℕ) : ℤ) + C (j : ℤ) * X))
  rw [basis_coeff_one_succ, prod_Ico_eq_prod_range, Nat.add_sub_cancel]
  have hsign : (-1 : ℤ[X]) ^ n = ∏ _ ∈ range n, (-1 : ℤ[X]) := by simp
  rw [hsign, ← prod_mul_distrib]
  refine prod_congr rfl ?_
  intro j hj
  have hjn := mem_range.mp hj
  have hle : 1 + j ≤ n + 1 := by omega
  simp only [map_sub, map_add, map_one, C_eq_natCast, Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
  ring

/-- The triangular equations on the positive part of a sequence. -/
def Solves (W : ℕ → ℕ → R) (b : ℕ → R) : Prop :=
  ∀ n, (∑ k ∈ range (n + 1), W (n + 1) (k + 1) * b (k + 1)) =
    if n = 0 then 1 else 0

theorem Solves.sum_range_eq {W : ℕ → ℕ → R} {b : ℕ → R} (hb : Solves W b)
    (hcol : ∀ n, W (n + 1) 0 = 0) (n : ℕ) :
    (∑ k ∈ range (n + 2), W (n + 1) k * b k) = if n = 0 then 1 else 0 := by
  rw [sum_range_succ', hcol n, zero_mul, add_zero]
  exact hb n

/-- Triangular systems with diagonal one have at most one solution in positive indices. -/
theorem triangular_unique {W : ℕ → ℕ → R} {b c : ℕ → R}
    (hdiag : ∀ n, W (n + 1) (n + 1) = 1) (hb : Solves W b) (hc : Solves W c) :
    ∀ n, b (n + 1) = c (n + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have he := (hb n).trans (hc n).symm
    rw [sum_range_succ, sum_range_succ, hdiag, one_mul, one_mul] at he
    have hsum : (∑ k ∈ range n, W (n + 1) (k + 1) * b (k + 1)) =
        ∑ k ∈ range n, W (n + 1) (k + 1) * c (k + 1) := by
      refine sum_congr rfl ?_
      intro k hk
      rw [ih k (mem_range.mp hk)]
    rw [hsum] at he
    exact add_left_cancel he

/-- The difference of the two translations, with no division by the shift parameter. -/
def shiftDifference (h : R) : R[X] →ₗ[R] R[X] :=
  taylor (1 + h) - taylor 1

private theorem basis_comp (h : R) (n : ℕ) (q : R[X]) :
    (basis h n).comp q = deltaBasis (C h) n q := by
  cases n with
  | zero => simp [basis, deltaBasis]
  | succ n =>
    simp only [basis, deltaBasis, mul_comp, X_comp, Polynomial.prod_comp, sub_comp,
      add_comp, natCast_comp, one_comp, C_comp]

@[simp] theorem shiftDifference_basis_zero (h : R) : shiftDifference h (basis h 0) = 0 := by
  simp [shiftDifference, LinearMap.sub_apply]

theorem shiftDifference_basis_succ (h : R) (n : ℕ) :
    shiftDifference h (basis h (n + 1)) = C (h * (↑(n + 1 : ℕ) : R)) * basis h n := by
  rw [shiftDifference, LinearMap.sub_apply, taylor_apply, taylor_apply, basis_comp, basis_comp]
  simp only [map_add, map_one, map_mul, map_natCast, Nat.cast_succ, ← add_assoc, basis]
  exact deltaBasis_shift (C h) X n

/-- The geometric coefficient in the difference of two translates of a power. -/
def geometric (h : R) (n : ℕ) : R :=
  ∑ j ∈ range n, (1 + h) ^ j

theorem one_add_pow_sub_one (h : R) (n : ℕ) :
    (1 + h) ^ n - 1 = h * geometric h n := by
  simpa only [geometric, add_sub_cancel_left, mul_comm _ h] using
    (geom_sum_mul (1 + h) n).symm

theorem shiftDifference_X_pow (h : R) (n : ℕ) :
    shiftDifference h (X ^ n) =
      ∑ q ∈ range n, C (h * (n.choose q : R) * geometric h (n - q)) * X ^ q := by
  ext i
  simp only [shiftDifference, LinearMap.sub_apply, coeff_sub, taylor_X_pow,
    coeff_X_add_C_pow, one_pow, one_mul, finsetSum_coeff, coeff_C_mul_X_pow,
    sum_ite_eq, mem_range]
  by_cases hi : i < n
  · rw [if_pos hi]
    calc
      _ = ((1 + h) ^ (n - i) - 1) * (n.choose i : R) := by ring
      _ = _ := by rw [one_add_pow_sub_one]; ring
  · simp [hi, Nat.sub_eq_zero_of_le (by omega : n ≤ i)]

private theorem taylor_coeff_below_degree (p : R[X]) (r : R) (d : ℕ)
    (hd : p.natDegree = d + 1) :
    (taylor r p).coeff d = p.coeff d + (↑(d + 1 : ℕ) : R) * p.coeff (d + 1) * r := by
  rw [taylor_coeff]
  have hdeg : (hasseDeriv d p).natDegree < 2 := by
    have hp := natDegree_hasseDeriv_le p d
    omega
  rw [(hasseDeriv d p).as_sum_range' 2 hdeg, sum_range_succ, sum_range_one]
  simp [hasseDeriv_coeff, Nat.add_comm 1 d, Nat.choose_succ_self_right]

/-- In characteristic zero a nonzero shift difference kills only constants. -/
theorem eq_C_of_shiftDifference_eq_zero [IsDomain R] [CharZero R] {h : R} (hh : h ≠ 0)
    {p : R[X]} (hp : shiftDifference h p = 0) : p = C (p.coeff 0) := by
  apply eq_C_of_natDegree_le_zero
  by_contra! hdeg
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hdeg)
  have he := congrArg (fun q : R[X] ↦ q.coeff d) hp
  change (taylor (1 + h) p - taylor 1 p).coeff d = (0 : R[X]).coeff d at he
  rw [coeff_sub, coeff_zero, taylor_coeff_below_degree p (1 + h) d hd,
    taylor_coeff_below_degree p 1 d hd] at he
  have htop : p.coeff (d + 1) ≠ 0 := by
    change p.coeff d.succ ≠ 0
    rw [← hd, coeff_natDegree, leadingCoeff_ne_zero]
    intro hpzero
    simp [hpzero] at hdeg
  have hcast : (↑(d + 1 : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply mul_ne_zero (mul_ne_zero hcast htop) hh
  linear_combination he

/-- Recurrence obtained by marking one block of a partition and choosing its complement. -/
def MarkedRecurrence (h : R) (W : ℕ → ℕ → R) : Prop :=
  ∀ n k, (↑(k + 1 : ℕ) : R) * W (n + 1) (k + 1) =
    ∑ q ∈ range (n + 1), ((n + 1).choose q : R) * geometric h (n + 1 - q) * W q k

private theorem shiftDifference_expansion (h : R) {W : ℕ → ℕ → R}
    (hrec : MarkedRecurrence h W) (n : ℕ) :
    shiftDifference h (∑ k ∈ range (n + 2), C (W (n + 1) k) * basis h k) =
      ∑ k ∈ range (n + 1),
        C (h * ∑ q ∈ range (n + 1),
          ((n + 1).choose q : R) * geometric h (n + 1 - q) * W q k) * basis h k := by
  rw [map_sum, sum_range_succ']
  have hz : shiftDifference h (C (W (n + 1) 0) * basis h 0) = 0 := by
    rw [← smul_eq_C_mul, map_smul, shiftDifference_basis_zero, smul_zero]
  rw [hz, add_zero]
  refine sum_congr rfl ?_
  intro k _
  rw [← smul_eq_C_mul, map_smul, shiftDifference_basis_succ,
    smul_eq_C_mul, ← mul_assoc, ← C_mul, ← hrec n k]
  congr 1
  congr 1
  ring

private theorem sum_weighted_basis (h : R) (W : ℕ → ℕ → R)
    (habove : ∀ n k, n < k → W n k = 0) (a : ℕ → R) (n : ℕ) :
    (∑ k ∈ range (n + 1),
        C (h * ∑ q ∈ range (n + 1), a q * W q k) * basis h k) =
      ∑ q ∈ range (n + 1), C (h * a q) * ∑ k ∈ range (q + 1), C (W q k) * basis h k := by
  simp_rw [mul_sum, map_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro q hq
  have hqn : q < n + 1 := mem_range.mp hq
  have hsub : range (q + 1) ⊆ range (n + 1) := range_mono (by omega)
  symm
  calc
    _ = ∑ k ∈ range (q + 1), C (h * (a q * W q k)) * basis h k := by
      refine sum_congr rfl ?_
      intro k _
      rw [← mul_assoc, ← C_mul, mul_assoc h]
    _ = _ := by
      refine sum_subset hsub ?_
      intro k _ hk
      have hqk : q < k := by
        simp only [mem_range] at hk
        omega
      simp [habove q k hqk]

/-- Every table with the marked-block recurrence expands the powers in the basic polynomials. -/
theorem basis_expansion [IsDomain R] [CharZero R] {h : R} (hh : h ≠ 0)
    {W : ℕ → ℕ → R} (hrec : MarkedRecurrence h W) (h00 : W 0 0 = 1)
    (hcol : ∀ n, W (n + 1) 0 = 0) (habove : ∀ n k, n < k → W n k = 0) (n : ℕ) :
    (∑ k ∈ range (n + 1), C (W n k) * basis h k) = X ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [h00]
    | succ n =>
      let p : R[X] := ∑ k ∈ range (n + 2), C (W (n + 1) k) * basis h k
      let a : ℕ → R := fun q ↦ ((n + 1).choose q : R) * geometric h (n + 1 - q)
      have hshift : shiftDifference h p = shiftDifference h (X ^ (n + 1)) := by
        calc
          _ = ∑ q ∈ range (n + 1),
              C (h * a q) * ∑ k ∈ range (q + 1), C (W q k) * basis h k := by
            change shiftDifference h (∑ k ∈ range (n + 2), _) = _
            rw [shiftDifference_expansion h hrec]
            exact sum_weighted_basis h W habove a n
          _ = ∑ q ∈ range (n + 1), C (h * a q) * X ^ q := by
            refine sum_congr rfl ?_
            intro q hq
            rw [ih q (mem_range.mp hq)]
          _ = _ := by simpa only [a, mul_assoc] using (shiftDifference_X_pow h (n + 1)).symm
      have hconst : p.coeff 0 = 0 := by
        change (∑ k ∈ range (n + 2), C (W (n + 1) k) * basis h k).coeff 0 = 0
        rw [sum_range_succ', coeff_add, finsetSum_coeff]
        simp [hcol n]
      have hp := eq_C_of_shiftDifference_eq_zero hh (p := p - X ^ (n + 1))
        (by rw [map_sub, hshift, sub_self])
      change p = X ^ (n + 1)
      apply sub_eq_zero.mp
      simpa [coeff_sub, hconst, coeff_X_pow] using hp

/-- The linear coefficients of the basic polynomials solve the finite triangular equations. -/
theorem solves_basis_coeff_one [IsDomain R] [CharZero R] {h : R} (hh : h ≠ 0)
    {W : ℕ → ℕ → R} (hrec : MarkedRecurrence h W) (h00 : W 0 0 = 1)
    (hcol : ∀ n, W (n + 1) 0 = 0) (habove : ∀ n k, n < k → W n k = 0) :
    Solves W (fun k ↦ (basis h k).coeff 1) := by
  intro n
  have he := congrArg (fun p : R[X] ↦ p.coeff 1) (basis_expansion hh hrec h00 hcol habove (n + 1))
  change (∑ k ∈ range (n + 2), C (W (n + 1) k) * basis h k).coeff 1 =
    (X ^ (n + 1) : R[X]).coeff 1 at he
  rw [sum_range_succ', coeff_add, finsetSum_coeff] at he
  simpa [coeff_C_mul, coeff_X_pow] using he

/-- The candidate closed form, with the unused zero index set to zero. -/
def signedMobiusRow (n : ℕ) : ℤ[X] :=
  if hn : 0 < n then (-1) ^ (n - 1) * mobiusRow ⟨n, hn⟩ else 0

@[simp] theorem signedMobiusRow_one : signedMobiusRow 1 = 1 := by
  norm_num [signedMobiusRow, mobiusRow]

theorem signedMobiusRow_eq_basis (n : ℕ) :
    signedMobiusRow n = (basis (X - 1 : ℤ[X]) n).coeff 1 := by
  by_cases hn : 0 < n
  · rw [signedMobiusRow, dif_pos hn]
    exact (basis_coeff_one_mobius ⟨n, hn⟩).symm
  · have hzero : n = 0 := by omega
    subst n
    simp [signedMobiusRow, coeff_one]

theorem geometric_X_sub_one (n : ℕ) :
    geometric (X - 1 : ℤ[X]) n = ∑ j ∈ range n, X ^ j := by
  simp [geometric]

/-- The signed product solves the triangular equations over the integer polynomial ring. -/
theorem solves_signedMobiusRow {W : ℕ → ℕ → ℤ[X]}
    (hrec : MarkedRecurrence (X - 1 : ℤ[X]) W) (h00 : W 0 0 = 1)
    (hcol : ∀ n, W (n + 1) 0 = 0) (habove : ∀ n k, n < k → W n k = 0) :
    Solves W signedMobiusRow := by
  have hh : (X - 1 : ℤ[X]) ≠ 0 := by
    intro he
    have hc := congrArg (fun p : ℤ[X] ↦ p.coeff 1) he
    simp [coeff_one] at hc
  intro n
  simpa only [signedMobiusRow_eq_basis] using solves_basis_coeff_one hh hrec h00 hcol habove n

/-- Any solution to the same diagonal-one system equals the signed Möbius product
when its table satisfies the marked-block recurrence. -/
theorem eq_signedMobiusRow_of_solves {W : ℕ → ℕ → ℤ[X]} {b : ℕ → ℤ[X]}
    (hrec : MarkedRecurrence (X - 1 : ℤ[X]) W) (h00 : W 0 0 = 1)
    (hcol : ∀ n, W (n + 1) 0 = 0) (habove : ∀ n k, n < k → W n k = 0)
    (hdiag : ∀ n, W (n + 1) (n + 1) = 1) (hb : Solves W b) :
    ∀ n, b (n + 1) = signedMobiusRow (n + 1) :=
  triangular_unique hdiag hb (solves_signedMobiusRow hrec h00 hcol habove)

#print axioms basis_coeff_one_succ
#print axioms basis_coeff_one_mobius
#print axioms Solves.sum_range_eq
#print axioms triangular_unique
#print axioms shiftDifference_basis_succ
#print axioms shiftDifference_X_pow
#print axioms eq_C_of_shiftDifference_eq_zero
#print axioms basis_expansion
#print axioms solves_basis_coeff_one
#print axioms signedMobiusRow_one
#print axioms signedMobiusRow_eq_basis
#print axioms geometric_X_sub_one
#print axioms solves_signedMobiusRow
#print axioms eq_signedMobiusRow_of_solves

end ClusterGraphAudit.DeltaInverse
