import Statement

/-! A strict coefficient margin for subtracting a small nonnegative row. -/

namespace ClusterGraphAudit

/-- Newton's adjacent-coefficient inequality implies a bound uniform in the interior index.
All quantities representing the two neighboring coefficients enter via their product. -/
theorem uniform_newton_margin {d i p neighbors : ℚ} (hi : 0 < i) (hi' : i < d)
    (hn : 0 ≤ neighbors)
    (hnewton : (i+1)*(d-i+1)*neighbors ≤ i*(d-i)*p^2) :
    (d+2)^2 * neighbors ≤ d^2*p^2 := by
  have hd : 0 < d := hi.trans hi'
  have hscaled := mul_le_mul_of_nonneg_left hnewton (sq_nonneg d)
  have hbalance : 0 ≤ (d+1) * (d-2*i)^2 * neighbors := by positivity
  have haux : 0 ≤ (i*(d-i)) * (d^2*p^2 - (d+2)^2*neighbors) := by
    nlinarith only [hscaled, hbalance]
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (mul_pos hi (sub_pos.mpr hi'))).mp haux)

/-- A uniform Newton margin and a central coefficient comparison imply strict log-concavity
of the difference; the neighboring subtrahends need only lie between zero and the old rows. -/
theorem strict_difference_of_margin {d p q l r l' r' : ℚ} (hd : 0 < d)
    (hp : 0 < p) (hl' : 0 ≤ l') (hr' : 0 ≤ r') (hl : l' ≤ l) (hr : r' ≤ r)
    (hs : (d+2)*q < 2*p) (hm : (d+2)^2*(l*r) ≤ d^2*p^2) :
    l'*r' < (p-q)^2 := by
  have hratio : d*p < (d+2)*(p-q) := by linarith
  have hsq := mul_self_lt_mul_self (le_of_lt (mul_pos hd hp)) hratio
  have hbound : (d+2)^2*(l*r) < (d+2)^2*(p-q)^2 := by nlinarith only [hsq, hm]
  have hprod := (mul_lt_mul_iff_right₀ (sq_pos_of_pos (by linarith : 0 < d+2))).mp hbound
  exact (mul_le_mul hl hr hr' (hl'.trans hl)).trans_lt hprod

/-- Apply the two scalar estimates to actual integer polynomial coefficients. -/
theorem coeff_sub_strict_of_newton {P Q : Polynomial ℤ} {d i : ℕ}
    (hi : 0 < i) (hi' : i < d)
    (hnonneg : ∀ j ≤ d, 0 ≤ Q.coeff j ∧ Q.coeff j ≤ P.coeff j)
    (hp : 0 < P.coeff i)
    (hsmall : ((d : ℤ)+2)*Q.coeff i < 2*P.coeff i)
    (hnewton : ((i : ℤ)+1)*((d : ℤ)-i+1)*(P.coeff (i-1)*P.coeff (i+1)) ≤
      (i : ℤ)*((d : ℤ)-i)*(P.coeff i)^2) :
    (P-Q).coeff (i-1) * (P-Q).coeff (i+1) < (P-Q).coeff i ^ 2 := by
  let l := P.coeff (i-1)
  let r := P.coeff (i+1)
  let ql := Q.coeff (i-1)
  let qr := Q.coeff (i+1)
  obtain ⟨hl0, hl⟩ := hnonneg (i-1) (by omega)
  obtain ⟨hr0, hr⟩ := hnonneg (i+1) (by omega)
  have hm := uniform_newton_margin (d := (d : ℚ)) (i := (i : ℚ)) (p := (P.coeff i : ℚ))
    (neighbors := (l : ℚ)*r) (by exact_mod_cast hi) (by exact_mod_cast hi')
    (by exact_mod_cast mul_nonneg (hl0.trans hl) (hr0.trans hr)) (by exact_mod_cast hnewton)
  have h := strict_difference_of_margin (d := (d : ℚ)) (p := (P.coeff i : ℚ))
    (q := (Q.coeff i : ℚ)) (l := (l : ℚ)) (r := (r : ℚ))
    (l' := ((l-ql : ℤ) : ℚ)) (r' := ((r-qr : ℤ) : ℚ))
    (by exact_mod_cast hi.trans hi') (by exact_mod_cast hp)
    (by exact_mod_cast sub_nonneg.mpr hl) (by exact_mod_cast sub_nonneg.mpr hr)
    (by exact_mod_cast sub_le_self l hl0) (by exact_mod_cast sub_le_self r hr0)
    (by exact_mod_cast hsmall) hm
  simp only [Polynomial.coeff_sub]
  exact_mod_cast h

#print axioms coeff_sub_strict_of_newton
#print axioms uniform_newton_margin
#print axioms strict_difference_of_margin

end ClusterGraphAudit
