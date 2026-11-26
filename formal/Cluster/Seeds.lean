import Statement

/-! Finite certificates for the small cluster-graph cases and the two induction seeds.
The Eulerian factors enumerate only the 6 and 24 permutations of orders 3 and 4.
The multicomponent rows are then formed by polynomial multiplication. -/

namespace ClusterGraphAudit.Seeds

open Polynomial

/-- Only orders three and four are used in the aggregated certificates. -/
def three : Size := ⟨3, by decide⟩

def four : Size := ⟨4, by decide⟩

private def computableDescents {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦
    ∃ l : Fin n, l.val = j.val + 1 ∧ π l < π j).card

private theorem computableDescents_eq {n : ℕ} (π : Equiv.Perm (Fin n)) :
    computableDescents π = descents π := by
  unfold computableDescents descents
  rw [Finset.filter_congr_decidable]

private def eulerianCount (n i : ℕ) : ℤ :=
  ∑ π ∈ @Finset.univ (Equiv.Perm (Fin n)) fintypePerm,
    if i = computableDescents π then 1 else 0

private theorem coeff_eulerian (m : Size) (i : ℕ) :
    (eulerian m).coeff i = eulerianCount m.val i := by
  unfold eulerian eulerianCount
  rw [finsetSum_coeff]
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin m.val))) =
      @Finset.univ (Equiv.Perm (Fin m.val)) fintypePerm := by
    ext π
    simp
  rw [huniv]
  simp only [coeff_X_pow, computableDescents_eq]

theorem descents_lt (m : Size) (π : Equiv.Perm (Fin m.val)) : descents π < m.val := by
  classical
  let P : Fin m.val → Prop := fun j ↦ ∃ l : Fin m.val, l.val = j.val + 1 ∧ π l < π j
  have hm := m.property
  let j : Fin m.val := ⟨m.val - 1, by omega⟩
  have hnot : ¬ P j := by
    rintro ⟨l, hl, _⟩
    change l.val = (m.val - 1) + 1 at hl
    have hlt := l.isLt
    omega
  have hsub : Finset.univ.filter P ⊂ Finset.univ :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, by
      intro h
      have hj : j ∈ Finset.univ.filter P := by rw [h]; exact Finset.mem_univ j
      exact hnot (Finset.mem_filter.mp hj).2⟩
  simpa [descents, P] using Finset.card_lt_card hsub

theorem coeff_eulerian_eq_zero (m : Size) {i : ℕ} (hi : m.val ≤ i) :
    (eulerian m).coeff i = 0 := by
  unfold eulerian
  rw [finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro π _
  have h := descents_lt m π
  simp only [coeff_X_pow, if_neg (show i ≠ descents π by omega)]

private noncomputable def ofCoeffs : List ℤ → Polynomial ℤ
  | [] => 0
  | c :: cs => C c + X * ofCoeffs cs

private theorem C_int (n : ℤ) : (C n : Polynomial ℤ) = n := by
  simp

private theorem coeff_ofCoeffs (cs : List ℤ) (i : ℕ) :
    (ofCoeffs cs).coeff i = cs[i]?.getD 0 := by
  induction cs generalizing i with
  | nil => simp [ofCoeffs]
  | cons c cs ih =>
    cases i with
    | zero => simp [ofCoeffs]
    | succ i =>
      rw [ofCoeffs, coeff_add, coeff_C, if_neg (Nat.succ_ne_zero i), coeff_X_mul, zero_add, ih]
      rfl

/-- Compare just the coefficients in the allowed degree range. -/
private theorem eulerian_ofCoeffs (m : Size) (cs : List ℤ) (hlen : cs.length = m.val)
    (h : ∀ i : ℕ, i < m.val → eulerianCount m.val i = cs[i]?.getD 0) :
    eulerian m = ofCoeffs cs := by
  ext i
  rw [coeff_ofCoeffs]
  by_cases hi : i < m.val
  · rw [coeff_eulerian]
    exact h i hi
  · have him := Nat.le_of_not_gt hi
    rw [coeff_eulerian_eq_zero m him, List.getElem?_eq_none (hlen ▸ him)]
    rfl

set_option maxRecDepth 4096 in
theorem eulerian_three : eulerian three = 1 + 4 * X + X^2 := by
  calc
    eulerian three = ofCoeffs [1, 4, 1] := by
      refine eulerian_ofCoeffs three _ rfl ?_
      intro i hi
      change i < 3 at hi
      interval_cases i <;> rfl
    _ = _ := by
      norm_num [ofCoeffs, C_int]
      ring

set_option maxRecDepth 4096 in
theorem eulerian_four : eulerian four = 1 + 11 * X + 11 * X^2 + X^3 := by
  calc
    eulerian four = ofCoeffs [1, 11, 11, 1] := by
      refine eulerian_ofCoeffs four _ rfl ?_
      intro i hi
      change i < 4 at hi
      interval_cases i <;> rfl
    _ = _ := by
      norm_num [ofCoeffs, C_int]
      ring

theorem mobius_three : mobiusRow three = 2 + 5 * X + 2 * X^2 := by
  change (∏ j ∈ Finset.Ico 1 3, (C ((3 - j : ℕ) : ℤ) + C (j : ℤ) * X)) = _
  rw [show Finset.Ico (1 : ℕ) 3 = {1, 2} by decide]
  norm_num [C_eq_intCast, Finset.prod_insert]
  ring

theorem mobius_four : mobiusRow four = 6 + 26 * X + 26 * X^2 + 6 * X^3 := by
  change (∏ j ∈ Finset.Ico 1 4, (C ((4 - j : ℕ) : ℤ) + C (j : ℤ) * X)) = _
  rw [show Finset.Ico (1 : ℕ) 4 = {1, 2, 3} by decide]
  norm_num [C_eq_intCast, Finset.prod_insert]
  ring

private theorem lc_of_table (sizes : List Size) (cs : List ℤ)
    (hpoly : productDifference sizes = ofCoeffs cs)
    (hcheck : ∀ i : Fin (degreeBound sizes), 0 < i.val →
      cs[i.val - 1]?.getD 0 * cs[i.val + 1]?.getD 0 ≤ (cs[i.val]?.getD 0)^2) :
    CoefficientLC (productDifference sizes) (degreeBound sizes) := by
  intro i hi hd
  simpa only [hpoly, coeff_ofCoeffs] using hcheck ⟨i, hd⟩ hi

theorem three_base : CoefficientLC (productDifference [three]) (degreeBound [three]) := by
  refine lc_of_table _ [1, 1, 1] ?_ (by decide)
  norm_num [productDifference, mobius_three, eulerian_three, ofCoeffs, C_int]
  ring

theorem two_triangles_base :
    CoefficientLC (productDifference [three, three]) (degreeBound [three, three]) := by
  refine lc_of_table _ [3, 12, 15, 12, 3] ?_ (by decide)
  norm_num [productDifference, mobius_three, eulerian_three, ofCoeffs, C_int]
  ring

theorem three_triangles_base :
    CoefficientLC (productDifference [three, three, three]) (degreeBound [three, three, three]) := by
  refine lc_of_table _ [7, 48, 123, 157, 123, 48, 7] ?_ (by decide)
  norm_num [productDifference, mobius_three, eulerian_three, ofCoeffs, C_int]
  ring

theorem four_triangles_base :
    CoefficientLC (productDifference [three, three, three, three])
      (degreeBound [three, three, three, three]) := by
  refine lc_of_table _ [15, 144, 564, 1176, 1467, 1176, 564, 144, 15] ?_ (by decide)
  norm_num [productDifference, mobius_three, eulerian_three, ofCoeffs, C_int]
  ring

theorem four_base : CoefficientLC (productDifference [four]) (degreeBound [four]) := by
  refine lc_of_table _ [5, 15, 15, 5] ?_ (by decide)
  norm_num [productDifference, mobius_four, eulerian_four, ofCoeffs, C_int]
  ring

theorem four_three_base :
    CoefficientLC (productDifference [four, three]) (degreeBound [four, three]) := by
  refine lc_of_table _ [11, 67, 138, 138, 67, 11] ?_ (by decide)
  norm_num [productDifference, mobius_four, mobius_three, eulerian_four, eulerian_three,
    ofCoeffs, C_int]
  ring

theorem triangles_base (h : ℕ) (hh : h ≤ 4) :
    CoefficientLC (productDifference (List.replicate h three))
      (degreeBound (List.replicate h three)) := by
  interval_cases h
  · simp [CoefficientLC, degreeBound]
  · exact three_base
  · exact two_triangles_base
  · exact three_triangles_base
  · exact four_triangles_base

private theorem nonneg_ofCoeffs (cs : List ℤ)
    (h : ∀ i : Fin cs.length, 0 ≤ cs[i.val]?.getD 0) (i : ℕ) : 0 ≤ (ofCoeffs cs).coeff i := by
  rw [coeff_ofCoeffs]
  by_cases hi : i < cs.length
  · exact h ⟨i, hi⟩
  · simp [List.getElem?_eq_none (Nat.le_of_not_gt hi)]

/-- The coefficientwise ratio bound for one four-clique and two triangles. -/
theorem mixed_seed (i : ℕ) :
    5 * (eulerian four * eulerian three^2).coeff i ≤ (mobiusRow four * mobiusRow three^2).coeff i := by
  let cs : List ℤ := [19, 129, 237, 47, 47, 237, 129, 19]
  have hpoly : mobiusRow four * mobiusRow three^2 -
      C 5 * (eulerian four * eulerian three^2) = ofCoeffs cs := by
    norm_num [mobius_four, mobius_three, eulerian_four, eulerian_three, cs, ofCoeffs, C_int]
    ring
  have h := nonneg_ofCoeffs cs (by decide) i
  rw [← hpoly] at h
  simpa only [coeff_sub, coeff_C_mul, sub_nonneg] using h

/-- The coefficientwise ratio bound for five triangles. -/
theorem triangles_seed (i : ℕ) :
    25 * (eulerian three^5).coeff i ≤ 4 * (mobiusRow three^5).coeff i := by
  let cs : List ℤ := [103, 1100, 4515, 8400, 6030, 1500, 6030, 8400, 4515, 1100, 103]
  have hpoly : C 4 * (mobiusRow three^5) - C 25 * (eulerian three^5) = ofCoeffs cs := by
    norm_num [mobius_three, eulerian_three, cs, ofCoeffs, C_int]
    ring
  have h := nonneg_ofCoeffs cs (by decide) i
  rw [← hpoly] at h
  simpa only [coeff_sub, coeff_C_mul, sub_nonneg] using h

#print axioms descents_lt
#print axioms coeff_eulerian_eq_zero
#print axioms eulerian_three
#print axioms eulerian_four
#print axioms mobius_three
#print axioms mobius_four
#print axioms three_base
#print axioms two_triangles_base
#print axioms three_triangles_base
#print axioms four_triangles_base
#print axioms four_base
#print axioms four_three_base
#print axioms triangles_base
#print axioms mixed_seed
#print axioms triangles_seed

end ClusterGraphAudit.Seeds
