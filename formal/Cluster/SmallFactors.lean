import Cluster.EulerianInsertion
import Cluster.Seeds

/-! Adding an isolated vertex or a single edge to a disjoint union of cliques. -/

noncomputable section

namespace ClusterGraphAudit.SmallFactors

open Polynomial

/-- Every coefficient through `d` is positive, and every higher coefficient vanishes. -/
def PositiveSupport (p : Polynomial ℤ) (d : ℕ) : Prop :=
  (∀ i ≤ d, 0 < p.coeff i) ∧ (∀ i, d < i → p.coeff i = 0)

def StrictCoefficientLC (p : Polynomial ℤ) (d : ℕ) : Prop :=
  ∀ i : ℕ, 0 < i → i < d → p.coeff (i - 1) * p.coeff (i + 1) < (p.coeff i)^2

theorem StrictCoefficientLC.weak {p : Polynomial ℤ} {d : ℕ}
    (h : StrictCoefficientLC p d) : CoefficientLC p d :=
  fun i hi hd ↦ (h i hi hd).le

theorem coeff_factor_zero (p : Polynomial ℤ) : ((1 + X) * p).coeff 0 = p.coeff 0 := by
  rw [add_mul, one_mul, coeff_add, coeff_X_mul_zero, add_zero]

theorem coeff_factor_succ (p : Polynomial ℤ) (i : ℕ) :
    ((1 + X) * p).coeff (i + 1) = p.coeff (i + 1) + p.coeff i := by
  rw [add_mul, one_mul, coeff_add, coeff_X_mul]

private theorem coeff_nonneg {p : Polynomial ℤ} {d : ℕ}
    (h : PositiveSupport p d) (i : ℕ) : 0 ≤ p.coeff i := by
  by_cases hi : i ≤ d
  · exact (h.1 i hi).le
  · rw [h.2 i (by omega)]

theorem positiveSupport_factor {p : Polynomial ℤ} {d : ℕ} (h : PositiveSupport p d) :
    PositiveSupport ((1 + X) * p) (d + 1) := by
  constructor
  · intro i hi
    cases i with
    | zero =>
      rw [coeff_factor_zero]
      exact h.1 0 (Nat.zero_le d)
    | succ i =>
      rw [coeff_factor_succ]
      exact add_pos_of_nonneg_of_pos (coeff_nonneg h _) (h.1 i (by omega))
  · intro i hi
    cases i with
    | zero => omega
    | succ i => rw [coeff_factor_succ, h.2 (i + 1) (by omega), h.2 i (by omega), add_zero]

private def margin (p : Polynomial ℤ) (i : ℕ) : ℤ :=
  (p.coeff i)^2 - p.coeff (i - 1) * p.coeff (i + 1)

private theorem margin_last {p : Polynomial ℤ} {d : ℕ} (h : PositiveSupport p d) :
    0 < margin p d := by
  have hp := h.1 d le_rfl
  rw [margin, h.2 (d + 1) (by omega), mul_zero, sub_zero]
  positivity

private theorem margin_nonneg {p : Polynomial ℤ} {d i : ℕ}
    (h : PositiveSupport p d) (hlc : CoefficientLC p d) (hi : 0 < i) (hd : i ≤ d) :
    0 ≤ margin p i := by
  rcases lt_or_eq_of_le hd with hlt | rfl
  · exact sub_nonneg.mpr (hlc i hi hlt)
  · exact (margin_last h).le

/-- The cross inequality from two adjacent log-concavity inequalities, including the
    zero coefficient above the support. -/
theorem cross_le {p : Polynomial ℤ} {d i : ℕ}
    (h : PositiveSupport p d) (hlc : CoefficientLC p d) (hi : 2 ≤ i) (hd : i ≤ d) :
    p.coeff (i - 2) * p.coeff (i + 1) ≤ p.coeff (i - 1) * p.coeff i := by
  have h₁ := h.1 (i - 1) (by omega)
  have h₂ := h.1 i hd
  rcases lt_or_eq_of_le hd with hlt | rfl
  · have hleft := hlc (i - 1) (by omega) (by omega)
    rw [show i - 1 - 1 = i - 2 by omega, show i - 1 + 1 = i by omega] at hleft
    have hright := hlc i (by omega) hlt
    apply (mul_le_mul_iff_right₀ (mul_pos h₁ h₂)).mp
    calc
      _ = (p.coeff (i - 2) * p.coeff i) * (p.coeff (i - 1) * p.coeff (i + 1)) := by ring
      _ ≤ (p.coeff (i - 1))^2 * (p.coeff i)^2 :=
        mul_le_mul hleft hright (mul_nonneg h₁.le (coeff_nonneg h _)) (sq_nonneg _)
      _ = _ := by ring
  · rw [h.2 (i + 1) (by omega), mul_zero]
    exact (mul_pos h₁ h₂).le

private theorem margin_factor_at_one (p : Polynomial ℤ) :
    margin ((1 + X) * p) 1 = margin p 1 + (p.coeff 0)^2 + p.coeff 0 * p.coeff 1 := by
  unfold margin
  rw [coeff_factor_zero, coeff_factor_succ p 0, coeff_factor_succ p 1]
  ring

private theorem margin_factor_after_one (p : Polynomial ℤ) {i : ℕ} (hi : 2 ≤ i) :
    margin ((1 + X) * p) i = margin p i + margin p (i - 1) +
      (p.coeff (i - 1) * p.coeff i - p.coeff (i - 2) * p.coeff (i + 1)) := by
  have hc : ((1 + X) * p).coeff i = p.coeff i + p.coeff (i - 1) := by
    simpa only [show i - 1 + 1 = i by omega] using coeff_factor_succ p (i - 1)
  have hl : ((1 + X) * p).coeff (i - 1) = p.coeff (i - 1) + p.coeff (i - 2) := by
    simpa only [show i - 2 + 1 = i - 1 by omega] using coeff_factor_succ p (i - 2)
  unfold margin
  rw [hc, hl, coeff_factor_succ p i, show i - 1 - 1 = i - 2 by omega,
    show i - 1 + 1 = i by omega]
  ring

private theorem margin_factor {p : Polynomial ℤ} {d i : ℕ}
    (h : PositiveSupport p d) (hlc : CoefficientLC p d) (hi : 0 < i) (hd : i ≤ d) :
    0 ≤ margin ((1 + X) * p) i ∧
      ((i = 1 ∨ i = d ∨ 0 < margin p i) → 0 < margin ((1 + X) * p) i) := by
  have hp := margin_nonneg h hlc hi hd
  by_cases hfirst : i = 1
  · subst i
    rw [margin_factor_at_one]
    have hz := h.1 0 (Nat.zero_le _)
    have ho := h.1 1 hd
    have hsq : 0 < (p.coeff 0)^2 := by positivity
    have hprod := mul_pos hz ho
    have hpos : 0 < margin p 1 + (p.coeff 0)^2 + p.coeff 0 * p.coeff 1 :=
      add_pos (add_pos_of_nonneg_of_pos hp hsq) hprod
    exact ⟨hpos.le, fun _ ↦ hpos⟩
  · rw [margin_factor_after_one p (by omega)]
    have hp' := margin_nonneg h hlc (show 0 < i - 1 by omega) (show i - 1 ≤ d by omega)
    have hcross := sub_nonneg.mpr (cross_le h hlc (by omega : 2 ≤ i) hd)
    refine ⟨add_nonneg (add_nonneg hp hp') hcross, ?_⟩
    intro hstrict
    have hpStrict : 0 < margin p i := by
      rcases hstrict with he | he | hpStrict
      · exact (hfirst he).elim
      · subst i
        exact margin_last h
      · exact hpStrict
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hpStrict hp') hcross

theorem coefficientLC_factor {p : Polynomial ℤ} {d : ℕ}
    (h : PositiveSupport p d) (hlc : CoefficientLC p d) :
    CoefficientLC ((1 + X) * p) (d + 1) := by
  intro i hi hd
  exact sub_nonneg.mp (margin_factor h hlc hi (by omega)).1

theorem coefficientStrict_factor_boundary {p : Polynomial ℤ} {d i : ℕ}
    (h : PositiveSupport p d) (hlc : CoefficientLC p d) (hi : 0 < i) (hd : i ≤ d)
    (he : i = 1 ∨ i = d) :
    ((1 + X) * p).coeff (i - 1) * ((1 + X) * p).coeff (i + 1) <
      (((1 + X) * p).coeff i)^2 :=
  sub_pos.mp ((margin_factor h hlc hi hd).2 (he.imp_right Or.inl))

theorem strictCoefficientLC_factor {p : Polynomial ℤ} {d : ℕ}
    (h : PositiveSupport p d) (hlc : StrictCoefficientLC p d) :
    StrictCoefficientLC ((1 + X) * p) (d + 1) := by
  intro i hi hd
  by_cases hlt : i < d
  · exact sub_pos.mp ((margin_factor h hlc.weak hi (by omega)).2
      (Or.inr (Or.inr (sub_pos.mpr (hlc i hi hlt)))))
  · exact coefficientStrict_factor_boundary h hlc.weak hi (by omega) (Or.inr (by omega))

abbrev one : Size := ⟨1, by decide⟩
abbrev two : Size := ⟨2, by decide⟩

theorem eulerian_one : eulerian one = 1 := EulerianInsertion.eulerian_one

theorem eulerian_two : eulerian two = 1 + X := EulerianInsertion.eulerian_two

@[simp] theorem mobius_one : mobiusRow one = 1 := by
  simp [mobiusRow]

@[simp] theorem mobius_two : mobiusRow two = 1 + X := by
  change (∏ j ∈ Finset.Ico 1 2, (C ((2 - j : ℕ) : ℤ) + C (j : ℤ) * X)) = _
  rw [show Finset.Ico (1 : ℕ) 2 = {1} by decide]
  norm_num [C_eq_intCast]

@[simp] theorem degreeBound_one (sizes : List Size) : degreeBound (one :: sizes) =
    degreeBound sizes := by
  change 0 + degreeBound sizes = degreeBound sizes
  exact Nat.zero_add _

@[simp] theorem degreeBound_two (sizes : List Size) : degreeBound (two :: sizes) =
    degreeBound sizes + 1 := by
  change 1 + degreeBound sizes = degreeBound sizes + 1
  exact Nat.add_comm _ _

@[simp] theorem productDifference_one (sizes : List Size) : productDifference (one :: sizes) =
    productDifference sizes := by
  simp only [productDifference, List.map_cons, List.prod_cons, mobius_one,
    eulerian_one, one_mul]

@[simp] theorem productDifference_two (sizes : List Size) : productDifference (two :: sizes) =
    (1 + X) * productDifference sizes := by
  simp only [productDifference, List.map_cons, List.prod_cons, mobius_two,
    eulerian_two, mul_sub]

/-- The empty graph and the graphs with only singleton or two-vertex components
    can use the zero branch, at any allowed degree bound. -/
def SupportedLC (p : Polynomial ℤ) (d : ℕ) : Prop :=
  p = 0 ∨ (PositiveSupport p d ∧ CoefficientLC p d)

theorem SupportedLC.weak {p : Polynomial ℤ} {d : ℕ} (h : SupportedLC p d) :
    CoefficientLC p d := by
  rcases h with rfl | ⟨_, hlc⟩
  · intro i _ _
    simp
  · exact hlc

theorem SupportedLC.factor {p : Polynomial ℤ} {d : ℕ} (h : SupportedLC p d) :
    SupportedLC ((1 + X) * p) (d + 1) := by
  rcases h with rfl | ⟨hp, hlc⟩
  · exact Or.inl (mul_zero _)
  · exact Or.inr ⟨positiveSupport_factor hp, coefficientLC_factor hp hlc⟩

theorem supportedLC_cons_small {sizes : List Size} {m : Size} (hm : m.val ≤ 2)
    (h : SupportedLC (productDifference sizes) (degreeBound sizes)) :
    SupportedLC (productDifference (m :: sizes)) (degreeBound (m :: sizes)) := by
  have hmCases : m = one ∨ m = two := by
    have hpos := m.property
    have he : m.val = 1 ∨ m.val = 2 := by omega
    exact he.imp Subtype.ext Subtype.ext
  rcases hmCases with rfl | rfl
  · simpa only [productDifference_one, degreeBound_one] using h
  · simpa only [productDifference_two, degreeBound_two] using h.factor

theorem supportedLC_prepend_small {small sizes : List Size}
    (hs : ∀ m ∈ small, m.val ≤ 2)
    (h : SupportedLC (productDifference sizes) (degreeBound sizes)) :
    SupportedLC (productDifference (small ++ sizes)) (degreeBound (small ++ sizes)) := by
  induction small with
  | nil => exact h
  | cons m small ih =>
    exact supportedLC_cons_small (hs m (List.mem_cons_self ..))
      (ih (fun n hn ↦ hs n (List.mem_cons_of_mem _ hn)))

theorem productDifference_perm {sizes other : List Size} (h : sizes.Perm other) :
    productDifference sizes = productDifference other := by
  unfold productDifference
  rw [(h.map mobiusRow).prod_eq, (h.map eulerian).prod_eq]

theorem degreeBound_perm {sizes other : List Size} (h : sizes.Perm other) :
    degreeBound sizes = degreeBound other :=
  (h.map fun m : Size ↦ m.val - 1).sum_eq

/-- The original product claim reduces to cores all of whose component sizes are at least three.
    The hypothesis also applies to the empty core, whose difference is zero. -/
theorem productClaim_of_large
    (h : ∀ sizes : List Size, (∀ m ∈ sizes, 3 ≤ m.val) →
      SupportedLC (productDifference sizes) (degreeBound sizes)) : ProductClaim := by
  intro sizes
  let isSmall : Size → Bool := fun m ↦ decide (m.val ≤ 2)
  let small := sizes.filter isSmall
  let large := sizes.filter (fun m ↦ !isSmall m)
  have hsmall (m : Size) (hm : m ∈ small) : m.val ≤ 2 := by
    simpa [isSmall] using (List.mem_filter.mp hm).2
  have hlarge (m : Size) (hm : m ∈ large) : 3 ≤ m.val := by
    have hnot : ¬m.val ≤ 2 := by
      simpa [isSmall] using (List.mem_filter.mp hm).2
    omega
  have hperm : (small ++ large).Perm sizes := List.filter_append_perm isSmall sizes
  rw [← productDifference_perm hperm, ← degreeBound_perm hperm]
  exact (supportedLC_prepend_small hsmall (h large hlarge)).weak

theorem productDifference_only_small {sizes : List Size}
    (hs : ∀ m ∈ sizes, m.val ≤ 2) : productDifference sizes = 0 := by
  induction sizes with
  | nil => simp [productDifference]
  | cons m sizes ih =>
    have hm := hs m (List.mem_cons_self ..)
    have hpos := m.property
    have he : m.val = 1 ∨ m.val = 2 := by omega
    have hzero := ih (fun n hn ↦ hs n (List.mem_cons_of_mem _ hn))
    rcases he.imp (Subtype.ext : m.val = one.val → m = one)
        (Subtype.ext : m.val = two.val → m = two) with rfl | rfl
    · rwa [productDifference_one]
    · rw [productDifference_two, hzero, mul_zero]

theorem triangle_difference : productDifference [Seeds.three] = 1 + X + X^2 := by
  simp only [productDifference, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, Seeds.mobius_three, Seeds.eulerian_three]
  ring

theorem triangle_support : PositiveSupport (productDifference [Seeds.three]) 2 := by
  rw [triangle_difference]
  constructor
  · intro i hi
    interval_cases i <;> norm_num [coeff_add, coeff_X_pow, coeff_X, coeff_one]
  · intro i hi
    simp [coeff_add, coeff_X_pow, coeff_X, coeff_one,
      show i ≠ 0 by omega, show 1 ≠ i by omega, show i ≠ 2 by omega]

theorem triangle_equality :
    (productDifference [Seeds.three]).coeff 0 * (productDifference [Seeds.three]).coeff 2 =
      ((productDifference [Seeds.three]).coeff 1)^2 := by
  rw [triangle_difference]
  norm_num [coeff_add, coeff_X_pow, coeff_X, coeff_one]

theorem edge_triangle_strict : StrictCoefficientLC (productDifference [two, Seeds.three])
    (degreeBound [two, Seeds.three]) := by
  rw [productDifference_two, degreeBound_two]
  change StrictCoefficientLC ((1 + X) * productDifference [Seeds.three]) (2 + 1)
  intro i hi hd
  exact coefficientStrict_factor_boundary triangle_support Seeds.three_base hi (by omega)
    (by omega)

#print axioms positiveSupport_factor
#print axioms cross_le
#print axioms coefficientLC_factor
#print axioms coefficientStrict_factor_boundary
#print axioms strictCoefficientLC_factor
#print axioms mobius_one
#print axioms mobius_two
#print axioms eulerian_one
#print axioms eulerian_two
#print axioms productDifference_one
#print axioms productDifference_two
#print axioms supportedLC_prepend_small
#print axioms productClaim_of_large
#print axioms productDifference_only_small
#print axioms triangle_support
#print axioms triangle_equality
#print axioms edge_triangle_strict

end ClusterGraphAudit.SmallFactors
