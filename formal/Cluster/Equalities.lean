import Cluster.ProductTheorem

/-! Zero coefficients and equality cases for the difference of the two products. -/

noncomputable section

namespace ClusterGraphAudit.Equalities

open Polynomial SmallFactors

/-- The clique orders remaining after the isolated vertices are removed. -/
def nonSingletons (sizes : List Size) : List Size :=
  sizes.filter (fun m ↦ decide (2 ≤ m.val))

private theorem nonSingletons_cons {m : Size} (hm : 2 ≤ m.val) (sizes : List Size) :
    nonSingletons (m :: sizes) = m :: nonSingletons sizes :=
  List.filter_cons_of_pos (decide_eq_true hm)

private theorem nonSingletons_cons_one (sizes : List Size) :
    nonSingletons (one :: sizes) = nonSingletons sizes :=
  List.filter_cons_of_neg (by decide)

private theorem prod_map_nonSingletons (f : Size → Polynomial ℤ) (hf : f one = 1)
    (sizes : List Size) : ((nonSingletons sizes).map f).prod = (sizes.map f).prod := by
  induction sizes with
  | nil => rfl
  | cons m sizes ih =>
    by_cases hm : 2 ≤ m.val
    · rw [nonSingletons_cons hm, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ih]
    · have hpos := m.property
      have he : m = one := Subtype.ext (by change m.val = 1; omega)
      subst m
      simpa only [nonSingletons_cons_one, List.map_cons, List.prod_cons, hf, one_mul] using ih

theorem productDifference_nonSingletons (sizes : List Size) :
    productDifference (nonSingletons sizes) = productDifference sizes := by
  simp only [productDifference, prod_map_nonSingletons mobiusRow mobius_one,
    prod_map_nonSingletons eulerian eulerian_one]

theorem degreeBound_nonSingletons (sizes : List Size) :
    degreeBound (nonSingletons sizes) = degreeBound sizes := by
  induction sizes with
  | nil => rfl
  | cons m sizes ih =>
    by_cases hm : 2 ≤ m.val
    · rw [nonSingletons_cons hm]
      simp only [degreeBound, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
    · have hpos := m.property
      have he : m = one := Subtype.ext (by change m.val = 1; omega)
      subst m
      simpa only [nonSingletons_cons_one, degreeBound_one] using ih

private theorem positive_strict_cons_edge {sizes : List Size}
    (hp : PositiveSupport (productDifference sizes) (degreeBound sizes))
    (hs : StrictCoefficientLC (productDifference sizes) (degreeBound sizes)) :
    PositiveSupport (productDifference (two :: sizes)) (degreeBound (two :: sizes)) ∧
      StrictCoefficientLC (productDifference (two :: sizes)) (degreeBound (two :: sizes)) := by
  rw [productDifference_two, degreeBound_two]
  exact ⟨positiveSupport_factor hp, strictCoefficientLC_factor hp hs⟩

private theorem positive_strict_prepend_edges {edges core : List Size}
    (he : ∀ m ∈ edges, m = two)
    (hp : PositiveSupport (productDifference core) (degreeBound core))
    (hs : StrictCoefficientLC (productDifference core) (degreeBound core)) :
    PositiveSupport (productDifference (edges ++ core)) (degreeBound (edges ++ core)) ∧
      StrictCoefficientLC (productDifference (edges ++ core)) (degreeBound (edges ++ core)) := by
  induction edges with
  | nil => exact ⟨hp, hs⟩
  | cons m edges ih =>
    have hm := he m List.mem_cons_self
    subst m
    exact (ih (fun j hj ↦ he j (List.mem_cons_of_mem _ hj))).elim positive_strict_cons_edge

private theorem positive_strict_triangle_with_edges {edges : List Size}
    (he : ∀ m ∈ edges, m = two) (hne : edges ≠ []) :
    PositiveSupport (productDifference (edges ++ [Seeds.three]))
        (degreeBound (edges ++ [Seeds.three])) ∧
      StrictCoefficientLC (productDifference (edges ++ [Seeds.three]))
        (degreeBound (edges ++ [Seeds.three])) := by
  induction edges with
  | nil => exact (hne rfl).elim
  | cons m edges ih =>
    have hm := he m List.mem_cons_self
    subst m
    by_cases htail : edges = []
    · subst edges
      refine ⟨?_, edge_triangle_strict⟩
      change PositiveSupport (productDifference [two, Seeds.three]) (degreeBound [two, Seeds.three])
      rw [productDifference_two, degreeBound_two]
      exact positiveSupport_factor triangle_support
    · exact (ih (fun j hj ↦ he j (List.mem_cons_of_mem _ hj)) htail).elim
        positive_strict_cons_edge

/-- With a component of order at least three, only a lone triangle can fail strict
interior log-concavity. Isolated vertices do not affect either conclusion. -/
theorem positive_strict_of_exists_large {sizes : List Size}
    (hlarge : ∃ m ∈ sizes, 3 ≤ m.val) (htriangle : nonSingletons sizes ≠ [Seeds.three]) :
    PositiveSupport (productDifference sizes) (degreeBound sizes) ∧
      StrictCoefficientLC (productDifference sizes) (degreeBound sizes) := by
  let s := nonSingletons sizes
  let isEdge : Size → Bool := fun m ↦ decide (m.val ≤ 2)
  let edges := s.filter isEdge
  let core := s.filter (fun m ↦ !isEdge m)
  have he (m : Size) (hm : m ∈ edges) : m = two := by
    obtain ⟨hm', hle⟩ := List.mem_filter.mp hm
    have hle' : m.val ≤ 2 := by simpa [isEdge] using hle
    have hge : 2 ≤ m.val := by simpa using (List.mem_filter.mp hm').2
    exact Subtype.ext (by change m.val = 2; omega)
  have hc (m : Size) (hm : m ∈ core) : 3 ≤ m.val := by
    have h := (List.mem_filter.mp hm).2
    simp [isEdge] at h
    omega
  have hp : (edges ++ core).Perm s := List.filter_append_perm isEdge s
  have hcore : core ≠ [] := by
    obtain ⟨m, hm, hm3⟩ := hlarge
    have hms : m ∈ s := List.mem_filter.mpr ⟨hm, decide_eq_true (by omega)⟩
    have hmc : m ∈ core := List.mem_filter.mpr ⟨hms, by simp [isEdge, show ¬ m.val ≤ 2 by omega]⟩
    intro hnil
    simp [hnil] at hmc
  rw [← productDifference_nonSingletons sizes, ← degreeBound_nonSingletons sizes,
    ← productDifference_perm hp, ← degreeBound_perm hp]
  by_cases ht : core = [Seeds.three]
  · have hne : edges ≠ [] := by
      intro hnil
      have hs : [Seeds.three].Perm s := by simpa [hnil, ht] using hp
      exact htriangle (by simpa using hs.symm)
    rw [ht]
    exact positive_strict_triangle_with_edges he hne
  · exact (core_positive_strict hc hcore ht).elim (positive_strict_prepend_edges he)

private theorem triangle_degree {sizes : List Size} (ht : nonSingletons sizes = [Seeds.three]) :
    degreeBound sizes = 2 := by
  rw [← degreeBound_nonSingletons sizes, ht]
  rfl

theorem positiveSupport_of_exists_large {sizes : List Size}
    (hlarge : ∃ m ∈ sizes, 3 ≤ m.val) :
    PositiveSupport (productDifference sizes) (degreeBound sizes) := by
  by_cases ht : nonSingletons sizes = [Seeds.three]
  · rw [← productDifference_nonSingletons sizes, ht, triangle_degree ht]
    exact triangle_support
  · exact (positive_strict_of_exists_large hlarge ht).1

private theorem exists_large_of_not_only_small {sizes : List Size}
    (h : ¬ ∀ m ∈ sizes, m.val ≤ 2) : ∃ m ∈ sizes, 3 ≤ m.val := by
  push Not at h
  obtain ⟨m, hm, hm'⟩ := h
  exact ⟨m, hm, by omega⟩

theorem productDifference_eq_zero_iff (sizes : List Size) :
    productDifference sizes = 0 ↔ ∀ m ∈ sizes, m.val ≤ 2 := by
  refine ⟨?_, productDifference_only_small⟩
  intro hz
  by_contra hs
  have hp := (positiveSupport_of_exists_large (exists_large_of_not_only_small hs)).1 0 (by omega)
  simp [hz] at hp

/-- A coefficient vanishes exactly for the zero polynomial or above the degree bound. -/
theorem coeff_eq_zero_iff (sizes : List Size) (i : ℕ) :
    (productDifference sizes).coeff i = 0 ↔
      (∀ m ∈ sizes, m.val ≤ 2) ∨ degreeBound sizes < i := by
  by_cases hs : ∀ m ∈ sizes, m.val ≤ 2
  · rw [productDifference_only_small hs]
    exact ⟨fun _ ↦ Or.inl hs, fun _ ↦ by simp⟩
  have hp := positiveSupport_of_exists_large (exists_large_of_not_only_small hs)
  by_cases hi : degreeBound sizes < i
  · simp [hi, hp.2 i hi]
  · simp only [hs, hi, false_or]
    exact iff_false_intro (ne_of_gt (hp.1 i (by omega)))

theorem coeff_pos_iff (sizes : List Size) (i : ℕ) :
    0 < (productDifference sizes).coeff i ↔
      (∃ m ∈ sizes, 3 ≤ m.val) ∧ i ≤ degreeBound sizes := by
  constructor
  · intro hp
    have h := fun hz ↦ (ne_of_gt hp) ((coeff_eq_zero_iff sizes i).2 hz)
    exact ⟨exists_large_of_not_only_small (fun hs ↦ h (Or.inl hs)),
      Nat.le_of_not_gt (fun hi ↦ h (Or.inr hi))⟩
  · exact fun ⟨hl, hi⟩ ↦ (positiveSupport_of_exists_large hl).1 i hi

/-- Interior equality holds for the zero difference, or at the middle coefficient
of the triangle with any number of isolated vertices. -/
theorem interior_lc_eq_iff (sizes : List Size) {i : ℕ} (hi : 0 < i)
    (hd : i < degreeBound sizes) :
    (productDifference sizes).coeff (i - 1) * (productDifference sizes).coeff (i + 1) =
        (productDifference sizes).coeff i ^ 2 ↔
      (∀ m ∈ sizes, m.val ≤ 2) ∨ (nonSingletons sizes = [Seeds.three] ∧ i = 1) := by
  by_cases hs : ∀ m ∈ sizes, m.val ≤ 2
  · rw [productDifference_only_small hs]
    exact ⟨fun _ ↦ Or.inl hs, fun _ ↦ by simp⟩
  by_cases ht : nonSingletons sizes = [Seeds.three]
  · have hdegree := triangle_degree ht
    have he : i = 1 := by omega
    subst i
    rw [← productDifference_nonSingletons sizes, ht]
    simpa [ht] using triangle_equality
  · have hl := (positive_strict_of_exists_large (exists_large_of_not_only_small hs) ht).2 i hi hd
    simp only [hs, false_or]
    simp [ht, ne_of_lt hl]

theorem interior_lc_strict_iff (sizes : List Size) {i : ℕ} (hi : 0 < i)
    (hd : i < degreeBound sizes) :
    (productDifference sizes).coeff (i - 1) * (productDifference sizes).coeff (i + 1) <
        (productDifference sizes).coeff i ^ 2 ↔
      (∃ m ∈ sizes, 3 ≤ m.val) ∧ nonSingletons sizes ≠ [Seeds.three] := by
  constructor
  · intro h
    have hne := ne_of_lt h
    have hlarge := exists_large_of_not_only_small
      (fun hz ↦ hne ((interior_lc_eq_iff sizes hi hd).2 (Or.inl hz)))
    refine ⟨hlarge, fun ht ↦ hne ((interior_lc_eq_iff sizes hi hd).2 (Or.inr ⟨ht, ?_⟩))⟩
    have hdegree := triangle_degree ht
    omega
  · exact fun ⟨hl, ht⟩ ↦ (positive_strict_of_exists_large hl ht).2 i hi hd

/-- For positive indices, equality can also occur beyond the common degree bound.
At the degree bound itself the inequality is strict whenever the polynomial is nonzero. -/
theorem lc_eq_iff (sizes : List Size) {i : ℕ} (hi : 0 < i) :
    (productDifference sizes).coeff (i - 1) * (productDifference sizes).coeff (i + 1) =
        (productDifference sizes).coeff i ^ 2 ↔
      (∀ m ∈ sizes, m.val ≤ 2) ∨ degreeBound sizes < i ∨
        (nonSingletons sizes = [Seeds.three] ∧ i = 1) := by
  by_cases hd : i < degreeBound sizes
  · simpa [show ¬ degreeBound sizes < i by omega] using interior_lc_eq_iff sizes hi hd
  by_cases hz : ∀ m ∈ sizes, m.val ≤ 2
  · rw [productDifference_only_small hz]
    exact ⟨fun _ ↦ Or.inl hz, fun _ ↦ by simp⟩
  have hp := positiveSupport_of_exists_large (exists_large_of_not_only_small hz)
  have hnext := hp.2 (i + 1) (by omega)
  by_cases hout : degreeBound sizes < i
  · simp [hout, hp.2 i hout, hnext]
  have hneq : ¬(nonSingletons sizes = [Seeds.three] ∧ i = 1) := by
    rintro ⟨ht, h1⟩
    have hdegree := triangle_degree ht
    omega
  have hsq := pow_ne_zero 2 (ne_of_gt (hp.1 i (by omega)))
  simp only [hz, false_or]
  simp [hout, hneq, hnext, Ne.symm hsq]

/-- Strictness at a positive index includes the top degree of every nonzero difference. -/
theorem lc_strict_iff (sizes : List Size) {i : ℕ} (hi : 0 < i) :
    (productDifference sizes).coeff (i - 1) * (productDifference sizes).coeff (i + 1) <
        (productDifference sizes).coeff i ^ 2 ↔
      (∃ m ∈ sizes, 3 ≤ m.val) ∧ i ≤ degreeBound sizes ∧
        ¬(nonSingletons sizes = [Seeds.three] ∧ i = 1) := by
  constructor
  · intro hs
    have h := fun he ↦ (ne_of_lt hs) ((lc_eq_iff sizes hi).2 he)
    exact ⟨exists_large_of_not_only_small (fun hz ↦ h (Or.inl hz)),
      Nat.le_of_not_gt (fun hd ↦ h (Or.inr (Or.inl hd))), fun ht ↦ h (Or.inr (Or.inr ht))⟩
  · intro ⟨hlarge, hle, htriangle⟩
    by_cases hd : i < degreeBound sizes
    · apply (interior_lc_strict_iff sizes hi hd).2
      refine ⟨hlarge, fun ht ↦ htriangle ⟨ht, ?_⟩⟩
      have hdegree := triangle_degree ht
      omega
    · have hp := positiveSupport_of_exists_large hlarge
      rw [hp.2 (i + 1) (by omega), mul_zero]
      exact pow_pos (hp.1 i hle) 2

#print axioms productDifference_nonSingletons
#print axioms degreeBound_nonSingletons
#print axioms positive_strict_of_exists_large
#print axioms positiveSupport_of_exists_large
#print axioms productDifference_eq_zero_iff
#print axioms coeff_eq_zero_iff
#print axioms coeff_pos_iff
#print axioms interior_lc_eq_iff
#print axioms interior_lc_strict_iff
#print axioms lc_eq_iff
#print axioms lc_strict_iff

end ClusterGraphAudit.Equalities
