import Cluster.CoreCases
import Cluster.SmallFactors
import Cluster.Seeds
import Cluster.RowBounds
import Cluster.EulerianInsertion

/-! Exact coefficient certificates for the finite short cores in the product claim. -/

noncomputable section

namespace ClusterGraphAudit.ShortRows

open Polynomial Seeds CoreCases SmallFactors

private def table : List ℤ → Polynomial ℤ
  | [] => 0
  | a :: rest => C a + X * table rest

private theorem coeff_table (cs : List ℤ) (i : ℕ) :
    (table cs).coeff i = cs[i]?.getD 0 := by
  induction cs generalizing i with
  | nil => simp [table]
  | cons a cs ih =>
    cases i with
    | zero => simp [table]
    | succ i =>
      rw [table, coeff_add, coeff_C, if_neg (Nat.succ_ne_zero i), coeff_X_mul, zero_add, ih]
      rfl

private theorem strict_table {p : Polynomial ℤ} {d : ℕ} (cs : List ℤ)
    (hp : p = table cs) (hlen : cs.length = d + 1)
    (hpos : ∀ i : Fin cs.length, 0 < cs[i.val]?.getD 0)
    (hstrict : ∀ i : Fin d, 0 < i.val →
      cs[i.val - 1]?.getD 0 * cs[i.val + 1]?.getD 0 < (cs[i.val]?.getD 0)^2) :
    PositiveSupport p d ∧ StrictCoefficientLC p d := by
  rw [hp]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i hi
    rw [coeff_table]
    exact hpos ⟨i, by omega⟩
  · intro i hi
    rw [coeff_table, List.getElem?_eq_none (show cs.length ≤ i by omega)]
    rfl
  · intro i hi hd
    simpa only [coeff_table] using hstrict ⟨i, hd⟩ hi

private def PositiveStrict (s : List Size) : Prop :=
  PositiveSupport (productDifference s) (degreeBound s) ∧
    StrictCoefficientLC (productDifference s) (degreeBound s)

private theorem two_triangles : PositiveStrict [three, three] := by
  refine strict_table [3, 12, 15, 12, 3] ?_ rfl (by decide) (by decide)
  simp [productDifference, mobius_three, eulerian_three, table]
  ring

private theorem three_triangles : PositiveStrict [three, three, three] := by
  refine strict_table [7, 48, 123, 157, 123, 48, 7] ?_ rfl (by decide) (by decide)
  simp [productDifference, mobius_three, eulerian_three, table]
  ring

private theorem four_triangles : PositiveStrict [three, three, three, three] := by
  refine strict_table [15, 144, 564, 1176, 1467, 1176, 564, 144, 15] ?_ rfl
    (by decide) (by decide)
  simp [productDifference, mobius_three, eulerian_three, table]
  ring

private theorem four_strict : PositiveStrict [four] := by
  refine strict_table [5, 15, 15, 5] ?_ rfl (by decide) (by decide)
  simp [productDifference, mobius_four, eulerian_four, table]
  ring

private theorem four_three_strict : PositiveStrict [four, three] := by
  refine strict_table [11, 67, 138, 138, 67, 11] ?_ rfl (by decide) (by decide)
  simp [productDifference, mobius_four, mobius_three, eulerian_four, eulerian_three, table]
  ring

private theorem eulerian_five : eulerian five = 1 + 26 * X + 66 * X^2 + 26 * X^3 + X^4 := by
  have h : eulerian five = EulerianInsertion.step 4 (eulerian four) :=
    (EulerianInsertion.eulerian_succ four).symm
  rw [h, eulerian_four]
  norm_num [EulerianInsertion.step, derivative_add, derivative_mul, derivative_pow]
  ring

private theorem eulerian_six :
    eulerian six = 1 + 57 * X + 302 * X^2 + 302 * X^3 + 57 * X^4 + X^5 := by
  have h : eulerian six = EulerianInsertion.step 5 (eulerian five) :=
    (EulerianInsertion.eulerian_succ five).symm
  rw [h, eulerian_five]
  norm_num [EulerianInsertion.step, derivative_add, derivative_mul, derivative_pow]
  ring

private theorem singleton_difference (m : Size) :
    productDifference [m] = mobiusRow m - eulerian m := by
  simp only [productDifference, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one]

private theorem five_strict : PositiveStrict [five] := by
  refine strict_table [23, 128, 203, 128, 23] ?_ rfl (by decide) (by decide)
  rw [singleton_difference, eulerian_five]
  change (∏ j ∈ Finset.Ico 1 5, (C ((5 - j : ℕ) : ℤ) + C (j : ℤ) * X)) - _ = _
  rw [show Finset.Ico (1 : ℕ) 5 = {1, 2, 3, 4} by decide]
  norm_num [table, C_eq_intCast, Finset.prod_insert]
  ring

private theorem six_strict : PositiveStrict [six] := by
  refine strict_table [119, 987, 2422, 2422, 987, 119] ?_ rfl (by decide) (by decide)
  rw [singleton_difference, eulerian_six]
  change (∏ j ∈ Finset.Ico 1 6, (C ((6 - j : ℕ) : ℤ) + C (j : ℤ) * X)) - _ = _
  rw [show Finset.Ico (1 : ℕ) 6 = {1, 2, 3, 4, 5} by decide]
  norm_num [table, C_eq_intCast, Finset.prod_insert]
  ring

theorem short_positive_strict {s : List Size} (h : Short s) (hn : s ≠ [])
    (ht : s ≠ [three]) :
    PositiveSupport (productDifference s) (degreeBound s) ∧
      StrictCoefficientLC (productDifference s) (degreeBound s) := by
  cases h with
  | empty => exact (hn rfl).elim
  | triangle => exact (ht rfl).elim
  | triangle2 => exact two_triangles
  | triangle3 => exact three_triangles
  | triangle4 => exact four_triangles
  | fourOnly => exact four_strict
  | fourThree => exact four_three_strict
  | @mid m hm hm' =>
    have he : m.val = 5 ∨ m.val = 6 := by omega
    rcases he with h₅ | h₆
    · have he : m = five := Subtype.ext h₅
      subst m
      exact five_strict
    · have he : m = six := Subtype.ext h₆
      subst m
      exact six_strict

theorem short_supported {s : List Size} (h : Short s) :
    SupportedLC (productDifference s) (degreeBound s) := by
  by_cases hn : s = []
  · subst s
    exact Or.inl (by simp [productDifference])
  by_cases ht : s = [three]
  · subst s
    exact Or.inr ⟨triangle_support, three_base⟩
  obtain ⟨hp, hs⟩ := short_positive_strict h hn ht
  exact Or.inr ⟨hp, hs.weak⟩

/-- Among interior indices for short cores, equality occurs exactly for one triangle at one. -/
theorem short_interior_eq_iff {s : List Size} (h : Short s) {i : ℕ}
    (hi : 0 < i) (hd : i < degreeBound s) :
    (productDifference s).coeff (i - 1) * (productDifference s).coeff (i + 1) =
      ((productDifference s).coeff i)^2 ↔ s = [three] ∧ i = 1 := by
  constructor
  · intro he
    have hn : s ≠ [] := by
      intro he
      subst s
      exact (Nat.not_lt_zero _) hd
    have ht : s = [three] := by
      by_contra ht
      exact ((short_positive_strict h hn ht).2 i hi hd).ne he
    subst s
    change i < 2 at hd
    exact ⟨rfl, by omega⟩
  · rintro ⟨rfl, rfl⟩
    exact triangle_equality

#print axioms short_positive_strict
#print axioms short_supported
#print axioms short_interior_eq_iff

end ClusterGraphAudit.ShortRows
