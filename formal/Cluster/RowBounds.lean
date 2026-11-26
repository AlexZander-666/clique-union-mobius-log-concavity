import Cluster.EulerianInsertion
import Cluster.NewtonProduct
import Cluster.RowComparison
import Cluster.Seeds

noncomputable section
namespace ClusterGraphAudit.RowBounds
open Polynomial RowComparison

private def table : List ℕ → Polynomial ℤ
  | [] => 0
  | k :: ks => C (k : ℤ) + X * table ks

private theorem table_nonnegative (xs : List ℕ) : Nonnegative (table xs) := by
  induction xs with
  | nil => simp [table, Nonnegative]
  | cons a xs ih =>
    refine Nonnegative.add ?_ (Nonnegative.mul ?_ ih)
    · intro i
      rw [coeff_C]
      split <;> positivity
    · intro i
      simp [coeff_X, apply_ite]

private theorem mobius_five :
    mobiusRow ⟨5, by decide⟩ = 24 + 154*X + 269*X^2 + 154*X^3 + 24*X^4 := by
  change (∏ j ∈ Finset.Ico 1 5, (C ((5-j : ℕ) : ℤ)+C (j : ℤ)*X)) = _
  rw [show Finset.Ico (1 : ℕ) 5 = {1,2,3,4} by decide]
  norm_num [C_eq_intCast, Finset.prod_insert]
  ring

private theorem mobius_six : mobiusRow ⟨6, by decide⟩ =
    120 + 1044*X + 2724*X^2 + 2724*X^3 + 1044*X^4 + 120*X^5 := by
  change (∏ j ∈ Finset.Ico 1 6, (C ((6-j : ℕ) : ℤ)+C (j : ℤ)*X)) = _
  rw [show Finset.Ico (1 : ℕ) 6 = {1,2,3,4,5} by decide]
  norm_num [C_eq_intCast, Finset.prod_insert]
  ring

private theorem bound_of_table {p q : Polynomial ℤ} {a b : ℤ} {xs : List ℕ}
    (he : C a*p - C b*q = table xs) (i : ℕ) : b*q.coeff i ≤ a*p.coeff i := by
  have h := table_nonnegative xs i
  rw [← he] at h
  simpa only [coeff_sub, coeff_C_mul, sub_nonneg] using h

theorem bound_three (i : ℕ) :
    5*(eulerian Seeds.three).coeff i ≤ 4*(mobiusRow Seeds.three).coeff i := by
  apply bound_of_table (xs := [3,0,3])
  rw [Seeds.eulerian_three, Seeds.mobius_three]
  norm_num [table, C_eq_intCast]
  ring

theorem bound_four (i : ℕ) :
    7*(eulerian Seeds.four).coeff i ≤ 3*(mobiusRow Seeds.four).coeff i := by
  apply bound_of_table (xs := [11,1,1,11])
  rw [Seeds.eulerian_four, Seeds.mobius_four]
  norm_num [table, C_eq_intCast]
  ring

private theorem fifth_insertion : insertStep 4 (eulerian Seeds.four) =
    1+26*X+66*X^2+26*X^3+X^4 := by
  rw [Seeds.eulerian_four]
  norm_num [insertStep, derivative_add, derivative_mul, derivative_pow]
  ring

private theorem sixth_insertion : insertStep 5 (insertStep 4 (eulerian Seeds.four)) =
    1+57*X+302*X^2+302*X^3+57*X^4+X^5 := by
  rw [fifth_insertion]
  norm_num [insertStep, derivative_add, derivative_mul, derivative_pow]
  ring

/-- The fifth-row certificate written in terms of insertion on the original fourth row. -/
theorem fifth_certificate (i : ℕ) :
    4*(insertStep 4 (eulerian Seeds.four)).coeff i ≤ (mobiusRow ⟨5, by decide⟩).coeff i := by
  rw [← one_mul ((mobiusRow _).coeff i)]
  apply bound_of_table (xs := [20,50,5,50,20])
  rw [mobius_five, fifth_insertion]
  norm_num [table, C_eq_intCast]
  ring

/-- The sixth-row certificate used to start the infinite tail. -/
theorem sixth_certificate (i : ℕ) :
    6*(insertStep 5 (insertStep 4 (eulerian Seeds.four))).coeff i ≤
      (mobiusRow ⟨6, by decide⟩).coeff i := by
  rw [← one_mul ((mobiusRow _).coeff i)]
  apply bound_of_table (xs := [114,702,912,912,702,114])
  rw [mobius_six, sixth_insertion]
  norm_num [table, C_eq_intCast]
  ring

/-- Coefficient comparisons propagate from one genuine Eulerian row to the next via
its insertion identity. The Möbius-side comparison in this step is unconditional. -/
theorem next_bound (m : ℕ) (hm : 3 ≤ m)
    (hstep : eulerian ⟨m+1, by omega⟩ = insertStep m (eulerian ⟨m, by omega⟩))
    (h : ∀ i, (m : ℤ)*(eulerian ⟨m, by omega⟩).coeff i ≤ (mobiusRow ⟨m, by omega⟩).coeff i)
    (i : ℕ) : ((m : ℤ)+1)*(eulerian ⟨m+1, by omega⟩).coeff i ≤
      (mobiusRow ⟨m+1, by omega⟩).coeff i := by
  let s : Size := ⟨m, by omega⟩
  have ht := insertStep_preserves_scaled h
    (fun j hj ↦ Seeds.coeff_eulerian_eq_zero s hj)
    (fun j hj ↦ (mobiusRow_positiveLinearProduct s).coeff_support.2 j (by dsimp [s]; omega)) i
  have hd := mobiusRow_dominates_insert m hm i
  simp only [coeff_sub, coeff_C_mul, sub_nonneg] at hd
  rw [hstep]
  apply le_of_mul_le_mul_left (a := (m : ℤ))
  · calc
      _ = ((m : ℤ)+1)*((m : ℤ)*(insertStep m (eulerian s)).coeff i) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left ht (by positivity)).trans hd
  · omega

theorem bound_five (i : ℕ) :
    4*(eulerian ⟨5, by decide⟩).coeff i ≤ (mobiusRow ⟨5, by decide⟩).coeff i := by
  have he : eulerian ⟨5, by decide⟩ = insertStep 4 (eulerian Seeds.four) :=
    (EulerianInsertion.eulerian_succ Seeds.four).symm
  rw [he]
  exact fifth_certificate i

/-- Starting from a single sixth-row certificate, this covers every larger component
and every index, including the vanishing coefficients above the degree. -/
theorem bound_large (m : ℕ) (hm : 6 ≤ m) (i : ℕ) :
    (m : ℤ)*(eulerian ⟨m, by omega⟩).coeff i ≤ (mobiusRow ⟨m, by omega⟩).coeff i := by
  induction m, hm using Nat.le_induction generalizing i with
  | base =>
    have h₅ : eulerian ⟨5, by decide⟩ = insertStep 4 (eulerian Seeds.four) :=
      (EulerianInsertion.eulerian_succ Seeds.four).symm
    have h₆ : eulerian ⟨6, by decide⟩ = insertStep 5 (eulerian ⟨5, by decide⟩) :=
      (EulerianInsertion.eulerian_succ ⟨5, by decide⟩).symm
    rw [h₆, h₅]
    exact sixth_certificate i
  | succ m hm ih =>
    exact_mod_cast next_bound m (by omega)
      (EulerianInsertion.eulerian_succ ⟨m, by omega⟩).symm ih i

#print axioms bound_five
#print axioms bound_large
#print axioms sixth_certificate
#print axioms next_bound
end ClusterGraphAudit.RowBounds
