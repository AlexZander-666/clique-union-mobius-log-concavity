import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic

noncomputable section
open scoped Classical BigOperators
open Polynomial IncidenceAlgebra
namespace ClusterGraphAudit.Mobius

/-- The sum over all maximal elements of the finite weighted poset. A top
element is not required. The Möbius value is the incidence-algebra function
satisfying the paper's interval recurrence. -/
def maximalPolynomial (P : Type*) [PartialOrder P] [Fintype P] [OrderBot P]
    [LocallyFiniteOrder P] [DecidableEq P] (w : P → ℕ) : Polynomial ℤ :=
  ∑ a : P, if IsMax a then C (mu ℤ (⊥ : P) a) * X^(w a) else 0

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

private theorem isMax_pair (a : P) (b : Q) : IsMax (a,b) ↔ IsMax a ∧ IsMax b := by
  constructor
  · intro h
    exact ⟨fun x h' => (h (show (a,b) ≤ (x,b) from ⟨h', le_rfl⟩)).1,
      fun y h' => (h (show (a,b) ≤ (a,y) from ⟨le_rfl, h'⟩)).2⟩
  · rintro ⟨ha,hb⟩ x hx
    exact ⟨ha hx.1, hb hx.2⟩

/-- Weights add on a product, so the polynomial formed from the *original*
maximal-interval Möbius sum multiplies. -/
theorem maximalPolynomial_prod [Fintype P] [Fintype Q] [OrderBot P] [OrderBot Q]
    [LocallyFiniteOrder P] [LocallyFiniteOrder Q] [DecidableEq P] [DecidableEq Q]
    [DecidableLE P] [DecidableLE Q] (w : P → ℕ) (v : Q → ℕ) :
    maximalPolynomial (P × Q) (fun t => w t.1 + v t.2) =
      maximalPolynomial P w * maximalPolynomial Q v := by
  unfold maximalPolynomial
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  by_cases ha : IsMax a <;> by_cases hb : IsMax b <;>
    simp [isMax_pair, ha, hb, ← mu_prod_mu, pow_add, mul_mul_mul_comm]

#print axioms maximalPolynomial_prod

end ClusterGraphAudit.Mobius
