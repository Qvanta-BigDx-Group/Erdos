import Mathlib

/-- `4/n = 1/x + 1/y + 1/z` has a solution in positive integers. -/
def ErdosStraus (n : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
    4 * x * y * z = n * (y * z + x * z + x * y)

/-- The Erdős–Straus conjecture. -/
def ErdosStrausConjecture : Prop := ∀ n : ℕ, 2 ≤ n → ErdosStraus n

/-- If the conjecture is false, a prime counterexample exists. -/
theorem ErdosStraus.disproof_requires_prime_counterexample :
    ¬ ErdosStrausConjecture →
    ∃ p : ℕ, p.Prime ∧ ¬ ErdosStraus p := by
  sorry
