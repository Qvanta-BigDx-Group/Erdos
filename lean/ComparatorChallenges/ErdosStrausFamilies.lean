import Mathlib

/-- `4/n = 1/x + 1/y + 1/z` has a solution in positive integers. -/
def ErdosStraus (n : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
    4 * x * y * z = n * (y * z + x * z + x * y)

namespace ErdosStraus

/-- Six infinite parametric families of solutions. -/
theorem erdosStraus_72t17 (t : ℕ) : ErdosStraus (72 * t + 17) := by
  sorry

theorem erdosStraus_120t41 (t : ℕ) : ErdosStraus (120 * t + 41) := by
  sorry

theorem erdosStraus_24t17 (t : ℕ) : ErdosStraus (24 * t + 17) := by
  sorry

theorem erdosStraus_168t97 (t : ℕ) : ErdosStraus (168 * t + 97) := by
  sorry

theorem erdosStraus_168t145 (t : ℕ) : ErdosStraus (168 * t + 145) := by
  sorry

theorem erdosStraus_56t17 (t : ℕ) : ErdosStraus (56 * t + 17) := by
  sorry

end ErdosStraus
