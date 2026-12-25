import Mathlib

set_option maxHeartbeats 800000

open Nat

/-- A natural number `n` satisfies the Erdős–Straus property if there exist positive
    integers `x`, `y`, `z` such that `4/n = 1/x + 1/y + 1/z`.
    Equivalently: `4 * x * y * z = n * (y * z + x * z + x * y)`. -/
def ErdosStraus (n : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
    4 * x * y * z = n * (y * z + x * z + x * y)

/-
If `n` satisfies the Erdős–Straus property, then `m * n` does too.
-/
theorem ErdosStraus.mul_left {m n : ℕ} (hn : ErdosStraus n) (hm : 0 < m) :
    ErdosStraus (m * n) := by
  obtain ⟨ x, y, z, hx, hy, hz, heq ⟩ := hn;
  exact ⟨ m*x, m*y, m*z, by positivity, by positivity, by positivity, by nlinarith [ pow_pos hm 3 ] ⟩

/-
Any prime factor of a counterexample (with n > 0) is also a counterexample.
-/
theorem ErdosStraus.counterexample_has_prime_counterexample
    {n : ℕ} (hn : ¬ ErdosStraus n) (hn_pos : 0 < n)
    {p : ℕ} (_hp : p.Prime) (hdvd : p ∣ n) :
    ¬ ErdosStraus p := by
  intro hp
  apply hn
  obtain ⟨ k, hk ⟩ := hdvd;
  convert ErdosStraus.mul_left hp ( Nat.pos_of_ne_zero ( by aesop_cat : k ≠ 0 ) ) using 1 ; linarith

/-
`ErdosStraus 1` is false.
-/
theorem not_erdosStraus_1 : ¬ ErdosStraus 1 := by
  -- Assume for contradiction that `ErdosStraus 1` is true.
  by_contra h
  -- Then by definition, `∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 4 * x * y * z = 1 * (y * z + x * z + x * y)`.
  rcases h with ⟨x, y, z, hx_pos, hy_pos, hz_pos, h_eq⟩;
  nlinarith [ mul_pos hx_pos hy_pos, mul_pos hx_pos hz_pos, mul_pos hy_pos hz_pos ]

/-- The Erdős–Straus conjecture. -/
def ErdosStrausConjecture : Prop := ∀ n : ℕ, 2 ≤ n → ErdosStraus n

/-
If the conjecture is false, a prime counterexample exists.
-/
theorem ErdosStraus.disproof_requires_prime_counterexample :
    ¬ ErdosStrausConjecture →
    ∃ p : ℕ, p.Prime ∧ ¬ ErdosStraus p := by
  intro h_not_conj
  obtain ⟨n, hn_ge_2, hn_not_erdos⟩ : ∃ n : ℕ, 2 ≤ n ∧ ¬ ErdosStraus n := by
    contrapose! h_not_conj; tauto;
  exact ⟨ Nat.minFac n, Nat.minFac_prime ( by linarith ), ErdosStraus.counterexample_has_prime_counterexample hn_not_erdos ( by linarith ) ( Nat.minFac_prime ( by linarith ) ) ( Nat.minFac_dvd n ) ⟩