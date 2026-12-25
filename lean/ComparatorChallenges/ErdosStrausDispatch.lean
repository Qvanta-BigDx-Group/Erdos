import Mathlib

/-- `4/n = 1/x + 1/y + 1/z` has a solution in positive integers. -/
def ErdosStraus (n : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
    4 * x * y * z = n * (y * z + x * z + x * y)

/-- Mordell's six exceptional residues modulo `840`. -/
def ErdosStraus.mordellResidues : Finset ℤ := {1, 121, 169, 289, 361, 529}

/-- Search reduction, second half: `ES(p)` for every prime `p ≤ B` gives `ES(n)` for every
`2 ≤ n ≤ B`. -/
theorem ErdosStraus.of_primes_le {B : ℕ} (h : ∀ p : ℕ, p.Prime → p ≤ B → ErdosStraus p) :
    ∀ n : ℕ, 2 ≤ n → n ≤ B → ErdosStraus n := by
  sorry

/-- Every `n ≥ 2` with `n ≡ 2 (mod 5)` or `n ≡ 3, 5, 6 (mod 7)` satisfies `ES(n)`. -/
theorem ErdosStraus.crt_ext (n : ℕ) (hn : 2 ≤ n)
    (hres : n % 5 = 2 ∨ n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6) : ErdosStraus n := by
  sorry

/-- No-go, Variant A (`16LM = 2Mn + 2n + 4`, `n = 840t + r`). -/
theorem ErdosStraus.LM_nogo_A {r a b c d : ℤ} (hr : r ∈ ErdosStraus.mordellResidues)
    (hpos : ∃ T : ℤ, ∀ t ≥ T, 0 < a * t + b ∧ 0 < c * t + d)
    (hid : ∀ t : ℤ, 16 * (a * t + b) * (c * t + d) =
      2 * (c * t + d) * (840 * t + r) + 2 * (840 * t + r) + 4) : False := by
  sorry

/-- No-go, Variant B (`16LM = 2Mn + 4n + 2`, `n = 840t + r`). -/
theorem ErdosStraus.LM_nogo_B {r a b c d : ℤ} (hr : r ∈ ErdosStraus.mordellResidues)
    (hpos : ∃ T : ℤ, ∀ t ≥ T, 0 < a * t + b ∧ 0 < c * t + d)
    (hid : ∀ t : ℤ, 16 * (a * t + b) * (c * t + d) =
      2 * (c * t + d) * (840 * t + r) + 4 * (840 * t + r) + 2) : False := by
  sorry

/-- Remark after the no-go theorem, shape `(L, 2LM, 2LMn)` (`8LM = 2Mn + n + 1`). -/
theorem ErdosStraus.LM_nogo_C {r a b c d : ℤ} (hr : r ∈ ErdosStraus.mordellResidues)
    (hpos : ∃ T : ℤ, ∀ t ≥ T, 0 < a * t + b ∧ 0 < c * t + d)
    (hid : ∀ t : ℤ, 8 * (a * t + b) * (c * t + d) =
      2 * (c * t + d) * (840 * t + r) + (840 * t + r) + 1) : False := by
  sorry

/-- Remark after the no-go theorem, shape `(2L, 4LM, 4LMn)` (`16LM = 2Mn + n + 1`). -/
theorem ErdosStraus.LM_nogo_D {r a b c d : ℤ} (hr : r ∈ ErdosStraus.mordellResidues)
    (hpos : ∃ T : ℤ, ∀ t ≥ T, 0 < a * t + b ∧ 0 < c * t + d)
    (hid : ∀ t : ℤ, 16 * (a * t + b) * (c * t + d) =
      2 * (c * t + d) * (840 * t + r) + (840 * t + r) + 1) : False := by
  sorry
