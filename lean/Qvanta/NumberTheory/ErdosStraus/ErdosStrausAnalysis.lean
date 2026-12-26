import Mathlib
import Qvanta.NumberTheory.ErdosStraus.ErdosStraus

/-!
# Computational Analysis of the Erdős–Straus Conjecture

This file provides computational evidence and additional analysis regarding
the possibility of disproving the Erdős–Straus conjecture.
-/

/-! ### Computational search for witnesses -/

/-- Bounded search for an Erdős–Straus decomposition of 4/n.
    Searches over x from 1 to bound, y from x to bound, z from y to bound. -/
def findErdosStrausWitness (n : ℕ) (bound : ℕ := 200) : Option (ℕ × ℕ × ℕ) :=
  Id.run do
    for x in List.range bound do
      let x := x + 1
      for y in List.range bound do
        let y := y + x
        for z in List.range bound do
          let z := z + y
          if 4 * x * y * z == n * (y * z + x * z + x * y) then
            return some (x, y, z)
    return none

-- Verify for small primes
#eval findErdosStrausWitness 2
#eval findErdosStrausWitness 3
#eval findErdosStrausWitness 5
#eval findErdosStrausWitness 7
#eval findErdosStrausWitness 11
#eval findErdosStrausWitness 13

/-! ### Formal verification of specific instances -/

theorem erdosStraus_2 : ErdosStraus 2 := ⟨1, 2, 2, by omega, by omega, by omega, by norm_num⟩
theorem erdosStraus_3 : ErdosStraus 3 := ⟨1, 4, 12, by omega, by omega, by omega, by norm_num⟩
theorem erdosStraus_5 : ErdosStraus 5 := ⟨2, 4, 20, by omega, by omega, by omega, by norm_num⟩
theorem erdosStraus_7 : ErdosStraus 7 := ⟨2, 15, 210, by omega, by omega, by omega, by norm_num⟩
theorem erdosStraus_11 : ErdosStraus 11 := ⟨3, 42, 154, by omega, by omega, by omega, by norm_num⟩
theorem erdosStraus_13 : ErdosStraus 13 := ⟨4, 20, 130, by omega, by omega, by omega, by norm_num⟩

/-! ### Summary of the structural facts used in the paper

1. **Reduction to primes** (formalized in `ErdosStraus.lean`):
   any counterexample yields a prime counterexample
   (`ErdosStraus.counterexample_has_prime_counterexample`).

2. **Elementary residue classes** (three-term identities, repeats allowed):
   - `n = 4k`: `4/n = 1/k = 1/(2k) + 1/(3k) + 1/(6k)`.
   - `n = 2m`: `4/n = 2/m = 1/m + 1/(2m) + 1/(2m)`.
   - `n + 1 = 4t` (`n ≡ 3 mod 4`): `4/n = 1/t + 1/(2nt) + 1/(2nt)`.
   - `n ≡ 1 (mod 4)` is the hard case: the families of
     `ErdosStrausParametric.lean` cover further residue classes, and Mordell's six
     classes modulo `840` remain uncovered.

3. **Computation**: Mihnea and Dumitru (2025) report a check of every `n ≤ 10^18`,
   so a counterexample would be a prime above that bound. This is cited, not
   formalized.

4. **If the conjecture is false, a prime counterexample exists**
   (`ErdosStraus.disproof_requires_prime_counterexample`).

The conjecture itself is neither proved nor disproved here.
-/
