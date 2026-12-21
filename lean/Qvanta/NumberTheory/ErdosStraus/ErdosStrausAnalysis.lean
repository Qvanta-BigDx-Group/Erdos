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

/-! ### Key structural properties that make disproof extremely unlikely

1. **Reduction to primes** (formalized in `ErdosStraus.lean`):
   Any counterexample can be reduced to a prime counterexample
   (`ErdosStraus.counterexample_has_prime_counterexample`).

2. **Modular coverage**: For each residue class of primes modulo small numbers,
   explicit parametric families of solutions exist. For instance:
   - If n ≡ 0 (mod 4): 4/n = 4/(4k) = 1/k, trivially representable.
   - If n ≡ 2 (mod 4): 4/n = 2/(n/2), and 2/m = 1/m + 1/m.
   - If n ≡ 3 (mod 4): 4/n = 1/n + 3/n, and n+1 is divisible by 4,
     giving 4/n = 1/((n+1)/4) + 1/(n(n+1)/4).
   - If n ≡ 1 (mod 4): Hardest case; further subdivision by residues
     mod 3, 5, 7, etc. covers progressively more primes.

3. **Density argument**: The fraction of primes not covered by known parametric
   families decreases rapidly with the modular coverage depth.

4. **Computational verification**: Verified for all n ≤ 10^18
   (Mihnea & Dumitru, 2025). Any counterexample prime must exceed this bound.

5. **If the conjecture is false, a prime counterexample must exist**
   (formalized as `ErdosStraus.disproof_requires_prime_counterexample`).

**Conclusion**: A disproof appears extremely unlikely but remains a logical
possibility since no formal proof of the full conjecture exists.
-/
