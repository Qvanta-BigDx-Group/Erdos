import Mathlib

open Finset

/-- The image of `f` restricted to subsets of `Y`. -/
def subsetImage {n : ℕ} (f : Finset (Fin n) → Fin n) (Y : Finset (Fin n)) : Finset (Fin n) :=
  Y.powerset.image f

/-- `f` covers `Fin n` on every set of size at least `m`. -/
def coversAtThreshold {n : ℕ} (f : Finset (Fin n) → Fin n) (m : ℕ) : Prop :=
  ∀ Y : Finset (Fin n), m ≤ Y.card → subsetImage f Y = univ

/-- Some `f` covers at threshold `m`, that is, `H(n) ≤ m`. -/
def achievable (n m : ℕ) : Prop :=
  ∃ f : Finset (Fin n) → Fin n, coversAtThreshold f m

/-- `H(2^k) ≥ k + 1` for `k ≥ 4`. -/
theorem not_achievable_pow2_k {k : ℕ} (hk : 4 ≤ k) :
    ¬ achievable (2 ^ k) k := by
  sorry
