/-
# Proposition 2.1 (`prop:trivial`): Trivial Counting Bound

For every n ≥ 1, H(n) ≥ ⌈log₂ n⌉.

Equivalently: for any f : 𝒫(X) → X and Y ⊆ X, |Imf(Y)| ≤ 2^|Y|.
If Imf(Y) = X then n ≤ 2^|Y|, so |Y| ≥ ⌈log₂ n⌉.

# Proposition 2.3 (`prop:upper-trivial`): Easy Upper Bound

For every n ≥ 1, H(n) ≤ n. There exists f such that Imf(X) = X.
-/
import Mathlib
import Qvanta.Combinatorics.ErdosHajnalThreshold.Defs

open Finset

/-
**Proposition 2.1 (`prop:trivial`)** (Counting bound, core inequality).
The image of f on subsets of Y has at most 2^|Y| elements,
since Y has exactly 2^|Y| subsets.
-/
theorem subsetImage_card_le {n : ℕ} (f : Finset (Fin n) → Fin n)
    (Y : Finset (Fin n)) :
    (subsetImage f Y).card ≤ 2 ^ Y.card := by
  exact Finset.card_image_le.trans ( by rw [ Finset.card_powerset ] )

/-
**Proposition 2.1 (`prop:trivial`)** (Counting bound).
If Imf(Y) = X (the full set Fin n), then n ≤ 2^|Y|.
-/
theorem counting_bound {n : ℕ} (f : Finset (Fin n) → Fin n)
    (Y : Finset (Fin n)) (hcover : subsetImage f Y = univ) :
    n ≤ 2 ^ Y.card := by
  convert subsetImage_card_le f Y;
  rw [ hcover, Finset.card_fin ]

/-
**Proposition 2.1 (`prop:trivial`)** (Counting bound, threshold form).
No f can cover at threshold m when 2^m < n.
-/
theorem no_cover_below_log {n : ℕ} (f : Finset (Fin n) → Fin n)
    (m : ℕ) (hm : 2 ^ m < n) :
    ¬ coversAtThreshold f m := by
  by_cases hm' : m ≤ n;
  · obtain ⟨Y, hY⟩ : ∃ Y : Finset (Fin n), Y.card = m := by
      have := Finset.exists_subset_card_eq ( show m ≤ Finset.card ( Finset.univ : Finset ( Fin n ) ) from by simpa ) ; tauto;
    exact fun h => hm.not_ge <| by have := h Y hY.ge; have := counting_bound f Y this; aesop;
  · exact absurd hm ( by linarith [ Nat.pow_le_pow_right two_pos ( show m ≥ n by linarith ), show 2 ^ n ≥ n + 1 from Nat.recOn n ( by norm_num ) fun n ihn => by rw [ pow_succ' ] ; linarith [ ihn ] ] )

/-
**Proposition 2.3 (`prop:upper-trivial`)** (Easy upper bound).
For n ≥ 1, there exists f such that f covers at threshold n, i.e., achievable n n.
(For n = 0, Fin 0 is empty so no function exists.)
-/
theorem achievable_n_n {n : ℕ} (hn : 0 < n) : achievable n n := by
  use fun x => if h : ∃ i, {i} = x then h.choose else ⟨0, hn⟩;
  intro Y hY;
  ext i; simp [subsetImage];
  use {i}; simp [hY];
  exact Finset.eq_of_subset_of_card_le ( Finset.subset_univ Y ) ( by simpa ) ▸ Finset.mem_univ i