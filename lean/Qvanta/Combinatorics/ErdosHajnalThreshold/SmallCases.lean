/-
# Small finite values of H(n) for n ≤ 8 (Propositions 3.3, 3.4 and 3.7 of the paper)

Certificates:
  * Lower bound `belowThreshold n m`: counting bound (`no_cover_below_log`) when
    `2^m < n`; otherwise an UNSAT certificate (DRAT/LRAT in `preprints/The-Erdos-Hajnal-threshold-H-n-December-21-2026/verification/proofs/`)
  * Upper bound `atMostThreshold n m`: explicit witness `f`

Status: `H1`, `H2`, `H3` and the counting halves `H5_lower`, `H6_lower` are
proved. `H4`–`H8` remain `sorry` placeholders: their upper bounds need the
explicit witnesses of `preprints/The-Erdos-Hajnal-threshold-H-n-December-21-2026/verification/witnesses/` and the lower bounds of `H4`,
`H7`, `H8` need imported UNSAT certificates. No other file depends on them.
-/
import Qvanta.Combinatorics.ErdosHajnalThreshold.Threshold

open Erdos624

/-! ### Values with pen-and-paper certificates -/

/-- `f(A) = |A| mod n` covers `Fin n` at threshold `n - 1`: for every `i < n`,
a set `Y` with `|Y| ≥ n - 1` has a subset of size `i`. -/
theorem card_mod_good (n : ℕ) (hn : 0 < n) : Good n (n - 1) := by
  refine ⟨fun A => ⟨A.card % n, Nat.mod_lt _ hn⟩, ?_⟩
  intro Y hY
  ext i
  simp only [subsetImage, Finset.mem_image, Finset.mem_powerset, Finset.mem_univ, iff_true]
  obtain ⟨A, hAY, hAc⟩ := Finset.exists_subset_card_eq (show (i : ℕ) ≤ Y.card by omega)
  exact ⟨A, hAY, Fin.ext (by simp [hAc, Nat.mod_eq_of_lt i.isLt])⟩

theorem H1 : isThreshold 1 0 := ⟨card_mod_good 1 (by norm_num), Or.inl rfl⟩

theorem H2 : isThreshold 2 1 :=
  ⟨card_mod_good 2 (by norm_num),
    Or.inr fun ⟨f, hf⟩ => no_cover_below_log f 0 (by norm_num) hf⟩

theorem H3 : isThreshold 3 2 :=
  ⟨card_mod_good 3 (by norm_num),
    Or.inr fun ⟨f, hf⟩ => no_cover_below_log f 1 (by norm_num) hf⟩

/-- Counting half of `H(5) = 3`: `2^2 < 5`. -/
theorem H5_lower : belowThreshold 5 2 := fun ⟨f, hf⟩ => no_cover_below_log f 2 (by norm_num) hf

/-- Counting half of `H(6) = 3`: `2^2 < 6`. -/
theorem H6_lower : belowThreshold 6 2 := fun ⟨f, hf⟩ => no_cover_below_log f 2 (by norm_num) hf

/-! ### SAT-assisted placeholders (witness + UNSAT; reproducible via `preprints/The-Erdos-Hajnal-threshold-H-n-December-21-2026/verification/`) -/

theorem H4 : isThreshold 4 3 := by sorry

theorem H5 : isThreshold 5 3 := by sorry

theorem H6 : isThreshold 6 3 := by sorry

theorem H7 : isThreshold 7 4 := by sorry

theorem H8 : isThreshold 8 4 := by sorry

/-! ### Corollaries of the placeholders: strict improvements over ⌈log₂ n⌉ -/

theorem H4_sharp : ceilLog2 4 < 3 ∧ isThreshold 4 3 := by
  refine ⟨?_, H4⟩
  have h4 : ceilLog2 4 = 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 from by norm_num, ceilLog2_pow]
  omega

theorem H7_H8_sharp : isThreshold 7 4 ∧ isThreshold 8 4 := by
  exact ⟨H7, H8⟩

/-! ### Alon covers n = 16 lower bound only -/

theorem H16_lower : belowThreshold 16 4 := by
  -- Proposition 2.6 (`prop:alon-k-plus-one`) with k = 4, n = 2^4
  simpa [belowThreshold, Good] using not_achievable_pow2_k (k := 4) (by decide)

theorem H16_atLeast5 : belowThreshold 16 4 := H16_lower
