/-
# Small finite values of H(n) for n ≤ 8 (Propositions 3.3, 3.4 and 3.7 of the paper)

Certificates:
  * Lower bound `belowThreshold n m`: counting bound (`no_cover_below_log`) when
    `2^m < n`; otherwise an UNSAT certificate (DRAT/LRAT in `preprints/The-Erdos-Hajnal-threshold-H-n-December-21-2026/verification/proofs/`)
  * Upper bound `atMostThreshold n m`: explicit witness `f`

Status: `H1`–`H6` are proved. `H4`–`H6` use the witnesses from
`verification/witnesses/`, checked by `decide` (`decide +kernel` for `H6`, whose table is
too deep for the elaborator); `H4`'s lower bound is a pigeonhole argument instead of the
UNSAT certificate. `H7_upper` ($H(7) \le 4$) is proved the same way, by
`decide +kernel`. `H7_lower` and `H8` remain `sorry` placeholders: the lower bounds
$H(7) > 3$ and $H(8) > 3$ are certified outside Lean by DRAT proofs (see
`preprints/The-Erdos-Hajnal-threshold-H-n-December-21-2026/verification/proofs/MANIFEST.md`),
and the upper bound $H(8) \le 4$ by the witness `verification/witnesses/H_n8_m4.json`.
Only the corollary `H7_H8_sharp` depends on them.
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

/-! ### `H(4) = 3` -/

/-- The witness for `H(4) ≤ 3`, from
`preprints/The-Erdos-Hajnal-threshold-H-n-December-21-2026/verification/witnesses/H_n4_m3.json`.
Sets not listed map to `0`. -/
def f4 (A : Finset (Fin 4)) : Fin 4 :=
  if A = {0} then 2 else if A = {1} then 1 else if A = {2} then 2 else if A = {3} then 3
  else if A = {0, 1} then 3 else if A = {0, 2} then 1 else 0

theorem H4_upper : atMostThreshold 4 3 :=
  ⟨f4, by unfold coversAtThreshold subsetImage f4; decide⟩

/-- `H(4) > 2`: on a pair `{a, b}` the four subsets must take all four values, so `f` is
injective there; then `f ∅` and the four `f {i}` are five distinct values in `Fin 4`. -/
theorem H4_lower : belowThreshold 4 2 := by
  rintro ⟨f, hf⟩
  have key : ∀ a b : Fin 4, a ≠ b →
      Set.InjOn f (({a, b} : Finset (Fin 4)).powerset : Set (Finset (Fin 4))) := by
    intro a b hab
    have hY : subsetImage f {a, b} = Finset.univ := hf _ (by simp [Finset.card_pair hab])
    apply Finset.card_image_iff.mp
    change (subsetImage f {a, b}).card = _
    rw [hY, Finset.card_powerset, Finset.card_pair hab]
    rfl
  let g : Option (Fin 4) → Fin 4 := fun o => o.elim (f ∅) (fun i => f {i})
  have other : ∀ j : Fin 4, ∃ b, j ≠ b := fun j => ⟨j + 1, by fin_cases j <;> decide⟩
  have hg : Function.Injective g := by
    rintro (_ | i) (_ | j) h
    · rfl
    · obtain ⟨b, hb⟩ := other j
      exact absurd (key j b hb (by simp) (by simp) h) (Finset.singleton_nonempty j).ne_empty.symm
    · obtain ⟨b, hb⟩ := other i
      exact absurd (key i b hb (by simp) (by simp) h) (Finset.singleton_nonempty i).ne_empty
    · by_cases hij : i = j
      · rw [hij]
      · exact absurd (Finset.singleton_inj.mp (key i j hij (by simp) (by simp) h)) hij
  simpa using Fintype.card_le_of_injective g hg

theorem H4 : isThreshold 4 3 := ⟨H4_upper, Or.inr H4_lower⟩

/-! ### `H(5) = 3` -/

/-- The witness for `H(5) ≤ 3`, from
`preprints/The-Erdos-Hajnal-threshold-H-n-December-21-2026/verification/witnesses/H_n5_m3.json`.
Sets not listed map to `0`. -/
def f5 (A : Finset (Fin 5)) : Fin 5 :=
  if A = {0} then 3 else if A = {1} then 1 else if A = {2} then 3 else if A = {3} then 4 else
  if A = {4} then 2 else if A = {0, 1} then 3 else if A = {0, 2} then 4 else
  if A = {0, 3} then 2 else if A = {0, 4} then 1 else if A = {1, 2} then 2 else
  if A = {1, 3} then 3 else if A = {1, 4} then 4 else if A = {2, 3} then 1 else 0

theorem H5_upper : atMostThreshold 5 3 :=
  ⟨f5, by unfold coversAtThreshold subsetImage f5; decide⟩

theorem H5 : isThreshold 5 3 := ⟨H5_upper, Or.inr H5_lower⟩

/-! ### `H(6) = 3` -/

/-- The witness for `H(6) ≤ 3`, from
`preprints/The-Erdos-Hajnal-threshold-H-n-December-21-2026/verification/witnesses/H_n6_m3.json`.
Sets not listed map to `0`. -/
def f6 (A : Finset (Fin 6)) : Fin 6 :=
  if A = {0} then 4 else if A = {1} then 1 else if A = {2} then 5 else if A = {3} then 4 else
  if A = {4} then 3 else if A = {5} then 3 else if A = {0, 1} then 5 else
  if A = {0, 2} then 3 else if A = {0, 3} then 2 else if A = {0, 4} then 5 else
  if A = {0, 5} then 1 else if A = {1, 2} then 3 else if A = {1, 3} then 4 else
  if A = {1, 4} then 5 else if A = {1, 5} then 2 else if A = {2, 3} then 1 else
  if A = {2, 4} then 2 else if A = {2, 5} then 2 else if A = {3, 4} then 2 else
  if A = {3, 5} then 1 else if A = {4, 5} then 1 else if A = {0, 1, 2} then 2 else
  if A = {0, 1, 3} then 3 else if A = {0, 1, 4} then 2 else if A = {0, 2, 4} then 1 else
  if A = {0, 3, 4} then 1 else if A = {0, 3, 5} then 5 else if A = {0, 4, 5} then 2 else
  if A = {1, 2, 3} then 2 else if A = {1, 2, 4} then 4 else if A = {1, 2, 5} then 4 else
  if A = {1, 3, 5} then 5 else if A = {1, 4, 5} then 4 else if A = {2, 4, 5} then 4 else
  if A = {3, 4, 5} then 5 else 0

theorem H6_upper : atMostThreshold 6 3 :=
  ⟨f6, by unfold coversAtThreshold subsetImage f6; decide +kernel⟩

theorem H6 : isThreshold 6 3 := ⟨H6_upper, Or.inr H6_lower⟩

/-! ### SAT-assisted placeholders (witness + UNSAT; reproducible via `preprints/The-Erdos-Hajnal-threshold-H-n-December-21-2026/verification/`) -/



/-- The witness for `H(7) ≤ 4`, from
`preprints/The-Erdos-Hajnal-threshold-H-n-December-21-2026/verification/witnesses/H_n7_m4.json`.
Sets not listed map to `0`. -/
def f7 (A : Finset (Fin 7)) : Fin 7 :=
  if A = {0} then 5 else if A = {1} then 1 else if A = {2} then 5 else if A = {3} then 3 else
  if A = {4} then 4 else if A = {5} then 5 else if A = {6} then 6 else
  if A = {0, 1} then 2 else if A = {0, 2} then 2 else if A = {0, 3} then 2 else
  if A = {0, 4} then 2 else if A = {1, 2} then 2 else if A = {1, 3} then 1 else
  if A = {1, 4} then 3 else if A = {2, 3} then 4 else if A = {2, 4} then 1 else
  if A = {2, 5} then 6 else if A = {2, 6} then 3 else if A = {3, 4} then 2 else
  if A = {3, 5} then 1 else if A = {0, 1, 5} then 6 else if A = {0, 2, 3} then 6 else
  if A = {0, 2, 5} then 4 else if A = {0, 5, 6} then 3 else if A = {1, 3, 4} then 6 else
  if A = {1, 3, 6} then 4 else if A = {0, 1, 2, 4} then 6 else if A = {0, 1, 2, 5} then 3 else
  if A = {0, 1, 2, 6} then 4 else if A = {0, 1, 3, 5} then 4 else
  if A = {0, 1, 5, 6} then 4 else if A = {0, 2, 3, 6} then 1 else
  if A = {0, 2, 4, 5} then 3 else if A = {0, 2, 5, 6} then 1 else
  if A = {0, 3, 4, 5} then 6 else if A = {0, 3, 4, 6} then 1 else
  if A = {0, 3, 5, 6} then 4 else if A = {0, 4, 5, 6} then 1 else
  if A = {1, 2, 5, 6} then 4 else if A = {1, 3, 4, 6} then 5 else
  if A = {1, 3, 5, 6} then 2 else if A = {1, 4, 5, 6} then 2 else
  if A = {2, 3, 5, 6} then 2 else if A = {2, 4, 5, 6} then 2 else 0

theorem H7_upper : atMostThreshold 7 4 :=
  ⟨f7, by unfold coversAtThreshold subsetImage f7; decide +kernel⟩

/-- `H(7) > 3`. Certified outside Lean: UNSAT of the symmetry-reduced instance
`H_n7_m3_sym.cnf` (DRAT proof checked by `drat-trim`, see `verification/proofs/MANIFEST.md`)
together with the paper's symmetry lemma. -/
theorem H7_lower : belowThreshold 7 3 := by sorry

theorem H7 : isThreshold 7 4 := ⟨H7_upper, Or.inr H7_lower⟩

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
