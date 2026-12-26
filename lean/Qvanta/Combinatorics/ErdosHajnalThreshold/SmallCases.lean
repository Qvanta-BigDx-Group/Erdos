/-
# Small finite values of H(n) for n ≤ 8 (Propositions 3.3, 3.4 and 3.7 of the paper)

Certificates:
  * Lower bound `belowThreshold n m`: counting bound (`no_cover_below_log`) when
    `2^m < n`; otherwise an UNSAT certificate (DRAT/LRAT in `preprints/The-Erdos-Hajnal-threshold-H-n-December-21-2026/verification/proofs/`)
  * Upper bound `atMostThreshold n m`: explicit witness `f`

Status: `H1`–`H6` are proved, and so are the upper bounds `H7_upper` ($H(7) \le 4$)
and `H8_upper` ($H(8) \le 4$). The upper bounds use the witnesses from
`verification/witnesses/`, written as decision trees and checked by `decide +kernel` on the
sets of exactly `m` elements (`covers_of_card_eq`). `H4`'s lower bound is a pigeonhole
argument instead of the UNSAT certificate. Only the lower bounds `H7_lower` ($H(7) > 3$) and
`H8_lower` ($H(8) > 3$) remain `sorry` placeholders; they are certified outside Lean by
DRAT proofs (see
`preprints/The-Erdos-Hajnal-threshold-H-n-December-21-2026/verification/proofs/MANIFEST.md`).
Only `H7`, `H8` and the corollary `H7_H8_sharp` depend on them.
-/
import Qvanta.Combinatorics.ErdosHajnalThreshold.Threshold

open Erdos624

/-- Covering only needs checking on the sets of exactly `m` elements
(`failsAtThreshold_iff_exists_bad_boundary`). Checking just those `C(n, m)` sets,
with the witness written as a decision tree, keeps the `decide +kernel` checks below
to seconds. -/
theorem covers_of_card_eq {n m : ℕ} (f : Finset (Fin n) → Fin n)
    (h : ∀ Y ∈ (Finset.univ : Finset (Fin n)).powersetCard m, subsetImage f Y = Finset.univ) :
    coversAtThreshold f m := by
  by_contra hc
  obtain ⟨Y, hY, hne⟩ := (failsAtThreshold_iff_exists_bad_boundary f).mp hc
  exact hne (h Y (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hY⟩))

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
`preprints/The-Erdos-Hajnal-threshold-H-n-December-21-2026/verification/witnesses/H_n4_m3.json`,
written as a decision tree on membership of `0, 1, …, 3`. -/
def f4 (A : Finset (Fin 4)) : Fin 4 :=
  if (0 : Fin 4) ∈ A then
    if (1 : Fin 4) ∈ A then
      if (2 : Fin 4) ∈ A then 0 else if (3 : Fin 4) ∈ A then 0 else 3
    else
      if (2 : Fin 4) ∈ A then
        if (3 : Fin 4) ∈ A then 0 else 1
      else
        if (3 : Fin 4) ∈ A then 0 else 2
  else
    if (1 : Fin 4) ∈ A then
      if (2 : Fin 4) ∈ A then 0 else if (3 : Fin 4) ∈ A then 0 else 1
    else
      if (2 : Fin 4) ∈ A then
        if (3 : Fin 4) ∈ A then 0 else 2
      else
        if (3 : Fin 4) ∈ A then 3 else 0

theorem H4_upper : atMostThreshold 4 3 :=
  ⟨f4, covers_of_card_eq f4 (by unfold subsetImage f4; decide +kernel)⟩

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
`preprints/The-Erdos-Hajnal-threshold-H-n-December-21-2026/verification/witnesses/H_n5_m3.json`,
written as a decision tree on membership of `0, 1, …, 4`. -/
def f5 (A : Finset (Fin 5)) : Fin 5 :=
  if (0 : Fin 5) ∈ A then
    if (1 : Fin 5) ∈ A then
      if (2 : Fin 5) ∈ A then
        0
      else
        if (3 : Fin 5) ∈ A then 0 else if (4 : Fin 5) ∈ A then 0 else 3
    else
      if (2 : Fin 5) ∈ A then
        if (3 : Fin 5) ∈ A then 0 else if (4 : Fin 5) ∈ A then 0 else 4
      else
        if (3 : Fin 5) ∈ A then
          if (4 : Fin 5) ∈ A then 0 else 2
        else
          if (4 : Fin 5) ∈ A then 1 else 3
  else
    if (1 : Fin 5) ∈ A then
      if (2 : Fin 5) ∈ A then
        if (3 : Fin 5) ∈ A then 0 else if (4 : Fin 5) ∈ A then 0 else 2
      else
        if (3 : Fin 5) ∈ A then
          if (4 : Fin 5) ∈ A then 0 else 3
        else
          if (4 : Fin 5) ∈ A then 4 else 1
    else
      if (2 : Fin 5) ∈ A then
        if (3 : Fin 5) ∈ A then
          if (4 : Fin 5) ∈ A then 0 else 1
        else
          if (4 : Fin 5) ∈ A then 0 else 3
      else
        if (3 : Fin 5) ∈ A then
          if (4 : Fin 5) ∈ A then 0 else 4
        else
          if (4 : Fin 5) ∈ A then 2 else 0

theorem H5_upper : atMostThreshold 5 3 :=
  ⟨f5, covers_of_card_eq f5 (by unfold subsetImage f5; decide +kernel)⟩

theorem H5 : isThreshold 5 3 := ⟨H5_upper, Or.inr H5_lower⟩

/-! ### `H(6) = 3` -/

/-- The witness for `H(6) ≤ 3`, from
`preprints/The-Erdos-Hajnal-threshold-H-n-December-21-2026/verification/witnesses/H_n6_m3.json`,
written as a decision tree on membership of `0, 1, …, 5`. -/
def f6 (A : Finset (Fin 6)) : Fin 6 :=
  if (0 : Fin 6) ∈ A then
    if (1 : Fin 6) ∈ A then
      if (2 : Fin 6) ∈ A then
        if (3 : Fin 6) ∈ A then
          0
        else
          if (4 : Fin 6) ∈ A then 0 else if (5 : Fin 6) ∈ A then 0 else 2
      else
        if (3 : Fin 6) ∈ A then
          if (4 : Fin 6) ∈ A then 0 else if (5 : Fin 6) ∈ A then 0 else 3
        else
          if (4 : Fin 6) ∈ A then
            if (5 : Fin 6) ∈ A then 0 else 2
          else
            if (5 : Fin 6) ∈ A then 0 else 5
    else
      if (2 : Fin 6) ∈ A then
        if (3 : Fin 6) ∈ A then
          0
        else
          if (4 : Fin 6) ∈ A then
            if (5 : Fin 6) ∈ A then 0 else 1
          else
            if (5 : Fin 6) ∈ A then 0 else 3
      else
        if (3 : Fin 6) ∈ A then
          if (4 : Fin 6) ∈ A then
            if (5 : Fin 6) ∈ A then 0 else 1
          else
            if (5 : Fin 6) ∈ A then 5 else 2
        else
          if (4 : Fin 6) ∈ A then
            if (5 : Fin 6) ∈ A then 2 else 5
          else
            if (5 : Fin 6) ∈ A then 1 else 4
  else
    if (1 : Fin 6) ∈ A then
      if (2 : Fin 6) ∈ A then
        if (3 : Fin 6) ∈ A then
          if (4 : Fin 6) ∈ A then 0 else if (5 : Fin 6) ∈ A then 0 else 2
        else
          if (4 : Fin 6) ∈ A then
            if (5 : Fin 6) ∈ A then 0 else 4
          else
            if (5 : Fin 6) ∈ A then 4 else 3
      else
        if (3 : Fin 6) ∈ A then
          if (4 : Fin 6) ∈ A then 0 else if (5 : Fin 6) ∈ A then 5 else 4
        else
          if (4 : Fin 6) ∈ A then
            if (5 : Fin 6) ∈ A then 4 else 5
          else
            if (5 : Fin 6) ∈ A then 2 else 1
    else
      if (2 : Fin 6) ∈ A then
        if (3 : Fin 6) ∈ A then
          if (4 : Fin 6) ∈ A then 0 else if (5 : Fin 6) ∈ A then 0 else 1
        else
          if (4 : Fin 6) ∈ A then
            if (5 : Fin 6) ∈ A then 4 else 2
          else
            if (5 : Fin 6) ∈ A then 2 else 5
      else
        if (3 : Fin 6) ∈ A then
          if (4 : Fin 6) ∈ A then
            if (5 : Fin 6) ∈ A then 5 else 2
          else
            if (5 : Fin 6) ∈ A then 1 else 4
        else
          if (4 : Fin 6) ∈ A then
            if (5 : Fin 6) ∈ A then 1 else 3
          else
            if (5 : Fin 6) ∈ A then 3 else 0

theorem H6_upper : atMostThreshold 6 3 :=
  ⟨f6, covers_of_card_eq f6 (by unfold subsetImage f6; decide +kernel)⟩

theorem H6 : isThreshold 6 3 := ⟨H6_upper, Or.inr H6_lower⟩

/-! ### SAT-assisted placeholders (witness + UNSAT; reproducible via `preprints/The-Erdos-Hajnal-threshold-H-n-December-21-2026/verification/`) -/



/-- The witness for `H(7) ≤ 4`, from
`preprints/The-Erdos-Hajnal-threshold-H-n-December-21-2026/verification/witnesses/H_n7_m4.json`,
written as a decision tree on membership of `0, 1, …, 6`. -/
def f7 (A : Finset (Fin 7)) : Fin 7 :=
  if (0 : Fin 7) ∈ A then
    if (1 : Fin 7) ∈ A then
      if (2 : Fin 7) ∈ A then
        if (3 : Fin 7) ∈ A then
          0
        else
          if (4 : Fin 7) ∈ A then
            if (5 : Fin 7) ∈ A then 0 else if (6 : Fin 7) ∈ A then 0 else 6
          else
            if (5 : Fin 7) ∈ A then
              if (6 : Fin 7) ∈ A then 0 else 3
            else
              if (6 : Fin 7) ∈ A then 4 else 0
      else
        if (3 : Fin 7) ∈ A then
          if (4 : Fin 7) ∈ A then
            0
          else
            if (5 : Fin 7) ∈ A then if (6 : Fin 7) ∈ A then 0 else 4 else 0
        else
          if (4 : Fin 7) ∈ A then
            0
          else
            if (5 : Fin 7) ∈ A then
              if (6 : Fin 7) ∈ A then 4 else 6
            else
              if (6 : Fin 7) ∈ A then 0 else 2
    else
      if (2 : Fin 7) ∈ A then
        if (3 : Fin 7) ∈ A then
          if (4 : Fin 7) ∈ A then
            0
          else
            if (5 : Fin 7) ∈ A then 0 else if (6 : Fin 7) ∈ A then 1 else 6
        else
          if (4 : Fin 7) ∈ A then
            if (5 : Fin 7) ∈ A then if (6 : Fin 7) ∈ A then 0 else 3 else 0
          else
            if (5 : Fin 7) ∈ A then
              if (6 : Fin 7) ∈ A then 1 else 4
            else
              if (6 : Fin 7) ∈ A then 0 else 2
      else
        if (3 : Fin 7) ∈ A then
          if (4 : Fin 7) ∈ A then
            if (5 : Fin 7) ∈ A then
              if (6 : Fin 7) ∈ A then 0 else 6
            else
              if (6 : Fin 7) ∈ A then 1 else 0
          else
            if (5 : Fin 7) ∈ A then
              if (6 : Fin 7) ∈ A then 4 else 0
            else
              if (6 : Fin 7) ∈ A then 0 else 2
        else
          if (4 : Fin 7) ∈ A then
            if (5 : Fin 7) ∈ A then
              if (6 : Fin 7) ∈ A then 1 else 0
            else
              if (6 : Fin 7) ∈ A then 0 else 2
          else
            if (5 : Fin 7) ∈ A then
              if (6 : Fin 7) ∈ A then 3 else 0
            else
              if (6 : Fin 7) ∈ A then 0 else 5
  else
    if (1 : Fin 7) ∈ A then
      if (2 : Fin 7) ∈ A then
        if (3 : Fin 7) ∈ A then
          0
        else
          if (4 : Fin 7) ∈ A then
            0
          else
            if (5 : Fin 7) ∈ A then
              if (6 : Fin 7) ∈ A then 4 else 0
            else
              if (6 : Fin 7) ∈ A then 0 else 2
      else
        if (3 : Fin 7) ∈ A then
          if (4 : Fin 7) ∈ A then
            if (5 : Fin 7) ∈ A then 0 else if (6 : Fin 7) ∈ A then 5 else 6
          else
            if (5 : Fin 7) ∈ A then
              if (6 : Fin 7) ∈ A then 2 else 0
            else
              if (6 : Fin 7) ∈ A then 4 else 1
        else
          if (4 : Fin 7) ∈ A then
            if (5 : Fin 7) ∈ A then
              if (6 : Fin 7) ∈ A then 2 else 0
            else
              if (6 : Fin 7) ∈ A then 0 else 3
          else
            if (5 : Fin 7) ∈ A then 0 else if (6 : Fin 7) ∈ A then 0 else 1
    else
      if (2 : Fin 7) ∈ A then
        if (3 : Fin 7) ∈ A then
          if (4 : Fin 7) ∈ A then
            0
          else
            if (5 : Fin 7) ∈ A then
              if (6 : Fin 7) ∈ A then 2 else 0
            else
              if (6 : Fin 7) ∈ A then 0 else 4
        else
          if (4 : Fin 7) ∈ A then
            if (5 : Fin 7) ∈ A then
              if (6 : Fin 7) ∈ A then 2 else 0
            else
              if (6 : Fin 7) ∈ A then 0 else 1
          else
            if (5 : Fin 7) ∈ A then
              if (6 : Fin 7) ∈ A then 0 else 6
            else
              if (6 : Fin 7) ∈ A then 3 else 5
      else
        if (3 : Fin 7) ∈ A then
          if (4 : Fin 7) ∈ A then
            if (5 : Fin 7) ∈ A then 0 else if (6 : Fin 7) ∈ A then 0 else 2
          else
            if (5 : Fin 7) ∈ A then
              if (6 : Fin 7) ∈ A then 0 else 1
            else
              if (6 : Fin 7) ∈ A then 0 else 3
        else
          if (4 : Fin 7) ∈ A then
            if (5 : Fin 7) ∈ A then 0 else if (6 : Fin 7) ∈ A then 0 else 4
          else
            if (5 : Fin 7) ∈ A then
              if (6 : Fin 7) ∈ A then 0 else 5
            else
              if (6 : Fin 7) ∈ A then 6 else 0

theorem H7_upper : atMostThreshold 7 4 :=
  ⟨f7, covers_of_card_eq f7 (by unfold subsetImage f7; decide +kernel)⟩

/-- `H(7) > 3`. Certified outside Lean: UNSAT of the symmetry-reduced instance
`H_n7_m3_sym.cnf` (DRAT proof checked by `drat-trim`, see `verification/proofs/MANIFEST.md`)
together with the paper's symmetry lemma. -/
theorem H7_lower : belowThreshold 7 3 := by sorry

theorem H7 : isThreshold 7 4 := ⟨H7_upper, Or.inr H7_lower⟩

/-! ### `H(8) = 4` -/

/-- The witness for `H(8) ≤ 4`, from
`preprints/The-Erdos-Hajnal-threshold-H-n-December-21-2026/verification/witnesses/H_n8_m4.json`,
written as a decision tree on membership of `0, 1, …, 7`. -/
def f8 (A : Finset (Fin 8)) : Fin 8 :=
  if (0 : Fin 8) ∈ A then
    if (1 : Fin 8) ∈ A then
      if (2 : Fin 8) ∈ A then
        if (3 : Fin 8) ∈ A then
          0
        else
          if (4 : Fin 8) ∈ A then
            if (5 : Fin 8) ∈ A then
              0
            else
              if (6 : Fin 8) ∈ A then 0 else if (7 : Fin 8) ∈ A then 0 else 3
          else
            if (5 : Fin 8) ∈ A then
              if (6 : Fin 8) ∈ A then 0 else if (7 : Fin 8) ∈ A then 0 else 3
            else
              if (6 : Fin 8) ∈ A then
                if (7 : Fin 8) ∈ A then 0 else 3
              else
                if (7 : Fin 8) ∈ A then 6 else 2
      else
        if (3 : Fin 8) ∈ A then
          if (4 : Fin 8) ∈ A then
            if (5 : Fin 8) ∈ A then
              0
            else
              if (6 : Fin 8) ∈ A then 0 else if (7 : Fin 8) ∈ A then 0 else 7
          else
            if (5 : Fin 8) ∈ A then
              0
            else
              if (6 : Fin 8) ∈ A then
                if (7 : Fin 8) ∈ A then 0 else 1
              else
                if (7 : Fin 8) ∈ A then 1 else 3
        else
          if (4 : Fin 8) ∈ A then
            if (5 : Fin 8) ∈ A then
              if (6 : Fin 8) ∈ A then 0 else if (7 : Fin 8) ∈ A then 0 else 3
            else
              if (6 : Fin 8) ∈ A then
                if (7 : Fin 8) ∈ A then 0 else 3
              else
                if (7 : Fin 8) ∈ A then 2 else 6
          else
            if (5 : Fin 8) ∈ A then
              if (6 : Fin 8) ∈ A then
                if (7 : Fin 8) ∈ A then 0 else 3
              else
                if (7 : Fin 8) ∈ A then 2 else 7
            else
              if (6 : Fin 8) ∈ A then
                if (7 : Fin 8) ∈ A then 1 else 0
              else
                if (7 : Fin 8) ∈ A then 7 else 5
    else
      if (2 : Fin 8) ∈ A then
        if (3 : Fin 8) ∈ A then
          if (4 : Fin 8) ∈ A then
            0
          else
            if (5 : Fin 8) ∈ A then
              0
            else
              if (6 : Fin 8) ∈ A then 0 else if (7 : Fin 8) ∈ A then 0 else 3
        else
          if (4 : Fin 8) ∈ A then
            if (5 : Fin 8) ∈ A then
              if (6 : Fin 8) ∈ A then 0 else if (7 : Fin 8) ∈ A then 0 else 2
            else
              if (6 : Fin 8) ∈ A then 0 else if (7 : Fin 8) ∈ A then 2 else 7
          else
            if (5 : Fin 8) ∈ A then
              if (6 : Fin 8) ∈ A then
                if (7 : Fin 8) ∈ A then 0 else 3
              else
                if (7 : Fin 8) ∈ A then 2 else 5
            else
              if (6 : Fin 8) ∈ A then
                if (7 : Fin 8) ∈ A then 0 else 7
              else
                if (7 : Fin 8) ∈ A then 7 else 1
      else
        if (3 : Fin 8) ∈ A then
          if (4 : Fin 8) ∈ A then
            if (5 : Fin 8) ∈ A then
              if (6 : Fin 8) ∈ A then 0 else if (7 : Fin 8) ∈ A then 0 else 3
            else
              if (6 : Fin 8) ∈ A then
                if (7 : Fin 8) ∈ A then 0 else 3
              else
                if (7 : Fin 8) ∈ A then 0 else 5
          else
            if (5 : Fin 8) ∈ A then
              if (6 : Fin 8) ∈ A then
                if (7 : Fin 8) ∈ A then 0 else 3
              else
                if (7 : Fin 8) ∈ A then 0 else 7
            else
              if (6 : Fin 8) ∈ A then
                if (7 : Fin 8) ∈ A then 1 else 7
              else
                if (7 : Fin 8) ∈ A then 6 else 4
        else
          if (4 : Fin 8) ∈ A then
            if (5 : Fin 8) ∈ A then
              if (6 : Fin 8) ∈ A then
                if (7 : Fin 8) ∈ A then 0 else 3
              else
                if (7 : Fin 8) ∈ A then 2 else 5
            else
              if (6 : Fin 8) ∈ A then 5 else if (7 : Fin 8) ∈ A then 0 else 1
          else
            if (5 : Fin 8) ∈ A then
              if (6 : Fin 8) ∈ A then
                if (7 : Fin 8) ∈ A then 5 else 6
              else
                if (7 : Fin 8) ∈ A then 6 else 0
            else
              if (6 : Fin 8) ∈ A then
                if (7 : Fin 8) ∈ A then 6 else 0
              else
                if (7 : Fin 8) ∈ A then 0 else 4
  else
    if (1 : Fin 8) ∈ A then
      if (2 : Fin 8) ∈ A then
        if (3 : Fin 8) ∈ A then
          if (4 : Fin 8) ∈ A then
            0
          else
            if (5 : Fin 8) ∈ A then
              0
            else
              if (6 : Fin 8) ∈ A then
                if (7 : Fin 8) ∈ A then 0 else 1
              else
                if (7 : Fin 8) ∈ A then 0 else 3
        else
          if (4 : Fin 8) ∈ A then
            if (5 : Fin 8) ∈ A then
              0
            else
              if (6 : Fin 8) ∈ A then 0 else if (7 : Fin 8) ∈ A then 0 else 2
          else
            if (5 : Fin 8) ∈ A then
              if (6 : Fin 8) ∈ A then
                if (7 : Fin 8) ∈ A then 0 else 3
              else
                if (7 : Fin 8) ∈ A then 2 else 5
            else
              if (6 : Fin 8) ∈ A then
                if (7 : Fin 8) ∈ A then 1 else 0
              else
                if (7 : Fin 8) ∈ A then 0 else 7
      else
        if (3 : Fin 8) ∈ A then
          if (4 : Fin 8) ∈ A then
            if (5 : Fin 8) ∈ A then
              0
            else
              if (6 : Fin 8) ∈ A then 0 else if (7 : Fin 8) ∈ A then 0 else 3
          else
            if (5 : Fin 8) ∈ A then
              if (6 : Fin 8) ∈ A then
                if (7 : Fin 8) ∈ A then 0 else 3
              else
                if (7 : Fin 8) ∈ A then 0 else 7
            else
              if (6 : Fin 8) ∈ A then
                if (7 : Fin 8) ∈ A then 1 else 7
              else
                if (7 : Fin 8) ∈ A then 7 else 6
        else
          if (4 : Fin 8) ∈ A then
            if (5 : Fin 8) ∈ A then
              if (6 : Fin 8) ∈ A then
                if (7 : Fin 8) ∈ A then 0 else 3
              else
                if (7 : Fin 8) ∈ A then 0 else 2
            else
              if (6 : Fin 8) ∈ A then 0 else if (7 : Fin 8) ∈ A then 0 else 5
          else
            if (5 : Fin 8) ∈ A then
              if (6 : Fin 8) ∈ A then if (7 : Fin 8) ∈ A then 5 else 6 else 0
            else
              if (6 : Fin 8) ∈ A then 0 else if (7 : Fin 8) ∈ A then 0 else 4
    else
      if (2 : Fin 8) ∈ A then
        if (3 : Fin 8) ∈ A then
          if (4 : Fin 8) ∈ A then
            0
          else
            if (5 : Fin 8) ∈ A then
              0
            else
              if (6 : Fin 8) ∈ A then
                if (7 : Fin 8) ∈ A then 0 else 3
              else
                if (7 : Fin 8) ∈ A then 1 else 7
        else
          if (4 : Fin 8) ∈ A then
            if (5 : Fin 8) ∈ A then
              if (6 : Fin 8) ∈ A then 0 else if (7 : Fin 8) ∈ A then 2 else 5
            else
              if (7 : Fin 8) ∈ A then 0 else 3
          else
            if (5 : Fin 8) ∈ A then
              if (6 : Fin 8) ∈ A then 0 else if (7 : Fin 8) ∈ A then 0 else 6
            else
              if (6 : Fin 8) ∈ A then
                if (7 : Fin 8) ∈ A then 0 else 6
              else
                if (7 : Fin 8) ∈ A then 5 else 4
      else
        if (3 : Fin 8) ∈ A then
          if (4 : Fin 8) ∈ A then
            if (5 : Fin 8) ∈ A then
              if (6 : Fin 8) ∈ A then
                if (7 : Fin 8) ∈ A then 0 else 3
              else
                if (7 : Fin 8) ∈ A then 0 else 4
            else
              if (6 : Fin 8) ∈ A then
                if (7 : Fin 8) ∈ A then 0 else 6
              else
                if (7 : Fin 8) ∈ A then 7 else 6
          else
            if (5 : Fin 8) ∈ A then
              if (6 : Fin 8) ∈ A then 0 else if (7 : Fin 8) ∈ A then 5 else 6
            else
              if (6 : Fin 8) ∈ A then
                if (7 : Fin 8) ∈ A then 0 else 5
              else
                if (7 : Fin 8) ∈ A then 4 else 2
        else
          if (4 : Fin 8) ∈ A then
            if (5 : Fin 8) ∈ A then
              if (6 : Fin 8) ∈ A then
                if (7 : Fin 8) ∈ A then 0 else 5
              else
                if (7 : Fin 8) ∈ A then 7 else 0
            else
              if (6 : Fin 8) ∈ A then
                if (7 : Fin 8) ∈ A then 4 else 7
              else
                if (7 : Fin 8) ∈ A then 6 else 1
          else
            if (5 : Fin 8) ∈ A then
              if (6 : Fin 8) ∈ A then
                if (7 : Fin 8) ∈ A then 7 else 0
              else
                if (7 : Fin 8) ∈ A then 0 else 1
            else
              if (6 : Fin 8) ∈ A then
                if (7 : Fin 8) ∈ A then 0 else 2
              else
                if (7 : Fin 8) ∈ A then 3 else 0

theorem H8_upper : atMostThreshold 8 4 :=
  ⟨f8, covers_of_card_eq f8 (by unfold subsetImage f8; decide +kernel)⟩

/-- `H(8) > 3`. Certified outside Lean: UNSAT of `H_n8_m3.cnf` (DRAT proof checked by
`drat-trim`, see `verification/proofs/MANIFEST.md`). -/
theorem H8_lower : belowThreshold 8 3 := by sorry

theorem H8 : isThreshold 8 4 := ⟨H8_upper, Or.inr H8_lower⟩

/-! ### Strict improvements over ⌈log₂ n⌉ (`H7_H8_sharp` depends on the SAT placeholders; `H4_sharp` does not) -/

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
