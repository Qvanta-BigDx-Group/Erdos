/-
# Threshold predicates for H(n)

`H(n)` is the least `m` with `Good n m`. We avoid a decidable minimum and use
explicit lower/upper threshold predicates, matching the paper's proof style.
-/
import Qvanta.Combinatorics.ErdosHajnalThreshold.Defs
import Qvanta.Combinatorics.ErdosHajnalThreshold.Log2
import Qvanta.Combinatorics.ErdosHajnalThreshold.CountingBound
import Qvanta.Combinatorics.ErdosHajnalThreshold.AlonBound

open Finset
open Erdos624

/-- Some `f` covers `Fin n` at threshold `m`. -/
abbrev Good (n m : ℕ) : Prop := achievable n m

/-- Threshold `m` is too low: no `f` works (proved lower-bound certificate). -/
def belowThreshold (n m : ℕ) : Prop := ¬ Good n m

/-- Threshold `m` suffices: some `f` works (proved upper-bound certificate). -/
def atMostThreshold (n m : ℕ) : Prop := Good n m

/-- `H(n) = m`: threshold `m` works and, if `m > 0`, threshold `m - 1` does not.
The `m = 0` disjunct is needed because `0 - 1 = 0` in `ℕ`. -/
def isThreshold (n m : ℕ) : Prop :=
  atMostThreshold n m ∧ (m = 0 ∨ belowThreshold n (m - 1))

/-- Monotonicity of images under enlarging `Y` (Remark 1.5, `rem:monotone`). -/
theorem subsetImage_mono {n : ℕ} (f : Finset (Fin n) → Fin n)
    {Y Y' : Finset (Fin n)} (h : Y ⊆ Y') :
    subsetImage f Y ⊆ subsetImage f Y' := by
  intro x hx
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hx
  refine Finset.mem_image.mpr ⟨A, ?_, rfl⟩
  exact Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hA).trans h)

/-- Boundary formulation: `f` fails at threshold `m` iff some `Y` of exact size `m` fails. -/
theorem failsAtThreshold_iff_exists_bad_boundary {n m : ℕ}
    (f : Finset (Fin n) → Fin n) :
    (¬ coversAtThreshold f m) ↔
      ∃ Y : Finset (Fin n), Y.card = m ∧ subsetImage f Y ≠ univ := by
  constructor
  · intro h
    -- some `Y'` of size `≥ m` fails; shrink it to exact size `m` using monotonicity.
    unfold coversAtThreshold at h
    push Not at h
    obtain ⟨Y', hY'card, hY'ne⟩ := h
    obtain ⟨Y, hYsub, hYcard⟩ := Finset.exists_subset_card_eq hY'card
    refine ⟨Y, hYcard, fun hcov => hY'ne ?_⟩
    have huniv : (univ : Finset (Fin n)) ⊆ subsetImage f Y' :=
      hcov ▸ subsetImage_mono f hYsub
    exact Finset.Subset.antisymm (Finset.subset_univ _) huniv
  · rintro ⟨Y, hYcard, hYne⟩ hcov
    exact hYne (hcov Y hYcard.ge)

/-- Trivial counting lower bound: `⌈log₂ n⌉ ≤ H(n)` in predicate form. -/
theorem lower_bound_predicate (n : ℕ) (_hn : 0 < n) (m : ℕ)
    (hm : m < ceilLog2 n) : belowThreshold n m := by
  rintro ⟨f, hf⟩
  exact no_cover_below_log f m (pow_lt_of_lt_ceilLog2 hm) hf

/-- Easy upper bound: `H(n) ≤ n` in predicate form. -/
theorem upper_bound_predicate (n : ℕ) (hn : 0 < n) :
    atMostThreshold n n := by
  simpa [Good, atMostThreshold] using achievable_n_n hn

/-- Alon: for `k ≥ 4`, threshold `k` is not achievable at `n = 2^k`. -/
theorem power_two_lower_bound (k : ℕ) (hk : 4 ≤ k) :
    belowThreshold (2 ^ k) k := by
  simpa [Good, belowThreshold] using not_achievable_pow2_k hk

/-- Equivalent finite form of Erdős #624: for every `R`, eventually `H(n) > ⌊log₂ n⌋ + R`. -/
def erdos624_target : Prop :=
  ∀ R : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ m : ℕ,
    floorLog2 n + R < m ∧ belowThreshold n m

/-- Reduction: image-size obstruction at exact size `⌊log₂ n⌋ + R` implies #624. -/
theorem erdos624_from_obstruction
    (h : ∀ R : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ f : Finset (Fin n) → Fin n,
        ∃ Y : Finset (Fin n),
          Y.card = floorLog2 n + R ∧ subsetImage f Y ≠ univ) :
    erdos624_target := by
  intro R
  obtain ⟨n₀, hn₀⟩ := h (R + 1)
  refine ⟨n₀, fun n hn => ⟨floorLog2 n + (R + 1), by omega, ?_⟩⟩
  rintro ⟨f, hf⟩
  obtain ⟨Y, hYcard, hYne⟩ := hn₀ n hn f
  exact hYne (hf Y hYcard.ge)
