/-
# Natural binary logarithms for Erdős #624

We avoid `Real.log` and work with powers of two on `ℕ`, reusing Mathlib's
`Nat.clog` (ceiling) and `Nat.log` (floor) base-2 logarithms.

  `ceilLog2 n  = min { k | n ≤ 2^k }`  (with `ceilLog2 0 = ceilLog2 1 = 0`),
  `floorLog2 n = max { k | 2^k ≤ n }`  (with `floorLog2 0 = 0`).
-/
import Mathlib

namespace Erdos624

/-- `ceilLog2 n` is the least `k` with `n ≤ 2^k` (Mathlib `Nat.clog 2`). -/
def ceilLog2 (n : ℕ) : ℕ := Nat.clog 2 n

/-- `floorLog2 n` is the greatest `k` with `2^k ≤ n` (Mathlib `Nat.log 2`). -/
def floorLog2 (n : ℕ) : ℕ := Nat.log 2 n

theorem ceilLog2_spec (n : ℕ) (hn : 1 < n) :
    2 ^ (ceilLog2 n - 1) < n ∧ n ≤ 2 ^ (ceilLog2 n) := by
  refine ⟨?_, Nat.le_pow_clog (by norm_num) n⟩
  have h := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) hn
  simpa [ceilLog2, Nat.pred_eq_sub_one] using h

theorem floorLog2_spec (n : ℕ) (hn : 0 < n) :
    2 ^ (floorLog2 n) ≤ n ∧ n < 2 ^ (floorLog2 n + 1) := by
  refine ⟨Nat.pow_log_le_self 2 hn.ne', ?_⟩
  have h := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) n
  simpa [floorLog2, Nat.succ_eq_add_one] using h

theorem ceilLog2_pow (k : ℕ) : ceilLog2 (2 ^ k) = k :=
  Nat.clog_pow 2 k (by norm_num)

theorem floorLog2_pow (k : ℕ) : floorLog2 (2 ^ k) = k :=
  Nat.log_pow (by norm_num) k

/-- For a non-power of two `n ≥ 1`, the ceiling exceeds the floor by exactly one. -/
theorem ceilLog2_eq_floorLog2_add_one (n : ℕ) (hpos : 0 < n)
    (hn : ¬ ∃ k, n = 2 ^ k) :
    ceilLog2 n = floorLog2 n + 1 := by
  have hb : (1 : ℕ) < 2 := by norm_num
  set L := Nat.log 2 n with hL
  have h1 : 2 ^ L ≤ n := Nat.pow_log_le_self 2 hpos.ne'
  have h2 : n < 2 ^ (L + 1) := by
    have h := Nat.lt_pow_succ_log_self (b := 2) hb n
    simpa [Nat.succ_eq_add_one] using h
  have hlt : 2 ^ L < n := lt_of_le_of_ne h1 (fun h => hn ⟨L, h.symm⟩)
  have hup : Nat.clog 2 n ≤ L + 1 := by
    have h := Nat.clog_mono_right 2 (le_of_lt h2)
    rwa [Nat.clog_pow 2 (L + 1) hb] at h
  have hlo : L + 1 ≤ Nat.clog 2 n := by
    by_contra hc
    push_neg at hc
    have hle : Nat.clog 2 n ≤ L := Nat.lt_succ_iff.mp hc
    have : n ≤ 2 ^ L :=
      le_trans (Nat.le_pow_clog hb n) (Nat.pow_le_pow_right (by norm_num) hle)
    omega
  unfold ceilLog2 floorLog2
  omega

/-- The clog/pow comparison used for the counting lower bound:
`m < ⌈log₂ n⌉ ↔ 2^m < n`. -/
theorem pow_lt_of_lt_ceilLog2 {n m : ℕ} (hm : m < ceilLog2 n) : 2 ^ m < n :=
  (Nat.lt_clog_iff_pow_lt (by norm_num)).mp hm

end Erdos624
