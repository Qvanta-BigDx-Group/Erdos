import Mathlib
import Qvanta.NumberTheory.ErdosStraus.ErdosStraus

/-!
Parametric witnesses for infinite congruence classes.

Classical polynomial identities from Yamamoto, Salez, and Mordell; we give
machine-checked proofs for several infinite families.
-/

open Nat

namespace ErdosStraus

/-- Witness for every even `n = 2 * m`, `m ≥ 1`:
    `4/(2m) = 1/m + 1/(m+1) + 1/(m*(m+1))`. -/
theorem erdosStraus_even (m : ℕ) (hm : 0 < m) : ErdosStraus (2 * m) := by
  refine ⟨m, m + 1, m * (m + 1), hm, by linarith, by nlinarith [show 0 < m + 1 from by linarith], ?_⟩
  ring

/-- Every even integer `n ≥ 2` satisfies the Erdős–Straus property. -/
theorem erdosStraus_of_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) : ErdosStraus n := by
  obtain ⟨m, hm_eq⟩ := heven
  have hm : 0 < m := by
    by_contra h
    push Not at h
    have hm0 : m = 0 := by omega
    simp [hm0, hm_eq] at hn
  convert erdosStraus_even m hm using 1
  omega

private lemma three_dvd_add_one_of_modEq_two {n : ℕ} (h : n ≡ 2 [MOD 3]) : 3 ∣ n + 1 := by
  have h' : n % 3 = 2 := h
  exact Nat.dvd_of_mod_eq_zero (by omega : (n + 1) % 3 = 0)

/-- Witness for `n ≡ 2 (mod 3)`, `n ≥ 2`:
    with `s = (n+1)/3`, one has `4/n = 1/n + 1/s + 1/(n*s)`. -/
theorem erdosStraus_mod3_two (n : ℕ) (hn : 2 ≤ n) (hmod : n ≡ 2 [MOD 3]) :
    ErdosStraus n := by
  have hdiv : 3 ∣ n + 1 := three_dvd_add_one_of_modEq_two hmod
  set s := (n + 1) / 3 with hs
  have hs_eq : n + 1 = 3 * s := by
    rw [hs, Nat.mul_comm, Nat.div_mul_cancel hdiv]
  have hs_pos : 0 < s := by
    rw [hs] at hs_eq
    nlinarith
  have hn_pos : 0 < n := by linarith
  have hns_pos : 0 < n * s := mul_pos hn_pos hs_pos
  refine ⟨n, s, n * s, hn_pos, hs_pos, hns_pos, ?_⟩
  have hsum : s + n + 1 = 4 * s := by nlinarith [hs_eq]
  have hpair :
      s * (n * s) + n * (n * s) + n * s = (n * s) * (s + n + 1) := by ring
  calc
    4 * n * s * (n * s)
        = n * (n * s) * 4 * s := by ring
    _ = n * (n * s) * (s + n + 1) := by
      rw [show n * (n * s) * 4 * s = n * (n * s) * (4 * s) from by ring, hsum.symm]
    _ = n * (s * (n * s) + n * (n * s) + n * s) := by
      calc n * (n * s) * (s + n + 1)
          = n * ((n * s) * (s + n + 1)) := by ring
        _ = n * (s * (n * s) + n * (n * s) + n * s) := by rw [hpair]

private lemma four_dvd_add_one_of_modEq_three {n : ℕ} (h : n ≡ 3 [MOD 4]) : 4 ∣ n + 1 := by
  have h' : n % 4 = 3 := h
  exact Nat.dvd_of_mod_eq_zero (by omega : (n + 1) % 4 = 0)

/-- Yamamoto/OEIS identity for `n ≡ 3 (mod 4)`, `n ≥ 3`:
    with `u = (n+1)/4` and `t = n(n+1)/2`, one has `4/n = 1/u + 1/t + 1/t`. -/
theorem erdosStraus_mod4_three (n : ℕ) (hn : 3 ≤ n) (hmod : n ≡ 3 [MOD 4]) :
    ErdosStraus n := by
  have hdiv : 4 ∣ n + 1 := four_dvd_add_one_of_modEq_three hmod
  set u := (n + 1) / 4 with hu
  set t := n * (n + 1) / 2 with ht
  have hu_eq : n + 1 = 4 * u := by
    rw [hu, Nat.mul_comm, Nat.div_mul_cancel hdiv]
  have h_even : 2 ∣ n * (n + 1) := even_iff_two_dvd.mp (even_mul_succ_self n)
  have ht_eq : 2 * t = n * (n + 1) := by
    rw [ht, Nat.mul_div_cancel' h_even]
  have hu_pos : 0 < u := by
    rw [hu] at hu_eq
    nlinarith
  have ht_pos : 0 < t := by
    rw [ht]
    apply Nat.div_pos
    · nlinarith [show 3 ≤ n from hn]
    · omega
  refine ⟨u, t, t, hu_pos, ht_pos, ht_pos, ?_⟩
  have hkey : n * (t + 2 * u) = 4 * u * t := by nlinarith [hu_eq, ht_eq]
  have hpair : t * t + u * t + u * t = t * (t + 2 * u) := by ring
  calc
    4 * u * t * t = t * (4 * u * t) := by ring
    _ = t * (n * (t + 2 * u)) := by rw [hkey.symm]
    _ = n * t * (t + 2 * u) := by ring
    _ = n * (t * (t + 2 * u)) := by ring
    _ = n * (t * t + u * t + u * t) := by rw [hpair]

/-- Salez/Mordell identity for `n = 8t - 3`, `t ≥ 1` (so `n ≡ 5 (mod 8)`):
    `4/n = 1/(2t) + 1/(tn) + 1/(2tn)`. -/
theorem erdosStraus_mod8_five (t : ℕ) (ht : 0 < t) :
    ErdosStraus (8 * t - 3) := by
  set n := 8 * t - 3 with hn
  have hn_pos : 0 < n := by
    rw [hn]
    omega
  have hn_eq : n + 3 = 8 * t := by
    rw [hn]
    omega
  have h2t_pos : 0 < 2 * t := by nlinarith
  have htn_pos : 0 < t * n := mul_pos ht hn_pos
  have h2tn_pos : 0 < 2 * t * n := mul_pos h2t_pos hn_pos
  refine ⟨2 * t, t * n, 2 * t * n, h2t_pos, htn_pos, h2tn_pos, ?_⟩
  have hpair :
      (t * n) * (2 * t * n) + (2 * t) * (2 * t * n) + (2 * t) * (t * n) =
        2 * t ^ 2 * n ^ 2 + 6 * t ^ 2 * n := by ring
  have hsum : 2 * t ^ 2 * n ^ 2 + 6 * t ^ 2 * n = 2 * t ^ 2 * n * (n + 3) := by ring
  have hkey : 16 * t ^ 3 * n ^ 2 = 2 * t ^ 2 * n ^ 2 * (n + 3) := by
    calc
      16 * t ^ 3 * n ^ 2 = 2 * t ^ 2 * n ^ 2 * (8 * t) := by ring
      _ = 2 * t ^ 2 * n ^ 2 * (n + 3) := by rw [hn_eq]
  calc
    4 * (2 * t) * (t * n) * (2 * t * n)
        = 16 * t ^ 3 * n ^ 2 := by ring
    _ = 2 * t ^ 2 * n ^ 2 * (n + 3) := hkey
    _ = n * (2 * t ^ 2 * n ^ 2 + 6 * t ^ 2 * n) := by ring
    _ = n * ((t * n) * (2 * t * n) + (2 * t) * (2 * t * n) + (2 * t) * (t * n)) := by
      congr 1
      exact hpair.symm

/-- Generic proof for the Salez/Mordell `(L,M)` template
    `x = 2L`, `y = 2LM`, `z = LMn`, assuming `16LM = 2Mn + 2n + 4`. -/
private theorem erdosStraus_of_LM_template {n L M : ℕ}
    (hn : 0 < n) (hL : 0 < L) (hM : 0 < M)
    (hkey : 16 * L * M = 2 * M * n + 2 * n + 4) : ErdosStraus n := by
  have hLM : 0 < L * M := mul_pos hL hM
  have h2L : 0 < 2 * L := by nlinarith
  have h2LM : 0 < 2 * L * M := mul_pos h2L hM
  have hLMn : 0 < L * M * n := mul_pos hLM hn
  refine ⟨2 * L, 2 * L * M, L * M * n, h2L, h2LM, hLMn, ?_⟩
  have hpair :
      (2 * L * M) * (L * M * n) + (2 * L) * (L * M * n) + (2 * L) * (2 * L * M) =
        L ^ 2 * M * (2 * M * n + 2 * n + 4) := by ring
  calc
    4 * (2 * L) * (2 * L * M) * (L * M * n) = L ^ 3 * M ^ 2 * n * 16 := by ring
    _ = L ^ 2 * M * n * (16 * L * M) := by ring
    _ = L ^ 2 * M * n * (2 * M * n + 2 * n + 4) := by rw [hkey]
    _ = n * (L ^ 2 * M * (2 * M * n + 2 * n + 4)) := by ring
    _ = n * ((2 * L * M) * (L * M * n) + (2 * L) * (L * M * n) + (2 * L) * (2 * L * M)) := by
      rw [hpair]

/-- Generic proof for the Salez `(L,M)` template
    `x = 2L`, `y = LM`, `z = 2LMn`, assuming `16LM = 2Mn + 4n + 2`. -/
private theorem erdosStraus_of_LM_template' {n L M : ℕ}
    (hn : 0 < n) (hL : 0 < L) (hM : 0 < M)
    (hkey : 16 * L * M = 2 * M * n + 4 * n + 2) : ErdosStraus n := by
  have hLM : 0 < L * M := mul_pos hL hM
  have h2L : 0 < 2 * L := by nlinarith
  have hLM_pos : 0 < L * M := hLM
  have h2LMn : 0 < 2 * L * M * n := by nlinarith
  refine ⟨2 * L, L * M, 2 * L * M * n, h2L, hLM_pos, h2LMn, ?_⟩
  have hpair :
      (L * M) * (2 * L * M * n) + (2 * L) * (2 * L * M * n) + (2 * L) * (L * M) =
        L ^ 2 * M * (2 * M * n + 4 * n + 2) := by ring
  calc
    4 * (2 * L) * (L * M) * (2 * L * M * n) = L ^ 3 * M ^ 2 * n * 16 := by ring
    _ = L ^ 2 * M * n * (16 * L * M) := by ring
    _ = L ^ 2 * M * n * (2 * M * n + 4 * n + 2) := by rw [hkey]
    _ = n * (L ^ 2 * M * (2 * M * n + 4 * n + 2)) := by ring
    _ = n * ((L * M) * (2 * L * M * n) + (2 * L) * (2 * L * M * n) + (2 * L) * (L * M)) := by
      rw [hpair]

/-- Generic proof for the `(L,M)` template
    `x = L`, `y = 2LM`, `z = 2LMn`, assuming `16LM = 4Mn + 2n + 2`. -/
private theorem erdosStraus_of_LM_template_c {n L M : ℕ}
    (hn : 0 < n) (hL : 0 < L) (hM : 0 < M)
    (hkey : 16 * L * M = 4 * M * n + 2 * n + 2) : ErdosStraus n := by
  have h2LM : 0 < 2 * L * M := by positivity
  have h2LMn : 0 < 2 * L * M * n := mul_pos h2LM hn
  refine ⟨L, 2 * L * M, 2 * L * M * n, hL, h2LM, h2LMn, ?_⟩
  have hpair :
      (2 * L * M) * (2 * L * M * n) + L * (2 * L * M * n) + L * (2 * L * M) =
        L ^ 2 * M * (4 * M * n + 2 * n + 2) := by ring
  calc
    4 * L * (2 * L * M) * (2 * L * M * n) = L ^ 3 * M ^ 2 * n * 16 := by ring
    _ = L ^ 2 * M * n * (16 * L * M) := by ring
    _ = L ^ 2 * M * n * (4 * M * n + 2 * n + 2) := by rw [hkey]
    _ = n * (L ^ 2 * M * (4 * M * n + 2 * n + 2)) := by ring
    _ = n * ((2 * L * M) * (2 * L * M * n) + L * (2 * L * M * n) + L * (2 * L * M)) := by
      rw [hpair]

/-- Generic proof for the `(L,M)` template
    `x = 2L`, `y = 4LM`, `z = 4LMn`, assuming `16LM = 2Mn + n + 1`. -/
private theorem erdosStraus_of_LM_template_d {n L M : ℕ}
    (hn : 0 < n) (hL : 0 < L) (hM : 0 < M)
    (hkey : 16 * L * M = 2 * M * n + n + 1) : ErdosStraus n := by
  have h2L : 0 < 2 * L := by linarith
  have h4LM : 0 < 4 * L * M := by positivity
  have h4LMn : 0 < 4 * L * M * n := mul_pos h4LM hn
  refine ⟨2 * L, 4 * L * M, 4 * L * M * n, h2L, h4LM, h4LMn, ?_⟩
  have hpair :
      (4 * L * M) * (4 * L * M * n) + (2 * L) * (4 * L * M * n) + (2 * L) * (4 * L * M) =
        8 * L ^ 2 * M * (2 * M * n + n + 1) := by ring
  calc
    4 * (2 * L) * (4 * L * M) * (4 * L * M * n) = L ^ 3 * M ^ 2 * n * 128 := by ring
    _ = 8 * L ^ 2 * M * n * (16 * L * M) := by ring
    _ = 8 * L ^ 2 * M * n * (2 * M * n + n + 1) := by rw [hkey]
    _ = n * (8 * L ^ 2 * M * (2 * M * n + n + 1)) := by ring
    _ = n * ((4 * L * M) * (4 * L * M * n) + (2 * L) * (4 * L * M * n) + (2 * L) * (4 * L * M)) := by
      rw [hpair]

/-- Salez identity for `n = 120t - 23` (`n ≡ 1 (mod 24)`, `n ≡ 2 (mod 5)`):
    with `L = 15t - 1`, `M = 16t - 3`, one has
    `4/n = 1/(2L) + 1/(LM) + 1/(2LMn)`. -/
theorem erdosStraus_salez_120t23 (t : ℕ) (ht : 0 < t) :
    ErdosStraus (120 * t - 23) := by
  set n := 120 * t - 23 with hn
  set L := 15 * t - 1 with hLdef
  set M := 16 * t - 3 with hMdef
  have hn_pos : 0 < n := by
    rw [hn]
    omega
  have hL : 0 < L := by
    rw [hLdef]
    omega
  have hM : 0 < M := by
    rw [hMdef]
    omega
  have hkey : 16 * L * M = 2 * M * n + 4 * n + 2 := by
    rw [hn, hLdef, hMdef]
    have key : ∀ t' ≥ 1,
        16 * (15 * t' - 1) * (16 * t' - 3) =
          2 * (16 * t' - 3) * (120 * t' - 23) + 4 * (120 * t' - 23) + 2 := by
      intro t' ht'
      induction t', ht' using Nat.le_induction with
      | base => norm_num
      | succ t' htl ih =>
          simp only [Nat.mul_succ, Nat.mul_sub_left_distrib, Nat.mul_sub_right_distrib,
            Nat.add_mul] at ih ⊢
          ring_nf at ih ⊢
          omega
    exact key t ht
  exact erdosStraus_of_LM_template' hn_pos hL hM hkey

/-- Mordell/Salez piecewise identity for `n = 56t + 33`
    (`n ≡ 5 (mod 7)`, `n ≡ 1 (mod 8)`; the residue mod 5 depends on `t`,
    e.g. `n ≡ 4 (mod 5)` exactly when `t ≡ 1 (mod 5)`):
    with `L = 7t + 5`, `M = 8t + 5`, one has
    `4/n = 1/(2L) + 1/(2LM) + 1/(LMn)`. -/
theorem erdosStraus_mordell_56t33 (t : ℕ) :
    ErdosStraus (56 * t + 33) := by
  set n := 56 * t + 33 with hn
  set L := 7 * t + 5 with hLdef
  set M := 8 * t + 5 with hMdef
  have hn_pos : 0 < n := by
    rw [hn]
    omega
  have hL : 0 < L := by
    rw [hLdef]
    omega
  have hM : 0 < M := by
    rw [hMdef]
    omega
  have hkey : 16 * L * M = 2 * M * n + 2 * n + 4 := by
    rw [hn, hLdef, hMdef]
    ring
  exact erdosStraus_of_LM_template hn_pos hL hM hkey

/-- Python-discovered family `n = 72t + 17`, `L = 18t + 5`, `M = 12t + 3`:
    `4/n = 1/L + 1/(2LM) + 1/(2LMn)`. -/
theorem erdosStraus_72t17 (t : ℕ) : ErdosStraus (72 * t + 17) := by
  set n := 72 * t + 17 with hn
  set L := 18 * t + 5 with hLdef
  set M := 12 * t + 3 with hMdef
  have hn_pos : 0 < n := by rw [hn]; omega
  have hL : 0 < L := by rw [hLdef]; omega
  have hM : 0 < M := by rw [hMdef]; omega
  have hkey : 16 * L * M = 4 * M * n + 2 * n + 2 := by rw [hn, hLdef, hMdef]; ring
  exact erdosStraus_of_LM_template_c hn_pos hL hM hkey

/-- Python-discovered family `n = 120t + 41`, `L = 30t + 11`, `M = 20t + 7`:
    `4/n = 1/L + 1/(2LM) + 1/(2LMn)`. -/
theorem erdosStraus_120t41 (t : ℕ) : ErdosStraus (120 * t + 41) := by
  set n := 120 * t + 41 with hn
  set L := 30 * t + 11 with hLdef
  set M := 20 * t + 7 with hMdef
  have hn_pos : 0 < n := by rw [hn]; omega
  have hL : 0 < L := by rw [hLdef]; omega
  have hM : 0 < M := by rw [hMdef]; omega
  have hkey : 16 * L * M = 4 * M * n + 2 * n + 2 := by rw [hn, hLdef, hMdef]; ring
  exact erdosStraus_of_LM_template_c hn_pos hL hM hkey

/-- Python-discovered family `n = 24t + 17`, `L = 6t + 5`, `M = 4t + 3`:
    `4/n = 1/L + 1/(2LM) + 1/(2LMn)`. -/
theorem erdosStraus_24t17 (t : ℕ) : ErdosStraus (24 * t + 17) := by
  set n := 24 * t + 17 with hn
  set L := 6 * t + 5 with hLdef
  set M := 4 * t + 3 with hMdef
  have hn_pos : 0 < n := by rw [hn]; omega
  have hL : 0 < L := by rw [hLdef]; omega
  have hM : 0 < M := by rw [hMdef]; omega
  have hkey : 16 * L * M = 4 * M * n + 2 * n + 2 := by rw [hn, hLdef, hMdef]; ring
  exact erdosStraus_of_LM_template_c hn_pos hL hM hkey

/-- Python-discovered family `n = 168t + 97`, `L = 21t + 13`, `M = 12t + 7`:
    `4/n = 1/(2L) + 1/(4LM) + 1/(4LMn)`. -/
theorem erdosStraus_168t97 (t : ℕ) : ErdosStraus (168 * t + 97) := by
  set n := 168 * t + 97 with hn
  set L := 21 * t + 13 with hLdef
  set M := 12 * t + 7 with hMdef
  have hn_pos : 0 < n := by rw [hn]; omega
  have hL : 0 < L := by rw [hLdef]; omega
  have hM : 0 < M := by rw [hMdef]; omega
  have hkey : 16 * L * M = 2 * M * n + n + 1 := by rw [hn, hLdef, hMdef]; ring
  exact erdosStraus_of_LM_template_d hn_pos hL hM hkey

/-- Python-discovered family `n = 168t + 145`, `L = 21t + 19`, `M = 24t + 21`:
    `4/n = 1/(2L) + 1/(2LM) + 1/(LMn)`. -/
theorem erdosStraus_168t145 (t : ℕ) : ErdosStraus (168 * t + 145) := by
  set n := 168 * t + 145 with hn
  set L := 21 * t + 19 with hLdef
  set M := 24 * t + 21 with hMdef
  have hn_pos : 0 < n := by rw [hn]; omega
  have hL : 0 < L := by rw [hLdef]; omega
  have hM : 0 < M := by rw [hMdef]; omega
  have hkey : 16 * L * M = 2 * M * n + 2 * n + 4 := by rw [hn, hLdef, hMdef]; ring
  exact erdosStraus_of_LM_template hn_pos hL hM hkey

/-- Python-discovered family `n = 56t + 17`, `L = 7t + 3`, `M = 16t + 5`:
    `4/n = 1/(2L) + 1/(LM) + 1/(2LMn)` (Salez template). -/
theorem erdosStraus_56t17 (t : ℕ) : ErdosStraus (56 * t + 17) := by
  set n := 56 * t + 17 with hn
  set L := 7 * t + 3 with hLdef
  set M := 16 * t + 5 with hMdef
  have hn_pos : 0 < n := by rw [hn]; omega
  have hL : 0 < L := by rw [hLdef]; omega
  have hM : 0 < M := by rw [hMdef]; omega
  have hkey : 16 * L * M = 2 * M * n + 4 * n + 2 := by rw [hn, hLdef, hMdef]; ring
  exact erdosStraus_of_LM_template' hn_pos hL hM hkey

/-- Witness for `n = 9` (`n ≡ 9 (mod 20)` base case): `4/9 = 1/3 + 1/10 + 1/90`. -/
theorem erdosStraus_9 : ErdosStraus 9 := by
  refine ⟨3, 10, 90, by norm_num, by norm_num, by norm_num, ?_⟩
  norm_num

/-- Witness for `n = 49` (`n ≡ 9 (mod 20)` at `t = 1`):
    `4/49 = 1/14 + 1/147 + 1/294`. -/
theorem erdosStraus_49 : ErdosStraus 49 := by
  refine ⟨14, 147, 294, by norm_num, by norm_num, by norm_num, ?_⟩
  norm_num

/-- Witness for `n = 129` (`n ≡ 9 (mod 20)` at `t = 3`):
    `4/129 = 1/43 + 1/258 + 1/258`. -/
theorem erdosStraus_129 : ErdosStraus 129 := by
  refine ⟨43, 258, 258, by norm_num, by norm_num, by norm_num, ?_⟩
  norm_num

/-- If `n ≡ 2 (mod 5)` and `n ≡ 2 (mod 3)`, the mod-3 family applies. -/
theorem erdosStraus_mod5_two_of_mod3_two {n : ℕ} (hn : 2 ≤ n)
    (_h5 : n ≡ 2 [MOD 5]) (h3 : n ≡ 2 [MOD 3]) : ErdosStraus n :=
  erdosStraus_mod3_two n hn h3

/-- If `n ≡ 2 (mod 5)` and `n ≡ 3 (mod 4)`, the mod-4 family applies. -/
theorem erdosStraus_mod5_two_of_mod4_three {n : ℕ} (hn : 3 ≤ n)
    (_h5 : n ≡ 2 [MOD 5]) (h4 : n ≡ 3 [MOD 4]) : ErdosStraus n :=
  erdosStraus_mod4_three n hn h4

/-- If `n ≡ 2 (mod 5)` and `n ≡ 5 (mod 8)`, the mod-8 family applies. -/
theorem erdosStraus_mod5_two_of_mod8_five (t : ℕ) (ht : 0 < t)
    (_h5 : (8 * t - 3) ≡ 2 [MOD 5]) (_h8 : (8 * t - 3) ≡ 5 [MOD 8]) :
    ErdosStraus (8 * t - 3) :=
  erdosStraus_mod8_five t ht

/-- If `n ≡ 3 (mod 5)` and `n ≡ 3 (mod 4)`, the mod-4 family applies. -/
theorem erdosStraus_mod5_three_of_mod4_three {n : ℕ} (hn : 3 ≤ n)
    (_h5 : n ≡ 3 [MOD 5]) (h4 : n ≡ 3 [MOD 4]) : ErdosStraus n :=
  erdosStraus_mod4_three n hn h4

/-- If `n ≡ 3 (mod 7)` and `n ≡ 3 (mod 4)`, the mod-4 family applies. -/
theorem erdosStraus_mod7_three_of_mod4_three {n : ℕ} (hn : 3 ≤ n)
    (_h7 : n ≡ 3 [MOD 7]) (h4 : n ≡ 3 [MOD 4]) : ErdosStraus n :=
  erdosStraus_mod4_three n hn h4

/-- If `n ≡ 5 (mod 7)` and `n ≡ 5 (mod 8)`, the mod-8 family applies. -/
theorem erdosStraus_mod7_five_of_mod8_five (t : ℕ) (ht : 0 < t)
    (_h7 : (8 * t - 3) ≡ 5 [MOD 7]) (_h8 : (8 * t - 3) ≡ 5 [MOD 8]) :
    ErdosStraus (8 * t - 3) :=
  erdosStraus_mod8_five t ht

/-- If `n ≡ 6 (mod 7)` and `n ≡ 3 (mod 4)`, the mod-4 family applies. -/
theorem erdosStraus_mod7_six_of_mod4_three {n : ℕ} (hn : 3 ≤ n)
    (_h7 : n ≡ 6 [MOD 7]) (h4 : n ≡ 3 [MOD 4]) : ErdosStraus n :=
  erdosStraus_mod4_three n hn h4

/-- If `n ≡ 2 (mod 5)` and `n ≡ 1 (mod 24)`, Salez's `120t - 23` family applies. -/
theorem erdosStraus_mod5_two_of_salez120 (t : ℕ) (ht : 0 < t)
    (_h5 : (120 * t - 23) ≡ 2 [MOD 5]) (_h24 : (120 * t - 23) ≡ 1 [MOD 24]) :
    ErdosStraus (120 * t - 23) :=
  erdosStraus_salez_120t23 t ht

/-- If `n ≡ 1 (mod 3)` and `n ≡ 2 (mod 5)`, Salez's `120t - 23` family applies. -/
theorem erdosStraus_mod5_two_of_salez120_mod3 (t : ℕ) (ht : 0 < t)
    (_h5 : (120 * t - 23) ≡ 2 [MOD 5]) (_h3 : (120 * t - 23) ≡ 1 [MOD 3]) :
    ErdosStraus (120 * t - 23) :=
  erdosStraus_salez_120t23 t ht

/-- If `n ≡ 4 (mod 5)` and `n ≡ 5 (mod 7)`, Mordell's `56t + 33` family applies. -/
theorem erdosStraus_mod5_four_of_mordell56 (t : ℕ)
    (_h5 : (56 * t + 33) ≡ 4 [MOD 5]) (_h7 : (56 * t + 33) ≡ 5 [MOD 7]) :
    ErdosStraus (56 * t + 33) :=
  erdosStraus_mordell_56t33 t

/-- If `n ≡ 5 (mod 7)` and `n ≡ 1 (mod 8)`, Mordell's `56t + 33` family applies. -/
theorem erdosStraus_mod7_five_of_mordell56 (t : ℕ)
    (_h7 : (56 * t + 33) ≡ 5 [MOD 7]) (_h8 : (56 * t + 33) ≡ 1 [MOD 8]) :
    ErdosStraus (56 * t + 33) :=
  erdosStraus_mordell_56t33 t

/-- If `n ≡ 4 (mod 5)` and `n ≡ 1 (mod 8)`, Mordell's `56t + 33` family applies. -/
theorem erdosStraus_mod5_four_of_mordell56_mod8 (t : ℕ)
    (_h5 : (56 * t + 33) ≡ 4 [MOD 5]) (_h8 : (56 * t + 33) ≡ 1 [MOD 8]) :
    ErdosStraus (56 * t + 33) :=
  erdosStraus_mordell_56t33 t

/-- If `n ≡ 1 (mod 15)` and `n = 56t + 33`, the Mordell family applies
    (e.g. `n = 201 = 56 · 3 + 33`). -/
theorem erdosStraus_mod15_one_of_mordell56 (t : ℕ)
    (_h15 : (56 * t + 33) ≡ 1 [MOD 15]) : ErdosStraus (56 * t + 33) :=
  erdosStraus_mordell_56t33 t

/-- If `n ≡ 9 (mod 20)` and `n = 9`, the base-case witness applies. -/
theorem erdosStraus_mod20_nine_base : ErdosStraus 9 :=
  erdosStraus_9

/-- If `n ≡ 9 (mod 20)` and `n = 49`, the piecewise witness applies. -/
theorem erdosStraus_mod20_nine_fortyNine : ErdosStraus 49 :=
  erdosStraus_49

/-- If `n ≡ 9 (mod 20)` and `n = 129`, the piecewise witness applies. -/
theorem erdosStraus_mod20_nine_oneTwentyNine : ErdosStraus 129 :=
  erdosStraus_129

end ErdosStraus
