import Mathlib
import Qvanta.NumberTheory.ErdosStraus.ErdosStraus
import Qvanta.NumberTheory.ErdosStraus.ErdosStrausAnalysis
import Qvanta.NumberTheory.ErdosStraus.ErdosStrausParametric

/-!
The three results of the Erdős–Straus paper that were previously proved on paper only:

* `ErdosStraus.of_primes_le`: the second half of the search reduction
  (`cor:search`): if `ES(p)` for every prime `p ≤ B`, then `ES(n)` for `2 ≤ n ≤ B`.
* `ErdosStraus.crt_ext`: the extended dispatch (`thm:crt-ext`): every `n ≥ 2` with
  `n ≡ 2 (mod 5)` or `n ≡ 3, 5, 6 (mod 7)` satisfies `ES(n)`, by the families
  already proved in `ErdosStrausParametric.lean` or by lifting `ES(3)`.
* `ErdosStraus.LM_nogo_A`, `ErdosStraus.LM_nogo_B`: the `(L, M)` no-go theorem
  (`thm:mordell-nogo`) for Mordell's six residues modulo `840`.
* `ErdosStraus.LM_nogo_C`, `ErdosStraus.LM_nogo_D`: the same for the two other witness
  shapes (`rem:nogo-other`).
-/

namespace ErdosStraus

/-- Search reduction, second half: `ES(p)` for every prime `p ≤ B` gives `ES(n)` for every
`2 ≤ n ≤ B`. -/
theorem of_primes_le {B : ℕ} (h : ∀ p : ℕ, p.Prime → p ≤ B → ErdosStraus p) :
    ∀ n : ℕ, 2 ≤ n → n ≤ B → ErdosStraus n := by
  intro n hn hnB
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  obtain ⟨k, hk⟩ := Nat.minFac_dvd n
  have hk0 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hES := (h _ hp ((Nat.minFac_le (by omega)).trans hnB)).mul_left hk0
  rwa [mul_comm, ← hk] at hES

/-- Extended dispatch: every `n ≥ 2` with `n ≡ 2 (mod 5)` or `n ≡ 3, 5, 6 (mod 7)` satisfies
`ES(n)`, using only the Lean families and the lift of `ES(3)`. -/
theorem crt_ext (n : ℕ) (hn : 2 ≤ n)
    (hres : n % 5 = 2 ∨ n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6) : ErdosStraus n := by
  -- even `n`
  by_cases h2 : n % 2 = 0
  · exact erdosStraus_of_even hn (Nat.even_iff.mpr h2)
  -- `n ≡ 2 (mod 3)`
  by_cases h3 : n % 3 = 2
  · exact erdosStraus_mod3_two n hn h3
  -- `n ≡ 0 (mod 3)`: lift `ES(3)`
  by_cases h30 : n % 3 = 0
  · obtain ⟨k, rfl⟩ : ∃ k, n = k * 3 := ⟨n / 3, by omega⟩
    exact erdosStraus_3.mul_left (by omega)
  -- `n ≡ 3 (mod 4)`
  by_cases h4 : n % 4 = 3
  · exact erdosStraus_mod4_three n (by omega) h4
  -- `n ≡ 5 (mod 8)`
  by_cases h8 : n % 8 = 5
  · obtain ⟨t, rfl⟩ : ∃ t, n = 8 * t - 3 := ⟨(n + 3) / 8, by omega⟩
    exact erdosStraus_mod8_five t (by omega)
  -- the remaining `n` are `≡ 1 (mod 24)`
  have h24 : n % 24 = 1 := by omega
  clear h2 h3 h30 h4 h8
  rcases hres with h | h | h | h
  · have ht : n = 120 * ((n + 23) / 120) - 23 := by omega
    rw [ht]; exact erdosStraus_salez_120t23 _ (by omega)
  · have ht : n = 56 * (n / 56) + 17 := by omega
    rw [ht]; exact erdosStraus_56t17 _
  · have ht : n = 56 * (n / 56) + 33 := by omega
    rw [ht]; exact erdosStraus_mordell_56t33 _
  · have ht : n = 168 * (n / 168) + 97 := by omega
    rw [ht]; exact erdosStraus_168t97 _

/-- Positivity of `c t + d` for all large `t` forces `c ≥ 0`, and `d > 0` if `c = 0`. -/
private lemma eventually_pos {c d : ℤ} (h : ∃ T : ℤ, ∀ t ≥ T, 0 < c * t + d) :
    0 ≤ c ∧ (c = 0 → 0 < d) := by
  obtain ⟨T, hT⟩ := h
  refine ⟨?_, ?_⟩
  · by_contra hc
    have := hT (|T| + |d| + 1) (by linarith [le_abs_self T, abs_nonneg d])
    nlinarith [le_abs_self d, abs_nonneg T, abs_nonneg d]
  · rintro rfl
    simpa using hT T le_rfl

/-- Mordell's six exceptional residues modulo `840`. -/
def mordellResidues : Finset ℤ := {1, 121, 169, 289, 361, 529}

/-- No-go, Variant A (`16LM = 2Mn + 2n + 4`): no linear `L = at + b`, `M = ct + d`, positive
for all large `t`, satisfies the key identity with `n = 840t + r` for a Mordell residue `r`. -/
theorem LM_nogo_A {r a b c d : ℤ} (hr : r ∈ mordellResidues)
    (hpos : ∃ T : ℤ, ∀ t ≥ T, 0 < a * t + b ∧ 0 < c * t + d)
    (hid : ∀ t : ℤ, 16 * (a * t + b) * (c * t + d) =
      2 * (c * t + d) * (840 * t + r) + 2 * (840 * t + r) + 4) : False := by
  obtain ⟨hc, hc0⟩ := eventually_pos (c := c) (d := d)
    (hpos.imp fun _ h t ht => (h t ht).2)
  have e0 := hid 0
  have e1 := hid 1
  have e2 := hid (-1)
  have k2' : 32 * (c * (a - 105)) = 0 := by linear_combination e1 + e2 - 2 * e0
  have k2 : c * (a - 105) = 0 := by linarith
  have k1 : 32 * (a * d + b * c) = 4 * c * r + 3360 * d + 3360 := by
    linear_combination e1 - e2
  have k0' : 2 * (d * (8 * b - r)) = 2 * (r + 2) := by linear_combination e0
  have k0 : d * (8 * b - r) = r + 2 := by linarith
  simp only [mordellResidues, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hc.lt_or_eq with hc | rfl
  · have ha : a = 105 := by
      have := mul_eq_zero.mp k2; omega
    subst ha
    have kD : c * (8 * b - r) = 840 := by linarith
    have hD : 0 < 8 * b - r := by nlinarith
    have h840 : 8 * b - r ∣ 840 := ⟨c, by linarith [kD]⟩
    have hr2 : 8 * b - r ∣ r + 2 := ⟨d, by linarith [k0]⟩
    have h3 : 8 * b - r ∣ 3 := by
      have := Int.dvd_coe_gcd h840 hr2
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at this <;> exact this
    have := Int.le_of_dvd (by norm_num) h3
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have hd := hc0 rfl
    have kd : d * (a - 105) = 105 := by linarith
    have h105 : d ∣ 105 := ⟨a - 105, kd.symm⟩
    have hr2 : d ∣ r + 2 := ⟨8 * b - r, k0.symm⟩
    have h3 : d ∣ 3 := by
      have := Int.dvd_coe_gcd h105 hr2
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at this <;> exact this
    have := Int.le_of_dvd (by norm_num) h3
    interval_cases d <;> rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- No-go, Variant B (`16LM = 2Mn + 4n + 2`), as `LM_nogo_A`. -/
theorem LM_nogo_B {r a b c d : ℤ} (hr : r ∈ mordellResidues)
    (hpos : ∃ T : ℤ, ∀ t ≥ T, 0 < a * t + b ∧ 0 < c * t + d)
    (hid : ∀ t : ℤ, 16 * (a * t + b) * (c * t + d) =
      2 * (c * t + d) * (840 * t + r) + 4 * (840 * t + r) + 2) : False := by
  obtain ⟨hc, hc0⟩ := eventually_pos (c := c) (d := d)
    (hpos.imp fun _ h t ht => (h t ht).2)
  have e0 := hid 0
  have e1 := hid 1
  have e2 := hid (-1)
  have k2' : 32 * (c * (a - 105)) = 0 := by linear_combination e1 + e2 - 2 * e0
  have k2 : c * (a - 105) = 0 := by linarith
  have k1 : 32 * (a * d + b * c) = 4 * c * r + 3360 * d + 6720 := by
    linear_combination e1 - e2
  have k0' : 2 * (d * (8 * b - r)) = 2 * (2 * r + 1) := by linear_combination e0
  have k0 : d * (8 * b - r) = 2 * r + 1 := by linarith
  simp only [mordellResidues, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hc.lt_or_eq with hc | rfl
  · have ha : a = 105 := by
      have := mul_eq_zero.mp k2; omega
    subst ha
    have kD : c * (8 * b - r) = 1680 := by linarith
    have hD : 0 < 8 * b - r := by nlinarith
    have h1680 : 8 * b - r ∣ 1680 := ⟨c, by linarith [kD]⟩
    have hr2 : 8 * b - r ∣ 2 * r + 1 := ⟨d, by linarith [k0]⟩
    have h3 : 8 * b - r ∣ 3 := by
      have := Int.dvd_coe_gcd h1680 hr2
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at this <;> exact this
    have := Int.le_of_dvd (by norm_num) h3
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have hd := hc0 rfl
    have kd : d * (a - 105) = 210 := by linarith
    have h210 : d ∣ 210 := ⟨a - 105, kd.symm⟩
    have hr2 : d ∣ 2 * r + 1 := ⟨8 * b - r, k0.symm⟩
    have h3 : d ∣ 3 := by
      have := Int.dvd_coe_gcd h210 hr2
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at this <;> exact this
    have := Int.le_of_dvd (by norm_num) h3
    interval_cases d <;> rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- The remark after the no-go theorem, first shape `(L, 2LM, 2LMn)`, key identity
`8LM = 2Mn + n + 1`: no linear `L`, `M`, positive for all large `t`, satisfies it with
`n = 840t + r` for a Mordell residue `r`. -/
theorem LM_nogo_C {r a b c d : ℤ} (hr : r ∈ mordellResidues)
    (hpos : ∃ T : ℤ, ∀ t ≥ T, 0 < a * t + b ∧ 0 < c * t + d)
    (hid : ∀ t : ℤ, 8 * (a * t + b) * (c * t + d) =
      2 * (c * t + d) * (840 * t + r) + (840 * t + r) + 1) : False := by
  obtain ⟨hc, hc0⟩ := eventually_pos (c := c) (d := d)
    (hpos.imp fun _ h t ht => (h t ht).2)
  have e0 := hid 0
  have e1 := hid 1
  have e2 := hid (-1)
  have k2' : 16 * (c * (a - 210)) = 0 := by linear_combination e1 + e2 - 2 * e0
  have k2 : c * (a - 210) = 0 := by linarith
  have k1 : 16 * (a * d + b * c) = 4 * c * r + 3360 * d + 1680 := by
    linear_combination e1 - e2
  have k0 : 2 * (d * (4 * b - r)) = r + 1 := by linear_combination e0
  simp only [mordellResidues, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hc.lt_or_eq with hc | rfl
  · have ha : a = 210 := by
      have := mul_eq_zero.mp k2; omega
    subst ha
    have kE : c * (4 * b - r) = 420 := by linarith
    have hE : 0 < 4 * b - r := by nlinarith
    have h420 : 4 * b - r ∣ 420 := ⟨c, by linarith [kE]⟩
    have hr1 : 4 * b - r ∣ r + 1 := ⟨2 * d, by linarith [k0]⟩
    have hg := Int.dvd_coe_gcd h420 hr1
    generalize hEdef : 4 * b - r = E at *
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hg <;>
      have := Int.le_of_dvd (by norm_num) hg <;> interval_cases E <;> omega
  · have hd := hc0 rfl
    have kd : d * (a - 210) = 105 := by linarith
    have h105 : d ∣ 105 := ⟨a - 210, kd.symm⟩
    have hr1 : d ∣ r + 1 := ⟨2 * (4 * b - r), by linarith [k0]⟩
    have hg := Int.dvd_coe_gcd h105 hr1
    generalize hEdef : 4 * b - r = E at *
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hg <;>
      have := Int.le_of_dvd (by norm_num) hg <;> interval_cases d <;> omega

/-- The remark after the no-go theorem, second shape `(2L, 4LM, 4LMn)`, key identity
`16LM = 2Mn + n + 1`, as `LM_nogo_C`. -/
theorem LM_nogo_D {r a b c d : ℤ} (hr : r ∈ mordellResidues)
    (hpos : ∃ T : ℤ, ∀ t ≥ T, 0 < a * t + b ∧ 0 < c * t + d)
    (hid : ∀ t : ℤ, 16 * (a * t + b) * (c * t + d) =
      2 * (c * t + d) * (840 * t + r) + (840 * t + r) + 1) : False := by
  obtain ⟨hc, hc0⟩ := eventually_pos (c := c) (d := d)
    (hpos.imp fun _ h t ht => (h t ht).2)
  have e0 := hid 0
  have e1 := hid 1
  have e2 := hid (-1)
  have k2' : 32 * (c * (a - 105)) = 0 := by linear_combination e1 + e2 - 2 * e0
  have k2 : c * (a - 105) = 0 := by linarith
  have k1 : 32 * (a * d + b * c) = 4 * c * r + 3360 * d + 1680 := by
    linear_combination e1 - e2
  have k0 : 2 * (d * (8 * b - r)) = r + 1 := by linear_combination e0
  simp only [mordellResidues, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hc.lt_or_eq with hc | rfl
  · have ha : a = 105 := by
      have := mul_eq_zero.mp k2; omega
    subst ha
    have kD : c * (8 * b - r) = 420 := by linarith
    have hD : 0 < 8 * b - r := by nlinarith
    have h420 : 8 * b - r ∣ 420 := ⟨c, by linarith [kD]⟩
    have hr1 : 8 * b - r ∣ r + 1 := ⟨2 * d, by linarith [k0]⟩
    have hg := Int.dvd_coe_gcd h420 hr1
    generalize hDdef : 8 * b - r = D at *
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hg <;>
      have := Int.le_of_dvd (by norm_num) hg <;> interval_cases D <;> omega
  · have kd : 2 * (d * (a - 105)) = 105 := by linarith
    generalize d * (a - 105) = x at kd
    omega

end ErdosStraus
