/-
# Corollary 2.20 (`thm:window-lower`): window lower bound extending Alon's argument

For `k ≥ 4` and `2^k - ⌊k/2⌋ + 2 ≤ n ≤ 2^k` we have `H(n) ≥ k+1`, i.e.
threshold `k` is not achievable.  This contains Alon's `H(2^k) ≥ k+1` as the
endpoint `n = 2^k` and additionally covers non-powers `n ∈ {63,127,254,255,…}`.

The proof reuses, unchanged, the general-`n` infrastructure:
  * `pigeonhole_pairs`   (Qvanta.Combinatorics.ErdosHajnalThreshold.AlonBound)
  * `fiber_bound`        (Qvanta.Combinatorics.ErdosHajnalThreshold.FiberBound)
and replaces only the single `2^k`-specific lemma `edge_concentration` by the
general `edge_concentration_gen` below, whose proof is the same combinatorial
argument with the two power-of-two facts replaced by the explicit hypotheses
`k ≤ n` and `4·⌊k/2⌋·(⌊k/2⌋-1) ≤ n-1`.
-/
import Mathlib
import Qvanta.Combinatorics.ErdosHajnalThreshold.Defs
import Qvanta.Combinatorics.ErdosHajnalThreshold.FiberBound
import Qvanta.Combinatorics.ErdosHajnalThreshold.AlonBound

open Finset

/-- `k*k ≤ 2^k` for `k ≥ 4` (used to discharge the window arithmetic). -/
theorem sq_le_pow (k : ℕ) (hk : 4 ≤ k) : k * k ≤ 2 ^ k := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_or_ge m 4 with hm | hm
    · have hm3 : m = 3 := by omega
      subst hm3; norm_num
    · have ih' := ih hm
      rw [pow_succ]
      nlinarith [ih', hm]

set_option maxHeartbeats 1000000 in
/-- **Edge concentration, general `n`** (Lemma 2.19, `lem:induced-edges-gen`;
generalises `edge_concentration`).
A set `S` of ≥ `(n-1)/2` pairs in `Fin n`, with `4·⌊k/2⌋·(⌊k/2⌋-1) ≤ n-1` and
`k ≤ n`, has `≥ ⌊k/2⌋` of its pairs inside some `k`-set `Y`. -/
theorem edge_concentration_gen {n k : ℕ} (hk : 4 ≤ k) (hkn : k ≤ n)
    (hhyp : 4 * (k / 2) * (k / 2 - 1) ≤ n - 1)
    (S : Finset (Finset (Fin n)))
    (hS_pairs : ∀ P ∈ S, P.card = 2)
    (hS_size : (n - 1) / 2 ≤ S.card) :
    ∃ Y : Finset (Fin n),
      Y.card = k ∧ k / 2 ≤ (S.filter (fun P => P ⊆ Y)).card := by
  by_cases h_case2 : ∀ v : Fin n, ((S.filter (fun P => v ∈ P)).card ≤ k / 2 - 1)
  · -- Low-degree case: build a maximal matching M (a vertex cover).
    obtain ⟨M, hM⟩ : ∃ M : Finset (Finset (Fin n)), M ⊆ S ∧ (∀ P ∈ M, P.card = 2) ∧ (∀ P ∈ M, ∀ Q ∈ M, P ≠ Q → P ∩ Q = ∅) ∧ (∀ P ∈ S, ∃ Q ∈ M, P ∩ Q ≠ ∅) := by
      obtain ⟨M, hM⟩ : ∃ M : Finset (Finset (Fin n)), M ⊆ S ∧ (∀ P ∈ M, P.card = 2) ∧ (∀ P ∈ M, ∀ Q ∈ M, P ≠ Q → P ∩ Q = ∅) ∧ ∀ N : Finset (Finset (Fin n)), N ⊆ S → (∀ P ∈ N, P.card = 2) → (∀ P ∈ N, ∀ Q ∈ N, P ≠ Q → P ∩ Q = ∅) → M.card ≥ N.card := by
        have h_max : ∃ M ∈ Finset.filter (fun N => (∀ P ∈ N, P.card = 2) ∧ (∀ P ∈ N, ∀ Q ∈ N, P ≠ Q → P ∩ Q = ∅)) (Finset.powerset S), ∀ N ∈ Finset.filter (fun N => (∀ P ∈ N, P.card = 2) ∧ (∀ P ∈ N, ∀ Q ∈ N, P ≠ Q → P ∩ Q = ∅)) (Finset.powerset S), M.card ≥ N.card := by
          exact Finset.exists_max_image _ _ ⟨ ∅, by aesop ⟩
        grind
      refine' ⟨ M, hM.1, hM.2.1, hM.2.2.1, fun P hP => _ ⟩
      contrapose! hM
      refine' fun hM₁ hM₂ hM₃ => ⟨ Insert.insert P M, _, _, _, _ ⟩ <;> simp_all +decide [ Finset.subset_iff ]
      · exact fun Q hQ hQP => by rw [ Finset.inter_comm, hM Q hQ ]
      · rw [ Finset.card_insert_of_notMem ] ; aesop
        intro h; specialize hM P h; specialize hS_pairs P hP; aesop
    have h_vertex_cover : S.card ≤ 2 * M.card * (k / 2 - 1) := by
      have h_vertex_cover : S.card ≤ ∑ v ∈ M.biUnion id, ((S.filter (fun P => v ∈ P)).card) := by
        have h_vertex_cover : ∀ P ∈ S, ∃ v ∈ M.biUnion id, v ∈ P := by
          grind
        have h_vertex_cover : S ⊆ Finset.biUnion (M.biUnion id) (fun v => Finset.filter (fun P => v ∈ P) S) := by
          intro P hP; specialize h_vertex_cover P hP; aesop
        exact le_trans ( Finset.card_le_card h_vertex_cover ) ( Finset.card_biUnion_le )
      refine le_trans h_vertex_cover <| le_trans ( Finset.sum_le_sum fun x hx => h_case2 x ) ?_
      have hdisj : (M : Set (Finset (Fin n))).PairwiseDisjoint id := fun x hx y hy hxy =>
        Finset.disjoint_iff_inter_eq_empty.mpr (hM.2.2.1 x hx y hy hxy)
      rw [Finset.sum_const, smul_eq_mul, Finset.card_biUnion hdisj]
      simp only [id_eq]
      rw [Finset.sum_congr rfl hM.2.1, Finset.sum_const, smul_eq_mul, mul_comm M.card 2]
    -- The matching is large: |M| ≥ ⌊k/2⌋.
    have h_card_M : M.card ≥ k / 2 := by
      have ht : 2 ≤ k / 2 := half_ge_two k hk
      have hlow : 2 * (k / 2) * (k / 2 - 1) ≤ (n - 1) / 2 := by
        rw [Nat.le_div_iff_mul_le (by norm_num)]
        nlinarith [hhyp]
      by_contra hcon
      push_neg at hcon
      have hchain : (n - 1) / 2 ≤ 2 * M.card * (k / 2 - 1) := le_trans hS_size h_vertex_cover
      obtain ⟨u, hu⟩ : ∃ u, k / 2 = u + 1 := ⟨k / 2 - 1, by omega⟩
      have hu1 : k / 2 - 1 = u := by omega
      rw [hu1] at hlow hchain
      rw [hu] at hlow ht hcon
      nlinarith [hlow, hchain, hcon, ht]
    obtain ⟨T, hT⟩ : ∃ T : Finset (Finset (Fin n)), T ⊆ M ∧ T.card = k / 2 ∧ (∀ P ∈ T, P.card = 2) ∧ (∀ P ∈ T, ∀ Q ∈ T, P ≠ Q → P ∩ Q = ∅) := by
      exact Exists.elim ( Finset.exists_subset_card_eq h_card_M ) fun T hT => ⟨ T, hT.1, hT.2, fun P hP => hM.2.1 P ( hT.1 hP ), fun P hP Q hQ hPQ => hM.2.2.1 P ( hT.1 hP ) Q ( hT.1 hQ ) hPQ ⟩
    obtain ⟨Y, hY⟩ : ∃ Y : Finset (Fin n), Y.card = k ∧ (T.biUnion id) ⊆ Y := by
      have h_card_T : (T.biUnion id).card = 2 * (k / 2) := by
        rw [ Finset.card_biUnion ]
        · simp_all +decide [ mul_comm ]
        · exact fun x hx y hy hxy => Finset.disjoint_iff_inter_eq_empty.mpr ( hT.2.2.2 x hx y hy hxy )
      have h_card_Y : ∃ Y : Finset (Fin n), Y.card = k - 2 * (k / 2) ∧ Disjoint (T.biUnion id) Y := by
        have h_sdiff : (Finset.univ \ (T.biUnion id)).card ≥ k - 2 * (k / 2) := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, h_card_T]
          omega
        obtain ⟨ Y, hY ⟩ := Finset.exists_subset_card_eq h_sdiff
        exact ⟨ Y, hY.2, Finset.disjoint_left.mpr fun x hx₁ hx₂ => Finset.mem_sdiff.mp ( hY.1 hx₂ ) |>.2 hx₁ ⟩
      obtain ⟨ Y, hY₁, hY₂ ⟩ := h_card_Y
      refine ⟨ T.biUnion id ∪ Y, ?_, Finset.subset_union_left ⟩
      rw [Finset.card_union_of_disjoint hY₂, h_card_T, hY₁]
      omega
    use Y
    exact ⟨ hY.1, by rw [ ← hT.2.1 ] ; exact Finset.card_le_card fun x hx => Finset.mem_filter.mpr ⟨ hM.1 ( hT.1 hx ), Finset.subset_biUnion_of_mem id hx |> Finset.Subset.trans <| hY.2 ⟩ ⟩
  · -- High-degree case: a vertex of degree ≥ ⌊k/2⌋.
    obtain ⟨ v, hv ⟩ := not_forall.mp h_case2
    obtain ⟨neighbors, h_neighbors⟩ : ∃ neighbors : Finset (Fin n), neighbors.card = k / 2 ∧ ∀ w ∈ neighbors, w ≠ v ∧ {v, w} ∈ S := by
      have h_neighbors : Finset.card (Finset.biUnion (Finset.filter (fun P => v ∈ P) S) (fun P => P.erase v)) ≥ k / 2 := by
        rw [ Finset.card_biUnion ]
        · rw [ Finset.sum_congr rfl fun x hx => by rw [ Finset.card_erase_of_mem ( Finset.mem_filter.mp hx |>.2 ), hS_pairs x ( Finset.mem_filter.mp hx |>.1 ) ] ] ; norm_num ; omega
        · intros P hP Q hQ hPQ; simp_all +decide [ Finset.disjoint_left ]
          intro a ha₁ ha₂ ha₃; have := Finset.card_eq_two.mp ( hS_pairs P hP.1 ) ; have := Finset.card_eq_two.mp ( hS_pairs Q hQ.1 ) ; simp_all +decide [ Finset.ext_iff ]
          grind
      obtain ⟨ neighbors, h_neighbors ⟩ := Finset.exists_subset_card_eq h_neighbors
      use neighbors
      simp_all +decide [ Finset.subset_iff ]
      intro w hw; obtain ⟨ a, ha₁, ha₂, ha₃ ⟩ := h_neighbors.1 hw; have := hS_pairs a ha₁.1; simp_all +decide [ Finset.card_eq_two ]
      convert ha₁.1 using 1 ; rw [ show a = { v, w } from by obtain ⟨ x, y, hxy, rfl ⟩ := hS_pairs a ha₁.1; aesop ]
    obtain ⟨S', hS'⟩ : ∃ S' : Finset (Fin n), S' ∩ ({v} ∪ neighbors) = ∅ ∧ S'.card = k - (1 + k / 2) := by
      have hv_not : v ∉ neighbors := fun h => (h_neighbors.2 v h).1 rfl
      have hvun : ({v} ∪ neighbors).card = 1 + k / 2 := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_left.mpr hv_not),
          Finset.card_singleton, h_neighbors.1]
      have h_card : (Finset.univ \ ({v} ∪ neighbors)).card ≥ k - (1 + k / 2) := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hvun]
        omega
      obtain ⟨ S', hS' ⟩ := Finset.exists_subset_card_eq h_card
      exact ⟨ S', Finset.disjoint_iff_inter_eq_empty.mp ( Finset.disjoint_left.mpr fun x hx hx' => Finset.mem_sdiff.mp ( hS'.1 hx ) |>.2 hx' ), hS'.2 ⟩
    refine' ⟨ { v } ∪ neighbors ∪ S', _, _ ⟩ <;> simp_all +decide [ Finset.subset_iff ]
    · rw [ Finset.card_insert_of_notMem, Finset.card_union_of_disjoint ] <;> simp_all +decide [ Finset.disjoint_iff_inter_eq_empty ]
      · omega
      · grind
      · exact ⟨ fun h => h_neighbors.2 v h |>.1 rfl, fun h => Finset.notMem_empty v <| hS'.1 ▸ Finset.mem_inter_of_mem h ( Finset.mem_insert_self _ _ ) ⟩
    · refine' le_trans _ ( Finset.card_mono <| show Finset.image ( fun w => { v, w } ) neighbors ⊆ { P ∈ S | ∀ ⦃x : Fin n ⦄, x ∈ P → x = v ∨ x ∈ neighbors ∨ x ∈ S' } from _ )
      · rw [ Finset.card_image_of_injOn ]
        · linarith
        · intro w hw w' hw' h; simp_all +decide [ Finset.ext_iff ]
          cases h w ; cases h w' ; aesop
      · grind

/-- **Existence of a bad `k`-set in the window.**
For `n` in the window, every `f` admits `Y` with `|Y| = k` and `Imf(Y) ≠ X`. -/
theorem window_bad_set {n k : ℕ} (hk : 4 ≤ k)
    (hlo : 2 ^ k - k / 2 + 2 ≤ n) (hhi : n ≤ 2 ^ k)
    (f : Finset (Fin n) → Fin n) :
    ∃ Y : Finset (Fin n), Y.card = k ∧ subsetImage f Y ≠ univ := by
  have hk2k : k + k / 2 ≤ 2 ^ k := by
    have h := sq_le_pow k hk
    nlinarith [h, hk, Nat.div_le_self k 2]
  have hkn : k ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have key : 4 * (k / 2) * (k / 2 - 1) + 2 * k ≤ k * k := by
    obtain ⟨a, ha⟩ : ∃ a, k / 2 = a + 1 := ⟨k / 2 - 1, by omega⟩
    have ha1 : k / 2 - 1 = a := by omega
    rw [ha1, ha]
    rcases (show k = 2 * a + 2 ∨ k = 2 * a + 3 from by omega) with rfl | rfl <;> nlinarith
  have hH1 : 4 * (k / 2) * (k / 2 - 1) + k / 2 ≤ 2 ^ k + 1 := by
    have hsq := sq_le_pow k hk
    omega
  have hhyp : 4 * (k / 2) * (k / 2 - 1) ≤ n - 1 := by omega
  obtain ⟨z, S, hSpairs, hScard, hSz⟩ :
      ∃ z : Fin n, ∃ S : Finset (Finset (Fin n)),
        (∀ P ∈ S, P.card = 2) ∧ (n - 1) / 2 ≤ S.card ∧ ∀ P ∈ S, f P = z := by
    obtain ⟨z, hz⟩ := pigeonhole_pairs hn2 f
    exact ⟨z, _, fun P hP => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hP).1).2, hz,
      fun P hP => (Finset.mem_filter.mp hP).2⟩
  obtain ⟨Y, hYcard, hYfilter⟩ := edge_concentration_gen hk hkn hhyp S hSpairs hScard
  have hsub : (S.filter (fun P => P ⊆ Y)) ⊆ Y.powerset :=
    fun P hP => Finset.mem_powerset.mpr (Finset.mem_filter.mp hP).2
  have hne : (S.filter (fun P => P ⊆ Y)).Nonempty := by
    have := half_ge_two k hk
    exact Finset.card_pos.mp (by omega)
  have h_fiber : (Y.powerset.image f).card ≤
      Y.powerset.card - (S.filter (fun P => P ⊆ Y)).card + 1 :=
    fiber_bound Y.powerset f (S.filter (fun P => P ⊆ Y)) z hsub hne
      (fun u hu => hSz u (Finset.mem_filter.mp hu).1)
  refine ⟨Y, hYcard, ?_⟩
  intro hcov
  have hcard : (Y.powerset.image f).card = n := by
    have h : subsetImage f Y = univ := hcov
    unfold subsetImage at h
    rw [h, Finset.card_univ, Fintype.card_fin]
  have hpow : Y.powerset.card = 2 ^ k := by rw [Finset.card_powerset, hYcard]
  have hFle : (S.filter (fun P => P ⊆ Y)).card ≤ 2 ^ k := by
    rw [← hpow]; exact Finset.card_le_card hsub
  omega

/-- **Window lower bound (Corollary 2.20, threshold form): `H(n) ≥ k+1`.**
For `k ≥ 4` and `2^k - ⌊k/2⌋ + 2 ≤ n ≤ 2^k`, threshold `k` is not achievable. -/
theorem window_lower_not_achievable {n k : ℕ} (hk : 4 ≤ k)
    (hlo : 2 ^ k - k / 2 + 2 ≤ n) (hhi : n ≤ 2 ^ k) :
    ¬ achievable n k := by
  rintro ⟨f, hf⟩
  obtain ⟨Y, hYcard, hYne⟩ := window_bad_set hk hlo hhi f
  exact hYne (hf Y hYcard.ge)

/-- Alon's bound `H(2^k) ≥ k+1` is the endpoint `n = 2^k` of the window. -/
example {k : ℕ} (hk : 4 ≤ k) : ¬ achievable (2 ^ k) k :=
  not_achievable_pow2_k hk
