/-
# Proposition 2.6 (`prop:alon-k-plus-one`): Alon's Bound at Powers of Two

For k ≥ 4 and |X| = 2^k, H(2^k) ≥ k + 1.

The proof combines pigeonhole on pairs, edge concentration, and the fiber bound.
-/
import Mathlib
import Qvanta.Combinatorics.ErdosHajnalThreshold.Defs
import Qvanta.Combinatorics.ErdosHajnalThreshold.FiberBound

open Finset

/-- Key exponential inequality: for k ≥ 4, k*(k-2) + 1 ≤ 2^k.
    Equivalently, 2^k - 1 ≥ k*(k-2). Used in Lemma 2.9 (`lem:induced-edges`), Case 2. -/
theorem exp_ineq (k : ℕ) (hk : 4 ≤ k) : k * (k - 2) + 1 ≤ 2 ^ k := by
  rcases k with ( _ | _ | _ | _ | k ) <;> simp +arith +decide at *;
  exact Nat.recOn k ( by norm_num ) fun n ihn => by norm_num [ Nat.pow_succ' ] at * ; nlinarith;

/-- For k ≥ 4, k/2 ≥ 2. -/
theorem half_ge_two (k : ℕ) (hk : 4 ≤ k) : 2 ≤ k / 2 := by
  grind

/-
**Pigeonhole on pairs**: some value z is hit by ≥ (n-1)/2 pairs under f.
-/
theorem pigeonhole_pairs {n : ℕ} (hn : 2 ≤ n)
    (f : Finset (Fin n) → Fin n) :
    ∃ z : Fin n,
      (n - 1) / 2 ≤ ((univ : Finset (Fin n)).powersetCard 2 |>.filter (fun P => f P = z)).card := by
  -- By the pigeonhole principle, since there are $n$ elements in the codomain and $n(n-1)/2$ pairs, at least one element in the codomain must be hit by at least $(n-1)/2$ pairs.
  have h_pigeonhole : ∑ z : Fin n, Finset.card (Finset.filter (fun P => f P = z) (Finset.powersetCard 2 (Finset.univ : Finset (Fin n)))) = Nat.choose n 2 := by
    simp +decide only [card_filter];
    rw [ Finset.sum_comm ] ; aesop;
  contrapose! h_pigeonhole;
  refine' ne_of_lt ( lt_of_lt_of_le ( Finset.sum_lt_sum_of_nonempty ( Finset.univ_nonempty_iff.mpr ⟨ ⟨ 0, by linarith ⟩ ⟩ ) fun x hx => h_pigeonhole x ) _ ) ; simp +arith +decide [ Nat.choose_two_right ];
  rw [ Nat.le_div_iff_mul_le ] <;> nlinarith [ Nat.div_mul_le_self ( n - 1 ) 2, Nat.sub_add_cancel ( by linarith : 1 ≤ n ) ]

/-
**Edge concentration** (Lemma 2.9 (`lem:induced-edges`)).
For k ≥ 4, n = 2^k, if S is a set of ≥ (n-1)/2 two-element subsets of Fin n,
then there exists Y ⊆ Fin n with |Y| = k such that Y contains ≥ ⌊k/2⌋ elements of S
as subsets.
-/
set_option maxHeartbeats 400000 in
theorem edge_concentration {k : ℕ} (hk : 4 ≤ k)
    (S : Finset (Finset (Fin (2 ^ k))))
    (hS_pairs : ∀ P ∈ S, P.card = 2)
    (hS_size : (2 ^ k - 1) / 2 ≤ S.card) :
    ∃ Y : Finset (Fin (2 ^ k)),
      Y.card = k ∧ k / 2 ≤ (S.filter (fun P => P ⊆ Y)).card := by
  -- Case 2: Every vertex has degree ≤ t-1
  by_cases h_case2 : ∀ v : Fin (2 ^ k), ((S.filter (fun P => v ∈ P)).card ≤ k / 2 - 1);
  · -- Let M be a maximal collection of pairwise disjoint pairs from S.
    obtain ⟨M, hM⟩ : ∃ M : Finset (Finset (Fin (2 ^ k))), M ⊆ S ∧ (∀ P ∈ M, P.card = 2) ∧ (∀ P ∈ M, ∀ Q ∈ M, P ≠ Q → P ∩ Q = ∅) ∧ (∀ P ∈ S, ∃ Q ∈ M, P ∩ Q ≠ ∅) := by
      -- By definition of maximality, such an M exists.
      obtain ⟨M, hM⟩ : ∃ M : Finset (Finset (Fin (2 ^ k))), M ⊆ S ∧ (∀ P ∈ M, P.card = 2) ∧ (∀ P ∈ M, ∀ Q ∈ M, P ≠ Q → P ∩ Q = ∅) ∧ ∀ N : Finset (Finset (Fin (2 ^ k))), N ⊆ S → (∀ P ∈ N, P.card = 2) → (∀ P ∈ N, ∀ Q ∈ N, P ≠ Q → P ∩ Q = ∅) → M.card ≥ N.card := by
        have h_max : ∃ M ∈ Finset.filter (fun N => (∀ P ∈ N, P.card = 2) ∧ (∀ P ∈ N, ∀ Q ∈ N, P ≠ Q → P ∩ Q = ∅)) (Finset.powerset S), ∀ N ∈ Finset.filter (fun N => (∀ P ∈ N, P.card = 2) ∧ (∀ P ∈ N, ∀ Q ∈ N, P ≠ Q → P ∩ Q = ∅)) (Finset.powerset S), M.card ≥ N.card := by
          exact Finset.exists_max_image _ _ ⟨ ∅, by aesop ⟩;
        grind;
      refine' ⟨ M, hM.1, hM.2.1, hM.2.2.1, fun P hP => _ ⟩;
      contrapose! hM;
      refine' fun hM₁ hM₂ hM₃ => ⟨ Insert.insert P M, _, _, _, _ ⟩ <;> simp_all +decide [ Finset.subset_iff ];
      · exact fun Q hQ hQP => by rw [ Finset.inter_comm, hM Q hQ ] ;
      · rw [ Finset.card_insert_of_notMem ] ; aesop;
        intro h; specialize hM P h; specialize hS_pairs P hP; aesop;
    -- Since M is maximal, every pair in S intersects some pair in M, so the 2m vertices of M form a vertex cover.
    have h_vertex_cover : S.card ≤ 2 * M.card * (k / 2 - 1) := by
      have h_vertex_cover : S.card ≤ ∑ v ∈ M.biUnion id, ((S.filter (fun P => v ∈ P)).card) := by
        have h_vertex_cover : ∀ P ∈ S, ∃ v ∈ M.biUnion id, v ∈ P := by
          grind;
        have h_vertex_cover : S ⊆ Finset.biUnion (M.biUnion id) (fun v => Finset.filter (fun P => v ∈ P) S) := by
          intro P hP; specialize h_vertex_cover P hP; aesop;
        exact le_trans ( Finset.card_le_card h_vertex_cover ) ( Finset.card_biUnion_le );
      refine le_trans h_vertex_cover <| le_trans ( Finset.sum_le_sum fun x hx => h_case2 x ) ?_;
      simp +arith +decide [ mul_assoc, mul_comm, mul_left_comm, Finset.card_biUnion, hM.2.1 ];
      rw [ Finset.card_biUnion ];
      · simp +arith +decide [ mul_assoc, mul_comm, mul_left_comm, Finset.sum_congr rfl hM.2.1 ];
      · exact fun x hx y hy hxy => Finset.disjoint_iff_inter_eq_empty.mpr ( hM.2.2.1 x hx y hy hxy );
    -- Since $|S| \geq \frac{2^k - 1}{2}$, we have $2 * M.card * (k / 2 - 1) \geq \frac{2^k - 1}{2}$.
    have h_card_M : M.card ≥ k / 2 := by
      have := exp_ineq k hk;
      rcases k with ( _ | _ | k ) <;> simp_all +decide;
      rw [ Nat.div_le_iff_le_mul_add_pred ] at hS_size <;> norm_num at *;
      nlinarith [ Nat.div_mul_le_self ( k + 1 + 1 ) 2, Nat.sub_add_cancel ( show 1 ≤ ( k + 1 + 1 ) / 2 from Nat.div_pos ( by linarith ) zero_lt_two ) ];
    -- Take t pairs from M (they are pairwise disjoint). Their 2t endpoints plus k-2t additional vertices form Y with |Y| = k and ≥ t pairs from S inside Y.
    obtain ⟨T, hT⟩ : ∃ T : Finset (Finset (Fin (2 ^ k))), T ⊆ M ∧ T.card = k / 2 ∧ (∀ P ∈ T, P.card = 2) ∧ (∀ P ∈ T, ∀ Q ∈ T, P ≠ Q → P ∩ Q = ∅) := by
      exact Exists.elim ( Finset.exists_subset_card_eq h_card_M ) fun T hT => ⟨ T, hT.1, hT.2, fun P hP => hM.2.1 P ( hT.1 hP ), fun P hP Q hQ hPQ => hM.2.2.1 P ( hT.1 hP ) Q ( hT.1 hQ ) hPQ ⟩;
    -- Let Y be the union of the elements in T and k - 2 * (k / 2) additional vertices.
    obtain ⟨Y, hY⟩ : ∃ Y : Finset (Fin (2 ^ k)), Y.card = k ∧ (T.biUnion id) ⊆ Y := by
      have h_card_T : (T.biUnion id).card = 2 * (k / 2) := by
        rw [ Finset.card_biUnion ];
        · simp_all +decide [ mul_comm ];
        · exact fun x hx y hy hxy => Finset.disjoint_iff_inter_eq_empty.mpr ( hT.2.2.2 x hx y hy hxy );
      have h_card_Y : ∃ Y : Finset (Fin (2 ^ k)), Y.card = k - 2 * (k / 2) ∧ Disjoint (T.biUnion id) Y := by
        have h_card_Y : (Finset.univ \ (T.biUnion id)).card ≥ k - 2 * (k / 2) := by
          rw [ Finset.card_sdiff ] ; norm_num [ h_card_T ];
          rw [ Nat.sub_add_cancel ];
          · exact le_of_lt ( Nat.recOn k ( by norm_num ) fun n ihn => by rw [ pow_succ' ] ; linarith [ Nat.one_le_pow n 2 zero_lt_two ] );
          · exact le_trans ( Nat.mul_div_le _ _ ) ( by exact Nat.le_of_lt ( Nat.recOn k ( by norm_num ) fun n ihn => by norm_num [ Nat.pow_succ' ] at * ; linarith ) );
        obtain ⟨ Y, hY ⟩ := Finset.exists_subset_card_eq h_card_Y;
        exact ⟨ Y, hY.2, Finset.disjoint_left.mpr fun x hx₁ hx₂ => Finset.mem_sdiff.mp ( hY.1 hx₂ ) |>.2 hx₁ ⟩;
      obtain ⟨ Y, hY₁, hY₂ ⟩ := h_card_Y; use T.biUnion id ∪ Y; simp_all +decide [ Finset.card_union_of_disjoint ] ;
      rw [ Nat.add_sub_of_le ( by linarith [ Nat.div_mul_le_self k 2 ] ) ];
    use Y;
    exact ⟨ hY.1, by rw [ ← hT.2.1 ] ; exact Finset.card_le_card fun x hx => Finset.mem_filter.mpr ⟨ hM.1 ( hT.1 hx ), Finset.subset_biUnion_of_mem id hx |> Finset.Subset.trans <| hY.2 ⟩ ⟩;
  · obtain ⟨ v, hv ⟩ := not_forall.mp h_case2;
    -- Choose t pairs containing v; they give t neighbors w₁,...,wₜ. Take Y = {v, w₁,...,wₜ} ∪ S' where S' fills up to k vertices (possible since 2^k ≥ k).
    obtain ⟨neighbors, h_neighbors⟩ : ∃ neighbors : Finset (Fin (2 ^ k)), neighbors.card = k / 2 ∧ ∀ w ∈ neighbors, w ≠ v ∧ {v, w} ∈ S := by
      have h_neighbors : Finset.card (Finset.biUnion (Finset.filter (fun P => v ∈ P) S) (fun P => P.erase v)) ≥ k / 2 := by
        rw [ Finset.card_biUnion ];
        · rw [ Finset.sum_congr rfl fun x hx => by rw [ Finset.card_erase_of_mem ( Finset.mem_filter.mp hx |>.2 ), hS_pairs x ( Finset.mem_filter.mp hx |>.1 ) ] ] ; norm_num ; omega;
        · intros P hP Q hQ hPQ; simp_all +decide [ Finset.disjoint_left ] ;
          intro a ha₁ ha₂ ha₃; have := Finset.card_eq_two.mp ( hS_pairs P hP.1 ) ; have := Finset.card_eq_two.mp ( hS_pairs Q hQ.1 ) ; simp_all +decide [ Finset.ext_iff ] ;
          grind;
      obtain ⟨ neighbors, h_neighbors ⟩ := Finset.exists_subset_card_eq h_neighbors;
      use neighbors;
      simp_all +decide [ Finset.subset_iff ];
      intro w hw; obtain ⟨ a, ha₁, ha₂, ha₃ ⟩ := h_neighbors.1 hw; have := hS_pairs a ha₁.1; simp_all +decide [ Finset.card_eq_two ] ;
      convert ha₁.1 using 1 ; rw [ show a = { v, w } from by obtain ⟨ x, y, hxy, rfl ⟩ := hS_pairs a ha₁.1; aesop ];
    -- Take Y = {v, w₁,...,wₜ} ∪ S' where S' fills up to k vertices (possible since 2^k ≥ k).
    obtain ⟨S', hS'⟩ : ∃ S' : Finset (Fin (2 ^ k)), S' ∩ ({v} ∪ neighbors) = ∅ ∧ S'.card = k - (1 + k / 2) := by
      have h_card : (Finset.univ \ ({v} ∪ neighbors)).card ≥ k - (1 + k / 2) := by
        simp_all +decide [ Finset.card_sdiff, Finset.subset_iff ];
        rw [ Finset.card_insert_of_notMem ( fun h => by have := h_neighbors.2 v h; aesop ), h_neighbors.1 ];
        exact le_of_not_gt fun h => by have := Nat.sub_add_cancel ( show k / 2 + 1 ≤ 2 ^ k from by linarith [ Nat.div_mul_le_self k 2, show 2 ^ k ≥ k + 1 from Nat.recOn k ( by norm_num ) fun n ihn => by rw [ pow_succ' ] ; linarith [ ihn, Nat.one_le_pow n 2 zero_lt_two ] ] ) ; linarith [ Nat.div_mul_le_self k 2, show 2 ^ k ≥ k + 1 from Nat.recOn k ( by norm_num ) fun n ihn => by rw [ pow_succ' ] ; linarith [ ihn, Nat.one_le_pow n 2 zero_lt_two ] ] ;
      obtain ⟨ S', hS' ⟩ := Finset.exists_subset_card_eq h_card;
      exact ⟨ S', Finset.disjoint_iff_inter_eq_empty.mp ( Finset.disjoint_left.mpr fun x hx hx' => Finset.mem_sdiff.mp ( hS'.1 hx ) |>.2 hx' ), hS'.2 ⟩;
    refine' ⟨ { v } ∪ neighbors ∪ S', _, _ ⟩ <;> simp_all +decide [ Finset.subset_iff ];
    · rw [ Finset.card_insert_of_notMem, Finset.card_union_of_disjoint ] <;> simp_all +decide [ Finset.disjoint_iff_inter_eq_empty ];
      · omega;
      · grind;
      · exact ⟨ fun h => h_neighbors.2 v h |>.1 rfl, fun h => Finset.notMem_empty v <| hS'.1 ▸ Finset.mem_inter_of_mem h ( Finset.mem_insert_self _ _ ) ⟩;
    · refine' le_trans _ ( Finset.card_mono <| show Finset.image ( fun w => { v, w } ) neighbors ⊆ { P ∈ S | ∀ ⦃x : Fin ( 2 ^ k ) ⦄, x ∈ P → x = v ∨ x ∈ neighbors ∨ x ∈ S' } from _ );
      · rw [ Finset.card_image_of_injOn ];
        · linarith;
        · intro w hw w' hw' h; simp_all +decide [ Finset.ext_iff ] ;
          cases h w ; cases h w' ; aesop;
      · grind

/-
**Proposition 2.6 (`prop:alon-k-plus-one`)** (Alon's bound, existential form).
For k ≥ 4 and n = 2^k, every f admits Y ⊆ X with |Y| = k and Imf(Y) ≠ X.
-/
theorem alon_bound_exists {k : ℕ} (hk : 4 ≤ k)
    (f : Finset (Fin (2 ^ k)) → Fin (2 ^ k)) :
    ∃ Y : Finset (Fin (2 ^ k)), Y.card = k ∧ subsetImage f Y ≠ univ := by
  -- Use pigeonhole_pairs to get z and a set of pairs S mapping to z with |S| ≥ (2^k - 1)/2.
  obtain ⟨z, S, hS⟩ : ∃ z : Fin (2^k), ∃ S : Finset (Finset (Fin (2^k))), (∀ P ∈ S, P.card = 2) ∧ (2^k - 1) / 2 ≤ S.card ∧ ∀ P ∈ S, f P = z := by
    obtain ⟨ z, hz ⟩ := pigeonhole_pairs ( show 2 ≤ 2 ^ k from le_trans ( by decide ) ( pow_le_pow_right₀ ( by decide ) hk ) ) f;
    exact ⟨ z, _, fun P hP => Finset.mem_powersetCard.mp ( Finset.mem_filter.mp hP |>.1 ) |>.2, hz, fun P hP => Finset.mem_filter.mp hP |>.2 ⟩;
  obtain ⟨Y, hY⟩ : ∃ Y : Finset (Fin (2 ^ k)), Y.card = k ∧ k / 2 ≤ (S.filter (fun P => P ⊆ Y)).card := by
    apply edge_concentration hk S hS.left hS.right.left;
  -- Apply fiber_bound with U = Y.powerset, φ = f restricted to P(Y), S = the t pairs, c = z.
  have h_fiber_bound : (Y.powerset.image f).card ≤ Y.powerset.card - (S.filter (fun P => P ⊆ Y)).card + 1 := by
    apply fiber_bound;
    grind;
    exacts [ Finset.card_pos.mp ( by linarith [ Nat.div_add_mod k 2, Nat.mod_lt k two_pos ] ), fun u hu => hS.2.2 u ( Finset.mem_filter.mp hu |>.1 ) ];
  refine' ⟨ Y, hY.1, _ ⟩;
  intro h;
  simp_all +decide [ subsetImage ];
  grind

/-- **Proposition 2.6 (`prop:alon-k-plus-one`)** (Alon's bound).
For k ≥ 4 and n = 2^k, no f can cover at threshold k. -/
theorem alon_bound {k : ℕ} (hk : 4 ≤ k)
    (f : Finset (Fin (2 ^ k)) → Fin (2 ^ k)) :
    ¬ coversAtThreshold f k := by
  obtain ⟨ Y, hY₁, hY₂ ⟩ := alon_bound_exists hk f; exact fun h => hY₂ ( h Y ( by linarith ) ) ;

/-- **Proposition 2.6 (`prop:alon-k-plus-one`)** (threshold form).
For k ≥ 4, threshold k is not achievable for n = 2^k. -/
theorem not_achievable_pow2_k {k : ℕ} (hk : 4 ≤ k) :
    ¬ achievable (2 ^ k) k := by
  exact fun ⟨ f, hf ⟩ => alon_bound hk f hf