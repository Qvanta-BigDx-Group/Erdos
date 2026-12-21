/-
# Lemma 2.8 (`lem:fiber`): Fiber Bound

If φ : U → T is a map from a finite set U, and there exist t distinct elements
u₁, ..., uₜ ∈ U all mapping to the same value, then |φ(U)| ≤ |U| - t + 1.
-/
import Mathlib

open Finset

/-
**Fiber bound** (Lemma 2.8, `lem:fiber`, in the paper).
If `S` is a subset of `U` with `|S| = t` elements all mapping to the same value under `φ`,
then `|image φ U| ≤ |U| - t + 1`.
-/
theorem fiber_bound {α β : Type*} [DecidableEq β] [Fintype α] [DecidableEq α]
    (U : Finset α) (φ : α → β) (S : Finset α) (c : β)
    (hS_sub : S ⊆ U) (hS_nonempty : S.Nonempty)
    (hS_map : ∀ u ∈ S, φ u = c) :
    (U.image φ).card ≤ U.card - S.card + 1 := by
  -- Let $U_0 = U \setminus S$, so $|U_0| = |U| - |S|$.
  set U0 := U \ S with hU0
  have hU0_card : U0.card = U.card - S.card := by
    grind +qlia;
  -- Every $u \in U$ satisfies $\varphi(u) \in \{c\} \cup \varphi(U_0)$, so $|\varphi(U)| \leq 1 + |\varphi(U_0)|$.
  have h_bound : (image φ U).card ≤ 1 + (image φ U0).card := by
    have h_bound : image φ U ⊆ {c} ∪ image φ U0 := by
      grind +locals;
    exact le_trans ( Finset.card_le_card h_bound ) ( Finset.card_union_le _ _ );
  exact h_bound.trans ( by rw [ add_comm, ← hU0_card ] ; exact Nat.add_le_add_right ( Finset.card_image_le ) _ )