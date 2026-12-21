/-
# Erdős Problem #624: Definitions

We formalize the Erdős–Hajnal threshold H(n) and related concepts.

Let X be a finite set of size n. For f : 𝒫(X) → X and Y ⊆ X, define
  Imf(Y) := {f(A) : A ⊆ Y}.

H(n) is the least integer m for which there exists f : 𝒫(X) → X such that
Imf(Y) = X for every Y ⊆ X with |Y| ≥ m.
-/
import Mathlib

open Finset

/-- The image of f restricted to subsets of Y:
    Imf(Y) = {f(A) : A ⊆ Y} -/
def subsetImage {n : ℕ} (f : Finset (Fin n) → Fin n) (Y : Finset (Fin n)) : Finset (Fin n) :=
  Y.powerset.image f

/-- A function f : 𝒫(X) → X "covers at threshold m" if for every Y ⊆ X with |Y| ≥ m,
    we have Imf(Y) = X. -/
def coversAtThreshold {n : ℕ} (f : Finset (Fin n) → Fin n) (m : ℕ) : Prop :=
  ∀ Y : Finset (Fin n), m ≤ Y.card → subsetImage f Y = univ

/-- A threshold m is achievable for n if some f covers at threshold m. -/
def achievable (n m : ℕ) : Prop :=
  ∃ f : Finset (Fin n) → Fin n, coversAtThreshold f m
