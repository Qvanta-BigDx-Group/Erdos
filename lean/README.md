# Lean formalizations

This directory contains Lean formalizations of some results in this repository.
They are organized in a single library, `Qvanta`, with one directory per paper.

See the [Comparator README](ComparatorChallenges/README.md) for more information about how to verify the results.
The [formalization catalogue](formalization.yaml) lists the catalogued statements, and [`docs/`](docs/) describes the scope of the formalization for each paper.
[`visualization/Proof.html`](../visualization/Proof.html) draws each paper's declarations and dependencies as a surface, with the axioms and comparator challenge of each declaration; see [Two views of the proofs](../README.md#two-views-of-the-proofs).

## Contents

| Module | Paper |
| --- | --- |
| `Qvanta.NumberTheory.ErdosStraus` | [Structural reductions and parametric progress on the Erdős–Straus conjecture](../preprints/Structural-reductions-and-parametric-progress-on-the-Erdos-Straus-conjecture-December-21-2026/paper.pdf) ([scope](docs/001.md)) |
| `Qvanta.Combinatorics.ErdosHajnalThreshold` | [The Erdős–Hajnal threshold H(n)](../preprints/The-Erdos-Hajnal-threshold-H-n-December-21-2026/paper.pdf) ([scope](docs/002.md)) |

## Building

From this directory:

```sh
lake exe cache get
lake build
```

The only `sorry` warnings are the placeholders `H7_lower` and `H8_lower` in `Qvanta/Combinatorics/ErdosHajnalThreshold/SmallCases.lean`, for the SAT-certified lower bounds $H(7) > 3$ and $H(8) > 3$; $H(4) = H(5) = H(6) = 3$ and the upper bounds $H(7) \le 4$, $H(8) \le 4$ (`H7_upper`, `H8_upper`) are proved in Lean. Only `H7`, `H8` and the corollary `H7_H8_sharp` depend on them.
