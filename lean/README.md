# Lean formalizations

This directory contains Lean formalizations of some results in this repository.
They are organized in a single library, `Qvanta`, with one directory per paper.

See the [Comparator README](ComparatorChallenges/README.md) for more information about how to verify the results.
The [formalization catalogue](formalization.yaml) lists the catalogued statements, and [`docs/`](docs/) describes the scope of the formalization for each paper.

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

The only `sorry` warnings are the placeholders `H7` and `H8` in `Qvanta/Combinatorics/ErdosHajnalThreshold/SmallCases.lean`, for the values $H(7)$ and $H(8)$ that the paper certifies outside Lean; $H(4) = H(5) = H(6) = 3$ are proved in Lean. Only the corollary `H7_H8_sharp` depends on them.
