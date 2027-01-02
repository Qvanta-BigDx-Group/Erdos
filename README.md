# Readme

[![CI](https://github.com/Qvanta-BigDx-Group/Erdos/actions/workflows/ci.yml/badge.svg)](https://github.com/Qvanta-BigDx-Group/Erdos/actions/workflows/ci.yml)
[![Code Scan](https://github.com/Qvanta-BigDx-Group/Erdos/actions/workflows/code-scan.yml/badge.svg)](https://github.com/Qvanta-BigDx-Group/Erdos/actions/workflows/code-scan.yml)
[![Secret Scan](https://github.com/Qvanta-BigDx-Group/Erdos/actions/workflows/secret-scan.yml/badge.svg)](https://github.com/Qvanta-BigDx-Group/Erdos/actions/workflows/secret-scan.yml)
[![AI security scan](https://github.com/Qvanta-BigDx-Group/Erdos/actions/workflows/github-code-scanning/ai-scan/badge.svg)](https://github.com/Qvanta-BigDx-Group/Erdos/actions/workflows/github-code-scanning/ai-scan)

This repository contains mathematical manuscripts and supporting proof artifacts produced by Qvanta Group on open problems from Paul Erdős's collection, as catalogued at [erdosproblems.com](https://www.erdosproblems.com/) and tracked by [Erdős Problem a Day](https://erdosproblemaday.com/).

We choose problems that are open on both sites and where computation or formal proof can make real progress. Before starting on a problem, we read the literature, the problem's discussion thread and other people's attempts, so that we do not repeat settled work and can credit earlier results. We explore with computation and AI tools, and a result counts as machine-checked only when the Lean kernel accepts it with no `sorry`, or when it ships with a certificate and an independent checker.

This collection includes results at different stages of verification. Not every statement in every manuscript has a Lean formalization; each manuscript says which results are machine-checked, which are checked by computer, and which remain open. Neither manuscript settles its problem outright.

Some of the unformalized results could have issues. We will endeavor to fix any such issues quickly. Please report errors to [research@qvanta.io](mailto:research@qvanta.io); more about our work is at [qvanta.io/research/math](https://qvanta.io/research/math).

We defer to the math community completely on matters of credit, precedence, and concurrent work.

## Navigating the collection

The current catalogue contains 2 manuscripts organized into 2 families. A family groups related papers, which may include a principal result, companion arguments, consequences, or alternative proofs.

- Start with the [overview](overview.pdf) for descriptions of the families.
- Use the [manuscript map](CONTENTS.md) to find individual papers and their supporting materials.
- The [`preprints/`](preprints/) directory contains PDFs, source files, and manuscript-specific citation, build and verification instructions.
- The [Lean library](lean/README.md) and [formalization catalogue](lean/formalization.yaml) describe the available formal proofs, their associated papers, and verification configurations. See the [Comparator instructions](lean/ComparatorChallenges/README.md) for additional checking instructions.
- [What is proved](#what-is-proved) lists each result and how it is checked, and [Two views of the proofs](#two-views-of-the-proofs) shows each paper's Lean proof as a dependency surface.
- Updates to the repo are described in the [history](history.md).

| Family | Erdős problem | Subject | Status on [erdosproblems.com](https://www.erdosproblems.com/) |
|---|---|---|---|
| 001 | [#242](https://www.erdosproblems.com/242) | [Structural reductions and parametric progress on the Erdős–Straus conjecture](preprints/Structural-reductions-and-parametric-progress-on-the-Erdos-Straus-conjecture-December-21-2026/paper.pdf) | Open |
| 002 | [#624](https://www.erdosproblems.com/624) | [The Erdős–Hajnal threshold H(n)](preprints/The-Erdos-Hajnal-threshold-H-n-December-21-2026/paper.pdf) | Open on the site; a disproof by Howe, Huffman, Kohlmeyer and Kruer (November 2026, not yet refereed) has Lean proofs, and Formal Conjectures marks the problem solved (false) |

## What is proved

Every result marked **Lean** below is checked by Lean 4.37.1 with Mathlib, uses only the axioms `propext`, `Classical.choice` and `Quot.sound` (no `sorry`). The headline results are catalogued in [`lean/formalization.yaml`](lean/formalization.yaml), and the theorems in the five [Comparator challenges](lean/ComparatorChallenges/README.md) were also accepted by all six kernels that Comparator runs.

| Paper | Result | How it is checked |
|---|---|---|
| Erdős–Straus (#242) | A counterexample to the conjecture would have to include a prime (`disproof_requires_prime_counterexample`) | Lean, Comparator |
| | Six new parametric families, n = 72t + 17, 120t + 41, 24t + 17, 168t + 97, 168t + 145 and 56t + 17, each with an explicit solution (`erdosStraus_72t17`, …) | Lean, Comparator |
| | If every prime p ≤ B has a solution, so does every n with 2 ≤ n ≤ B (`of_primes_le`) | Lean, Comparator |
| | Every n ≥ 2 with n ≡ 2 (mod 5), or n ≡ 3, 5 or 6 (mod 7), has a solution (`crt_ext`) | Lean, Comparator |
| | No family of the paper's linear forms covers a Mordell residue class modulo 840 (`LM_nogo_A` to `LM_nogo_D`) | Lean, Comparator |
| Erdős–Hajnal (#624) | H(2^k) ≥ k + 1 for every k ≥ 4 (`not_achievable_pow2_k`) | Lean, Comparator |
| | H(n) ≥ k + 1 for k ≥ 4 and 2^k − ⌊k/2⌋ + 2 ≤ n ≤ 2^k (`window_lower_not_achievable`) | Lean, Comparator |
| | H(1), …, H(6) = 0, 1, 2, 3, 3, 3 (`H1` to `H6`) | Lean |
| | H(7) ≤ 4 and H(8) ≤ 4 (`H7_upper`, `H8_upper`) | Lean |
| | H(7) > 3 and H(8) > 3, so H(7) = H(8) = 4 | SAT solver, with DRAT proofs checked by `drat-trim`; these are the only two `sorry`s in the Lean library (`H7_lower`, `H8_lower`) |

The computations behind each paper (identity checks, coverage searches, witnesses and SAT certificates) are in its `verification/` folder, with instructions in the paper's README. Neither paper proves or disproves its Erdős problem.

## Two views of the proofs

| Erdős–Straus | Erdős–Hajnal threshold |
|---|---|
| ![Erdős–Straus proof surface: one broad lobe over a ring of short branches](figures/erdos-straus.png) | ![Erdős–Hajnal threshold proof surface: several long arms around a folded core](figures/erdos-hajnal.png) |
| 52 declarations · 80 dependencies · depth 3 | 67 declarations · 166 dependencies · depth 6 |

Each surface draws one paper's Lean proof. Each dot is a theorem or definition in the paper's Lean files. A line joins a declaration to another that its statement or proof uses, as Lean records it in the compiled proof. Lean core is excluded, and Mathlib appears only in the page's views *with Mathlib roots*. `Main` links to the paper's top results, the ones no other declaration of the paper uses, and depth counts the steps from `Main`.

**Shape.** Every declaration sits on its shortest path from `Main`, and receives a patch of the sphere sized by how many declarations hang below it on those paths. Each dot then adds a weight 1 + (*u* + *v*)<sup>1.7</sup> to its patch, where *u* counts the declarations it uses and *v* those that use it (their sum capped at 100). The weights are smoothed at three scales and combined, and the surface is pushed outward in proportion; the Relief slider scales this. A small sine ripple adds texture and carries no data. A long arm therefore marks many dependency links in one place, and the most connected declarations are the basic definitions:

| Paper | Most connected declarations (used by) |
|---|---|
| Erdős–Straus | the definition `ErdosStraus` (45) |
| Erdős–Hajnal threshold | `coversAtThreshold` (21), `belowThreshold` (20), `subsetImage` (20), `atMostThreshold` (15) |

Almost every Erdős–Straus family theorem uses the definition directly, which gives that proof one broad lobe and a shallow depth of 3: most of its results are independent parametric families resting on a few shared lemmas. The Erdős–Hajnal proof spreads its uses over several definitions and threshold lemmas and builds its bounds in layers, from the counting and pair-collision lemmas up to the window bound and the small values, so it grows several arms and reaches depth 6.

**Color.** On the 3D surface, color follows height, from dark blue where the surface is low to bright teal where it is high, under fixed lighting. Dots shade from cyan to gold as more declarations use them, and the selected declaration is orange. In the 2D map, each source file has its own color; the selected declaration's uses are green, the declarations that use it red, and its path to `Main` gold. The side panel's line count is the declaration's length in its source file. Shape and color measure how connected a declaration is, not its correctness, difficulty or mathematical importance.

**Open and rebuild.** Download [`visualization/Proof.html`](visualization/Proof.html) and open it in a browser. Pick one of the papers' nine headline results to locate it, rotate the surface or switch to the 2D map, and click any dot. The side panel then shows the declaration's kind and file, its Lean check (the axioms `#print axioms` reports, *standard only* or *uses sorry*), the comparator challenge that accepts it, its file's checking time, how many Mathlib declarations it uses, its uses and users, its shortest path to `Main`, and a link to its Lean source. The views *with Mathlib roots* add, as violet dots, the first Mathlib declarations each proof uses (255 for Erdős–Straus, 380 for Erdős–Hajnal). *Slowest file*, *Longest arm* and *Mathlib root* jump to those dots, and *How was this checked?* summarizes the build, axioms, comparator and SAT certificates. To rebuild after `lake build` in `lean/`, run `python3 visualization/map.py` (`PROFILE=1` also re-measures the file times in `visualization/times.json`); `python3 visualization/render.py chromium` redraws the two figures. Both surfaces use the same camera, lighting and algorithm. The geometry and drawing code are those of Qvanta Group's Riemann hypothesis reproduction; Mr. Mathematik's [Inside the 17-Million-Line Proof of the Riemann Hypothesis](https://www.youtube.com/watch?v=rO9WQuGAUh4) inspired the organism metaphor.

## How the results were produced

Each result was produced by Qvanta Group using computation, SAT solvers, the [Lean 4](https://lean-lang.org/) proof assistant with [Mathlib](https://github.com/leanprover-community/mathlib4), and AI systems for literature search, drafting, code and formalization. AI systems are not authors. Every statement was checked by Qvanta Group, and results described as machine-checked were verified by the Lean kernel or by the scripts shipped with the manuscript. Qvanta Group takes full responsibility for the content.

We thank Paul Erdős for the problems; Thomas Bloom and [erdosproblems.com](https://www.erdosproblems.com/) for the collection and its authoritative statements; [teorth/erdosproblems](https://github.com/teorth/erdosproblems) and [Erdős Problem a Day](https://erdosproblemaday.com/) for problem status; [Google DeepMind Formal Conjectures](https://github.com/google-deepmind/formal-conjectures) for Lean statements of the problems; and the Lean and Mathlib communities.

## Versions and citations

We will preserve the public release history of this collection. Corrections and revisions will be recorded as new versions, with previously released versions remaining accessible.

To cite the individual manuscript, use the BibTeX block in its directory.

© 2024–2026 Qvanta® LLC. Qvanta® is a trademark of Qvanta® LLC.

