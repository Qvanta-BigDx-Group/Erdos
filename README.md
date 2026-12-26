# Readme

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
- [Two views of the proofs](#two-views-of-the-proofs) shows each paper's Lean proof as a dependency surface.
- Updates to the repo are described in the [history](history.md).

| Family | Erdős problem | Subject | Status on [erdosproblems.com](https://www.erdosproblems.com/) |
|---|---|---|---|
| 001 | [#242](https://www.erdosproblems.com/242) | [Structural reductions and parametric progress on the Erdős–Straus conjecture](preprints/Structural-reductions-and-parametric-progress-on-the-Erdos-Straus-conjecture-December-21-2026/paper.pdf) | Open |
| 002 | [#624](https://www.erdosproblems.com/624) | [The Erdős–Hajnal threshold H(n)](preprints/The-Erdos-Hajnal-threshold-H-n-December-21-2026/paper.pdf) | Open on the site; a disproof by Howe, Huffman, Kohlmeyer and Kruer (November 2026, not yet refereed) has Lean proofs, and Formal Conjectures marks the problem solved (false) |

## Two views of the proofs

| Erdős–Straus | Erdős–Hajnal threshold |
|---|---|
| ![Erdős–Straus proof surface: one broad lobe over a ring of short branches](figures/erdos-straus.png) | ![Erdős–Hajnal threshold proof surface: several long arms around a folded core](figures/erdos-hajnal.png) |
| 52 declarations · 80 dependencies · depth 3 | 67 declarations · 166 dependencies · depth 6 |

Each dot is a theorem or definition in the paper's Lean files, reachable from `Main`, which links to the results no other declaration of the paper uses. A dependency is a declaration whose type or proof uses another, as Lean records it in the compiled proof; Mathlib and Lean core are excluded. The Erdős–Straus proof is shallow: most of its results are independent parametric families resting on a few shared lemmas. The Erdős–Hajnal proof builds the threshold bounds in layers, from the counting and pair-collision lemmas up to the window bound and the small values. Each surface uses the same camera, lighting and algorithm; its relief reflects a smoothed density of dependency connections plus an artistic ripple. The colors group source files and do not measure correctness, difficulty or mathematical importance.

Open [`visualization/Proof.html`](visualization/Proof.html) in a browser to rotate the surfaces, switch to the 2D map and inspect each declaration, with a link to its Lean source. To rebuild it after `lake build` in `lean/`, run `python3 visualization/map.py`; `python3 visualization/render.py <path-to-Chrome>` redraws the two figures. The geometry and drawing code are those of Qvanta Group's Riemann hypothesis reproduction; Mr. Mathematik's [Inside the 17-Million-Line Proof of the Riemann Hypothesis](https://www.youtube.com/watch?v=rO9WQuGAUh4) inspired the organism metaphor.

## How the results were produced

Each result was produced by Qvanta Group using computation, SAT solvers, the [Lean 4](https://lean-lang.org/) proof assistant with [Mathlib](https://github.com/leanprover-community/mathlib4), and AI systems for literature search, drafting, code and formalization. AI systems are not authors. Every statement was checked by Qvanta Group, and results described as machine-checked were verified by the Lean kernel or by the scripts shipped with the manuscript. Qvanta Group takes full responsibility for the content.

We thank Paul Erdős for the problems; Thomas Bloom and [erdosproblems.com](https://www.erdosproblems.com/) for the collection and its authoritative statements; [teorth/erdosproblems](https://github.com/teorth/erdosproblems) and [Erdős Problem a Day](https://erdosproblemaday.com/) for problem status; [Google DeepMind Formal Conjectures](https://github.com/google-deepmind/formal-conjectures) for Lean statements of the problems; and the Lean and Mathlib communities.

## Versions and citations

We will preserve the public release history of this collection. Corrections and revisions will be recorded as new versions, with previously released versions remaining accessible.

To cite the individual manuscript, use the BibTeX block in its directory.

© 2024–2026 Qvanta® LLC. Qvanta® is a trademark of Qvanta® LLC.
