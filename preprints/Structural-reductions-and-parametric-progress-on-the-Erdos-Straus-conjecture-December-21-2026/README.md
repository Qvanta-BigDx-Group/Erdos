# [Structural reductions and parametric progress on the Erdős–Straus conjecture](paper.pdf)

Qvanta Group  
December 21, 2026

## Citation

```bibtex
@misc{QVG:Structural-reductions-and-parametric-progress-on-the-Erdos-Straus-conjecture-December-21-2026,
  author = {{Qvanta Group}},
  title = {{Structural reductions and parametric progress on the Erd\H{o}s--Straus conjecture}},
  howpublished = {Qvanta Group Erd\H{o}s Problems preprint
                  \href{https://github.com/Qvanta-BigDx-Group/Erdos/blob/main/preprints/Structural-reductions-and-parametric-progress-on-the-Erdos-Straus-conjecture-December-21-2026/paper.pdf}{QVG:Structural-reductions-and-parametric-progress-on-the-Erdos-Straus-conjecture-December-21-2026}},
  year = {2026}
}
```

## Proof surface

![Erdős–Straus proof surface](../../figures/erdos-straus.png)

The paper's Lean proof drawn as a surface: 52 theorems and definitions, 80 dependencies, depth 3 (Mathlib and Lean core excluded). Open [`visualization/Proof.html`](../../visualization/Proof.html) in a browser to rotate it, pick a headline result and click any declaration to see its Lean check (axioms, comparator challenge, file time) and its source; a second view adds the 255 Mathlib declarations the proofs use first. The [repository README](../../README.md#two-views-of-the-proofs) explains how the shape and colors are computed.

## Verification

The four scripts in `verification/` require Python 3.9 or later and use only
the standard library. Each script checks the paper's statements with `assert`,
so run them with assertions enabled (no `-O`, `PYTHONOPTIMIZE` unset). Run from
this paper directory:

```sh
env -u PYTHONOPTIMIZE python3 -B verification/verify_identities.py
env -u PYTHONOPTIMIZE python3 -B verification/search_parametric.py
env -u PYTHONOPTIMIZE python3 -B verification/coverage_report.py
env -u PYTHONOPTIMIZE python3 -B verification/mordell_analysis.py
```

A successful run exits with status 0; any mismatch with the paper raises an
`AssertionError`. The scripts end as follows:

- `verify_identities.py` re-checks every parametric family numerically and
  prints `All verified families passed.` (under a second).
- `search_parametric.py` runs the exhaustive `(L,M)` template classifier with
  `1 <= a,b,c <= 40` on every progression reported in the paper and prints
  `All outcomes match the paper. Elapsed ...s.` (about 3 seconds).
- `coverage_report.py` reports mod-5 and mod-7 coverage by the paper's
  families and lifting, and prints
  `All coverage statements of the paper confirmed.` (under a second).
- `mordell_analysis.py` checks the mod-840 orbits of the families against
  Mordell's six classes (every line `Mordell6 hits: NONE`) and the coefficient
  conditions used in the proof of the obstruction theorem (under a second).

These scripts document discovery and the numerical facts behind the no-go
arguments, which are also proved in Lean; they are not part of the Lean proof.

The structural reductions, every parametric identity, the extended dispatch
theorem and the no-go results for Mordell's six classes are formalized in
Lean 4 in the shared library [`../../lean`](../../lean/README.md), under the
module path `Qvanta.NumberTheory.ErdosStraus` (files in
`lean/Qvanta/NumberTheory/ErdosStraus/`; `Main.lean` imports all of them).
The development contains no `sorry`. From `lean/`:

```sh
lake exe cache get
lake build Qvanta.NumberTheory.ErdosStraus.Main
```

Erdős problem [#242](https://www.erdosproblems.com/242).
