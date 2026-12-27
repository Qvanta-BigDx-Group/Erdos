# [The Erdős–Hajnal threshold H(n)](paper.pdf)

Qvanta Group  
December 21, 2026

## Citation

```bibtex
@misc{QVG:The-Erdos-Hajnal-threshold-H-n-December-21-2026,
  author = {{Qvanta Group}},
  title = {{The {Erd\H{o}s--Hajnal} threshold $H(n)$}},
  howpublished = {Qvanta Group Erd\H{o}s Problems preprint
                  \href{https://github.com/Qvanta-BigDx-Group/Erdos/blob/main/preprints/The-Erdos-Hajnal-threshold-H-n-December-21-2026/paper.pdf}{QVG:The-Erdos-Hajnal-threshold-H-n-December-21-2026}},
  year = {2026}
}
```

## Proof surface

![Erdős–Hajnal threshold proof surface](../../figures/erdos-hajnal.png)

The paper's Lean proof drawn as a surface: 67 theorems and definitions, 166 dependencies, depth 6 (Mathlib and Lean core excluded). Open [`visualization/Proof.html`](../../visualization/Proof.html) in a browser to rotate it, pick a headline result and click any declaration to see its Lean check (axioms, comparator challenge, file time) and its source; a second view adds the 380 Mathlib declarations the proofs use first. The [repository README](../../README.md#two-views-of-the-proofs) explains how the shape and colors are computed.

## Verification

The scripts in `verification/` require Python 3.9 or later. The SAT-based
scripts (`h_threshold_sat.py`, `h_threshold_verify.py`, `h_threshold_drat.py`
and witness extraction in `h_threshold_witness.py`) also need `python-sat`, as
listed in `verification/requirements.txt`; witness re-verification and the two
arithmetic checks use only the standard library. The arithmetic checks use
`assert`, so run them with assertions enabled (no `-O`, `PYTHONOPTIMIZE`
unset). Run from this paper directory:

```sh
python3 -m venv .venv && . .venv/bin/activate
pip install -r verification/requirements.txt

env -u PYTHONOPTIMIZE python3 -B verification/window_bound_check.py --kmax 16
env -u PYTHONOPTIMIZE python3 -B verification/multisize_bound_check.py
env -u PYTHONOPTIMIZE python3 -B verification/h_threshold_witness.py --verify
env -u PYTHONOPTIMIZE python3 -B verification/h_threshold_verify.py --quick
```

Each command exits with status 0 on success and nonzero on any mismatch. The
scripts end as follows:

- `window_bound_check.py --kmax 16` tabulates the window
  `[2^k - floor(k/2) + 2, 2^k]` of the window corollary for `4 <= k <= 16`
  (non-powers `63, 127, 254, 255, ...`), checks every arithmetic hypothesis of
  its proof, and prints `All arithmetic hypotheses of the window theorem hold.`
  (under a second).
- `multisize_bound_check.py` checks the deficiency identity and the multi-size
  collision bound on random functions for `n <= 6` and prints `ALL OK` (under a
  second).
- `h_threshold_witness.py --verify` re-checks, without a SAT solver, the five
  explicit upper-bound witnesses in `verification/witnesses/`
  (`H(4) <= 3`, `H(5) <= 3`, `H(6) <= 3`, `H(7) <= 4`, `H(8) <= 4`); each line
  reads `VERIFIED (ok)` and the run ends with `All witnesses verified.` (under a
  second).
- `h_threshold_verify.py --quick` reproduces `H(1), ..., H(8) =
  0, 1, 2, 3, 3, 3, 4, 4` by checking SAT at `H(n)` and UNSAT at `H(n) - 1`,
  skipping only the hard instance `n = 7`, `m = 3`, and prints
  `All checks passed.` (about a second). Without `--quick` it also re-solves
  that instance, which takes several minutes (about 6 minutes with Glucose).

The UNSAT lower bounds are certified by DRAT/LRAT proofs checked with
`drat-trim`; see [verification/proofs/MANIFEST.md](verification/proofs/MANIFEST.md).
The CNFs for all five instances and the proofs for `n = 4, 5, 6` are shipped
in `verification/proofs/`. The proofs for `n = 7` (DRAT about 256 MB) and
`n = 8` (DRAT about 24 MB) are not shipped because of their size; regenerate
and check them with CaDiCaL and `drat-trim` built locally:

```sh
git clone https://github.com/arminbiere/cadical verification/tools/cadical
(cd verification/tools/cadical && ./configure && make)   # on macOS: CXX=clang++ ./configure
git clone https://github.com/marijnheule/drat-trim verification/tools/drat-trim
cc -O2 -o verification/tools/drat-trim/drat-trim verification/tools/drat-trim/drat-trim.c

python3 -B verification/h_threshold_drat.py --n 8 --m 3
python3 -B verification/h_threshold_drat.py --n 7 --m 3 --fix-empty
```

The script uses the copies of CaDiCaL and `drat-trim` on `PATH` or in
`verification/tools/`. The paper's `--cadical PATH/cadical` and
`--drat-trim PATH/drat-trim` options choose between those copies.

For both, `drat-trim` reports `VERIFIED` and the script exits with status 0;
the CNF, DRAT and LRAT files are written to `verification/proofs/` as
`H_n8_m3.*` and `H_n7_m3_sym.*` (ignored by git). The `n = 8` run takes about
15 seconds (DRAT about 24–25 MB depending on the CaDiCaL version, LRAT about 69 MB). The `n = 7` run certifies the
symmetry-reduced instance `f(∅) = 0`, which implies the full bound by the
symmetry lemma of the paper; it takes about 5 minutes in total (DRAT about
260 MB, LRAT about 890 MB, so allow about 1.2 GB of free disk). The
shipped `n = 4, 5, 6` proofs are regenerated the same way, e.g. `--n 4 --m 2`
without `--fix-empty` (this overwrites the shipped files).

The proved results (counting bounds, fiber bound, edge concentration, Alon's
bound `H(2^k) >= k + 1` for `k >= 4`, and the window corollary) are formalized
in Lean 4 in the shared library [`../../lean`](../../lean/README.md), under the
module path `Qvanta.Combinatorics.ErdosHajnalThreshold` (files in
`lean/Qvanta/Combinatorics/ErdosHajnalThreshold/`; `Main.lean` imports all of
them). `H(4) = H(5) = H(6) = 3` are proved in Lean (theorems `H4`, `H5`,
`H6`), and so are the upper bounds `H(7) <= 4` and `H(8) <= 4` (`H7_upper`,
`H8_upper`). The only `sorry`s are the placeholders `H7_lower` and
`H8_lower` in `SmallCases.lean`, for the SAT-certified lower bounds
`H(7) > 3` and `H(8) > 3`; no result described in the
paper as machine-checked uses them. From `lean/`:

```sh
lake exe cache get
lake build Qvanta.Combinatorics.ErdosHajnalThreshold.Main
```

Erdős problem [#624](https://www.erdosproblems.com/624). A written disproof of
the conjecture, `H(n) <= log2 n + O(1)`, by Howe, Huffman, Kohlmeyer and Kruer
(unrefereed, with Lean formalizations) was made public in November–December
2026; the lower bounds proved here are consistent with it.
