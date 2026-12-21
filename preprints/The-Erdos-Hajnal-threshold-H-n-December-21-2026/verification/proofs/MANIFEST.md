# DRAT/LRAT certificates for the UNSAT lower bounds of H(n)

`UNSAT at m` for the instance "does some `f : P(X) -> X` cover at threshold `m`?"
means `H(n) > m`. Each row below is a `drat-trim`-verified proof of that UNSAT,
produced by `../h_threshold_drat.py`.

Generated with CaDiCaL 3.0.0 (proof) + drat-trim (verification), June 2026.

| instance | bound | symmetry | vars | clauses | DRAT size | drat-trim | notes |
|----------|-------|----------|------|---------|-----------|-----------|-------|
| `H_n4_m2` | H(4) ≥ 3 | none | 64   | 156   | 2.7 KB  | **VERIFIED** | unconditional |
| `H_n5_m2` | H(5) ≥ 3 | none | 160  | 482   | 12 KB   | **VERIFIED** | unconditional |
| `H_n6_m2` | H(6) ≥ 3 | none | 384  | 1366  | 18 KB   | **VERIFIED** | unconditional |
| `H_n7_m3_sym` | H(7) ≥ 4 | `f(∅)=0` | 896  | 3516  | 256 MB  | **VERIFIED** (216 s, 1.1×10⁸ res. steps) | needs symmetry lemma |
| `H_n8_m3` | H(8) ≥ 4 | none | 2048 | 9176  | 24 MB   | **VERIFIED** | unconditional |

Combined with the explicit upper-bound witnesses in `../witnesses/`, this makes
`H(4)=3, H(5)=3, H(6)=3, H(7)=4, H(8)=4` certificate-backed on **both** sides.

## Conditional vs. unconditional

* `n = 4,5,6,8` use **no symmetry breaking**, so the DRAT proves "no `f` at all"
  covers at threshold `m` — fully unconditional.
* `n = 7` at `m = 3` is a hard boundary instance. We did not produce an
  unconditional proof; we certify the **symmetry-reduced** instance (`f(∅)=0`),
  whose UNSAT implies the full UNSAT by the WLOG lemma `lem:symmetry-empty` in
  `build/source/main.tex`. The symmetry-reduced proof is ~256 MB and
  verifies in ~216 s.

## Trust base

The only remaining trust is in `drat-trim` itself. Running a formally verified
checker (`cake_lpr`) on the LRAT files would discharge that. CaDiCaL can emit
LRAT directly (`cadical --lrat in.cnf out.lrat`).

## Regenerate / re-verify

Shipped here: the CNFs for all five instances and the DRAT/LRAT proofs for
`n = 4, 5, 6`. The proofs for `n = 7` (`H_n7_m3_sym.drat`, `.lrat`) and `n = 8`
(`H_n8_m3.drat`, `.lrat`) are **not committed** because of their size (see
`.gitignore`); recreate and verify them with:

```bash
git clone https://github.com/arminbiere/cadical && (cd cadical && ./configure && make)
git clone https://github.com/marijnheule/drat-trim && cc -O2 -o drat-trim/drat-trim drat-trim/drat-trim.c
cd ..   # back to verification/
python h_threshold_drat.py --n 8 --m 3 --cadical ./cadical/build/cadical --drat-trim ./drat-trim/drat-trim              # n=8 (unconditional)
python h_threshold_drat.py --n 7 --m 3 --fix-empty --cadical ./cadical/build/cadical --drat-trim ./drat-trim/drat-trim  # n=7 (symmetry-reduced)
# n=4,5,6 (shipped), one at a time without --fix-empty, e.g.:
python h_threshold_drat.py --n 4 --m 2 --cadical ./cadical/build/cadical --drat-trim ./drat-trim/drat-trim
```
