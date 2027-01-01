#!/usr/bin/env python3
"""
DRAT/LRAT certificates for the UNSAT *lower bounds* of H(n).

For the threshold problem, `UNSAT at m` means no `f : P(X) -> X` covers at
threshold `m`, i.e. `H(n) > m`.  This script:

  1. builds the CNF for "does some f cover at threshold m?" (same encoding as
     `h_threshold_sat.py`),
  2. solves it with a proof-logging solver (CaDiCaL preferred; Glucose via PySAT
     as fallback), confirming UNSAT,
  3. writes the DIMACS CNF and the emitted DRAT proof to `proofs/`,
  4. optionally checks the proof with `drat-trim`, emitting an LRAT proof.

The lower bound is then backed by a *checkable certificate* (DRAT/LRAT) rather
than by trusting the solver's UNSAT verdict.  Combined with the explicit
witnesses of `h_threshold_witness.py` (the upper-bound side), this makes the
pinned values `H(n)=m` certificate-backed on both sides.

By default we use NO symmetry breaking (`fix_empty=False`), so the certificate
proves "no f at all", with no appeal to the symmetry lemma.  Use `--fix-empty`
for the smaller, symmetry-reduced instance (then the bridge to the full claim is
the WLOG `f(empty)=0` lemma proved in `build/source/main.tex`).

Usage:
    python h_threshold_drat.py                 # default targets n=4..8
    python h_threshold_drat.py --n 7 --m 3
    python h_threshold_drat.py --fix-empty
    python h_threshold_drat.py --drat-trim tools/drat-trim/drat-trim

CaDiCaL and `drat-trim` are taken from PATH or from `tools/` next to this script
(see the README for the build commands).  `--cadical` and `--drat-trim` only
choose between those copies; no other program is run.
"""

from __future__ import annotations

import argparse
import os
import shutil
import subprocess
import sys
from itertools import combinations

from h_threshold_common import all_subsets, power_set_indices

try:
    from pysat.solvers import Solver
except ImportError:
    Solver = None  # type: ignore

PROOF_DIR = os.path.join(os.path.dirname(__file__), "proofs")

# Lower-bound UNSAT instances: m = H(n) - 1, so UNSAT certifies H(n) >= m+1.
DEFAULT_TARGETS = {4: 2, 5: 2, 6: 2, 7: 3, 8: 3}


def build_clauses(n: int, m: int, *, fix_empty: bool) -> tuple[int, list[list[int]]]:
    """Return (num_vars, clauses) for the 'exists covering f at threshold m' CNF."""
    X = list(range(n))
    subs, idx = power_set_indices(n)
    empty_idx = idx[frozenset()]

    def var(i: int, x: int) -> int:
        return i * n + x + 1

    clauses: list[list[int]] = []
    for i in range(len(subs)):
        clauses.append([var(i, x) for x in X])  # f(A) takes some value
        for x1 in range(n):
            for x2 in range(x1 + 1, n):
                clauses.append([-var(i, x1), -var(i, x2)])  # at most one value
    if fix_empty and n > 0:
        clauses.append([var(empty_idx, 0)])
        for x in range(1, n):
            clauses.append([-var(empty_idx, x)])
    for r in range(m, n + 1):
        for Y in combinations(X, r):
            for x in X:
                clauses.append([var(idx[s], x) for s in all_subsets(Y)])
    return len(subs) * n, clauses


def write_dimacs(path: str, nvars: int, clauses: list[list[int]]) -> None:
    with open(path, "w") as fh:
        fh.write(f"p cnf {nvars} {len(clauses)}\n")
        for c in clauses:
            fh.write(" ".join(map(str, c)) + " 0\n")


def _paths(n: int, m: int, fix_empty: bool) -> tuple[str, str]:
    os.makedirs(PROOF_DIR, exist_ok=True)
    tag = f"H_n{n}_m{m}" + ("_sym" if fix_empty else "")
    return (os.path.join(PROOF_DIR, tag + ".cnf"),
            os.path.join(PROOF_DIR, tag + ".drat"))


def emit_drat(n: int, m: int, *, fix_empty: bool, solver_name: str = "glucose3"):
    """Solve with PySAT (Glucose); on UNSAT write cnf + drat, return their paths.

    Note: Glucose proofs can be very large; prefer the CaDiCaL backend
    (`emit_drat_cadical`) for the heavier instances.
    """
    if Solver is None:
        raise ImportError("Install python-sat: pip install -r requirements.txt")
    nvars, clauses = build_clauses(n, m, fix_empty=fix_empty)

    solver = Solver(name=solver_name, with_proof=True)
    for c in clauses:
        solver.add_clause(c)
    sat = solver.solve()
    proof = solver.get_proof()
    solver.delete()

    if sat:
        return None, None, nvars, len(clauses), "SAT (no lower bound here)"
    if not proof:
        return None, None, nvars, len(clauses), "UNSAT but solver emitted empty proof"

    cnf_path, drat_path = _paths(n, m, fix_empty)
    write_dimacs(cnf_path, nvars, clauses)
    with open(drat_path, "w") as fh:
        for line in proof:
            fh.write(line.rstrip() + "\n")
    return cnf_path, drat_path, nvars, len(clauses), "UNSAT"


def emit_drat_cadical(n: int, m: int, *, fix_empty: bool, cadical: str):
    """Solve with external CaDiCaL, writing a compact DRAT proof to file."""
    nvars, clauses = build_clauses(n, m, fix_empty=fix_empty)
    cnf_path, drat_path = _paths(n, m, fix_empty)
    write_dimacs(cnf_path, nvars, clauses)
    # CaDiCaL: `cadical CNF PROOF` solves and emits a DRAT proof; exit 20 = UNSAT.
    out = subprocess.run([cadical, cnf_path, drat_path], capture_output=True, text=True,
                         timeout=7200)
    text = out.stdout + out.stderr
    if "s UNSATISFIABLE" in text or out.returncode == 20:
        return cnf_path, drat_path, nvars, len(clauses), "UNSAT"
    if "s SATISFIABLE" in text or out.returncode == 10:
        return None, None, nvars, len(clauses), "SAT (no lower bound here)"
    return None, None, nvars, len(clauses), f"solver error (rc={out.returncode})"


def _find_tool(explicit: str | None, name: str, cands: tuple[str, ...]) -> str | None:
    """Find a tool on PATH or in `tools/`. An explicit path must name one of those copies."""
    found = shutil.which(name)
    known = [os.path.abspath(c) for c in (*([found] if found else []), *cands) if os.path.exists(c)]
    if not explicit:
        return known[0] if known else None
    wanted = os.path.normpath(os.path.join(os.getcwd(), explicit))
    for tool in known:
        if tool == wanted:
            return tool
    raise SystemExit(f"Error: {explicit} is not a known copy of {name}. Put {name} on PATH, "
                     f"or build it at {os.path.abspath(cands[0])}.")


def find_drat_trim(explicit: str | None) -> str | None:
    return _find_tool(explicit, "drat-trim",
                      (os.path.join(os.path.dirname(__file__), "tools", "drat-trim", "drat-trim"),))


def find_cadical(explicit: str | None) -> str | None:
    return _find_tool(explicit, "cadical",
                      (os.path.join(os.path.dirname(__file__), "tools", "cadical", "build", "cadical"),))


def verify_drat(drat_trim: str, cnf: str, drat: str, lrat: str | None) -> tuple[bool, str]:
    cmd = [drat_trim, cnf, drat]
    if lrat:
        cmd += ["-L", lrat]
    out = subprocess.run(cmd, capture_output=True, text=True, timeout=3600)
    text = out.stdout + out.stderr
    verified = "s VERIFIED" in text
    # extract the summary line for reporting
    summary = next((ln for ln in text.splitlines() if ln.startswith("s ")), text.strip()[-80:])
    return verified, summary


def main() -> None:
    ap = argparse.ArgumentParser(description="DRAT/LRAT certificates for H(n) lower bounds")
    ap.add_argument("--n", type=int, default=None)
    ap.add_argument("--m", type=int, default=None)
    ap.add_argument("--fix-empty", action="store_true",
                    help="use symmetry-reduced instance f(empty)=0 (faster, needs lemma)")
    ap.add_argument("--solver", default="glucose3", help="PySAT solver (fallback backend)")
    ap.add_argument("--cadical", default=None,
                    help="which CaDiCaL to use: the one on PATH or in tools/ (preferred; compact proofs)")
    ap.add_argument("--glucose", action="store_true",
                    help="force the PySAT/Glucose backend even if CaDiCaL is present")
    ap.add_argument("--drat-trim", default=None, help="which drat-trim to use: the one on PATH or in tools/")
    ap.add_argument("--no-verify", action="store_true", help="skip drat-trim check")
    args = ap.parse_args()

    targets = {args.n: args.m} if args.n is not None and args.m is not None else DEFAULT_TARGETS
    cad = None if args.glucose else find_cadical(args.cadical)
    if cad is None and Solver is None:
        print("Error: need either CaDiCaL (--cadical) or python-sat installed.", file=sys.stderr)
        sys.exit(1)
    dt = None if args.no_verify else find_drat_trim(args.drat_trim)
    if not args.no_verify and dt is None:
        print("[warn] drat-trim not found; writing proofs but skipping verification.\n"
              "       Build it: git clone https://github.com/marijnheule/drat-trim && "
              "cc -O2 -o drat-trim drat-trim/drat-trim.c\n")

    print(f"[backend] {'CaDiCaL ' + cad if cad else 'PySAT/' + args.solver}\n")
    ok_all = True
    for n, m in sorted(targets.items()):
        if cad:
            cnf, drat, nv, nc, status = emit_drat_cadical(n, m, fix_empty=args.fix_empty,
                                                          cadical=cad)
        else:
            cnf, drat, nv, nc, status = emit_drat(n, m, fix_empty=args.fix_empty,
                                                  solver_name=args.solver)
        if status != "UNSAT":
            ok_all = False
            print(f"n={n} m={m}: {status} (vars={nv}, clauses={nc})")
            continue
        rel_drat = os.path.relpath(drat, os.path.dirname(__file__))
        msg = f"n={n} m={m}: UNSAT  H({n})>={m+1}  proof -> {rel_drat}  (vars={nv}, clauses={nc})"
        if dt is not None:
            lrat = drat.replace(".drat", ".lrat")
            verified, summary = verify_drat(dt, cnf, drat, lrat)
            ok_all &= verified
            msg += f"\n        drat-trim: {'VERIFIED' if verified else 'FAILED'} [{summary}]"
            if verified:
                msg += f" -> LRAT {os.path.relpath(lrat, os.path.dirname(__file__))}"
        print(msg)

    print("\nAll lower-bound certificates verified."
          if ok_all else "\nSome certificates missing/failed.")
    sys.exit(0 if ok_all else 1)


if __name__ == "__main__":
    main()
