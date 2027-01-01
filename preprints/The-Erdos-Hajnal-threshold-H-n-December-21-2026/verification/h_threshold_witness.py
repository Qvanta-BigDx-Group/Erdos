#!/usr/bin/env python3
"""
Extract and verify explicit upper-bound witnesses for H(n).

For each n, a witness is a function f : P(X) -> X (X = {0,...,n-1}) such that
Im_f(Y) = X for every Y with |Y| >= m.  Existence of such f certifies
H(n) <= m.  Combined with the (SAT/UNSAT) lower bound H(n) > m-1, this pins
H(n) = m for the values we extract.

A witness is a *self-contained, human/machine-checkable certificate*: unlike a
raw SAT decision it can be verified with no SAT solver (see `verify_witness`).

Outputs JSON files verification/witnesses/H_n{n}_m{m}.json with fields:
    n, m, order ("size-lex"), f (list of values, one per subset in canonical
    order), and the canonical subset order itself.

Usage:
    python h_threshold_witness.py            # extract+verify n=4..8 at H(n)
    python h_threshold_witness.py --verify   # only re-verify saved witnesses
    python h_threshold_witness.py --n 8 --m 4
"""

from __future__ import annotations

import argparse
import json
import os
import sys
from itertools import combinations

from h_threshold_common import all_subsets, power_set_indices

try:
    from pysat.solvers import Glucose3
except ImportError:
    Glucose3 = None  # type: ignore

WITNESS_DIR = os.path.join(os.path.dirname(__file__), "witnesses")

# H(n) = m pairs we extract witnesses for (upper-bound side).
DEFAULT_TARGETS = {4: 3, 5: 3, 6: 3, 7: 4, 8: 4}


def _canonical_subsets(n: int) -> list[tuple[int, ...]]:
    """Subsets of {0,...,n-1} as sorted tuples, in size-then-lex order."""
    subs, _ = power_set_indices(n)
    return [tuple(sorted(s)) for s in subs]


def extract_witness(n: int, m: int, *, fix_empty: bool = True) -> list[int] | None:
    """Return f (list over canonical subsets) certifying H(n) <= m, or None."""
    if Glucose3 is None:
        raise ImportError("Install python-sat: pip install -r requirements.txt")

    X = list(range(n))
    subs, idx = power_set_indices(n)
    empty_idx = idx[frozenset()]

    def var(i: int, x: int) -> int:
        return i * n + x + 1

    clauses: list[list[int]] = []
    for i in range(len(subs)):
        clauses.append([var(i, x) for x in X])
        for x1 in range(n):
            for x2 in range(x1 + 1, n):
                clauses.append([-var(i, x1), -var(i, x2)])
    if fix_empty and n > 0:
        clauses.append([var(empty_idx, 0)])
        for x in range(1, n):
            clauses.append([-var(empty_idx, x)])
    for r in range(m, n + 1):
        for Y in combinations(X, r):
            for x in X:
                clauses.append([var(idx[s], x) for s in all_subsets(Y)])

    solver = Glucose3()
    for c in clauses:
        solver.add_clause(c)
    if not solver.solve():
        return None
    model = set(solver.get_model())

    f = [0] * len(subs)
    for i in range(len(subs)):
        assigned = [x for x in X if var(i, x) in model]
        # exactly-one constraints guarantee len(assigned) == 1
        f[i] = assigned[0]
    return f


def verify_witness(n: int, m: int, f: list[int]) -> tuple[bool, str]:
    """Independently check (no SAT solver) that f certifies H(n) <= m."""
    subs = _canonical_subsets(n)
    if len(f) != len(subs):
        return False, f"f has {len(f)} entries, expected {len(subs)}"
    if any(not (0 <= v < n) for v in f):
        return False, "f maps outside X"
    index = {s: i for i, s in enumerate(subs)}
    X = set(range(n))
    for r in range(m, n + 1):
        for Y in combinations(range(n), r):
            image = {f[index[tuple(sorted(s))]] for s in all_subsets(Y)}
            if image != X:
                return False, f"Y={Y}: Im_f(Y)={sorted(image)} != X"
    return True, "ok"


def save_witness(n: int, m: int, f: list[int]) -> str:
    os.makedirs(WITNESS_DIR, exist_ok=True)
    path = os.path.join(WITNESS_DIR, f"H_n{n}_m{m}.json")
    payload = {
        "n": n,
        "m": m,
        "claims": f"H({n}) <= {m}",
        "order": "size-lex (as in power_set_indices)",
        "subsets": [list(s) for s in _canonical_subsets(n)],
        "f": f,
    }
    with open(path, "w") as fh:
        json.dump(payload, fh, indent=1)
    return path


def load_and_verify(path: str) -> tuple[bool, str]:
    with open(path) as fh:
        data = json.load(fh)
    return verify_witness(data["n"], data["m"], data["f"])


def main() -> None:
    ap = argparse.ArgumentParser(description="Extract/verify H(n) witnesses")
    ap.add_argument("--n", type=int, default=None)
    ap.add_argument("--m", type=int, default=None)
    ap.add_argument("--verify", action="store_true", help="re-verify saved files")
    args = ap.parse_args()

    if args.verify:
        if not os.path.isdir(WITNESS_DIR):
            print("No witnesses/ directory; run extraction first.")
            sys.exit(1)
        ok_all = True
        for fn in sorted(os.listdir(WITNESS_DIR)):
            if not fn.endswith(".json"):
                continue
            ok, msg = load_and_verify(os.path.join(WITNESS_DIR, fn))
            ok_all &= ok
            print(f"{fn}: {'VERIFIED' if ok else 'FAILED'} ({msg})")
        sys.exit(0 if ok_all else 1)

    targets = {args.n: args.m} if args.n is not None else DEFAULT_TARGETS
    ok_all = True
    for n, m in sorted(targets.items()):
        f = extract_witness(n, m)
        if f is None:
            print(f"n={n} m={m}: UNSAT (no witness; H({n}) > {m})")
            ok_all = False
            continue
        ok, msg = verify_witness(n, m, f)
        path = save_witness(n, m, f)
        ok_all &= ok
        print(
            f"n={n} m={m}: witness {'VERIFIED' if ok else 'FAILED ('+msg+')'} "
            f"-> {os.path.relpath(path, os.path.dirname(__file__))}"
        )
    print("\nAll witnesses verified." if ok_all else "\nSome witnesses FAILED.")
    sys.exit(0 if ok_all else 1)


if __name__ == "__main__":
    main()
