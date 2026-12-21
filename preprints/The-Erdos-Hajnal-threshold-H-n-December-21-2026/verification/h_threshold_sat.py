#!/usr/bin/env python3
"""
SAT encoding for the Erdős–Hajnal threshold H(n).

Decision problem: does there exist f: P(X) -> X such that Im_f(Y) = X for
every Y subseteq X with |Y| >= m?

  SAT  at m  =>  H(n) <= m
  UNSAT at m  =>  H(n) > m

Requires: pip install -r requirements.txt

Usage:
  python h_threshold_sat.py                    # H(n) for n=1..6
  python h_threshold_sat.py --n 7 --probe     # test specific m values
  python h_threshold_sat.py --n 4 --no-fix-empty
"""

from __future__ import annotations

import argparse
import sys
from itertools import combinations

from h_threshold_common import all_subsets, ceil_log2, power_set_indices

try:
    from pysat.solvers import Glucose3
except ImportError:
    Glucose3 = None  # type: ignore


def sat_exists(
    n: int,
    m: int,
    *,
    fix_empty: bool = True,
    solver_name: str = "glucose3",
    verbose: bool = False,
) -> bool:
    """Return True iff some f satisfies the covering condition at threshold m."""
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

    if verbose:
        print(
            f"  building instance: n={n}, m={m}, vars={len(subs)*n}, "
            f"clauses={len(clauses)}",
            flush=True,
        )

    if solver_name == "glucose3":
        solver = Glucose3()
    else:
        raise ValueError(f"Unknown solver: {solver_name}")

    for c in clauses:
        solver.add_clause(c)
    return solver.solve()


def compute_H(
    n: int,
    m_max: int | None = None,
    *,
    fix_empty: bool = True,
) -> int:
    """Least m with SAT; raises RuntimeError if none found up to m_max."""
    upper = (m_max if m_max is not None else n) + 1
    for m in range(0, upper + 1):
        if sat_exists(n, m, fix_empty=fix_empty):
            return m
    raise RuntimeError(f"No satisfying threshold found for n={n} up to m={upper}")


def probe(
    n: int,
    m_values: list[int] | None = None,
    *,
    fix_empty: bool = True,
    verbose: bool = False,
) -> None:
    """Print SAT/UNSAT for selected thresholds."""
    ceil = ceil_log2(n)
    if m_values is None:
        m_values = list(range(max(0, ceil - 1), min(n + 2, ceil + 3)))
    print(f"n={n}  ceil_log2={ceil}  fix_empty={fix_empty}")
    for m in m_values:
        ok = sat_exists(n, m, fix_empty=fix_empty, verbose=verbose)
        print(f"  m={m}: {'SAT (H <= {})'.format(m) if ok else 'UNSAT (H > {})'.format(m)}")


def main() -> None:
    parser = argparse.ArgumentParser(description="Compute H(n) via SAT")
    parser.add_argument("--n", type=int, default=None, help="Single n to study")
    parser.add_argument("--max-n", type=int, default=6, help="Scan n=1..max-n")
    parser.add_argument("--probe", action="store_true", help="Probe m values only")
    parser.add_argument(
        "--m",
        type=int,
        nargs="*",
        default=None,
        help="Thresholds to probe (with --probe)",
    )
    parser.add_argument(
        "--no-fix-empty",
        action="store_true",
        help="Do not fix f(empty)=0 (more symmetries, slower)",
    )
    parser.add_argument("-v", "--verbose", action="store_true")
    args = parser.parse_args()
    fix_empty = not args.no_fix_empty

    if Glucose3 is None:
        print("Error: python-sat not installed (pip install -r requirements.txt)", file=sys.stderr)
        sys.exit(1)

    if args.probe:
        targets = [args.n] if args.n is not None else list(range(1, args.max_n + 1))
        for n in targets:
            probe(n, args.m, fix_empty=fix_empty, verbose=args.verbose)
        return

    if args.n is not None:
        H = compute_H(args.n, fix_empty=fix_empty)
        print(f"n={args.n}  H(n)={H}  ceil_log2={ceil_log2(args.n)}")
        return

    print(f"{'n':>3}  {'H(n)':>4}  {'ceil_log2':>9}  note")
    print("-" * 32)
    for n in range(1, args.max_n + 1):
        try:
            H = compute_H(n, fix_empty=fix_empty)
            ceil = ceil_log2(n)
            note = ""
            if H > ceil:
                note = f"+{H - ceil} above trivial"
            elif H < ceil:
                note = "(!) below ceil"
            print(f"{n:3d}  {H:4d}  {ceil:9d}  {note}")
        except RuntimeError as e:
            print(f"{n:3d}  failed: {e}")


if __name__ == "__main__":
    main()
