#!/usr/bin/env python3
"""
Brute-force computation of H(n) for very small n (no dependencies).

Enumerates all functions f: P(X) -> X. Feasible only for n <= 4 (4^16 assignments).

Usage:
  python h_threshold_bruteforce.py
  python h_threshold_bruteforce.py --max-n 4
"""

from __future__ import annotations

import argparse
from itertools import combinations, product

from h_threshold_common import all_subsets, ceil_log2, power_set_indices


def exists_f(n: int, m: int) -> bool:
    """True iff some f works at threshold m."""
    X = tuple(range(n))
    subs, idx = power_set_indices(n)
    for vals in product(X, repeat=len(subs)):
        f = [vals[idx[s]] for s in subs]
        ok = True
        for r in range(m, n + 1):
            for Y in combinations(X, r):
                im = {f[idx[s]] for s in all_subsets(Y)}
                if im != set(X):
                    ok = False
                    break
            if not ok:
                break
        if ok:
            return True
    return False


def compute_H(n: int) -> int:
    for m in range(0, n + 2):
        if exists_f(n, m):
            return m
    raise RuntimeError(f"no threshold for n={n}")


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-n", type=int, default=4)
    args = parser.parse_args()

    print(f"{'n':>3}  {'H(n)':>4}  {'ceil_log2':>9}")
    for n in range(1, args.max_n + 1):
        num_assignments = n ** (2**n)
        if num_assignments > 10_000_000:
            print(f"{n:3d}  skip ({num_assignments} assignments)")
            continue
        H = compute_H(n)
        print(f"{n:3d}  {H:4d}  {ceil_log2(n):9d}")


if __name__ == "__main__":
    main()
