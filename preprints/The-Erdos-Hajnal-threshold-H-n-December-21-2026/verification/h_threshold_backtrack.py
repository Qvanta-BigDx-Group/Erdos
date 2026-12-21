#!/usr/bin/env python3
"""
Backtracking search for H(n) with pair-surjection pruning (n <= 5).

For n=4 enumerates 4^16 assignments with early pruning when a completed pair
 fails to surject onto X. Faster than naive brute force for n=4; still infeasible
for n>=5 without SAT.

Usage:
  python h_threshold_backtrack.py
  python h_threshold_backtrack.py --n 4
"""

from __future__ import annotations

import argparse
from itertools import combinations

from h_threshold_common import all_subsets, ceil_log2, power_set_indices


def exists_f_pruned(n: int, m: int) -> bool:
    X = tuple(range(n))
    subs, idx = power_set_indices(n)
    pair_indices = {
        frozenset(p): [idx[s] for s in all_subsets(frozenset(p))]
        for p in combinations(X, 2)
    }
    f = [0] * len(subs)
    prune_pairs = m <= 2 and n >= 2

    def surjects(indices: list[int]) -> bool:
        return len({f[i] for i in indices}) == n

    def check_all() -> bool:
        return all(
            len({f[idx[s]] for s in all_subsets(frozenset(Y))}) == n
            for r in range(m, n + 1)
            for Y in combinations(X, r)
        )

    def dfs(i: int) -> bool:
        if i == len(subs):
            return check_all()
        for v in range(n):
            f[i] = v
            if prune_pairs:
                ok = True
                for inds in pair_indices.values():
                    if max(inds) <= i and not surjects(inds):
                        ok = False
                        break
                if not ok:
                    continue
            if dfs(i + 1):
                return True
        return False

    return dfs(0)


def compute_H(n: int) -> int:
    for m in range(0, n + 2):
        if exists_f_pruned(n, m):
            return m
    raise RuntimeError(f"no threshold for n={n}")


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--n", type=int, default=None)
    parser.add_argument("--max-n", type=int, default=4)
    args = parser.parse_args()

    targets = [args.n] if args.n is not None else list(range(1, args.max_n + 1))
    print(f"{'n':>3}  {'H(n)':>4}  {'ceil_log2':>9}")
    for n in targets:
        if n >= 5:
            print(f"{n:3d}  skip (use h_threshold_sat.py)")
            continue
        H = compute_H(n)
        print(f"{n:3d}  {H:4d}  {ceil_log2(n):9d}")


if __name__ == "__main__":
    main()
