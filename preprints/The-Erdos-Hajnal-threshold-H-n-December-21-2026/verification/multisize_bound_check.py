#!/usr/bin/env python3
"""
Numerical verification of the bookkeeping identities in build/source/main.tex,
Section "Multi-size collisions and a reduction to anti-Ramsey".

For f : P(X) -> X and Y subseteq X with |Y| = k, with
    c_v   = #{ A subseteq Y : f(A) = v },
    q_j(Y)= #distinct values of f on the j-subsets of Y,
we check on random f (all Y) the two claims:

  (Deficiency identity, Prop.)   2^k - #Im_f(Y) = sum_v max(0, c_v - 1).
  (Multi-size bound, Prop.)      #Im_f(Y) <= sum_{j=0}^{k} q_j(Y).

Usage:  python multisize_bound_check.py [--nmax 6] [--trials 80]
"""

from __future__ import annotations

import argparse
import itertools
import random
from collections import Counter

from h_threshold_common import all_subsets


def test_n(n: int, trials: int) -> None:
    X = list(range(n))
    subs = [
        frozenset(s)
        for s in itertools.chain.from_iterable(
            itertools.combinations(X, r) for r in range(n + 1)
        )
    ]
    for _ in range(trials):
        f = {s: random.randrange(n) for s in subs}
        for r in range(0, n + 1):
            for Yt in itertools.combinations(X, r):
                sub_of_Y = [frozenset(s) for s in all_subsets(Yt)]
                im = {f[s] for s in sub_of_Y}

                # Deficiency identity
                c = Counter(f[s] for s in sub_of_Y)
                defic = sum(max(0, cv - 1) for cv in c.values())
                assert (2 ** r - len(im)) == defic, (n, Yt, "deficiency identity")

                # Multi-size bound
                qsum = 0
                for j in range(0, r + 1):
                    vals = {f[s] for s in sub_of_Y if len(s) == j}
                    qsum += len(vals)
                assert len(im) <= qsum, (n, Yt, len(im), qsum, "multi-size bound")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--nmax", type=int, default=6)
    ap.add_argument("--trials", type=int, default=80)
    args = ap.parse_args()
    for n in range(1, args.nmax + 1):
        trials = args.trials if n < 6 else max(10, args.trials // 5)
        test_n(n, trials)
        print(f"n={n}: deficiency identity AND multi-size bound hold (random f)")
    print("ALL OK")


if __name__ == "__main__":
    main()
