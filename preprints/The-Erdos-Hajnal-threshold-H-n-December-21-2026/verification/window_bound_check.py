#!/usr/bin/env python3
"""
Numerical sanity checks for Theorem (window lower bound) in build/source/main.tex.

Theorem: for k >= 4 and  2^k - floor(k/2) + 2 <= n <= 2^k,
         H(n) >= ceil(log2 n) + 1.

This script does NOT prove the theorem; it checks the *arithmetic hypotheses*
used in its proof for k = 4..K, and lists the new non-power-of-two values it
covers. It verifies:

  (H1) edge-concentration hypothesis at the top of the window:
       2^k - t + 1 >= 4 t (t-1),           t = floor(k/2);
  (H2) the convexity inequality            4 t (t-1) <= k (k-2);
  (H3) the window lies above 2^{k-1}, so   ceil(log2 n) = k on it;
  (H4) consistency with SAT data: the smallest covered n exceeds 8.

Usage:  python window_bound_check.py [--kmax 16]
"""

from __future__ import annotations

import argparse


def floor_half(k: int) -> int:
    return k // 2


def is_power_of_two(n: int) -> bool:
    return n > 0 and (n & (n - 1)) == 0


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--kmax", type=int, default=12)
    args = ap.parse_args()

    print(f"{'k':>3} {'t':>3} {'lo':>8} {'hi':>8} {'window':>14} {'new non-powers':>22}")
    smallest_covered = None
    for k in range(4, args.kmax + 1):
        t = floor_half(k)
        hi = 2 ** k
        lo = 2 ** k - t + 2
        assert (2 ** k - t + 1) >= 4 * t * (t - 1), f"(H1) fails at k={k}"
        assert 4 * t * (t - 1) <= k * (k - 2), f"(H2) fails at k={k}"
        assert lo > 2 ** (k - 1), f"(H3) fails at k={k}"
        nonpow = [n for n in range(lo, hi + 1) if not is_power_of_two(n)]
        if smallest_covered is None:
            smallest_covered = lo
        print(f"{k:>3} {t:>3} {lo:>8} {hi:>8} {f'[{lo},{hi}]':>14} {str(nonpow):>22}")

    assert smallest_covered > 8, "(H4) would conflict with SAT data n<=8"
    print(f"\n(H4) smallest n covered by any window (k>=4) = {smallest_covered} > 8  OK")
    print("All arithmetic hypotheses of the window theorem hold.")


if __name__ == "__main__":
    main()
