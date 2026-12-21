#!/usr/bin/env python3
"""
Reproduce verified values of H(n) cited in build/source/main.tex.

Runs brute force for n<=3, SAT for n=4..8, and reports open n=16.

Usage:
  python h_threshold_verify.py           # full: least SAT threshold for n=4..8
  python h_threshold_verify.py --quick   # pin each value by SAT at H(n) and
                                         # UNSAT at H(n)-1, skipping the hard
                                         # n=7, m=3 instance (several minutes)
"""

from __future__ import annotations

import argparse
import sys

from h_threshold_bruteforce import compute_H as brute_H
from h_threshold_common import ceil_log2

try:
    from h_threshold_sat import compute_H as sat_H, sat_exists
except ImportError:
    sat_H = None  # type: ignore
    sat_exists = None


# Instances skipped by --quick (UNSAT certified by DRAT in proofs/).
HARD = {(7, 3)}

VERIFIED = {
    1: 0,
    2: 1,
    3: 2,
    4: 3,
    5: 3,
    6: 3,
    7: 4,
    8: 4,
}

PARTIAL = {
    16: {"lower": 5, "note": "Alon Prop.; H(16)=5 reported by chenhaoyu, not checked here (SAT too large)"},
}


def check_brute(n: int) -> int:
    return brute_H(n)


def check_sat(n: int) -> int:
    if sat_H is None:
        raise ImportError("python-sat required: pip install -r requirements.txt")
    return sat_H(n)


def check_sat_pinned(n: int, expected: int) -> tuple[int | None, str]:
    """SAT at `expected` and UNSAT at `expected - 1`, unless that is in HARD."""
    if sat_exists is None:
        raise ImportError("python-sat required: pip install -r requirements.txt")
    if not sat_exists(n, expected, fix_empty=True):
        return None, "SAT@m"
    m = expected - 1
    if m < 0:
        return expected, "SAT@m"
    if (n, m) in HARD:
        return expected, f"SAT@{expected}; UNSAT@{m} skipped (see proofs/)"
    if sat_exists(n, m, fix_empty=True):
        return None, "SAT@m-1"
    return expected, f"SAT@{expected}, UNSAT@{m}"


def main() -> None:
    parser = argparse.ArgumentParser(description="Verify H(n) values from the note")
    parser.add_argument(
        "--quick",
        action="store_true",
        help="Pin each value by SAT at H(n) and UNSAT at H(n)-1, skipping n=7 m=3",
    )
    args = parser.parse_args()

    ok = True
    print("=== Verified values (main.tex Propositions small-H, H7-H8) ===")
    print(f"{'n':>3}  {'H(n)':>4}  {'ceil':>4}  {'method':>10}  status")
    print("-" * 45)

    for n, expected in sorted(VERIFIED.items()):
        if n <= 3:
            got = check_brute(n)
            method = "brute"
        elif args.quick:
            got, method = check_sat_pinned(n, expected)
        else:
            got = check_sat(n)
            method = "SAT"
        status = "OK" if got == expected else "MISMATCH"
        if got != expected:
            ok = False
        shown = "?" if got is None else str(got)
        print(f"{n:3d}  {shown:>4}  {ceil_log2(n):4d}  {method:>10}  {status} (expected {expected})")

    print("\n=== Partial / open values ===")
    for n, info in sorted(PARTIAL.items()):
        print(f"n={n}: H(n)>={info['lower']}  ({info['note']})")

    if args.quick:
        print("\n--quick: n=7, m=3 UNSAT not re-solved; it is certified by the")
        print("DRAT proof of proofs/H_n7_m3_sym.cnf (see proofs/MANIFEST.md).")

    print("\n" + ("All checks passed." if ok else "Some checks FAILED."))
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
