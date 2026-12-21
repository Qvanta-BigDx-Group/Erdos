#!/usr/bin/env python3
"""Report mod-5 / mod-7 coverage by the paper's families and lifting.

An integer n >= 2 counts as covered if one of the following gives an explicit,
re-checked witness:
  * the elementary families (even n, n = 2 mod 3, n = 3 mod 4, n = 5 mod 8);
  * lifting (scaling) a witness for 3, 5 or 7 to a proper multiple n;
  * Salez's 120t-23, Mordell's 56t+33, and the six (L,M) families of the
    paper (72t+17, 120t+41, 24t+17, 168t+97, 168t+145, 56t+17).

The paper states that the uncovered integers all satisfy n = 1 (mod 24), that
n = 0, 2 (mod 5) and n = 0, 3, 5, 6 (mod 7) contain no uncovered integer, and
that 193, 673, 1129, 1201 are uncovered. The script asserts these statements.
"""

from __future__ import annotations

from verify_identities import (
    erdos_straus_holds,
    verify_120t41,
    verify_168t97,
    verify_168t145,
    verify_24t17,
    verify_56t17,
    verify_72t17,
    verify_mod3_two,
    verify_mod4_three,
    verify_mod8_five,
    verify_mordell_56t33,
    verify_salez_120t23,
)

LIMIT = 20000
BASE = {3: (1, 4, 12), 5: (2, 4, 20), 7: (2, 15, 210)}

LM_FAMILIES = [
    ("120t-23", 120, -23, 1, verify_salez_120t23),
    ("56t+33", 56, 33, 0, verify_mordell_56t33),
    ("72t+17", 72, 17, 0, verify_72t17),
    ("120t+41", 120, 41, 0, verify_120t41),
    ("24t+17", 24, 17, 0, verify_24t17),
    ("168t+97", 168, 97, 0, verify_168t97),
    ("168t+145", 168, 145, 0, verify_168t145),
    ("56t+17", 56, 17, 0, verify_56t17),
]


def cover(n: int) -> str | None:
    """Name of the first family or lifting step that gives a checked witness."""
    if n % 2 == 0:
        m = n // 2
        assert erdos_straus_holds(n, m, m + 1, m * (m + 1))
        return "even"
    if n % 3 == 2:
        verify_mod3_two(n)
        return "mod3"
    if n % 4 == 3:
        verify_mod4_three(n)
        return "mod4"
    if n % 8 == 5:
        verify_mod8_five((n + 3) // 8)
        return "mod8"
    for p, (x, y, z) in BASE.items():
        if n % p == 0 and n > p:
            k = n // p
            assert erdos_straus_holds(n, k * x, k * y, k * z)
            return f"lift{p}"
    for name, Q, R, t_min, verify in LM_FAMILIES:
        if (n - R) % Q == 0 and (n - R) // Q >= t_min:
            nn, *_ = verify((n - R) // Q)
            assert nn == n
            return name
    if n in BASE:
        assert erdos_straus_holds(n, *BASE[n])
        return "base"
    return None


def report(modulus: int, gaps_all: list[int]) -> dict[int, list[int]]:
    print(f"\n=== mod {modulus} (2 <= n <= {LIMIT}) ===")
    out: dict[int, list[int]] = {}
    for r in range(modulus):
        total = sum(1 for n in range(2, LIMIT + 1) if n % modulus == r)
        gaps = [n for n in gaps_all if n % modulus == r]
        out[r] = gaps
        pct = 100.0 * (total - len(gaps)) / total
        print(f"  r={r}: {total - len(gaps)}/{total} ({pct:.2f}%)  first gaps: {gaps[:8]}")
    return out


def main() -> None:
    gaps = [n for n in range(2, LIMIT + 1) if cover(n) is None]
    print(f"Uncovered integers 2 <= n <= {LIMIT}: {len(gaps)}")
    outside = [n for n in gaps if n % 24 != 1]
    print(f"Uncovered integers with n != 1 (mod 24): {len(outside)}")
    assert not outside

    by5 = report(5, gaps)
    by7 = report(7, gaps)
    assert not by5[0] and not by5[2]
    assert not by7[0] and not by7[3] and not by7[5] and not by7[6]
    assert all(by5[r] for r in (1, 3, 4)) and all(by7[r] for r in (1, 2, 4))

    print("\nExamples cited in the paper (n = 1 mod 24, uncovered, prime):")
    for n in (193, 673, 1129, 1201):
        assert n in gaps and all(n % d for d in range(2, int(n ** 0.5) + 1))
        print(f"  n={n}: n mod 5 = {n % 5}, n mod 7 = {n % 7}, n mod 24 = {n % 24}")

    print("\nExample dispatch:")
    for n in (16, 31, 61, 81, 97, 121, 201, 241, 9, 29, 49, 129, 553, 193):
        print(f"  n={n:4d} -> {cover(n)}")
    print("\nAll coverage statements of the paper confirmed.")


if __name__ == "__main__":
    main()
