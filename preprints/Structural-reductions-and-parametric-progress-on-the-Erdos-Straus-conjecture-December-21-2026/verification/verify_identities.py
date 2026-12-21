#!/usr/bin/env python3
"""Verify Erdős–Straus witnesses and machine-checked parametric families."""

from __future__ import annotations


def erdos_straus_holds(n: int, x: int, y: int, z: int) -> bool:
    """Check 4*n*x*y*z == n*(y*z + x*z + x*y) for positive integers."""
    if min(n, x, y, z) < 1:
        return False
    return 4 * x * y * z == n * (y * z + x * z + x * y)


def verify_even(m: int) -> tuple[int, int, int]:
    x, y, z = m, m + 1, m * (m + 1)
    assert erdos_straus_holds(2 * m, x, y, z)
    return x, y, z


def verify_mod3_two(n: int) -> tuple[int, int, int]:
    s = (n + 1) // 3
    x, y, z = n, s, n * s
    assert erdos_straus_holds(n, x, y, z)
    return x, y, z


def verify_mod4_three(n: int) -> tuple[int, int, int]:
    u = (n + 1) // 4
    t = n * (n + 1) // 2
    x, y, z = u, t, t
    assert erdos_straus_holds(n, x, y, z)
    return x, y, z


def verify_mod8_five(t: int) -> tuple[int, int, int, int]:
    n = 8 * t - 3
    x, y, z = 2 * t, t * n, 2 * t * n
    assert erdos_straus_holds(n, x, y, z)
    return n, x, y, z


def verify_salez_120t23(t: int) -> tuple[int, int, int, int]:
    """Salez identity: n = 120t - 23, witness (2L, LM, 2LMn)."""
    n = 120 * t - 23
    L = 15 * t - 1
    M = 16 * t - 3
    x, y, z = 2 * L, L * M, 2 * L * M * n
    assert erdos_straus_holds(n, x, y, z)
    assert 16 * L * M == 2 * M * n + 4 * n + 2
    return n, x, y, z


def verify_mordell_56t33(t: int) -> tuple[int, int, int, int]:
    """Mordell piecewise identity: n = 56t + 33, witness (2L, 2LM, LMn)."""
    n = 56 * t + 33
    L = 7 * t + 5
    M = 8 * t + 5
    x, y, z = 2 * L, 2 * L * M, L * M * n
    assert erdos_straus_holds(n, x, y, z)
    assert 16 * L * M == 2 * M * n + 2 * n + 4
    return n, x, y, z


def verify_56t17(t: int) -> tuple[int, int, int, int]:
    """Search hit: n = 56t + 17, witness (2L, LM, 2LMn) (Salez template)."""
    n = 56 * t + 17
    L = 7 * t + 3
    M = 16 * t + 5
    x, y, z = 2 * L, L * M, 2 * L * M * n
    assert erdos_straus_holds(n, x, y, z)
    assert 16 * L * M == 2 * M * n + 4 * n + 2
    return n, x, y, z


def verify_72t17(t: int) -> tuple[int, int, int, int]:
    """Search hit: n = 72t + 17, witness (L, 2LM, 2LMn)."""
    n = 72 * t + 17
    L = 18 * t + 5
    M = 12 * t + 3
    x, y, z = L, 2 * L * M, 2 * L * M * n
    assert erdos_straus_holds(n, x, y, z)
    return n, x, y, z


def verify_120t41(t: int) -> tuple[int, int, int, int]:
    """Search hit: n = 120t + 41, witness (L, 2LM, 2LMn)."""
    n = 120 * t + 41
    L = 30 * t + 11
    M = 20 * t + 7
    x, y, z = L, 2 * L * M, 2 * L * M * n
    assert erdos_straus_holds(n, x, y, z)
    return n, x, y, z


def verify_24t17(t: int) -> tuple[int, int, int, int]:
    """Search hit: n = 24t + 17, witness (L, 2LM, 2LMn)."""
    n = 24 * t + 17
    L = 6 * t + 5
    M = 4 * t + 3
    x, y, z = L, 2 * L * M, 2 * L * M * n
    assert erdos_straus_holds(n, x, y, z)
    return n, x, y, z


def verify_168t97(t: int) -> tuple[int, int, int, int]:
    """Search hit: n = 168t + 97, witness (2L, 4LM, 4LMn)."""
    n = 168 * t + 97
    L = 21 * t + 13
    M = 12 * t + 7
    x, y, z = 2 * L, 4 * L * M, 4 * L * M * n
    assert erdos_straus_holds(n, x, y, z)
    return n, x, y, z


def verify_168t145(t: int) -> tuple[int, int, int, int]:
    """Search hit: n = 168t + 145, witness (2L, 2LM, LMn)."""
    n = 168 * t + 145
    L = 21 * t + 19
    M = 24 * t + 21
    x, y, z = 2 * L, 2 * L * M, L * M * n
    assert erdos_straus_holds(n, x, y, z)
    return n, x, y, z


def verify_mod20_base_cases() -> None:
    cases = {
        9: (3, 10, 90),
        49: (14, 147, 294),
        129: (43, 258, 258),
        149: (38, 2086, 19817),  # brute search; no uniform template for n ≡ 9 (mod 20)
    }
    for n, (x, y, z) in cases.items():
        assert erdos_straus_holds(n, x, y, z), n


def main() -> None:
    for m in range(1, 8):
        verify_even(m)
    for n in (2, 5, 8, 11, 14):
        verify_mod3_two(n)
    for n in (3, 7, 11, 15, 19):
        verify_mod4_three(n)
    for t in range(1, 8):
        verify_mod8_five(t)
        verify_salez_120t23(t)
    for t in range(0, 8):
        verify_mordell_56t33(t)
        verify_56t17(t)
        verify_72t17(t)
        verify_120t41(t)
        verify_24t17(t)
        verify_168t97(t)
        verify_168t145(t)
    verify_mod20_base_cases()
    print("All verified families passed.")


if __name__ == "__main__":
    main()
