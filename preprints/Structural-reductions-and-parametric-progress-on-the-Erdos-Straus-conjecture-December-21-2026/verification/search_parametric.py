#!/usr/bin/env python3
"""Exhaustive classifier for Salez-type (L,M) templates on progressions n = Q t + R.

A template is a witness
    x = a L,   y = b L M,   z = c L M n,
with L = l t + l0 and M = m t + m0 integer polynomials in t that are positive
for all large t, and fixed positive integers a, b, c. Clearing denominators,
4/n = 1/x + 1/y + 1/z is equivalent to the polynomial identity

    4abc L M = bc M n + ac n + ab.                                  (*)

Comparing coefficients of t^2, t^1, t^0 in (*) determines every solution:

  * m > 0:  l = Q/(4a),  m = aQ/(bE),  m0 = a(cR + b)/(bcE),
            where E = 4a l0 - R must be a positive divisor of aQ/b.
  * m = 0:  M = m0 > 0 constant,  b m0 (4a l - Q) = aQ,
            4abc l0 m0 = bc m0 R + ac R + ab.
  * m < 0 is excluded because M must be eventually positive.

For fixed (a, b, c) there are therefore only finitely many candidates, and the
search below is exhaustive in l, l0, m, m0 (no bound on these). The only
bound is 1 <= a, b, c <= A (default A = 40). Every hit is re-checked with
exact integer arithmetic on t = 0..199 wherever n, L, M > 0.

The script prints the outcome for every progression reported in the paper and
asserts that it matches the paper's statements.
"""

from __future__ import annotations

import sys
import time
from math import gcd

A_DEFAULT = 40


def divisors(x: int) -> list[int]:
    out, i = [], 1
    while i * i <= x:
        if x % i == 0:
            out.append(i)
            if i != x // i:
                out.append(x // i)
        i += 1
    return sorted(out)


def classify(Q: int, R: int, A: int = A_DEFAULT) -> list[tuple[int, ...]]:
    """All (l, l0, m, m0, a, b, c) with 1 <= a,b,c <= A solving (*)."""
    hits: list[tuple[int, ...]] = []
    for a in range(1, A + 1):
        for b in range(1, A + 1):
            if (a * Q) % b:
                continue
            K = a * Q // b
            for c in range(1, A + 1):
                for E in divisors(K):
                    # m > 0 branch
                    if Q % (4 * a) == 0 and (E + R) % (4 * a) == 0:
                        num = a * (c * R + b)
                        if num % (b * c * E) == 0:
                            hits.append((Q // (4 * a), (E + R) // (4 * a), K // E,
                                         num // (b * c * E), a, b, c))
                    # m = 0 branch: E plays the role of m0
                    m0 = E
                    if (K // m0 + Q) % (4 * a):
                        continue
                    l = (K // m0 + Q) // (4 * a)
                    num0 = b * c * m0 * R + a * c * R + a * b
                    if num0 % (4 * a * b * c * m0) == 0:
                        hits.append((l, num0 // (4 * a * b * c * m0), 0, m0, a, b, c))
    return sorted(set(hits))


def recheck(h: tuple[int, ...], Q: int, R: int) -> None:
    l, l0, m, m0, a, b, c = h
    checked = 0
    for t in range(200):
        n, L, M = Q * t + R, l * t + l0, m * t + m0
        if n <= 0 or L <= 0 or M <= 0:
            continue
        x, y, z = a * L, b * L * M, c * L * M * n
        assert 4 * x * y * z == n * (y * z + x * z + x * y), (h, Q, R, t)
        checked += 1
    assert checked >= 150, (h, Q, R)


def is_square_mod(r: int, q: int) -> bool:
    return any((u * u - r) % q == 0 for u in range(q))


def fmt(h: tuple[int, ...]) -> str:
    l, l0, m, m0, a, b, c = h
    return f"L={l}t{l0:+d}, M={m}t{m0:+d}, (a,b,c)=({a},{b},{c})"


# (Q, R, expected template in the paper or None for "no template")
PAPER_POSITIVE = {
    (120, -23): (15, -1, 16, -3, 2, 1, 2),
    (56, 33): (7, 5, 8, 5, 2, 2, 1),
    (72, 17): (18, 5, 12, 3, 1, 2, 2),
    (120, 41): (30, 11, 20, 7, 1, 2, 2),
    (24, 17): (6, 5, 4, 3, 1, 2, 2),
    (168, 97): (21, 13, 12, 7, 2, 4, 4),
    (168, 145): (21, 19, 24, 21, 2, 2, 1),
    (56, 17): (7, 3, 16, 5, 2, 1, 2),
}
PAPER_NEGATIVE = [(40, 9), (80, 9), (80, 49), (60, 1), (84, 1), (120, 1), (24, 1),
                  (168, 1), (168, 25), (168, 121), (28, 25), (35, 6), (15, 1)]
MOD120 = [1, 49, 81, 121, 169, 241, 321, 361, 441, 529, 601, 721]
MOD120_WITH_TEMPLATES = {81, 321, 441}  # all = 81 (mod 120), all divisible by 3
MORDELL6 = [1, 121, 169, 289, 361, 529]


def main() -> None:
    A = int(sys.argv[1]) if len(sys.argv) > 1 else A_DEFAULT
    t0 = time.time()
    print(f"Exhaustive (L,M) classification, 1 <= a,b,c <= {A}, "
          "all integer l,l0,m,m0 with L,M eventually positive\n")

    print("Positive families reported in the paper:")
    for (Q, R), want in PAPER_POSITIVE.items():
        hits = classify(Q, R, A)
        for h in hits:
            recheck(h, Q, R)
        assert want in hits, (Q, R)
        print(f"  n={Q}t{R:+d}: {len(hits)} template(s); paper's {fmt(want)} found")

    print("\nProgressions reported without a template:")
    for Q, R in PAPER_NEGATIVE:
        hits = classify(Q, R, A)
        sq = is_square_mod(R, Q) and gcd(Q, R) == 1
        print(f"  n={Q}t+{R}: {len(hits)} template(s); "
              f"offset a unit square mod {Q}: {sq}")
        assert not hits, (Q, R, hits[:2])

    print("\nScan n=120t+r:")
    for r in MOD120:
        hits = classify(120, r, A)
        for h in hits:
            recheck(h, 120, r)
        extra = f" e.g. {fmt(hits[0])}" if hits else ""
        print(f"  r={r:3d} (r mod 120 = {r % 120:2d}, r mod 3 = {r % 3}): "
              f"{len(hits)} template(s){extra}")
        assert bool(hits) == (r in MOD120_WITH_TEMPLATES), r
        if hits:
            assert r % 3 == 0
    for h in ((5, 4, 16, 11, 6, 3, 2), (10, 7, 40, 28, 3, 3, 1)):
        assert h in classify(120, 81, A), h
        print(f"  120t+81 includes {fmt(h)}")

    print("\nMordell's six classes n=840t+r:")
    for r in MORDELL6:
        hits = classify(840, r, A)
        print(f"  r={r:3d}: {len(hits)} template(s)")
        assert not hits, r

    print(f"\nAll outcomes match the paper. Elapsed {time.time() - t0:.1f}s.")


if __name__ == "__main__":
    main()
