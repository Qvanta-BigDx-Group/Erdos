#!/usr/bin/env python3
"""
Analysis of Mordell's six exceptional residue classes modulo 840.

Checks the following statements of the paper:
  1. Every existing parametric family avoids all six Mordell exceptional
     classes (mod-840 orbit analysis).
  2. The coefficient conditions in the proof of the obstruction theorem for
     the four (L,M) witness shapes (2L,2LM,LMn), (2L,LM,2LMn), (L,2LM,2LMn)
     and (2L,4LM,4LMn) on n = 840t + r.

Both are special cases of a classical theorem of Schinzel (Funct. Approx.
Comment. Math. 28 (2000), 187-194; see also Mordell, Diophantine Equations,
1969): if gcd(q,r) = 1 and r is a quadratic residue mod q, there is no
identity 4/(qt+r) = 1/F1(t) + 1/F2(t) + 1/F3(t) with polynomials F_i having
integer coefficients and positive leading coefficients.

Reference: Mordell (1969) showed that only
  r in {1, 121, 169, 289, 361, 529}  (mod 840)
remain unsettled by known parametric constructions; each r is a perfect
square mod 840 and satisfies r ≡ 1 (mod 24).
"""

from __future__ import annotations

import math

MORDELL6 = [1, 121, 169, 289, 361, 529]
MOD = 840  # = 2^3 * 3 * 5 * 7


# ---------------------------------------------------------------------------
# Part 1: Residue breakdown of the six exceptional classes
# ---------------------------------------------------------------------------

def residue_table() -> None:
    print("=== Mordell exceptional classes: residue breakdown ===\n")
    print(f"{'r':>5} | mod3 | mod4 | mod5 | mod7 | mod8 | mod24")
    print("-" * 50)
    for r in MORDELL6:
        print(f"{r:>5} |  {r%3}   |  {r%4}   |  {r%5}   |  {r%7}   |  {r%8}   |  {r%24}")
    print()
    print("Observation: every exceptional class satisfies r ≡ 1 (mod 24),")
    print("i.e. r ≡ 1 (mod 3) AND r ≡ 1 (mod 8) simultaneously.")
    print()


# ---------------------------------------------------------------------------
# Part 2: Mod-840 orbits of all known parametric families
# ---------------------------------------------------------------------------

def mod840_orbits() -> None:
    """Show that every existing family's mod-840 orbit avoids all six classes."""
    print("=== Mod-840 orbits of known parametric families ===\n")

    families = [
        ("even  (n=2m)",      2,   0),
        ("120t-23 (Salez)",  120, -23),
        ("56t+33 (Mordell)",  56,  33),
        ("72t+17",            72,  17),
        ("120t+41",          120,  41),
        ("24t+17",            24,  17),
        ("168t+97",          168,  97),
        ("168t+145",         168, 145),
        ("56t+17",            56,  17),
    ]

    for name, coeff, offset in families:
        orbit = sorted({(coeff * t + offset) % MOD for t in range(MOD)})
        hits = [r for r in orbit if r in MORDELL6]
        print(f"  {name:<20}: {len(orbit):3d} residues mod 840 | Mordell6 hits: {hits or 'NONE'}")

    print()
    print("Families blocked by congruence (never ≡ 1 mod 24):")
    print("  mod3  (n≡2 mod3)  : n ≡ 2 (mod 3) — all Mordell6 ≡ 1 (mod 3)")
    print("  mod4  (n≡3 mod4)  : n ≡ 3 (mod 4) — all Mordell6 ≡ 1 (mod 4)")
    print("  mod8  (n≡5 mod8)  : n ≡ 5 (mod 8) — all Mordell6 ≡ 1 (mod 8)")
    print()
    print("CONCLUSION: no existing family (Lean-formalized or Python-verified)")
    print("ever produces a value n ≡ r (mod 840) for any exceptional r.")
    print()


# ---------------------------------------------------------------------------
# Part 3: Algebraic no-go for linear (L,M) templates
# ---------------------------------------------------------------------------

def _gcd_check(r: int) -> dict:
    """
    For n = 840t + r, L = at + b, M = ct + d, the Lean template variants give:

    Variant A  (16LM = 2Mn + 2n + 4, i.e. x=2L, y=2LM, z=LMn):
        a = 105,  c = 840 / D,  d = (r+2) / D,   D = 8b - r.

    Variant B  (16LM = 2Mn + 4n + 2, i.e. x=2L, y=LM, z=2LMn):
        a = 105,  c = 1680 / D, d = (2r+1) / D,  D = 8b - r.

    For integer solutions, D must be a positive divisor of both numerators.
    """
    D_residue = (-r) % 8  # D = 8b - r ≡ -r (mod 8)
    gA = math.gcd(840, r + 2)
    gB = math.gcd(1680, 2 * r + 1)
    divs_gA_mod8 = sorted({d % 8 for d in range(1, gA + 1) if gA % d == 0})
    divs_gB_mod8 = sorted({d % 8 for d in range(1, gB + 1) if gB % d == 0})
    return {
        "r": r,
        "r+2": r + 2,
        "2r+1": 2 * r + 1,
        "D mod 8": D_residue,
        "gcd(840,r+2)": gA,
        "gcd(1680,2r+1)": gB,
        "div(gA) mod8": divs_gA_mod8,
        "div(gB) mod8": divs_gB_mod8,
        "blocked_A": D_residue not in divs_gA_mod8,
        "blocked_B": D_residue not in divs_gB_mod8,
    }


def algebraic_nogo() -> None:
    """
    Prove the algebraic obstruction for both Lean (L,M) template variants.

    For each variant, matching powers of t in the key polynomial identity
    forces D := 8b - r ≡ 7 (mod 8) (since r ≡ 1 mod 8).
    Integer solutions exist only if D divides gcd(K, numerator(d)).
    We show gcd = 3 for all six classes, and 3 has no divisors ≡ 7 (mod 8).
    """
    print("=== Algebraic no-go: linear (L,M) templates on Mordell classes ===\n")
    print("Template A: 16LM = 2Mn + 2n + 4  →  D | gcd(840, r+2)  with  D = 8b-r")
    print("Template B: 16LM = 2Mn + 4n + 2  →  D | gcd(1680,2r+1) with  D = 8b-r\n")

    all_blocked = True
    for r in MORDELL6:
        info = _gcd_check(r)
        blocked = info["blocked_A"] and info["blocked_B"]
        all_blocked = all_blocked and blocked
        status = "BLOCKED" if blocked else "NOT BLOCKED (unexpected)"
        print(f"  r = {r:3d}: D ≡ {info['D mod 8']} (mod 8)")
        print(f"          gcd(840, r+2={info['r+2']}) = {info['gcd(840,r+2)']},  "
              f"divisors mod 8: {info['div(gA) mod8']}")
        print(f"          gcd(1680,2r+1={info['2r+1']}) = {info['gcd(1680,2r+1)']}, "
              f"divisors mod 8: {info['div(gB) mod8']}")
        print(f"          → {status}\n")

    if all_blocked:
        print("THEOREM VERIFIED: Both Lean (L,M) template variants are algebraically")
        print("incompatible with n = 840t + r for every Mordell exceptional r.")
        print()
        print("Root cause:")
        print("  r ≡ 1 (mod 8)  →  D = 8b - r ≡ 7 (mod 8)  for any integer b.")
        print("  r + 2 ≡ 3 (mod 8), and (r+2) = 3 * q with q odd, gcd(q, 280) = 1")
        print("  for all six values, giving gcd(840, r+2) = 3.")
        print("  The only divisors of 3 are 1 ≡ 1 and 3 ≡ 3 (mod 8);")
        print("  neither equals 7, so no integer b exists when c > 0.")
        print("  If c = 0 (M constant), then d | 3 and dD ≡ 3 (mod 8) would need")
        print("  d ≡ 5 (mod 8); impossible.")
        print()
    else:
        print("WARNING: unexpected result — check the analysis above.")
    other_shapes()


def other_shapes() -> None:
    """Coefficient conditions for (L,2LM,2LMn) and (2L,4LM,4LMn)."""
    print("=== The two other shapes: (L,2LM,2LMn) and (2L,4LM,4LMn) ===\n")
    print("(L,2LM,2LMn):  8LM = 2Mn + n + 1  ->  cE = 420, dE = (r+1)/2, E = 4b-r ≡ 3 (mod 4)")
    print("(2L,4LM,4LMn): 16LM = 2Mn + n + 1 ->  cD = 420, dD = (r+1)/2, D = 8b-r ≡ 7 (mod 8)")
    print("               c = 0 gives 2d(a-105) = 105, impossible by parity\n")
    ok = True
    for r in MORDELL6:
        h = (r + 1) // 2
        g = math.gcd(420, h)
        divs = [e for e in range(1, g + 1) if g % e == 0]
        blocked = (h % 4 == 1 and g in (1, 5)
                   and all(e % 4 == 1 for e in divs)
                   and all(e % 8 != 7 for e in divs)
                   and math.gcd(105, h) in (1, 5))
        ok = ok and blocked
        print(f"  r = {r:3d}: (r+1)/2 = {h:3d} ≡ {h % 4} (mod 4), gcd(420,(r+1)/2) = {g}, "
              f"divisors {divs} -> {'BLOCKED' if blocked else 'NOT BLOCKED'}")
    print()
    if ok:
        print("VERIFIED: both further shapes are blocked on all six classes.")
    else:
        print("WARNING: unexpected result.")
    print()


# ---------------------------------------------------------------------------
# Part 4: What a covering template would need
# ---------------------------------------------------------------------------

def covering_requirements() -> None:
    """
    Describe what any new identity must look like to cover Mordell's classes.
    """
    print("=== Requirements for a covering identity ===\n")
    print("Any parametric identity for n = 840t + r (r in Mordell6) must:")
    print()
    print("  1. Target n ≡ 1 (mod 24), i.e., n ≡ 1 (mod 3) AND n ≡ 1 (mod 8).")
    print("     No family in the paper lands in a Mordell exceptional class mod 840.")
    print()
    print("  2. Not be a polynomial identity at all. By Schinzel's theorem")
    print("     (gcd(q,r) = 1, r a square mod q => no identity")
    print("     4/(qt+r) = 1/F1(t) + 1/F2(t) + 1/F3(t) with F_i in Z[t] having")
    print("     positive leading coefficients), this excludes linear or")
    print("     quadratic L(t), M(t), any other factored witness shape, and any")
    print("     finite cover of 840t+r by sub-progressions Qt+r' with identities:")
    print("     for s ≡ sqrt(r) (mod 840) with gcd(s,Q) = 1, the class s^2 mod Q")
    print("     lies inside 840t+r and is a primitive square class, so it is")
    print("     contained in no progression that carries an identity.")
    print()
    print("  3. Residues mod 5 and mod 7 (all are nonzero squares):")
    print()
    print(f"  {'r':>5} | mod5 | mod7 | square mod 5 | square mod 7")
    print("  " + "-" * 50)
    sq5 = {(u * u) % 5 for u in range(1, 5)}
    sq7 = {(u * u) % 7 for u in range(1, 7)}
    for r in MORDELL6:
        print(f"  {r:>5} |  {r%5}   |  {r%7}   | {str(r % 5 in sq5):>12} | {str(r % 7 in sq7):>12}")
    print()
    print("  Check of the sub-progression argument for Q = 840 * 11 * 13:")
    Q = 840 * 11 * 13
    for r in MORDELL6:
        s0 = math.isqrt(r)
        s = next(s0 + 840 * j for j in range(10**4) if math.gcd(s0 + 840 * j, Q) == 1)
        cls = (s * s) % Q
        assert cls % 840 == r and math.gcd(cls, Q) == 1
        print(f"    r = {r:3d}: s = {s}, s^2 mod Q = {cls} ≡ {cls % 840} (mod 840), unit square mod Q")
    print()


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def main() -> None:
    residue_table()
    mod840_orbits()
    algebraic_nogo()
    covering_requirements()


if __name__ == "__main__":
    main()
