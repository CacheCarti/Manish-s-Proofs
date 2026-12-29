"""
fold_peel.py — FOLD-PEEL (Engine 14)

Reusable exact-arithmetic utilities for multi-level base-p peeling and
q-probe 2x2 determinant / bad-prime auditing (extracted from Paper 2,
Theorems 1.3 and 1.4).
"""

from fractions import Fraction
import math
from typing import Dict, List, Set, Tuple


def vp_int(n: int, p: int) -> int:
    if n == 0:
        return 999999
    n = abs(n)
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def vp_frac(x: Fraction, p: int) -> int:
    if x == 0:
        return 999999
    return vp_int(x.numerator, p) - vp_int(x.denominator, p)


def egcd(a: int, b: int) -> Tuple[int, int, int]:
    """Iterative extended Euclidean algorithm returning (g, x, y) with a*x + b*y = g >= 0."""
    old_r, r = a, b
    old_s, s = 1, 0
    old_t, t = 0, 1
    while r != 0:
        q = old_r // r
        old_r, r = r, old_r - q * r
        old_s, s = s, old_s - q * s
        old_t, t = t, old_t - q * t
    if old_r < 0:
        return -old_r, -old_s, -old_t
    return old_r, old_s, old_t


def factor_int(n: int) -> Dict[int, int]:
    """Trial-division prime factorization (for small/medium integers & determinant audits)."""
    n = abs(n)
    factors: Dict[int, int] = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            factors[d] = factors.get(d, 0) + 1
            n //= d
        d = 3 if d == 2 else d + 2
    if n > 1:
        factors[n] = factors.get(n, 0) + 1
    return factors


def d3_term(k: int) -> Fraction:
    res = Fraction(1)
    for j in range(k):
        res *= Fraction(3 * j + 1, 3 * (j + 1))
    return (6 * k + 1) * (res ** 6)


def w_d3_q(u: int, q: int) -> Fraction:
    q5 = q ** 5
    ra = Fraction(1)
    for n in range(u):
        ra *= Fraction((3 * n + 1) ** 5 - q5, (3 * n + 1) ** 5)
    for n in range(1, u + 1):
        ra *= Fraction((3 * n) ** 5, (3 * n) ** 5 + q5)
    return d3_term(u) * ra


def d3_dougall_q_row(q: int) -> Tuple[Tuple[Fraction, Fraction], Set[int]]:
    """
    Return the exact rational probe row (c3(q), c5(q)) and bad primes p = 1 (mod 6)
    for Swisher (D.3) Theorem 1.3(2).
    """
    if q % 6 != 1 or q < 7:
        raise ValueError(f"Expected q = 1 (mod 6), q >= 7, got {q}")
    lim = (q - 1) // 3
    bad: Set[int] = {q}
    c3 = Fraction(0)
    c5 = Fraction(0)
    for u in range(lim + 1):
        wu = w_d3_q(u, q)
        for pr in factor_int(wu.denominator):
            if pr % 6 == 1:
                bad.add(pr)
        c3 += wu * ((6 * u + 1) ** 2 - 1)
        c5 += wu * ((6 * u + 1) ** 4 - 1)
    return (c3, c5), bad


def audit_q_probe_rows(
    rows: Dict[int, Tuple[Fraction, Fraction]],
    bad_primes: Dict[int, Set[int]],
    prime_filter_mod: int = 6,
    prime_filter_rem: int = 1,
) -> Dict[str, object]:
    """
    Given a dictionary of exact rational 2-component probe rows {q: (c_a, c_b)}
    and their bad denominator/self primes {q: set_of_primes}, compute:
      - all pairwise determinants Delta(q1, q2) = c_a(q1)*c_b(q2) - c_b(q1)*c_a(q2)
      - exact numerator gcd across all pairs
      - exact joint-exception primes (congruent to rem mod mod) failing every pair.
    """
    qs = sorted(rows.keys())
    dets: Dict[Tuple[int, int], Fraction] = {}
    for i in range(len(qs)):
        for j in range(i + 1, len(qs)):
            q1, q2 = qs[i], qs[j]
            a1, b1 = rows[q1]
            a2, b2 = rows[q2]
            dets[(q1, q2)] = a1 * b2 - b1 * a2

    nums = [abs(d.numerator) for d in dets.values() if d != 0]
    g_all = 0
    for nm in nums:
        g_all = math.gcd(g_all, nm)

    g_fac = factor_int(g_all) if g_all > 0 else {}
    cand: Set[int] = set()
    for pr in g_fac:
        if pr % prime_filter_mod == prime_filter_rem:
            cand.add(pr)
    for bp in bad_primes.values():
        for pr in bp:
            if pr % prime_filter_mod == prime_filter_rem:
                cand.add(pr)

    joint_exceptions: List[int] = []
    coverage: Dict[int, List[Tuple[int, int]]] = {}
    for p in sorted(cand):
        bad_pairs = []
        for (q1, q2), d in dets.items():
            if p in bad_primes.get(q1, set()) or p in bad_primes.get(q2, set()) or d.numerator % p == 0:
                bad_pairs.append((q1, q2))
        coverage[p] = bad_pairs
        if len(bad_pairs) == len(dets):
            joint_exceptions.append(p)

    return {
        "dets": dets,
        "gcd_numerators": g_all,
        "gcd_factors": g_fac,
        "candidates": sorted(cand),
        "coverage": coverage,
        "joint_exceptions": joint_exceptions,
    }
