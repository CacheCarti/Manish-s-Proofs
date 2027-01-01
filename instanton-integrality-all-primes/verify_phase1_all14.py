from fractions import Fraction
from math import factorial, comb
from collections import defaultdict
import sys

import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from probe_14_cy3 import RAW14, minimal_C, v_p

NEF14 = [
    [[1, 1, 1, 1, 1]], [[1, 1], [1, 1, 1, 1]], [[1, 1, 1], [1, 1, 1]],
    [[1, 1], [1, 1], [1, 1, 1]], [[1, 1], [1, 1], [1, 1], [1, 1]],
    [[2, 1, 1, 1, 1]], [[4, 1, 1, 1, 1]], [[5, 2, 1, 1, 1]],
    [[1, 1, 1], [2, 1, 1]], [[1, 1], [3, 1, 1, 1]], [[2, 2], [1, 1, 1, 1]],
    [[2, 1, 1], [3, 2, 1]], [[3, 3], [2, 2, 1, 1]], [[1, 1], [6, 4, 1, 1]],
]

def poly_mul(p1, p2):
    out = [Fraction(0)] * (len(p1) + len(p2) - 1)
    for i, a in enumerate(p1):
        if a == 0: continue
        for j, b in enumerate(p2):
            if b != 0: out[i + j] += a * b
    return out

def poly_add(p1, p2):
    out = [Fraction(0)] * max(len(p1), len(p2))
    for i, a in enumerate(p1): out[i] += a
    for i, b in enumerate(p2): out[i] += b
    return out

def poly_div_exact(num, den):
    num = list(num); den = list(den)
    while len(den) > 1 and den[-1] == 0: den.pop()
    while len(num) > 1 and num[-1] == 0: num.pop()
    if len(num) < len(den):
        return [Fraction(0)] if all(x == 0 for x in num) else None
    q = [Fraction(0)] * (len(num) - len(den) + 1)
    for i in range(len(q) - 1, -1, -1):
        c = num[i + len(den) - 1] / den[-1]
        q[i] = c
        for j in range(len(den)): num[i + j] -= c * den[j]
    return q if all(x == 0 for x in num) else None

def true_F1_exact(idx):
    name, nums, dens, _ = RAW14[idx]
    als = [Fraction(a, b) for a, b in zip(nums, dens)]
    C = minimal_C(als)
    poly = [Fraction(C), Fraction(0), Fraction(0), Fraction(0)]
    for a in als:
        out = [Fraction(0)] * 4
        for i in range(4):
            out[i] += poly[i] * a
            if i + 1 < 4: out[i + 1] += poly[i]
        poly = out
    for _ in range(4):
        out = [Fraction(0)] * 4; out[0] = poly[0]
        for i in range(1, 4): out[i] = poly[i] - out[i - 1]
        poly = out
    return name, poly

BLOCK_CACHE = {}
def get_block_powers(ell, p, max_k):
    key = (ell, p, max_k)
    if key in BLOCK_CACHE: return BLOCK_CACHE[key]
    def mul_b(A, B):
        out = defaultdict(int)
        for ea, va in A.items():
            for eb, vb in B.items():
                out[tuple(ea[i] + eb[i] for i in range(ell))] += va * vb
        return {k: v for k, v in out.items() if v != 0}
    zero = (0,) * ell
    f = {zero: 1}
    for i in range(ell): f[tuple(1 if j == i else 0 for j in range(ell))] = -1
    fp_1 = {zero: 1}
    for _ in range(p - 1): fp_1 = mul_b(fp_1, f)
    fp = mul_b(fp_1, f)
    fsig = {zero: 1}
    for i in range(ell): fsig[tuple(p if j == i else 0 for j in range(ell))] = -1
    G = defaultdict(int, fsig)
    for k, v in fp.items(): G[k] -= v
    G = {k: v // p for k, v in G.items() if v != 0}
    Pk = [fp_1]
    for _ in range(max_k): Pk.append(mul_b(Pk[-1], G))
    BLOCK_CACHE[key] = Pk
    return Pk

def block_num_den(w_block, k_r, c, p):
    ell = len(w_block); d_r = sum(w_block)
    Pk = get_block_powers(ell, p, k_r)[k_r]
    rems = tuple((w * c) % p for w in w_block)
    terms = []
    for a, v in Pk.items():
        if all(a[i] % p == rems[i] for i in range(ell)):
            e = tuple((a[i] - w_block[i] * c) // p for i in range(ell))
            m_end = k_r - sum(x for x in e if x > 0) + sum(-x for x in e if x < 0)
            num = [Fraction(v)]
            for t in range(1, m_end + 1): num = poly_mul(num, [Fraction(t), Fraction(d_r)])
            for wi, ei in zip(w_block, e):
                if ei > 0:
                    for j in range(ei): num = poly_mul(num, [Fraction(-j), Fraction(wi)])
            den = [Fraction(1)]
            for wi, ei in zip(w_block, e):
                if ei < 0:
                    for s in range(1, -ei + 1): den = poly_mul(den, [Fraction(s), Fraction(wi)])
            terms.append((num, den))
    return terms

def enum_k(s, K):
    if s == 1:
        yield (K,); return
    for k0 in range(K + 1):
        for rest in enum_k(s - 1, K - k0): yield (k0,) + rest

B = [Fraction(0)] * 99; B[0] = Fraction(1)
for m in range(1, 99):
    if m > 1 and m % 2 == 1: continue
    B[m] = -sum(comb(m + 1, k) * B[k] for k in range(m)) / (m + 1)
zeta5_3 = -(1 - Fraction(5**97)) * B[98] / 98

def verify_all14(p=5, max_K=3):
    print(f"=== PHASE 1 COMPLETE AUDIT: ALL 14 CY3s AT p={p}, K<={max_K} ===", flush=True)
    all_ok = True
    for idx, blocks in enumerate(NEF14):
        name, F1_true = true_F1_exact(idx)
        s = len(blocks); ds = [sum(b) for b in blocks]; ws = [w for b in blocks for w in b]
        div_fails = nonint_fails = total_checked = 0
        tot = [[Fraction(0), Fraction(0)] for _ in range(4)]
        for K in range(max_K + 1):
            for kt in enum_k(s, K):
                pref = Fraction(p**K, 1)
                for kr in kt: pref /= factorial(kr)
                for c in range(p):
                    bls = [block_num_den(blocks[r], kt[r], c, p) for r in range(s)]
                    if any(len(bl) == 0 for bl in bls): continue
                    by_den = []
                    for bl in bls:
                        dm = {}
                        for num, den in bl:
                            dk = tuple(den)
                            dm[dk] = poly_add(dm.get(dk, [Fraction(0)]), num)
                        by_den.append(list(dm.items()))
                    combos = [([Fraction(1)], [Fraction(1)])]
                    for items in by_den:
                        combos = [(poly_mul(n0, nk), poly_mul(d0, list(dk))) for n0, d0 in combos for dk, nk in items]
                    for na, da in combos:
                        total_checked += 1
                        q = poly_div_exact(na, da)
                        if q is None:
                            div_fails += 1
                            print(f"  DIV_FAIL idx={idx+1} K={K} kt={kt} c={c} den={da}")
                        else:
                            if not all(x.denominator == 1 for x in q): nonint_fails += 1
                            if c in (0, 1):
                                for j in range(min(4, len(q))): tot[j][c] += pref * q[j]
        a3_est = tot[3][0] / (p**3)
        a3_pred = -Fraction(sum(d**3 for d in ds) - sum(w**3 for w in ws), 3) * zeta5_3
        va3 = v_p(a3_est - a3_pred, p)
        diffs = [v_p(tot[j][1]/(p**j) - (F1_true[j] + (a3_est*F1_true[0] if j==3 else 0)), p) for j in range(4)]
        avs = [v_p(tot[j][0]/(p**j), p) for j in range(4)]
        if div_fails or nonint_fails: all_ok = False
        print(f"{idx+1:2d} {name:28s} | chk={total_checked:4d} df={div_fails} ni={nonint_fails} | v(A1-T)={diffs} | v(a1,a2)=({avs[1]},{avs[2]}) | v(a3-pr)={va3}", flush=True)
    print("\nALL 14 Z-INTEGRAL EXACT DIVISIBILITY:", "PASS" if all_ok else "FAIL")

verify_all14(p=5, max_K=3)
