"""Phase 2 Complete Verification Across ALL 14 Hypergeometric CY3s at p = 3."""
from fractions import Fraction
from math import factorial
import sys

import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from probe_14_cy3 import RAW14, minimal_C, v_p, p_mul, p_inv, p_exp, p_comp, p_rev
from verify_phase1_all14 import NEF14, poly_mul, poly_add, poly_div_exact, block_num_den

p = 3
def m3(x): return (x.numerator * pow(x.denominator, -1, 3)) % 3

def eval_kts_p3(blocks, kt_list, j_target, scale_div):
    s = len(blocks); res = [Fraction(0)] * 3
    for kt in kt_list:
        K = sum(kt); pref = Fraction(p**K, 1)
        for kr in kt: pref /= factorial(kr)
        for c in range(3):
            bls = [block_num_den(blocks[r], kt[r], c, p) for r in range(s)]
            if any(len(bl) == 0 for bl in bls): continue
            by_den = []
            for bl in bls:
                dm = {}
                for num, den in bl:
                    dk = tuple(den); dm[dk] = poly_add(dm.get(dk, [Fraction(0)]), num)
                by_den.append(list(dm.items()))
            combos = [([Fraction(1)], [Fraction(1)])]
            for items in by_den:
                combos = [(poly_mul(n0, nk), poly_mul(d0, list(dk))) for n0, d0 in combos for dk, nk in items]
            for na, da in combos:
                q = poly_div_exact(na, da)
                assert q is not None and all(x.denominator == 1 for x in q)
                if len(q) > j_target: res[c] += pref * q[j_target]
    return [m3(res[c] / scale_div) for c in range(3)]

def check_hostile_3B(blocks):
    s = len(blocks); res = [Fraction(0)] * 3
    for c in range(3):
        bls = [block_num_den(blocks[r], 0, c, p) for r in range(s)]
        if any(len(bl) == 0 for bl in bls): continue
        by_den = []
        for r, bl in enumerate(bls):
            dm = {}
            for num, den in bl:
                if r == s - 1:
                    num = poly_mul(num, [Fraction(0), Fraction(0), Fraction(0), Fraction(1)])
                dk = tuple(den); dm[dk] = poly_add(dm.get(dk, [Fraction(0)]), num)
            by_den.append(list(dm.items()))
        combos = [([Fraction(1)], [Fraction(1)])]
        for items in by_den:
            combos = [(poly_mul(n0, nk), poly_mul(d0, list(dk))) for n0, d0 in combos for dk, nk in items]
        for na, da in combos:
            q = poly_div_exact(na, da)
            assert q is not None and all(x.denominator == 1 for x in q)
            if len(q) > 3: res[c] += q[3]
    return [m3(res[c]) for c in range(3)]

def run_phase2_audit(N_high=28):
    print(f"=== PHASE 2 COMPLETE AUDIT (p = 3, ALL 14 CY3s, N = {N_high}) ===", flush=True)
    all_ok = True
    for idx, blocks in enumerate(NEF14):
        name, nums, dens, _ = RAW14[idx]
        als = [Fraction(a, b) for a, b in zip(nums, dens)]
        C = minimal_C(als); s = len(blocks)
        ds = [sum(b) for b in blocks]; ws = [w for b in blocks for w in b]
        cd = sum(d**3 for d in ds) - sum(w**3 for w in ws)
        u_pred = (-(cd // 3)) % 3 if cd % 9 != 0 else 0

        A0_m3 = eval_kts_p3(blocks, [tuple(0 for _ in range(s))], 0, 1)
        A1_m3 = eval_kts_p3(blocks, [tuple(1 if r==r0 else 0 for r in range(s)) for r0 in range(s)], 1, 3)
        A3_m3 = eval_kts_p3(blocks, [tuple(3 if r==r0 else 0 for r in range(s)) for r0 in range(s)], 3, 9)
        u3_m3 = check_hostile_3B(blocks)

        ok1 = (A3_m3 == [(u_pred * x) % 3 for x in A0_m3])
        one_m_Cz = [1, (-C) % 3, 0]
        ok2 = (A1_m3 == [(u_pred * (one_m_Cz[c] - A0_m3[c])) % 3 for c in range(3)])
        ok3B = (u3_m3 == A0_m3)

        F = [[Fraction(0)]*(N_high+1) for _ in range(4)]
        for n in range(N_high+1):
            poly = [Fraction(C**n), Fraction(0), Fraction(0), Fraction(0)]
            for k in range(n):
                for a in als:
                    out = [Fraction(0)]*4
                    for i in range(4):
                        out[i] += poly[i]*(a+k)
                        if i+1 < 4: out[i+1] += poly[i]
                    poly = out
                for _ in range(4):
                    inv0 = Fraction(1)/(1+k)
                    out = [Fraction(0)]*4; out[0] = poly[0]*inv0
                    for i in range(1, 4): out[i] = poly[i]*inv0 - inv0*out[i-1]
                    poly = out
            for j in range(4): F[j][n] = poly[j]
        F0_inv = p_inv(F[0], N_high)
        r1 = p_mul(F[1], F0_inv, N_high); r2 = p_mul(F[2], F0_inv, N_high); r3 = p_mul(F[3], F0_inv, N_high)
        E = p_exp(r1, N_high); Q = [Fraction(0)] + E[:N_high]; Z = p_rev(Q, N_high)
        r1_2 = p_mul(r1, r1, N_high); r1_3 = p_mul(r1_2, r1, N_high)
        V3 = p_comp([r3[i] - p_mul(r2, r1, N_high)[i] + r1_3[i]/3 for i in range(N_high+1)], Z, N_high)
        psi3 = [V3[n] - (V3[n//3]/27 if n%3==0 else 0) for n in range(1, N_high+1)]
        min_v3 = min(v_p(x, 3) for x in psi3)
        ok_end = (min_v3 >= 0)
        row_ok = (ok1 and ok2 and ok3B and ok_end)
        if not row_ok: all_ok = False
        print(f"{idx+1:2d} {name:26s} | u={u_pred} | I:{ok1} II:{ok2} 3B:{ok3B} | min_v3(psi3[1..{N_high}])={min_v3:2d} | {'PASS' if row_ok else 'FAIL'}", flush=True)
    print("\nPHASE 2 (p = 3, ALL 14 CY3s) OVERALL STATUS:", "14/14 PASS" if all_ok else "FAIL")

if __name__ == "__main__":
    run_phase2_audit(N_high=28)
