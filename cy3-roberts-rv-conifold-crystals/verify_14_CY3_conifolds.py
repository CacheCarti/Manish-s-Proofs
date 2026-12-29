"""
verify_14_CY3_conifolds.py
Comprehensive Phase 1 & Phase 2 audit for ALL 14 rigid hypergeometric CY3
Picard-Fuchs operators at the conifold z = +1, using fold-toolkit (Engines 12-13).
"""

from fractions import Fraction
import importlib
import math
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

fold_dual = importlib.import_module("fold-toolkit.fold_dual")
fold_conifold = importlib.import_module("fold-toolkit.fold_conifold")
fold_peel = importlib.import_module("fold-toolkit.fold_peel")
vp_int = fold_peel.vp_int

CY3_14 = [
    (1,  "1/2,1/2,1/2,1/2",     [Fraction(1,2),  Fraction(1,2),  Fraction(1,2),  Fraction(1,2)],   8),
    (2,  "1/2,1/2,1/3,2/3",     [Fraction(1,2),  Fraction(1,2),  Fraction(1,3),  Fraction(2,3)],   36),
    (3,  "1/2,1/2,1/4,3/4",     [Fraction(1,2),  Fraction(1,2),  Fraction(1,4),  Fraction(3,4)],   16),
    (4,  "1/2,1/2,1/6,5/6",     [Fraction(1,2),  Fraction(1,2),  Fraction(1,6),  Fraction(5,6)],   72),
    (5,  "1/3,2/3,1/3,2/3",     [Fraction(1,3),  Fraction(2,3),  Fraction(1,3),  Fraction(2,3)],   9),
    (6,  "1/3,2/3,1/4,3/4",     [Fraction(1,3),  Fraction(2,3),  Fraction(1,4),  Fraction(3,4)],   144),
    (7,  "1/3,2/3,1/6,5/6",     [Fraction(1,3),  Fraction(2,3),  Fraction(1,6),  Fraction(5,6)],   216),
    (8,  "1/4,3/4,1/4,3/4",     [Fraction(1,4),  Fraction(3,4),  Fraction(1,4),  Fraction(3,4)],   32),
    (9,  "1/4,3/4,1/6,5/6",     [Fraction(1,4),  Fraction(3,4),  Fraction(1,6),  Fraction(5,6)],   288),
    (10, "1/6,5/6,1/6,5/6",     [Fraction(1,6),  Fraction(5,6),  Fraction(1,6),  Fraction(5,6)],   72),
    (11, "1/5,2/5,3/5,4/5",     [Fraction(1,5),  Fraction(2,5),  Fraction(3,5),  Fraction(4,5)],   25),
    (12, "1/8,3/8,5/8,7/8",     [Fraction(1,8),  Fraction(3,8),  Fraction(5,8),  Fraction(7,8)],   128),
    (13, "1/10,3/10,7/10,9/10", [Fraction(1,10), Fraction(3,10), Fraction(7,10), Fraction(9,10)], 200),
    (14, "1/12,5/12,7/12,11/12",[Fraction(1,12), Fraction(5,12), Fraction(7,12), Fraction(11,12)],864),
]


def s3_of(al):
    return sum(
        al[i] * al[j] * al[k]
        for i in range(4) for j in range(i + 1, 4) for k in range(j + 1, 4)
    )


def audit_part1_dual():
    print("=== AUDIT 1: FOLD-DUAL J(1) ACROSS ALL 14 CY3s ===")
    for idx, label, al, lvl in CY3_14:
        s3 = s3_of(al)
        J1 = fold_dual.compute_lagrange_concomitant_balanced(al, z=1)
        expected = [
            [Fraction(0), -s3, Fraction(-1), Fraction(0)],
            [s3, Fraction(0), Fraction(0), Fraction(0)],
            [Fraction(1), Fraction(0), Fraction(0), Fraction(0)],
            [Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
        ]
        assert J1 == expected, f"J(1) mismatch on #{idx}: {J1}"
        J3 = fold_dual.submatrix(J1, [0, 1, 2])
        assert fold_dual.matrix_rank(J3) == 2
        v = [Fraction(0), Fraction(1), -s3]
        assert all(sum(J3[i][j] * v[j] for j in range(3)) == 0 for i in range(3))
    print("  [PASS] 14/14 CY3s have EXACT J(1) = [[0,-s3,-1,0],[s3,0,0,0],[1,0,0,0],[0,0,0,0]] and 1D kernel (0,1,-s3)^T!")


def audit_part2_mahler_small_primes():
    print("\n=== AUDIT 2: MAHLER THRESHOLD AT p = 2, 3, 5, 7 ===")
    for p in [2, 3, 5, 7]:
        th = fold_conifold.mahler_conifold_threshold(4, p, 30)
        print(f"  p={p}: min={th['min_val_for_d_ge_n']}, failing={th['failing_degrees'][:6]}")


def audit_part3_crystals_and_small_primes():
    print("\n=== AUDIT 3: ALL 14 CY3 CRYSTALS (p = 3, 5, 7 + NON-ORDINARY CHECK) ===")
    total_tests = 0
    non_ord_cases = []
    for idx, label, al, lvl in CY3_14:
        m = 1
        for a in al:
            m = math.lcm(m, a.denominator)
        s3 = s3_of(al)
        good_ps = [p for p in [3, 5, 7] if m % p != 0]
        for p in good_ps:
            prec = 14 if p >= 5 else 12
            D_max = 22 if p >= 5 else 42
            max_r = 3 if p <= 5 else 2
            pad = 12 if p >= 5 else 24
            res = fold_conifold.build_conifold_crystal_mod_p(
                al, p=p, prec=prec, D_max=D_max, max_r=max_r, pad=pad
            )
            mod = p ** prec
            Fc = res["F_con"]
            Y = res["Y_full"]

            s3_mod = (s3.numerator * pow(s3.denominator, -1, mod)) % mod
            J3 = [[0, (-s3_mod) % mod, (-1) % mod], [s3_mod, 0, 0], [1, 0, 0]]
            FtJF = [
                [
                    sum(Fc[a][i] * J3[a][b] * Fc[b][j] for a in range(3) for b in range(3)) % mod
                    for j in range(3)
                ]
                for i in range(3)
            ]
            symp_err = min(
                vp_int((FtJF[i][j] - (p ** 3) * J3[i][j]) % mod, p)
                for i in range(3) for j in range(3)
            )
            assert symp_err >= prec, f"Symplectic fail #{idx} p={p}: {symp_err}"

            v_van = [0, 1, (-s3_mod) % mod]
            Fv = [sum(Fc[i][j] * v_van[j] for j in range(3)) % mod for i in range(3)]
            assert Fv[0] == 0
            eig3 = Fv[1] % (p ** 4)
            if eig3 > p ** 4 // 2:
                eig3 -= p ** 4
            assert abs(eig3) == p
            for i in range(3):
                assert (Fv[i] - eig3 * v_van[i]) % mod == 0

            tr = (Fc[0][0] + Fc[1][1] + Fc[2][2]) % mod
            ap = (tr - eig3) % (p ** 5)
            if ap > p ** 5 // 2:
                ap -= p ** 5
            assert abs(ap) <= 2 * (p ** 1.5) + 1e-6

            Fc2_row0 = [sum(Fc[0][k] * Fc[k][j] for k in range(3)) % mod for j in range(3)]
            ann_row0 = [
                (Fc2_row0[j] - ap * Fc[0][j] + (p ** 3 if j == 0 else 0)) % mod
                for j in range(3)
            ]
            assert all(x == 0 for x in ann_row0)

            row0_vals = [
                vp_int((Fc[0][0] - ap) % mod, p),
                vp_int(Fc[0][1], p),
                vp_int(Fc[0][2], p),
            ]
            c_vals = [chk["valuations"] for chk in res["full_checks"]]
            e1 = vp_int((Y[1][0] - ap) % mod, p)
            e2 = vp_int((Y[2][0] - ap * Y[1][0] + (p ** 3) * Y[0][0]) % mod, p)
            e3 = vp_int((Y[3][0] - ap * Y[2][0] + (p ** 3) * Y[1][0]) % mod, p) if max_r >= 3 else None

            is_non_ord = (ap % p == 0)
            if is_non_ord:
                non_ord_cases.append((idx, label, p, ap, e1, e2, e3, c_vals))

            if p >= 5:
                for chk in res["full_checks"]:
                    assert all(v >= 4 * chk["r"] for v in chk["valuations"]), (idx, p, chk)
                assert min(row0_vals) >= 3
                assert e1 >= 3 and e2 >= 7 and (e3 is None or e3 >= 11)
            else:
                assert e1 >= 3 and e2 >= 6 and (e3 is None or e3 >= 10)

            tag = " [NON-ORD]" if is_non_ord else ""
            print(
                f"  #{idx:2d} ({label:21s}) p={p}: ap={ap:+4d} eps={eig3//p:+d} "
                f"row0={row0_vals} crys={[min(v) for v in c_vals]} 3term={(e1, e2, e3)}{tag}"
            )
            total_tests += 1

    print(f"\n  [PASS] {total_tests}/{total_tests} crystal & all-height audits passed 100%!")
    print(f"  Non-ordinary primes verified ({len(non_ord_cases)}):")
    for item in non_ord_cases:
        print("   ", item)


def audit_part4_p2_check():
    print("\n=== AUDIT 4: p = 2 CHECK ON ODD-DENOMINATOR CY3s (#5 and #11 Quintic) ===")
    for idx in [5, 11]:
        _, label, al, lvl = CY3_14[idx - 1]
        Fs = [Fraction(1)]
        for r in range(1, 5):
            s = Fraction(0)
            term = Fraction(1)
            for k in range(2 ** r):
                s += term
                num = Fraction(1)
                for a in al:
                    num *= (a + k)
                term *= num / Fraction((k + 1) ** 4)
            Fs.append(s)
        best = []
        for ap in range(-5, 6):
            v1 = fold_peel.vp_frac(Fs[1] - ap, 2)
            v2 = fold_peel.vp_frac(Fs[2] - ap * Fs[1] + 8, 2)
            v3 = fold_peel.vp_frac(Fs[3] - ap * Fs[2] + 8 * Fs[1], 2)
            v4 = fold_peel.vp_frac(Fs[4] - ap * Fs[3] + 8 * Fs[2], 2)
            if v2 >= 4:
                best.append((ap, (v1, v2, v3, v4)))
        print(f"  #{idx} ({label}) p=2: best ap candidates = {best}")


if __name__ == "__main__":
    audit_part1_dual()
    audit_part2_mahler_small_primes()
    audit_part3_crystals_and_small_primes()
    audit_part4_p2_check()

