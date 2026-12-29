"""
verify_14_CY3_conifolds.py
Non-circular p-adic crystal and all-height supercongruence audit for ALL 14 rigid
hypergeometric CY3 Picard-Fuchs operators at the conifold z = +1.

All modular form eigenvalues a_p(f_N) are sourced INDEPENDENTLY (zero trace fitting):
  - 11 families (#1-#9, #11, #12): computed directly from the published Dedekind
    eta-product formulas in Long-Tu-Yui-Zudilin (Adv. Math. 393, 2021, Table 1).
  - 3 non-eta families (#10: 216.4.a.c, #13: 200.4.a.f, #14: 864.4.a.a): sourced
    directly from LMFDB newform orbits (verified against LTYZ Table 1).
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
vp_frac = fold_peel.vp_frac

# (id, label, alpha, level N, LMFDB label) — matched to LTYZ (2021) Table 1
CY3_14 = [
    (1,  "1/2,1/2,1/2,1/2",     [Fraction(1,2),  Fraction(1,2),  Fraction(1,2),  Fraction(1,2)],   8,   "8.4.a.a"),
    (2,  "1/2,1/2,1/3,2/3",     [Fraction(1,2),  Fraction(1,2),  Fraction(1,3),  Fraction(2,3)],   36,  "36.4.a.a"),
    (3,  "1/2,1/2,1/4,3/4",     [Fraction(1,2),  Fraction(1,2),  Fraction(1,4),  Fraction(3,4)],   16,  "16.4.a.a"),
    (4,  "1/2,1/2,1/6,5/6",     [Fraction(1,2),  Fraction(1,2),  Fraction(1,6),  Fraction(5,6)],   72,  "72.4.a.b"),
    (5,  "1/3,2/3,1/3,2/3",     [Fraction(1,3),  Fraction(2,3),  Fraction(1,3),  Fraction(2,3)],   27,  "27.4.a.a"),
    (6,  "1/3,2/3,1/4,3/4",     [Fraction(1,3),  Fraction(2,3),  Fraction(1,4),  Fraction(3,4)],   9,   "9.4.a.a"),
    (7,  "1/3,2/3,1/6,5/6",     [Fraction(1,3),  Fraction(2,3),  Fraction(1,6),  Fraction(5,6)],   108, "108.4.a.a"),
    (8,  "1/4,3/4,1/4,3/4",     [Fraction(1,4),  Fraction(3,4),  Fraction(1,4),  Fraction(3,4)],   32,  "32.4.a.a"),
    (9,  "1/4,3/4,1/6,5/6",     [Fraction(1,4),  Fraction(3,4),  Fraction(1,6),  Fraction(5,6)],   144, "144.4.a.f"),
    (10, "1/6,5/6,1/6,5/6",     [Fraction(1,6),  Fraction(5,6),  Fraction(1,6),  Fraction(5,6)],   216, "216.4.a.c"),
    (11, "1/5,2/5,3/5,4/5",     [Fraction(1,5),  Fraction(2,5),  Fraction(3,5),  Fraction(4,5)],   25,  "25.4.a.b"),
    (12, "1/8,3/8,5/8,7/8",     [Fraction(1,8),  Fraction(3,8),  Fraction(5,8),  Fraction(7,8)],   128, "128.4.a.b"),
    (13, "1/10,3/10,7/10,9/10", [Fraction(1,10), Fraction(3,10), Fraction(7,10), Fraction(9,10)], 200, "200.4.a.f"),
    (14, "1/12,5/12,7/12,11/12",[Fraction(1,12), Fraction(5,12), Fraction(7,12), Fraction(11,12)],864, "864.4.a.a"),
]


# Published eta-product decompositions from LTYZ (2021) Table 1
ETA_FORMULAS = {
    1:  [(1, {2: 4, 4: 4})],
    2:  [(1, {6: 14, 2: -3, 18: -3}), (-3, {2: 3, 6: 2, 18: 3})],
    3:  [(1, {4: 16, 2: -4, 8: -4})],
    4:  [(1, {4: 3, 6: 6, 18: 2, 12: -2, 36: -1}), (-3, {2: 2, 6: 6, 36: 3, 4: -1, 12: -2}),
         (8, {2: 3, 12: 6, 36: 2, 6: -2, 18: -1}), (-16, {12: 12, 6: -4})],
    5:  [(1, {1: 3, 3: 4, 9: 1}), (-27, {3: 1, 9: 4, 27: 3})],
    6:  [(1, {3: 8})],
    7:  [(1, {6: 10, 18: -2}), (-27, {18: 10, 6: -2}), (9, {6: 7, 54: 3, 18: -2}), (-9, {2: 3, 18: 7, 6: -2})],
    8:  [(1, {4: 10, 8: -2}), (-8, {8: 10, 4: -2})],
    9:  [(1, {12: 32, 6: -12, 24: -12}), (16, {6: 4, 24: 4})],
    11: [(1, {5: 10, 1: -1, 25: -1}), (5, {1: 2, 5: 4, 25: 2})],
    12: [(1, {1: 2, 2: 1, 4: 3, 8: 3, 16: -1}), (2, {2: 2, 4: 3, 8: 2, 16: 1}),
         (8, {4: 2, 8: 2, 16: 2, 32: 2}), (-24, {4: 2, 16: 2, 32: 4})],
}

# Externally sourced LMFDB coefficients for the 3 non-eta newforms:
LMFDB_AP = {
    10: {5: 1, 7: -9, 11: -17, 13: -44},
    13: {3: 1, 7: -6, 11: -19, 13: 12},
    14: {5: -19, 7: -13, 11: -65, 13: -56},
}


def eta_coeff(fam_id: int, n: int) -> int:
    total = 0
    for c, factors in ETA_FORMULAS[fam_id]:
        num24 = sum(a * b for a, b in factors.items())
        assert num24 % 24 == 0
        shift = num24 // 24
        if shift > n:
            continue
        u = [1] + [0] * n
        for a, b in factors.items():
            for j in range(a, n + 1, a):
                for _ in range(abs(b)):
                    if b > 0:
                        for h in range(n, j - 1, -1):
                            u[h] -= u[h - j]
                    else:
                        for h in range(j, n + 1):
                            u[h] += u[h - j]
        total += c * u[n - shift]
    return total


def get_independent_ap(fam_id: int, p: int):
    if fam_id in ETA_FORMULAS:
        return eta_coeff(fam_id, p), "eta"
    return LMFDB_AP[fam_id][p], "LMFDB"


def s3_of(al):
    return sum(
        al[i] * al[j] * al[k]
        for i in range(4) for j in range(i + 1, 4) for k in range(j + 1, 4)
    )


def exact_Fr_1(al, p, max_r):
    Fs = [Fraction(1)]
    term = Fraction(1)
    s = Fraction(0)
    targets = {p ** r for r in range(1, max_r + 1)}
    for k in range(p ** max_r):
        s += term
        if (k + 1) in targets:
            Fs.append(s)
        num = Fraction(1)
        for a in al:
            num *= (a + k)
        term *= num / Fraction((k + 1) ** 4)
    return Fs


def fmt_val(v, prec):
    return f">={prec}" if v >= prec else str(v)


def audit_part1_dual():
    print("=== AUDIT 1: FOLD-DUAL J(1) ACROSS ALL 14 CY3s ===")
    for idx, label, al, lvl, lmfdb in CY3_14:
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


def audit_part2_legendre_convergence():
    print("\n=== AUDIT 2: EXACT LEGENDRE CONVERGENCE BOUND d - v_p((d-1)!) FOR d >= 4 ===")
    for p in [3, 5, 7]:
        vals = [d - vp_int(math.factorial(d - 1), p) for d in range(4, 31)]
        print(f"  p={p}: min_{{4<=d<=30}} (d - v_p((d-1)!)) = {min(vals)}, values(d=4..10) = {vals[:7]}")
        assert min(vals) >= (4 if p >= 5 else 3)


def audit_part3_crystals_and_small_primes():
    print("\n=== AUDIT 3: ALL 14 CY3 CRYSTALS (p = 3, 5, 7; INDEPENDENT a_p; EXACT r = 1, 2, 3) ===")
    total_tests = 0
    non_ord_cases = []
    for idx, label, al, lvl, lmfdb in CY3_14:
        m = 1
        for a in al:
            m = math.lcm(m, a.denominator)
        s3 = s3_of(al)
        good_ps = [p for p in [3, 5, 7] if m % p != 0]
        for p in good_ps:
            assert lvl % p != 0, f"Good prime p={p} divides level N={lvl} for #{idx}"
            ap, src = get_independent_ap(idx, p)
            prec = 14 if p >= 5 else 12
            D_max = 22 if p >= 5 else 42
            max_r = 3
            pad = 12 if p >= 5 else 24
            res = fold_conifold.build_conifold_crystal_mod_p(
                al, p=p, prec=prec, D_max=D_max, max_r=max_r, pad=pad
            )
            mod = p ** prec
            Fc = res["F_con"]

            s3_mod = (s3.numerator * pow(s3.denominator, -1, mod)) % mod
            J3 = [[0, (-s3_mod) % mod, (-1) % mod], [s3_mod, 0, 0], [1, 0, 0]]
            FtJF = [
                [
                    sum(Fc[a][i] * J3[a][b] * Fc[b][j] for a in range(3) for b in range(3)) % mod
                    for j in range(3)
                ]
                for i in range(3)
            ]
            for i in range(3):
                for j in range(3):
                    assert (FtJF[i][j] - (p ** 3) * J3[i][j]) % mod == 0, f"Symplectic fail #{idx} p={p}"

            v_van = [0, 1, (-s3_mod) % mod]
            Fv = [sum(Fc[i][j] * v_van[j] for j in range(3)) % mod for i in range(3)]
            assert Fv[0] == 0
            eig3 = Fv[1] % (p ** 4)
            if eig3 > p ** 4 // 2:
                eig3 -= p ** 4
            assert abs(eig3) == p
            for i in range(3):
                assert (Fv[i] - eig3 * v_van[i]) % mod == 0

            # NON-CIRCULAR TRACE CHECK: compare crystal trace directly against independent a_p(f_N)
            tr_bar = (Fc[0][0] + Fc[2][2] + s3_mod * Fc[1][2]) % mod
            assert (tr_bar - ap) % mod == 0, f"Trace mismatch #{idx} ({lmfdb}) p={p}: independent ap={ap}"
            det_bar = (Fc[0][0] * (Fc[2][2] + s3_mod * Fc[1][2]) - Fc[0][2] * (Fc[2][0] + s3_mod * Fc[1][0])) % mod
            assert (det_bar - p ** 3) % mod == 0

            Fc2_row0 = [sum(Fc[0][k] * Fc[k][j] for k in range(3)) % mod for j in range(3)]
            ann_row0 = [
                (Fc2_row0[j] - ap * Fc[0][j] + (p ** 3 if j == 0 else 0)) % mod
                for j in range(3)
            ]
            assert all(x == 0 for x in ann_row0)

            # Assert crystal vector error bounds for BOTH p >= 5 (4r) and p = 3 (4r - 1)
            c_vals = [chk["valuations"] for chk in res["full_checks"]]
            for chk in res["full_checks"]:
                req = 4 * chk["r"] if p >= 5 else 4 * chk["r"] - 1
                assert all(v >= req for v in chk["valuations"]), (idx, p, chk)

            # Exact rational 3-term supercongruence valuations for r = 1, 2, 3 (no mod cutoff)
            Fs = exact_Fr_1(al, p, 3)
            e1 = vp_frac(Fs[1] - ap, p)
            e2 = vp_frac(Fs[2] - ap * Fs[1] + (p ** 3) * Fs[0], p)
            e3 = vp_frac(Fs[3] - ap * Fs[2] + (p ** 3) * Fs[1], p)

            if p >= 5:
                c_unit = ((Fc[2][0] + s3_mod * Fc[1][0]) % p != 0)
                assert e1 >= 3 and e2 >= (7 if c_unit else 6) and e3 >= (11 if c_unit else 10)
            else:
                assert e1 >= 3 and e2 >= 6 and e3 >= 9

            is_non_ord = (ap % p == 0)
            if is_non_ord:
                non_ord_cases.append((idx, lmfdb, p, ap, (e1, e2, e3)))

            row0_vals = [
                fmt_val(vp_int((Fc[0][0] - ap) % mod, p), prec),
                fmt_val(vp_int(Fc[0][1], p), prec),
                fmt_val(vp_int(Fc[0][2], p), prec),
            ]
            c_mins = [fmt_val(min(v), prec) for v in c_vals]
            tag = " [NON-ORD]" if is_non_ord else ""
            print(
                f"  #{idx:2d} ({lmfdb:9s}) p={p}: ap={ap:+4d}({src:5s}) eps={eig3//p:+d} "
                f"row0={row0_vals} crys_min={c_mins} exact_3term={(e1, e2, e3)}{tag}"
            )
            total_tests += 1

    print(f"\n  [PASS] {total_tests}/{total_tests} non-circular crystal & exact r=1,2,3 audits passed 100%!")
    print(f"  Non-ordinary primes verified ({len(non_ord_cases)}):")
    for item in non_ord_cases:
        print("   ", item)


def audit_part4_p2_check():
    print("\n=== AUDIT 4: p = 2 EXACT RATIONAL CHECK ON ODD-DENOMINATOR CY3s (#5: 27.4.a.a, #11: 25.4.a.b) ===")
    for idx in [5, 11]:
        _, label, al, lvl, lmfdb = CY3_14[idx - 1]
        a2 = eta_coeff(idx, 2)
        Fs = exact_Fr_1(al, 2, 4)
        v1 = vp_frac(Fs[1] - a2, 2)
        v2 = vp_frac(Fs[2] - a2 * Fs[1] + 8 * Fs[0], 2)
        v3 = vp_frac(Fs[3] - a2 * Fs[2] + 8 * Fs[1], 2)
        v4 = vp_frac(Fs[4] - a2 * Fs[3] + 8 * Fs[2], 2)
        print(f"  #{idx:2d} ({lmfdb}) p=2: eta a_2={a2:+d}, exact valuations r=1..4 = {(v1, v2, v3, v4)}")
        assert v1 >= 3 and v2 >= 9 and v3 >= 15 and v4 >= 18


if __name__ == "__main__":
    audit_part1_dual()
    audit_part2_legendre_convergence()
    audit_part3_crystals_and_small_primes()
    audit_part4_p2_check()

