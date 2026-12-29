"""
verify_RRV_full.py — Comprehensive p-adic audit of the Full Roberts-Rodriguez Villegas
Conjecture 1 (Paper 5) across dimensions d = 4, 5, 6, 7, 8 (both tau = +-1),
including arbitrary-degree FOLD-BLOCK unit-root splitting and Corollaries 1.2 & 1.3.
"""

from fractions import Fraction
from math import comb
import importlib
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

fold_conifold = importlib.import_module("fold-toolkit.fold_conifold")
fold_trans = importlib.import_module("fold-toolkit.fold_trans")
fold_peel = importlib.import_module("fold-toolkit.fold_peel")


def fm(q: Fraction, m: int) -> int:
    return (q.numerator * pow(q.denominator, -1, m)) % m


def mm(A, B, m):
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) % m for j in range(n)] for i in range(n)]


def balanced_basis_mod(n: int, mod: int):
    inv4 = pow(4, -1, mod)
    B = [[(comb(k, j) * pow(inv4, k - j, mod)) % mod if j <= k else 0 for j in range(n)] for k in range(n)]
    Bi = [[(comb(k, j) * pow((-inv4) % mod, k - j, mod)) % mod if j <= k else 0 for j in range(n)] for k in range(n)]
    return B, Bi


def fold_block_unit_root(M, p: int, r_gap: int, prec: int) -> int:
    """Solve universal FOLD-BLOCK left-eigenvector system u^T M = gamma_p u^T for any k x k block matrix."""
    k = len(M)
    mod = p ** prec
    a = M[0][0] % mod
    assert a % p != 0
    pr = p ** r_gap
    for j in range(1, k):
        assert M[0][j] % pr == 0, f"Row-0 Hodge gap failed at (0,{j})"
    c = [M[i][0] % mod for i in range(1, k)]
    D = [[M[i][j] % mod for j in range(1, k)] for i in range(1, k)]
    y = [0] * (k - 1)
    for _ in range(prec + 4):
        gamma = (a + sum(y[i] * c[i] for i in range(k - 1))) % mod
        inv_g = pow(gamma, -1, mod)
        y = [((M[0][j + 1] + sum(y[i] * D[i][j] for i in range(k - 1))) * inv_g) % mod for j in range(k - 1)]
    gamma = (a + sum(y[i] * c[i] for i in range(k - 1))) % mod
    u = [1] + y
    assert [sum(u[i] * M[i][j] for i in range(k)) % mod for j in range(k)] == [(gamma * u[j]) % mod for j in range(k)]
    assert all(yi % pr == 0 for yi in y)
    return gamma


def compute_Fs(alphas, tau: int, p: int, max_s: int, mod: int):
    d = len(alphas)
    ck = Fraction(1)
    tp = 1
    s = 0
    out = [1]
    targets = {p ** r for r in range(1, max_s + 1)}
    for k in range(p ** max_s):
        if k > 0:
            num = Fraction(1)
            for a in alphas:
                num *= (a + k - 1)
            ck = ck * num / Fraction(k ** d)
            tp *= tau
        s = (s + fm(ck, mod) * tp) % mod
        if (k + 1) in targets:
            out.append(s)
    return out


def main():
    total, passed = 0, 0

    print("=== [Part 1] Artin-Schreier Column-Jump & Conifold Strong Divisibility (d=4,5,6,8) ===")
    con_cases = [
        ("d=4 Quintic (1/5,2/5,3/5,4/5)", [Fraction(1,5),Fraction(2,5),Fraction(3,5),Fraction(4,5)], 7),
        ("d=5 (1/2,1/3,2/3,1/4,3/4)", [Fraction(1,2),Fraction(1,3),Fraction(2,3),Fraction(1,4),Fraction(3,4)], 7),
        ("d=6 (1/3,2/3,1/4,3/4,1/6,5/6)", [Fraction(1,3),Fraction(2,3),Fraction(1,4),Fraction(3,4),Fraction(1,6),Fraction(5,6)], 7),
        ("d=6 (1/2)^6", [Fraction(1,2)] * 6, 7),
        ("d=8 (1/2)^8", [Fraction(1,2)] * 8, 11),
    ]
    for name, alphas, p in con_cases:
        total += 1
        d = len(alphas)
        res = fold_conifold.build_conifold_crystal_mod_p(alphas, p=p, prec=12, D_max=14, max_r=1)
        F = res["F_con"]
        expected_w = [j if j < d // 2 else j + 1 for j in range(d - 1)]
        col_mins = [min(fold_peel.vp_int(F[i][j], p) for i in range(d - 1)) for j in range(d - 1)]
        assert all(c >= w for c, w in zip(col_mins, expected_w)), (name, col_mins, expected_w)
        assert sum(expected_w) == d * (d - 1) // 2 - d // 2
        assert all(v >= d for v in res["full_checks"][0]["valuations"])
        passed += 1
        print(f"  [PASS] {name:34s} (p={p:2d}): col_mins={col_mins} >= w={expected_w}, sum={sum(expected_w)}")

    print("\n=== [Part 2] Corollary 1.2: d=6, alpha=(1/2)^6, tau=+1 (r=5, mod p^{6s-1} & p^{5s}) ===")
    a6 = [Fraction(1, 2)] * 6
    for p, prec, max_s in [(7, 18, 3), (11, 14, 2), (13, 14, 2), (17, 10, 1)]:
        total += 1
        mod = p ** prec
        res = fold_conifold.build_conifold_crystal_mod_p(a6, p=p, prec=prec, D_max=prec + 2, max_r=min(max_s, 2))
        F = res["F_con"]
        B, Bi = balanced_basis_mod(5, mod)
        Fb = mm(mm(B, F, mod), Bi, mod)
        assert all(Fb[i][j] == 0 for i in range(5) for j in range(5) if (i + j) % 2 == 1)
        F_ev = [[Fb[i][j] for j in [0, 2, 4]] for i in [0, 2, 4]]
        assert (32 * F_ev[0][1] - 3 * F_ev[0][2]) % mod == 0
        v_m = [0, 1, fm(Fraction(-3, 32), mod)]
        lam = sum(F_ev[1][j] * v_m[j] for j in range(3)) % mod
        lam_s = lam - mod if lam > mod // 2 else lam
        assert abs(lam_s) == p ** 2
        assert fold_peel.vp_int(F_ev[0][1], p) >= 5 and fold_peel.vp_int(F_ev[0][2], p) >= 5
        tr_ev = sum(F_ev[i][i] for i in range(3)) % mod
        ap6 = (tr_ev - lam) % mod
        ap6_s = ap6 - mod if ap6 > mod // 2 else ap6
        Fev2 = mm(F_ev, F_ev, mod)
        assert all((Fev2[0][j] - ap6 * F_ev[0][j] + (p ** 5 if j == 0 else 0)) % mod == 0 for j in range(3))
        Fs = compute_Fs(a6, 1, p, max_s, mod)
        v3 = []
        for s in range(1, max_s + 1):
            prev2 = Fs[s - 2] if s >= 2 else 0
            dval = (Fs[s] - ap6 * Fs[s - 1] + (p ** 5) * prev2) % mod
            vs = fold_peel.vp_int(dval, p)
            target = 5 if s == 1 else min(prec, 6 * s - 1)
            assert vs >= target, (p, s, vs, target)
            v3.append(vs)
        gp = fold_block_unit_root(F_ev, p, r_gap=5, prec=prec)
        vu = []
        for s in range(1, max_s + 1):
            ratio = (Fs[s] * pow(Fs[s - 1], -1, mod)) % mod
            us = fold_peel.vp_int((ratio - gp) % mod, p)
            assert us >= min(prec, 5 * s), (p, s, us)
            vu.append(us)
        passed += 1
        print(f"  [PASS] p={p:2d}: a_p(8.6.a.a)={ap6_s:5d}, lam_van={lam_s:5d}, 3term_v={v3}, unit_v={vu}")

    print("\n=== [Part 3] Corollary 1.3: Involution Family (1/2)^d, tau=(-1)^d (d=5,7,8, r=2, non-modular) ===")
    for d, p, prec, max_s in [(5, 7, 12, 2), (7, 11, 10, 2), (8, 11, 10, 2)]:
        total += 1
        mod = p ** prec
        alphas = [Fraction(1, 2)] * d
        tau = (-1) ** d
        if tau == -1:
            res = fold_trans.build_smooth_crystal_mod_p(alphas, Fraction(-1, 1), p=p, prec=prec, max_r=max_s)
            M = res["M_mat"]
            assert res["M_symplectic_ok"] and res["col_val_ok"]
            n_mat = d
        else:
            res = fold_conifold.build_conifold_crystal_mod_p(alphas, p=p, prec=prec, D_max=prec + 2, max_r=max_s)
            M = res["F_con"]
            n_mat = d - 1
        B, Bi = balanced_basis_mod(n_mat, mod)
        Mb = mm(mm(B, M, mod), Bi, mod)
        assert all(Mb[i][j] == 0 for i in range(n_mat) for j in range(n_mat) if (i + j) % 2 == 1)
        ev_idx = [i for i in range(n_mat) if i % 2 == 0]
        M_ev = [[Mb[i][j] for j in ev_idx] for i in ev_idx]
        gp = fold_block_unit_root(M_ev, p, r_gap=2, prec=prec)
        Fs = compute_Fs(alphas, tau, p, max_s, mod)
        vu = []
        for s in range(1, max_s + 1):
            ratio = (Fs[s] * pow(Fs[s - 1], -1, mod)) % mod
            us = fold_peel.vp_int((ratio - gp) % mod, p)
            assert us >= min(prec, 2 * s), (d, p, s, us)
            vu.append(us)
        passed += 1
        print(f"  [PASS] d={d}, tau={tau:+d}, p={p:2d}, deg(A_+)={len(ev_idx)}: exact even(+)odd split, unit_v={vu} (>=2s)")

    print(f"\nALL {passed}/{total} FULL ROBERTS-RV AUDITS PASSED 100%!")


if __name__ == "__main__":
    main()
