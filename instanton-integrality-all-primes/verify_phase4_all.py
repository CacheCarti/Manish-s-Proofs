"""Phase 4 Verification Suite: Multi-Parameter BB (h^{2,1}=2) & Non-Hypergeometric AESZ CY3s."""
from fractions import Fraction
from math import comb, factorial
import sys

import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from probe_14_cy3 import v_p, p_mul, p_inv, p_exp, p_comp, p_rev, mobius
from probe_phase4_2param import JET_MONS, JET_IDX, j_mul, j_inv, poch_jet, inv_poch_jet

def gamma_p_ratio_jet(p, c1, c2, M):
    if M == 0: return [Fraction(1)] + [Fraction(0)] * 9
    if M > 0:
        cur = [Fraction((-1)**(p * M))] + [Fraction(0)] * 9
        for k in range(1, p * M + 1):
            if k % p == 0: continue
            cur = j_mul(cur, [Fraction(k), Fraction(p * c1), Fraction(p * c2)] + [Fraction(0)] * 7)
        return cur
    K = -M
    cur = [Fraction((-1)**(p * K))] + [Fraction(0)] * 9
    for j in range(1, p * K + 1):
        if j % p == 0: continue
        cur = j_mul(cur, [Fraction(-j), Fraction(p * c1), Fraction(p * c2)] + [Fraction(0)] * 7)
    return j_inv(cur)

def verify_2param(name, d_forms, l_forms, kappa, chi_expected, D_max=7):
    morita_ok = True
    for p in (2, 3, 5):
        for n1 in range(4):
            for n2 in range(4 - n1):
                cn = [Fraction(1)] + [Fraction(0)] * 9
                cpn = [Fraction(1)] + [Fraction(0)] * 9
                Prat = [Fraction(1)] + [Fraction(0)] * 9
                for d1, d2 in d_forms:
                    M = d1 * n1 + d2 * n2
                    cn = j_mul(cn, poch_jet(d1, d2, M))
                    cpn = j_mul(cpn, poch_jet(p * d1, p * d2, p * M))
                    Prat = j_mul(Prat, gamma_p_ratio_jet(p, d1, d2, M))
                for l1, l2 in l_forms:
                    M = l1 * n1 + l2 * n2
                    cn = j_mul(cn, inv_poch_jet(l1, l2, M))
                    cpn = j_mul(cpn, inv_poch_jet(p * l1, p * l2, p * M))
                    Prat = j_mul(Prat, j_inv(gamma_p_ratio_jet(p, l1, l2, M)))
                if j_mul(Prat, cn) != cpn: morita_ok = False
    cub = [Fraction(0)] * 4
    for c1, c2 in d_forms:
        for idx_c, i in enumerate((3, 2, 1, 0)): cub[idx_c] += comb(3, i) * (c1**i) * (c2**(3 - i))
    for c1, c2 in l_forms:
        for idx_c, i in enumerate((3, 2, 1, 0)): cub[idx_c] -= comb(3, i) * (c1**i) * (c2**(3 - i))
    chi_calc = -Fraction(1, 3) * (kappa[(1,1,1)]*cub[0] + kappa[(1,1,2)]*cub[1] + kappa[(1,2,2)]*cub[2] + kappa[(2,2,2)]*cub[3])
    cdlovs_ok = (chi_calc == chi_expected)
    return morita_ok, cdlovs_ok, int(chi_calc)

def solve_PF_eps(P_coeffs, N=24):
    F = [[Fraction(0)] * (N + 1) for _ in range(4)]
    F[0][0] = Fraction(1)
    for n in range(1, N + 1):
        rhs = [Fraction(0)] * 4
        for m in range(1, min(n, len(P_coeffs) - 1) + 1):
            x0 = n - m; am = P_coeffs[m]; ae = [Fraction(0)] * 4
            for d, cd in enumerate(am):
                for j in range(min(4, d + 1)): ae[j] += cd * comb(d, j) * (x0**(d - j))
            cm = [F[j][n - m] for j in range(4)]
            for i in range(4):
                for j in range(4 - i): rhs[i + j] -= ae[i] * cm[j]
        poly = rhs
        for _ in range(4):
            inv0 = Fraction(1, n); out = [Fraction(0)] * 4; out[0] = poly[0] * inv0
            for i in range(1, 4): out[i] = poly[i] * inv0 - inv0 * out[i - 1]
            poly = out
        for j in range(4): F[j][n] = poly[j]
    return F

def verify_aesz(name, P_coeffs, H3, expected_c, N=24):
    F = solve_PF_eps(P_coeffs, N)
    assert [F[0][n] for n in range(len(expected_c))] == expected_c
    F0_inv = p_inv(F[0], N)
    r1 = p_mul(F[1], F0_inv, N); r2 = p_mul(F[2], F0_inv, N); r3 = p_mul(F[3], F0_inv, N)
    E = p_exp(r1, N); Q = [Fraction(0)] + E[:N]; Z = p_rev(Q, N)
    r1_2 = p_mul(r1, r1, N); r1_3 = p_mul(r1_2, r1, N)
    V2 = p_comp([r2[i] - r1_2[i] / 2 for i in range(N + 1)], Z, N)
    V3 = p_comp([r3[i] - p_mul(r2, r1, N)[i] + r1_3[i] / 3 for i in range(N + 1)], Z, N)
    K = [Fraction(1)] + [n * n * V2[n] for n in range(1, N + 1)]
    A_lam = [Fraction(0)] * (N + 1)
    for n in range(1, N + 1):
        A_lam[n] = sum(mobius(d) * K[n // d] for d in range(1, n + 1) if n % d == 0)
    all_int = all((H3 * A_lam[n] / (n**3)).denominator == 1 for n in range(1, N + 1))
    pvs = {p: min(v_p(H3 * (V3[n] - (V3[n//p]/(p**3) if n%p==0 else 0)), p) for n in range(1, N + 1))
           for p in (2, 3, 5, 7)}
    ok = all_int and pvs[2] >= 1 and pvs[3] >= 0 and pvs[5] >= 0 and pvs[7] >= 0
    print(f"4B {name:32s} | H3={H3:3d} N={N} | n_d in Z:{all_int} | H3*psi3(2,3,5,7)=({pvs[2]},{pvs[3]},{pvs[5]},{pvs[7]}) | {'PASS' if ok else 'FAIL'}", flush=True)
    return ok

if __name__ == "__main__":
    print("=== PHASE 4 COMPLETE AUDIT (Multi-Parameter BB + Non-Hypergeometric AESZ) ===", flush=True)
    ok1, c1, chi1 = verify_2param("P^4_{1,1,2,2,2}[8]", [(4,0)], [(0,1),(0,1),(1,0),(1,0),(1,0),(1,-2)],
                                  {(1,1,1):8,(1,1,2):4,(1,2,2):0,(2,2,2):0}, -168)
    print(f"4A P^4_{{1,1,2,2,2}}[8]               | Morita:{ok1} | CdlOvS chi={chi1}:{c1} | {'PASS' if (ok1 and c1) else 'FAIL'}")
    ok2, c2, chi2 = verify_2param("P^4_{1,1,1,6,9}[18]", [(6,0)], [(0,1),(0,1),(0,1),(2,0),(3,0),(1,-3)],
                                  {(1,1,1):9,(1,1,2):3,(1,2,2):1,(2,2,2):0}, -540)
    print(f"4A P^4_{{1,1,1,6,9}}[18]              | Morita:{ok2} | CdlOvS chi={chi2}:{c2} | {'PASS' if (ok2 and c2) else 'FAIL'}")
    L16 = [[0,0,0,0,1], [-8,-52,-132,-160,-80], [768,3584,5888,4096,1024]]
    ok3 = verify_aesz("AESZ 16 (diag (P^1)^4[2,2,2,2])", L16, 48, [1,8,168,5120,190120], N=24)
    L34 = [[0,0,0,0,1], [-5,-28,-63,-70,-35], [285,1088,1580,1036,259], [-900,-2700,-2925,-1350,-225]]
    ok4 = verify_aesz("AESZ 34 (diag (P^1)^5[(1^5)^2])", L34, 120, [1,5,45,545,7885], N=24)
    print("\nPHASE 4 OVERALL STATUS:", "4/4 PASS" if (ok1 and c1 and ok2 and c2 and ok3 and ok4) else "FAIL")

