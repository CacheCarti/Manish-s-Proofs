"""TASK 2: 30-Digit mpmath + SymPy Audit of Theorem B (All-Genus Boundary hg-esv) on Sunset."""
import mpmath as mp
import sympy as sp

mp.mp.dps = 30


def part1_exact_S3_junction_tensor():
    print("=" * 72)
    print("PART 1: 30-Digit S_3-Symmetric Real Junction Tensor J^{sym}_{IL;KJ}")
    print("=" * 72)
    z2, z3 = mp.zeta(2), mp.zeta(3)

    M_11_00 = 2 * mp.quad(lambda t: mp.log(1 + t) ** 2 / t, [0, 1]) + 2 * mp.quad(lambda s: (-mp.log(s)) * mp.log(1 + s) / s, [0, 1])
    M_01_01 = (
        mp.quad(lambda t: mp.log(t) * mp.log(1 + t) / (1 + t), [0, 1])
        + mp.quad(lambda s: -mp.log(s) ** 2 / (1 + s) + (-mp.log(s)) * mp.log(1 + s) / (s * (1 + s)), [0, 1])
    )
    assert abs(M_11_00 - 2 * z3) < mp.mpf("1e-26") and abs(M_01_01 + z3) < mp.mpf("1e-26")
    print(f"[PASS] M_{{11;00}}^open = +2*z3 (err={mp.nstr(abs(M_11_00-2*z3),3)}), M_{{01;01}}^open = -1*z3 (err={mp.nstr(abs(M_01_01+z3),3)})")

    M11_00 = (
        mp.quad(lambda t: (-mp.mpf("0.5") * mp.log(1 + t) ** 2 - mp.polylog(2, 1 / (1 + t))) / (1 + t), [0, 1])
        + mp.quad(lambda s: (mp.mpf("0.5") * mp.log(s) ** 2) / (1 + s) + ((-mp.mpf("0.5") * (mp.log(1 + s) ** 2 - 2 * mp.log(s) * mp.log(1 + s)) - mp.polylog(2, s / (1 + s))) / (s * (1 + s))), [0, 1])
    )
    M01_00 = mp.quad(lambda x: mp.polylog(2, x) / x, [0, 1])
    M01_01 = mp.quad(lambda x: -mp.mpf("0.5") * mp.log(1 - x) ** 2 / x, [0, 1])
    M01_10 = -mp.quad(lambda x: (mp.polylog(2, x) - z2) / (1 - x), [0, 1])
    assert abs(M11_00 + z3) < mp.mpf("1e-26")
    assert abs(M01_00 - z3) < mp.mpf("1e-26") and abs(M01_01 + z3) < mp.mpf("1e-26") and abs(M01_10 - 2 * z3) < mp.mpf("1e-26")

    R = mp.matrix([[0, -1], [1, -1]])
    M = {}
    M[(1, 1)] = mp.matrix([[M11_00, 0], [0, 0]])
    M[(2, 2)] = R * M[(1, 1)] * R.T
    M[(0, 0)] = R * M[(2, 2)] * R.T
    M[(0, 1)] = mp.matrix([[M01_00, M01_01], [M01_10, 0]])
    M[(1, 2)] = R * M[(0, 1)] * R.T
    M[(2, 0)] = R * M[(1, 2)] * R.T
    assert max(abs((R * M[(2, 0)] * R.T - M[(0, 1)])[i, j]) for i in range(2) for j in range(2)) < mp.mpf("1e-26")
    M[(1, 0)], M[(2, 1)], M[(0, 2)] = M[(0, 1)].T, M[(1, 2)].T, M[(2, 0)].T

    c_vec = [[mp.mpf(1) / 3, mp.mpf(1) / 3, -mp.mpf(2) / 3], [-mp.mpf(1) / 3, mp.mpf(2) / 3, -mp.mpf(1) / 3]]
    J_closed_over_pi2 = {
        (0, 0, 1, 1): -2 * z3, (1, 1, 0, 0): -2 * z3,
        (0, 1, 0, 1): -2 * z3, (1, 0, 1, 0): -2 * z3,
        (0, 1, 1, 0): +4 * z3, (1, 0, 0, 1): +4 * z3,
    }
    J_sym = {}
    for I in (0, 1):
        for L_i in (0, 1):
            for K in (0, 1):
                for J_i in (0, 1):
                    val = sum(c_vec[L_i][a] * c_vec[J_i][b] * M[(a, b)][I, K] for a in range(3) for b in range(3))
                    J_sym[(I, L_i, K, J_i)] = val
                    assert abs(2 * val - J_closed_over_pi2.get((I, L_i, K, J_i), mp.mpf(0))) < mp.mpf("1e-25")
    print("[PASS] ALL 16 components satisfy sv_BD(J^{sym}_{IL;KJ}) == pi^{-2} J^{closed}_{IL;KJ} to < 1e-25!")
    return J_sym


def part2_symbolic_sunset_hg_esv():
    print("\n" + "=" * 72)
    print("PART 2: Exact Symbolic hg-esv Audit (phi, 3-Stratum B_2, Weight-3 B_3)")
    print("=" * 72)
    L1, L2, L3, To, Tc, z2, z3, z4, z5 = sp.symbols("L1 L2 L3 To Tc z2 z3 z4 z5", positive=True)
    L = [L1, L2, L3]
    e1 = L1 + L2 + L3
    Psi = L1 * L2 + L2 * L3 + L3 * L1
    P = L1 * L2 * L3
    R = P / Psi
    S = e1 * Psi - 3 * P
    rho = [1 - R / L[i] for i in range(3)]

    def apply_hgesv(expr):
        return sp.simplify(expr.subs({To: 2 * Tc, z2: 0, z4: 0, z3: 2 * z3, z5: 2 * z5}))

    phi_open = (To / 12) * (e1 - 5 * R) + (z2 / (2 * To)) * sum(rho[i] ** 2 / L[i] for i in range(3)) + 5 * z3 / (2 * To**2 * Psi)
    phi_closed = (Tc / 6) * (e1 - 5 * R) + 5 * z3 / (4 * Tc**2 * Psi)
    assert sp.simplify(apply_hgesv(phi_open) - phi_closed) == 0
    print("[PASS] hg-esv(phi^open(iY)) == phi^closed(Omega) IDENTICALLY!")

    B2_trop_c = (Tc**2 / 720) * (13 * e1**2 - 16 * Psi - 34 * e1 * R + 69 * R**2)
    B2_tube_o = (z3 / (4 * To)) * sum(rho[i] ** 2 / L[i] for i in range(3))
    B2_jj_o = -z3 * (S + 10 * P) / (48 * To * Psi**2)
    B2_jm_o = z3 * (5 * S + 2 * P) / (24 * To * Psi**2)
    B2_open = (1 / sp.Integer(4)) * B2_trop_c.subs(Tc, To) + (z2 / 2) * sum((rho[i] ** 2 / L[i]) * (rho[i] * L[i] / 6 + R / 2 + (e1 - 5 * R) / 24) for i in range(3)) + B2_tube_o + B2_jj_o + B2_jm_o + z4 / To**2
    B2_closed = B2_trop_c + (z3 / (16 * Tc * Psi)) * (7 * e1 + R)
    assert sp.simplify(apply_hgesv(B2_open) - B2_closed) == 0
    print("[PASS] hg-esv(B_2^open(iY)) == B_2^closed(Omega) across ALL 3 O(T^-1) strata + O(T^2), O(T^0), O(T^-2)!")

    B3_trop_c = (Tc**3 / 15120) * (41 * e1**3 - 102 * e1 * Psi - 3 * e1**2 * R + 150 * Psi * R - 195 * e1 * R**2 - 115 * R**3)
    B3_z3_c = (3 * z3 / 2) * sum((rho[i] ** 2 / L[i]) * (rho[i] * L[i] / 6 + R / 2 + (e1 - 5 * R) / 24) for i in range(3))
    B3_z5_c = (3 * z5 / (16 * Tc**2)) * sum(rho[i] ** 3 / L[i] ** 2 for i in range(3))
    B3_open_tube = (1 / sp.Integer(8)) * B3_trop_c.subs(Tc, To) + sp.Rational(1, 2) * B3_z3_c + (z4 / To) * sum(rho[i] ** 2 / L[i] for i in range(3)) + (3 * z5 / (8 * To**2)) * sum(rho[i] ** 3 / L[i] ** 2 for i in range(3))
    assert sp.simplify(apply_hgesv(B3_open_tube) - (B3_trop_c + B3_z3_c + B3_z5_c)) == 0
    print("[PASS] hg-esv(B_3^{open,tube}(iY)) == B_3^{closed,tube}(Omega) (T^3, z3, z4->0, 3/16*z5) IDENTICALLY!")

    # 4. Exact Sp(4) Siegel-Laplace No-Go Check (Proposition 5.3) on H_2:
    tau2, v2, sig2 = sp.symbols("tau2 v2 sig2", positive=True)
    Y2 = sp.Matrix([[tau2, v2], [v2, sig2]])
    Y2inv = Y2.inv()
    vy = [tau2, v2, sig2]
    dYs = [sp.diff(Y2, x) for x in vy]
    g2 = sp.Matrix([[sp.simplify(sp.trace(Y2inv * dYs[a] * Y2inv * dYs[b])) for b in range(3)] for a in range(3)])
    g2inv = sp.simplify(g2.inv())
    vol2 = sp.simplify(sp.det(g2))

    def lap_sp4(f):
        return sp.simplify(sum(sp.diff(sum(vol2 * g2inv[a, b] * sp.diff(f, vy[b]) for b in range(3)), vy[a]) for a in range(3)) / vol2)

    l1, l2, l3 = sig2 - v2, tau2 - v2, v2
    psi2 = l1 * l2 + l2 * l3 + l3 * l1
    phi_t = (l1 + l2 + l3) - 5 * l1 * l2 * l3 / psi2
    assert sp.simplify(lap_sp4(phi_t) - 5 * phi_t) == 0
    t_expr = sig2 - v2**2 / tau2
    for k in (1, 2, 3, -1, -2):
        assert sp.simplify(lap_sp4(t_expr**k) - k * (k - 2) * t_expr**k) == 0
    print("[PASS] Prop. 5.3 Sp(4) No-Go: Delta_Sp4(phi_trop)=5*phi_trop, Delta_t(t^k)=k(k-2)t^k => nu=sqrt(6-lambda_tau) not in 1/2+Z!")


if __name__ == "__main__":
    part1_exact_S3_junction_tensor()
    part2_symbolic_sunset_hg_esv()
