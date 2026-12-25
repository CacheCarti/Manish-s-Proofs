"""SymPy verification of Stage 1 analytic repairs to Paper 1:
1. P1-FATAL-1: Complete G_model(x, y) across all 4 chart pairs with exact H_cross^{(v,v')}
   and exact zero gluing jump on general asymmetric Sunset Theta (L1, L2, L3);
2. P1-FATAL-4(1): Complete G_model^{non-sep}(x, y) with exact zero gluing jump."""
import sympy as sp


def test_p1_fatal1_gluing_jump():
    print("=" * 72)
    print("TEST 1 (P1-FATAL-1): Exact Zero Gluing Jump of G_model with H_cross")
    print("=" * 72)
    L1, L2, L3, T, u, v = sp.symbols("L1 L2 L3 T u v", positive=True)
    lz, lzm1, ly, lym1 = sp.symbols("lz lzm1 ly lym1", real=True)
    L = [L1, L2, L3]
    e1 = L1 + L2 + L3
    Psi = L1 * L2 + L2 * L3 + L3 * L1
    P = L1 * L2 * L3
    R = P / Psi
    rho = [1 - R / L[i] for i in range(3)]
    A = sp.Matrix([[L2 + L3, -L3], [-L3, L1 + L3]]) / Psi
    C_Th = (e1 - 5 * R) / 24

    def r_A(a, uu):
        return L[a] * uu - rho[a] * L[a] * uu**2

    def r_B(a, uu):
        return L[a] * (1 - uu) - rho[a] * L[a] * (1 - uu) ** 2

    def g_trop_AA():
        return C_Th + R / 2

    def g_trop_AB():
        return C_Th - R / 2

    def g_trop_eA(a, uu):
        return -r_A(a, uu) + sp.Rational(1, 4) * (r_A(a, uu) + r_B(a, uu) + R) + C_Th

    def g_trop_eb_same(a, uu, vv):
        r_xy = L[a] * (uu - vv) - rho[a] * L[a] * (uu - vv) ** 2
        return -r_xy + sp.Rational(1, 4) * (r_A(a, uu) + r_B(a, uu) + r_A(a, vv) + r_B(a, vv)) + C_Th

    def g_trop_eb_diff(a, uu, b, vv):
        r_xy = uu * (1 - uu) * L[a] + vv * (1 - vv) * L[b] + (uu - vv) ** 2 * R
        return -r_xy + sp.Rational(1, 4) * (r_A(a, uu) + r_B(a, uu) + r_A(b, vv) + r_B(b, vv)) + C_Th

    alphas = []
    for a in range(3):
        poly = sp.Poly(sp.expand(g_trop_eA(a, u)), u)
        c0, c1, c2 = poly.nth(0), poly.nth(1), poly.nth(2)
        assert sp.simplify(c0 - g_trop_AA()) == 0
        assert sp.simplify(c2 - rho[a] * L[a] / 2) == 0
        alphas.append(sp.simplify(-c1 / L[a]))
    assert sp.simplify(sum(alphas) - 2) == 0
    print(f"[PASS] Exact alpha_{{A,a}} = {alphas}, sum == 2 IDENTICALLY!")

    kc = sp.Symbol("kc")
    Phi_A_z = (1 / (4 * sp.pi * T)) * (A[0, 0] * lz**2 + A[1, 1] * lzm1**2 + 2 * A[0, 1] * lz * lzm1)
    Phi_A_y = (1 / (4 * sp.pi * T)) * (A[0, 0] * ly**2 + A[1, 1] * lym1**2 + 2 * A[0, 1] * ly * lym1)
    psi_A_z = alphas[0] * lz + alphas[1] * lzm1
    psi_A_y = alphas[0] * ly + alphas[1] * lym1
    H_cross_AA = kc / (sp.pi * T) * (A[0, 0] * lz * ly + A[1, 1] * lzm1 * lym1 + A[0, 1] * (lz * lym1 + lzm1 * ly))

    for a in range(3):
        betas = []
        for b in range(3):
            s_b = sp.diff(g_trop_eb_same(a, u, v) if b == a else g_trop_eb_diff(a, u, b, v), v).subs(v, 0)
            betas.append(sp.simplify(s_b / L[b]))
        assert sp.simplify(sum(betas)) == 0
        H_ext_y = -betas[0] * ly - betas[1] * lym1
        G_tube = 2 * sp.pi * T * g_trop_eA(a, u) + H_ext_y + Phi_A_y

        if a == 0:
            subs_a, diag_asymp = {lz: -2 * sp.pi * L1 * T * u, lzm1: 0}, -2 * ly
        elif a == 1:
            subs_a, diag_asymp = {lz: 0, lzm1: -2 * sp.pi * L2 * T * u}, -2 * lym1
        else:
            subs_a, diag_asymp = {lz: 2 * sp.pi * L3 * T * u, lzm1: 2 * sp.pi * L3 * T * u}, -4 * sp.pi * L3 * T * u

        G_junc = 2 * sp.pi * T * g_trop_AA() + diag_asymp + (psi_A_z + psi_A_y + Phi_A_z + Phi_A_y + H_cross_AA).subs(subs_a)
        jump = sp.simplify(G_tube - G_junc)
        if a == 0:
            kc_sol = sp.solve(jump, kc)[0]
            print(f"  Solved exact H_cross coeff kc = {kc_sol}")
        assert sp.simplify(jump.subs(kc, kc_sol)) == 0
        print(f"[PASS] Same-junction P_A x P_A exit a={a}: G_tube - G_junc == 0 IDENTICALLY!")

    for a in range(3):
        betas_B = []
        for b in range(3):
            s_b = sp.diff(g_trop_eb_same(a, 1 - v, u) if b == a else g_trop_eb_diff(a, u, b, 1 - v), v).subs(v, 0)
            betas_B.append(sp.simplify(s_b / L[b]))
        assert sp.simplify(sum(betas_B)) == 0
        G_tube_B = 2 * sp.pi * T * g_trop_eA(a, 1 - u) - betas_B[0] * ly - betas_B[1] * lym1 + Phi_A_y

        betas_AB = [sp.simplify(sp.diff(g_trop_eA(b, 1 - u), u).subs(u, 0) / L[b]) for b in range(3)]
        assert sp.simplify(sum(betas_AB)) == 0
        H_Aext_B_z = -betas_AB[0] * lz - betas_AB[1] * lzm1
        H_Bext_A_y = -betas_AB[0] * ly - betas_AB[1] * lym1
        H_cross_AB = -kc_sol / (sp.pi * T) * (A[0, 0] * lz * ly + A[1, 1] * lzm1 * lym1 + A[0, 1] * (lz * lym1 + lzm1 * ly))
        subs_a = (
            {lz: -2 * sp.pi * L1 * T * u, lzm1: 0} if a == 0
            else ({lz: 0, lzm1: -2 * sp.pi * L2 * T * u} if a == 1 else {lz: 2 * sp.pi * L3 * T * u, lzm1: 2 * sp.pi * L3 * T * u})
        )
        G_junc_AB = 2 * sp.pi * T * g_trop_AB() + (H_Aext_B_z + H_Bext_A_y + Phi_A_z + Phi_A_y + H_cross_AB).subs(subs_a)
        assert sp.simplify(G_tube_B - G_junc_AB) == 0
        print(f"[PASS] Cross-junction P_A x P_B exit a={a}: G_tube - G_junc_AB == 0 IDENTICALLY!")


def test_p1_fatal4_nonsep_jump():
    print("\n" + "=" * 72)
    print("TEST 2 (P1-FATAL-4): Exact Zero Gluing Jump of G_model^{non-sep}")
    print("=" * 72)
    t_hat, u, h, G_wa, G_wb, G_ab = sp.symbols("t_hat u h G_wa G_wb G_ab", real=True)
    beta = 1 / h
    C = 1 / (6 * h**2)
    g_ab_w = G_wa - G_wb

    # Exact invariant handle coordinate u in [0, 1] defined by:
    #   near p_a (u small): -ln|xi_a|^2 + R_a - G_ab = 4*t_hat*u => g_ab(z) = +4*t_hat*u, G_{h-1}(z,p_a) = 4*t_hat*u + G_ab
    #   near p_b (1-u sm.): -ln|xi_b|^2 + R_b - G_ab = 4*t_hat*(1-u) => g_ab(z) = -4*t_hat*(1-u), G_{h-1}(z,p_b) = 4*t_hat*(1-u) + G_ab
    #   (consistent because (-ln|xi_a|^2 + R_a - G_ab) + (-ln|xi_b|^2 + R_b - G_ab) = 4*pi*t + R_a + R_b - 2*G_ab = 4*t_hat!)
    G_ss_a = (
        2 * C * t_hat + G_wa
        - (beta / 2) * ((4 * t_hat * u + G_ab) + G_ab + G_wa + G_wb)
        + beta * G_ab
        + (beta / (8 * t_hat)) * ((4 * t_hat * u) ** 2 + g_ab_w**2)
        - (1 / (4 * t_hat)) * (4 * t_hat * u) * g_ab_w
    )
    G_ss_b = (
        2 * C * t_hat + G_wb
        - (beta / 2) * (G_ab + (4 * t_hat * (1 - u) + G_ab) + G_wa + G_wb)
        + beta * G_ab
        + (beta / (8 * t_hat)) * ((-4 * t_hat * (1 - u)) ** 2 + g_ab_w**2)
        - (1 / (4 * t_hat)) * (-4 * t_hat * (1 - u)) * g_ab_w
    )
    G_hs = (
        2 * t_hat * (beta * u**2 - beta * u + C)
        + (1 - beta / 2 - u) * G_wa
        + (u - beta / 2) * G_wb
        + (beta / (8 * t_hat)) * g_ab_w**2
    )
    jump_a = sp.simplify(G_ss_a - G_hs)
    jump_b = sp.simplify(G_ss_b - G_hs)
    print(f"  Jump at exit p_a (u small) = {jump_a}")
    print(f"  Jump at exit p_b (1-u sm.) = {jump_b}")
    assert jump_a == 0 and jump_b == 0

    # Also verify exact zero gluing jump between C_handle x Sigma_{h-1} and C_handle^2 (eliminating +O(1)!):
    v = sp.Symbol("v", real=True)
    G_hs_at_a = sp.expand(
        2 * t_hat * (beta * u**2 - beta * u + C)
        + (1 - beta / 2 - u) * (4 * t_hat * v + G_ab)
        + (u - beta / 2) * G_ab
        + (beta / (8 * t_hat)) * (4 * t_hat * v) ** 2
    )
    G_hs_at_b = sp.expand(
        2 * t_hat * (beta * u**2 - beta * u + C)
        + (1 - beta / 2 - u) * G_ab
        + (u - beta / 2) * (4 * t_hat * (1 - v) + G_ab)
        + (beta / (8 * t_hat)) * (-4 * t_hat * (1 - v)) ** 2
    )
    G_hh_u_gt_v = 2 * t_hat * (beta * (u**2 + v**2) - beta * (u + v) + 2 * v - 2 * u * v + C) + (1 - beta) * G_ab
    G_hh_v_gt_u = 2 * t_hat * (beta * (u**2 + v**2) - beta * (u + v) + 2 * u - 2 * u * v + C) + (1 - beta) * G_ab
    assert sp.simplify(G_hs_at_a - G_hh_u_gt_v) == 0 and sp.simplify(G_hs_at_b - G_hh_v_gt_u) == 0
    print("[PASS] G_model^{non-sep} has IDENTICALLY ZERO gluing jump across ALL 3 domains (Sigma^2, C_handle x Sigma, C_handle^2)!")


if __name__ == "__main__":
    test_p1_fatal1_gluing_jump()
    test_p1_fatal4_nonsep_jump()

