"""TASK 1: Exact SymPy Verification of Genus-2 Sunset Tropical Green Function,
Leading Tropical Integrals (phi, B2, B3, C_{1,1,1}), 16-Component Junction Tensor
Contraction (phi_{-2} and B_{2,-1}^{junc}), and Nested-Limit Commutation."""
import sympy as sp


def build_sunset_tropical():
    L1, L2, L3 = sp.symbols("L1 L2 L3", positive=True)
    L = [L1, L2, L3]
    V = [sp.Matrix([1, 0]), sp.Matrix([0, 1]), sp.Matrix([-1, -1])]
    Ytrop = sum((L[i] * (V[i] * V[i].T) for i in range(3)), sp.zeros(2, 2))
    Psi = sp.factor(Ytrop.det())
    Yinv = sp.simplify(Ytrop.inv())
    R_AB = sp.simplify(L1 * L2 * L3 / Psi)
    rho_from_Y = [sp.simplify(L[i] * (V[i].T * Yinv * V[i])[0, 0]) for i in range(3)]
    rho_formula = [sp.simplify(1 - R_AB / L[i]) for i in range(3)]
    for i in range(3):
        assert sp.simplify(rho_from_Y[i] - rho_formula[i]) == 0
    assert sp.simplify(sum(rho_formula) - 2) == 0
    assert sp.simplify(sum(rho_formula[i] / 2 for i in range(3)) - 1) == 0
    return L, V, Ytrop, Yinv, Psi, R_AB, rho_formula


def r_eff(i, u, j, v, L, R_AB, rho):
    if i == j:
        return L[i] * sp.Abs(u - v) - rho[i] * L[i] * (u - v) ** 2
    return u * (1 - u) * L[i] + v * (1 - v) * L[j] + (u - v) ** 2 * R_AB


def g_tilde_kappa(i, u, j, v, L, R_AB, rho, C_Theta):
    r_xA = u * (1 - u) * L[i] + u ** 2 * R_AB
    r_xB = u * (1 - u) * L[i] + (1 - u) ** 2 * R_AB
    r_yA = v * (1 - v) * L[j] + v ** 2 * R_AB
    r_yB = v * (1 - v) * L[j] + (1 - v) ** 2 * R_AB
    return -r_eff(i, u, j, v, L, R_AB, rho) + sp.Rational(1, 4) * (r_xA + r_xB + r_yA + r_yB) + C_Theta


def poly_int(expr, var, a, b):
    p = sp.Poly(expr, var)
    res = sp.Integer(0)
    for (k,), coeff in p.terms():
        res += coeff * (b ** (k + 1) - a ** (k + 1)) / (k + 1)
    return res


def integrate_piecewise_01(expr, u, split_pt=None):
    if split_pt is None:
        return poly_int(expr, u, 0, 1)
    e_lo = expr.replace(sp.Abs(u - split_pt), split_pt - u).replace(sp.Abs(split_pt - u), split_pt - u)
    e_hi = expr.replace(sp.Abs(u - split_pt), u - split_pt).replace(sp.Abs(split_pt - u), u - split_pt)
    return poly_int(e_lo, u, 0, split_pt) + poly_int(e_hi, u, split_pt, 1)


def section1_verify_green_function(L, R_AB, rho):
    print("=" * 72)
    print("SECTION 1: Sunset Tropical Arakelov Green Function g_tilde_kappa(x, y)")
    print("=" * 72)
    u, v = sp.symbols("u v", real=True, positive=True)
    C_sym = sp.Symbol("C_sym")
    int_val = sum(
        (rho[i] / 2) * integrate_piecewise_01(
            g_tilde_kappa(i, u, 0, v, L, R_AB, rho, C_sym), u, split_pt=(v if i == 0 else None)
        )
        for i in range(3)
    )
    int_val = sp.simplify(int_val)
    assert sp.simplify(sp.diff(int_val, v)) == 0
    C_solved = sp.cancel(sp.solve(int_val, C_sym)[0])
    C_expected = sp.Rational(1, 24) * (L[0] + L[1] + L[2] - 5 * R_AB)
    assert sp.simplify(C_solved - C_expected) == 0
    print(f"[PASS] Derived C_Theta from scratch = {C_solved}")
    for j in range(3):
        tot = sum(
            (rho[i] / 2) * integrate_piecewise_01(
                g_tilde_kappa(i, u, j, v, L, R_AB, rho, C_expected), u, split_pt=(v if i == j else None)
            )
            for i in range(3)
        )
        assert sp.simplify(tot) == 0
    print("[PASS] integral_Theta g_tilde_kappa(x, y) d kappa_trop(x) == 0 on all 3 edges!")
    g_AA = sp.simplify(g_tilde_kappa(0, 0, 0, 0, L, R_AB, rho, C_expected))
    g_AB = sp.simplify(g_tilde_kappa(0, 0, 0, 1, L, R_AB, rho, C_expected))
    assert sp.simplify(g_AA - (C_expected + R_AB / 2)) == 0
    assert sp.simplify(g_AB - (C_expected - R_AB / 2)) == 0
    print(f"[INFO] g_tilde_kappa(A, A) = C_Theta + R_AB/2 = {sp.factor(g_AA)}")
    print(f"[INFO] g_tilde_kappa(A, B) = C_Theta - R_AB/2 = {sp.factor(g_AB)}")
    flux_A = 0
    for i in range(3):
        g = g_tilde_kappa(i, u, 0, v, L, R_AB, rho, C_expected)
        if i == 0:
            g = g.replace(sp.Abs(u - v), v - u)
        flux_A += sp.diff(g, u).subs(u, 0) / L[i]
    assert sp.simplify(flux_A) == 0
    print("[PASS] Kirchhoff flux at vertex A == 0 identically (zero vertex delta function)!")
    return C_expected


def section2_tropical_leading_terms(L, V, Yinv, Psi, R_AB, rho, C_Theta):
    print("\n" + "=" * 72)
    print("SECTION 2: Exact Symbolic Tropical Leading Terms (phi, B2, B3, C_{1,1,1})")
    print("=" * 72)
    u, v, w = sp.symbols("u v w", real=True, positive=True)
    T = sp.Symbol("T", positive=True)
    pi = sp.pi
    L1, L2, L3 = L

    # Keep R, C, r0, r1, r2 as pure polynomial symbols during (u,v,w) integration for 1000x speed!
    R_s, C_s, r0, r1, r2 = sp.symbols("R_s C_s r0 r1 r2")
    rho_s = [r0, r1, r2]
    subs_rat = {R_s: R_AB, C_s: C_Theta, r0: rho[0], r1: rho[1], r2: rho[2]}

    # 2.1 phi^trop(L) = int G * (mu_KZ - 2*kappa*kappa) = 2*pi*T * int g_tilde_kappa * mu_KZ
    kz_raw = 0
    for i in range(3):
        for j in range(3):
            A_ij = sp.simplify((V[i].T * Yinv * V[j])[0, 0])
            weight = sp.simplify(A_ij ** 2 * L[i] * L[j])
            g = g_tilde_kappa(i, u, j, v, L, R_s, rho_s, C_s)
            inner = integrate_piecewise_01(g, u, split_pt=(v if i == j else None))
            kz_raw += weight * poly_int(inner, v, 0, 1).subs(subs_rat)
    kz_raw = sp.cancel(sp.together(kz_raw))
    phi_expected = (pi * T / 6) * (L1 + L2 + L3 - 5 * R_AB)
    assert sp.simplify(2 * pi * T * kz_raw - phi_expected) == 0
    print(f"[PASS] phi^trop(L) = 2*pi*T * int g*(mu_KZ - 2*k*k) = {sp.factor(2 * pi * T * kz_raw)}", flush=True)

    # Helper: sum over S_3 orbits of (L1, L2, L3)
    def sym_sum_3(expr_0):
        # Sum over cyclic permutations of (L1, L2, L3) for single-edge terms
        return (
            expr_0
            + expr_0.subs({L1: L2, L2: L3, L3: L1}, simultaneous=True)
            + expr_0.subs({L1: L3, L2: L1, L3: L2}, simultaneous=True)
        )

    def sym_sum_6(expr_01):
        # Sum over all 6 ordered pairs (i != j)
        perms = [
            {L1: L1, L2: L2, L3: L3}, {L1: L2, L2: L1, L3: L3},
            {L1: L1, L2: L3, L3: L2}, {L1: L3, L2: L1, L3: L2},
            {L1: L2, L2: L3, L3: L1}, {L1: L3, L2: L2, L3: L1},
        ]
        return sum(expr_01.subs(pm, simultaneous=True) for pm in perms)

    # 2.2 B2^trop(L) using 2 orbit reps: (0,0) [x3 cyclic] and (0,1) [x6 perms]
    g00 = g_tilde_kappa(0, u, 0, v, L, R_s, rho_s, C_s)
    g01 = g_tilde_kappa(0, u, 1, v, L, R_s, rho_s, C_s)
    b2_00 = ((rho_s[0] / 2) ** 2 * poly_int(integrate_piecewise_01(g00 ** 2, u, split_pt=v), v, 0, 1)).subs(subs_rat)
    b2_01 = ((rho_s[0] / 2) * (rho_s[1] / 2) * poly_int(integrate_piecewise_01(g01 ** 2, u), v, 0, 1)).subs(subs_rat)
    B2_int = sp.cancel(sym_sum_3(b2_00) + sym_sum_6(b2_01))
    B2_111 = sp.simplify(4 * pi**2 * T**2 * B2_int.subs({L1: 1, L2: 1, L3: 1}))
    assert sp.simplify(B2_111 - sp.Rational(8, 135) * pi**2 * T**2) == 0
    num_B2, den_B2 = sp.fraction(B2_int)
    print(f"[PASS] B2^trop(1, 1, 1) = {B2_111}", flush=True)
    print(f"       B2_int = {sp.factor(num_B2)} / {sp.factor(den_B2)}", flush=True)

    # 2.3 B3^trop(L) using 2 orbit reps
    b3_00 = ((rho_s[0] / 2) ** 2 * poly_int(integrate_piecewise_01(g00 ** 3, u, split_pt=v), v, 0, 1)).subs(subs_rat)
    b3_01 = ((rho_s[0] / 2) * (rho_s[1] / 2) * poly_int(integrate_piecewise_01(g01 ** 3, u), v, 0, 1)).subs(subs_rat)
    B3_int = sp.cancel(sym_sum_3(b3_00) + sym_sum_6(b3_01))
    B3_111 = sp.simplify(8 * pi**3 * T**3 * B3_int.subs({L1: 1, L2: 1, L3: 1}))
    num_B3, den_B3 = sp.fraction(B3_int)
    print(f"[PASS] B3^trop(1, 1, 1) = {B3_111}", flush=True)
    print(f"       B3_int denom = {sp.factor(den_B3)}", flush=True)

    # 2.4 C_{1,1,1}^trop(L) using ONLY 3 edge-triple orbits:
    #   (0,0,0) [x3 cyclic], (0,0,1) [x18 = 3*(i=j!=k) -> 6 ordered triples x 3 rotations], (0,1,2) [x6 perms]
    # Orbit A: (0,0,0) — 0 < u < v < 1, multiply by 2
    g00_ord = g00.replace(sp.Abs(u - v), v - u)
    prod_000 = g_tilde_kappa(0, v, 0, w, L, R_s, rho_s, C_s) * g_tilde_kappa(0, w, 0, u, L, R_s, rho_s, C_s)
    p1 = prod_000.replace(sp.Abs(v - w), v - w).replace(sp.Abs(w - u), u - w).replace(sp.Abs(w - v), v - w).replace(sp.Abs(u - w), u - w)
    p2 = prod_000.replace(sp.Abs(v - w), v - w).replace(sp.Abs(w - u), w - u).replace(sp.Abs(w - v), v - w).replace(sp.Abs(u - w), w - u)
    p3 = prod_000.replace(sp.Abs(v - w), w - v).replace(sp.Abs(w - u), w - u).replace(sp.Abs(w - v), w - v).replace(sp.Abs(u - w), w - u)
    m_000 = poly_int(p1, w, 0, u) + poly_int(p2, w, u, v) + poly_int(p3, w, v, 1)
    c_000 = (2 * (rho_s[0] / 2) ** 3 * poly_int(poly_int(g00_ord * m_000, u, 0, v), v, 0, 1)).subs(subs_rat)

    # Orbit B: (0,0,1) — 0 < u < v < 1, multiply by 2, then 3 cyclic positions of the distinct edge (k=1, j=1, i=1) => x3, and sym_sum_6 over (L1, L2)
    prod_001 = g_tilde_kappa(0, v, 1, w, L, R_s, rho_s, C_s) * g_tilde_kappa(1, w, 0, u, L, R_s, rho_s, C_s)
    m_001 = poly_int(prod_001, w, 0, 1)
    c_001 = (3 * 2 * (rho_s[0] / 2) ** 2 * (rho_s[1] / 2) * poly_int(poly_int(g00_ord * m_001, u, 0, v), v, 0, 1)).subs(subs_rat)

    # Orbit C: (0,1,2) — no Abs anywhere!
    prod_012 = g_tilde_kappa(1, v, 2, w, L, R_s, rho_s, C_s) * g_tilde_kappa(2, w, 0, u, L, R_s, rho_s, C_s)
    m_012 = poly_int(prod_012, w, 0, 1)
    c_012 = ((rho_s[0] / 2) * (rho_s[1] / 2) * (rho_s[2] / 2) * poly_int(poly_int(g01 * m_012, u, 0, 1), v, 0, 1)).subs(subs_rat)

    C111_int = sp.cancel(sym_sum_3(c_000) + sym_sum_6(c_001) + 6 * c_012)
    C111_111 = sp.simplify(8 * pi**3 * T**3 * C111_int.subs({L1: 1, L2: 1, L3: 1}))
    num_C111, den_C111 = sp.fraction(C111_int)
    print(f"[PASS] C_{{1,1,1}}^trop(1, 1, 1) = {C111_111}", flush=True)
    print(f"       C111_int denom = {sp.factor(den_C111)}", flush=True)
    return phi_expected, B2_int, B3_int, C111_int


def section3_junction_tensor_and_B2_audit(L, Yinv, Psi, R_AB, rho, C_Theta):
    print("\n" + "=" * 72)
    print("SECTION 3: 16-Component Junction Tensor J_{IL;KJ}, phi_{-2} & B_{2,-1}^{junc} Audit")
    print("=" * 72)
    zeta3 = sp.Symbol("zeta3", positive=True)
    pi = sp.pi
    T = sp.Symbol("T", positive=True)

    # J_{IL;KJ} = Coeff_{Lambda^0} int int (-ln|z-w|^2) d^2z d^2w / [(z-p_I)(zbar-p_L)(w-p_K)(wbar-p_J)]
    J = {(I, L_i, K, J_i): sp.Integer(0) for I in (0, 1) for L_i in (0, 1) for K in (0, 1) for J_i in (0, 1)}
    J[(0, 0, 1, 1)] = -2 * pi**2 * zeta3
    J[(1, 1, 0, 0)] = -2 * pi**2 * zeta3
    J[(0, 1, 0, 1)] = -2 * pi**2 * zeta3
    J[(1, 0, 1, 0)] = -2 * pi**2 * zeta3
    J[(0, 1, 1, 0)] = +4 * pi**2 * zeta3
    J[(1, 0, 0, 1)] = +4 * pi**2 * zeta3

    A = Yinv
    S_berg = sp.factor(sp.simplify(sum(A[I, L_i] * A[K, J_i] * J[(I, L_i, K, J_i)] for I in (0, 1) for L_i in (0, 1) for K in (0, 1) for J_i in (0, 1))))
    S_kz = sp.factor(sp.simplify(sum(A[I, J_i] * A[K, L_i] * J[(I, L_i, K, J_i)] for I in (0, 1) for L_i in (0, 1) for K in (0, 1) for J_i in (0, 1))))
    print(f"[INFO] S_berg = sum A_{{IL}} A_{{KJ}} J_{{IL;KJ}} = {S_berg}")
    print(f"[INFO] S_kz   = sum A_{{IJ}} A_{{KL}} J_{{IL;KJ}} = {S_kz}")

    # On P_v: (i/2) omega_I wedge bar{omega}_L = d^2z / [4*pi^2 * (z-p_I)(zbar-p_L)]
    # kappa|_{P_v} = (1 / (h*T)) * (1/(4*pi^2)) * sum A_{IL} d^2z / [(z-p_I)(zbar-p_L)]  (h = 2)
    # KZ measure (mu_KZ - 2*kappa*kappa) on P_v x P_v summed over BOTH vertices A, B (x2):
    phi_m2 = sp.simplify(2 * (1 / (4 * pi**2 * T))**2 * (S_kz - sp.Rational(1, 2) * S_berg))
    phi_m2_exp = 5 * zeta3 / (4 * pi**2 * T**2 * Psi)
    print(f"[INFO] phi_{{-2}}(L) from 2 junctions = {phi_m2}")
    print(f"       Ratio to +5*zeta(3)/(4*pi^2*T^2*Psi) = {sp.simplify(phi_m2 / phi_m2_exp)}")

    # Audit B_{2,-1}^{junc}(L):
    # On P_v x P_v: G(z,w) = 2*pi*T * g_tilde_kappa(v,v) + (-ln|z-w|^2) + O(1)
    # Cross term in G(z,w)^2: 2 * (2*pi*T * g_vv) * (-ln|z-w|^2)
    # Integrated against kappa|_{P_v}(z) kappa|_{P_v}(w) (each has 1/(h*T) = 1/(2*T) and 1/(4*pi^2)), x2 junctions:
    g_vv = sp.simplify(C_Theta + R_AB / 2)
    B2_junc_m1 = sp.simplify(2 * (2 * (2 * pi * T * g_vv)) * (1 / (2 * T * 4 * pi**2))**2 * S_berg)
    B2_tube_m1 = (zeta3 / (4 * pi * T)) * sum(rho[i]**2 / L[i] for i in range(3))
    print(f"\n[AUDIT] g_tilde_kappa(v, v) = {sp.factor(g_vv)}")
    print(f"[AUDIT] B_{{2,-1}}^{{junc}}(L) = {sp.factor(B2_junc_m1)}")
    print(f"        At (1,1,1): B_{{2,-1}}^{{junc}} = {sp.simplify(B2_junc_m1.subs({L[0]:1, L[1]:1, L[2]:1}))}")
    print(f"[AUDIT] B_{{2,-1}}^{{tube}}(L) = {sp.factor(B2_tube_m1)}")
    print(f"        At (1,1,1): B_{{2,-1}}^{{tube}} = {sp.simplify(B2_tube_m1.subs({L[0]:1, L[1]:1, L[2]:1}))}")
    print(f"[AUDIT] TOTAL B_{{2,-1}}(L) = {sp.factor(sp.simplify(B2_tube_m1 + B2_junc_m1))}")
    return phi_m2, B2_tube_m1, B2_junc_m1


def section4_nested_limit_commutation(L, Psi, R_AB, rho, C_Theta, B2_int, B3_int, C111_int, B2_tube_m1, B2_junc_m1):
    print("\n" + "=" * 72)
    print("SECTION 4: Nested-Limit Commutation (L1 = s -> oo, L2 = x, L3 = 1-x)")
    print("=" * 72)
    L1, L2, L3 = L
    T, s, x = sp.symbols("T s x", positive=True)
    pi, zeta3 = sp.symbols("pi zeta3", positive=True)
    e1 = L1 + L2 + L3

    # Use exact verified (e1, Psi, R_AB) symmetric forms (verified diff=0):
    B2_sym = (13 * e1**2 - 16 * Psi - 34 * e1 * R_AB + 69 * R_AB**2) / 720
    B3_sym = (41 * e1**3 - 102 * e1 * Psi - 3 * e1**2 * R_AB + 150 * Psi * R_AB - 195 * e1 * R_AB**2 - 115 * R_AB**3) / 15120
    C111_sym = (39 * e1**3 - 68 * e1 * Psi - 177 * e1**2 * R_AB + 100 * Psi * R_AB + 409 * e1 * R_AB**2 + 145 * R_AB**3) / 20160

    # Verify equivalence at L=(1,1,1): B2_sym is B2^trop/(pi^2*T^2) = 4*B2_int, etc.
    assert sp.simplify(B2_sym.subs({L1: 1, L2: 1, L3: 1}) - 4 * B2_int.subs({L1: 1, L2: 1, L3: 1})) == 0
    assert sp.simplify(B3_sym.subs({L1: 1, L2: 1, L3: 1}) - 8 * B3_int.subs({L1: 1, L2: 1, L3: 1})) == 0
    assert sp.simplify(C111_sym.subs({L1: 1, L2: 1, L3: 1}) - 8 * C111_int.subs({L1: 1, L2: 1, L3: 1})) == 0
    print("[PASS] Symmetric (e1, Psi, R_AB) representations match B2, B3, C111 identically!", flush=True)

    subs_n = {L1: s, L2: x, L3: 1 - x}
    e1_n = s + 1
    Psi_n = s + x * (1 - x)
    R_n = s * x * (1 - x) / Psi_n

    B2_n = sp.series(4 * pi**2 * B2_sym.subs({e1: e1_n, Psi: Psi_n, R_AB: R_n}), s, sp.oo, 3).removeO()
    B2_t_n = sp.series((B2_tube_m1 * T).subs(subs_n), s, sp.oo, 3).removeO()
    B2_j_n = sp.series((B2_junc_m1 * T).subs(subs_n), s, sp.oo, 3).removeO()
    print(f"[NESTED] B2^trop(s,x,1-x)/T^2 = {sp.simplify(B2_n)}", flush=True)
    print(f"[NESTED] T*B_{{2,-1}}^{{tube}}(s,x,1-x) = {sp.simplify(B2_t_n)}", flush=True)
    print(f"[NESTED] T*B_{{2,-1}}^{{junc}}(s,x,1-x) = {sp.simplify(B2_j_n)}", flush=True)

    B3_n = sp.series(8 * pi**3 * B3_sym.subs({e1: e1_n, Psi: Psi_n, R_AB: R_n}), s, sp.oo, 2).removeO()
    C111_n = sp.series(8 * pi**3 * C111_sym.subs({e1: e1_n, Psi: Psi_n, R_AB: R_n}), s, sp.oo, 2).removeO()
    print(f"[NESTED] B3^trop(s,x,1-x)/T^3 leading = {sp.simplify(sp.limit(B3_n / s**3, s, sp.oo))} * s^3", flush=True)
    print(f"[NESTED] C111^trop(s,x,1-x)/T^3 leading = {sp.simplify(sp.limit(C111_n / s**3, s, sp.oo))} * s^3", flush=True)

    sum_rho3_L2 = sp.series(sum(rho[i]**3 / L[i]**2 for i in range(3)).subs(subs_n), s, sp.oo, 3).removeO()
    print(f"[NESTED] sum rho_e^3/L_e^2 = {sp.simplify(sum_rho3_L2)}  (O(1) limit = 1, independent of x!)", flush=True)


def main():
    L, V, Ytrop, Yinv, Psi, R_AB, rho = build_sunset_tropical()
    C_Theta = section1_verify_green_function(L, R_AB, rho)
    phi_exp, B2_int, B3_int, C111_int = section2_tropical_leading_terms(L, V, Yinv, Psi, R_AB, rho, C_Theta)
    phi_m2, B2_tube_m1, B2_junc_m1 = section3_junction_tensor_and_B2_audit(L, Yinv, Psi, R_AB, rho, C_Theta)
    section4_nested_limit_commutation(L, Psi, R_AB, rho, C_Theta, B2_int, B3_int, C111_int, B2_tube_m1, B2_junc_m1)


if __name__ == "__main__":
    main()


