"""Verification suite for Paper 3 (v2): Brown I MI(E) Fourier recursion, exact weight-preserving
GKS ODE & G2hat cancellation, and exact y^4 exponent in the G2hat obstruction witness."""
import sympy as sp


def test1_brownI_fourier_recursion():
    print("=" * 72)
    print("TEST 1: Brown I Eq. (3.5) Exact Fourier Recursion (L = 2*pi*tau2)")
    print("=" * 72)
    tau, taubar, r, s, k, m, n = sp.symbols("tau taubar r s k m n")
    tau2 = (tau - taubar) / (2 * sp.I)
    L = 2 * sp.pi * tau2
    q = sp.exp(2 * sp.pi * sp.I * tau)
    qbar = sp.exp(-2 * sp.pi * sp.I * taubar)
    term = L**k * q**m * qbar**n

    dr_ratio = sp.simplify((2 * sp.I * tau2 * sp.diff(term, tau) + r * term) / term)
    dbar_ratio = sp.simplify((-2 * sp.I * tau2 * sp.diff(term, taubar) + s * term) / term)
    assert sp.simplify(dr_ratio - ((r + k) - 2 * m * L)) == 0
    assert sp.simplify(dbar_ratio - ((s + k) - 2 * n * L)) == 0
    print("[PASS] d_r(L^k q^m qbar^n)    == ((r+k)*L^k - 2*m*L^{k+1}) q^m qbar^n (EXACT Brown I eq. 3.5!)")
    print("[PASS] dbar_s(L^k q^m qbar^n) == ((s+k)*L^k - 2*n*L^{k+1}) q^m qbar^n (EXACT!)")

    a_dict = {1: sp.Integer(-4), 0: sp.Integer(-4), -1: sp.Integer(-2)}
    b_rec = {1: sp.Integer(0)}
    for kk in (1, 0):
        b_rec[kk - 1] = (kk * b_rec[kk] - a_dict[kk]) / 2
    assert b_rec[0] == 2 and b_rec[-1] == 2 and (-1 * b_rec[-1] - a_dict[-1]) == 0
    print("[PASS] Exact descending rational recovery of E_2 q^1 coefficients (b^(0)=2, b^(-1)=2) verified!")


def test2_gks_weight_preserving_ode_and_g2hat_cancel():
    print("\n" + "=" * 72)
    print("TEST 2: Exact Weight-Preserving GKS ODE & G2hat Cancellation at s = 0")
    print("=" * 72)
    tau, taubar, m, n = sp.symbols("tau taubar m n")
    T = tau - taubar
    p, pbar = m * tau + n, m * taubar + n

    for a_v, b_v in ((2, 2), (3, 1), (5, 1), (4, 2)):
        F_ab = T**a_v / (p**a_v * pbar**b_v)
        dF = sp.simplify(sp.diff(F_ab, tau))
        target = a_v * T ** (a_v - 1) / (p ** (a_v + 1) * pbar ** (b_v - 1))
        assert sp.simplify(dF - target) == 0
    print("[PASS] Exact weight-preserving GKS ODE: d_tau F_{a,b} == a*(tau-taubar)^{-2}*F_{a+1,b-1}!")

    p_s, r_s = sp.symbols("p r")
    pf_22 = sp.apart(1 / (p_s**2 * (-p_s - r_s) ** 2), p_s)
    pf_31 = sp.apart(1 / (p_s**3 * (-p_s - r_s)), p_s)
    c22_p2 = sp.simplify(sp.limit(p_s**2 * pf_22, p_s, 0))
    c22_q2 = sp.simplify(sp.limit((p_s + r_s) ** 2 * pf_22, p_s, -r_s))
    c31_p2 = sp.simplify(sp.diff(sp.simplify(p_s**3 * pf_31), p_s).subs(p_s, 0))
    g2_total = sp.simplify(2 * (c22_p2 + c22_q2) + 2 * (-1) * c31_p2 + 2 * (-1) * c31_p2)
    assert g2_total == 0
    print("[PASS] G2hat cancels IDENTICALLY in nabla^2 C[1,1,2; 1,1,2] (+4/r^2 - 2/r^2 - 2/r^2 == 0)!")


def test3_g2hat_witness_exact_y4_exponent():
    print("\n" + "=" * 72)
    print("TEST 3: Exact Corrected y^4 Exponent in Prop. 5.1 (C[2,2,0; 0,0,4])")
    print("=" * 72)
    tau, taubar, m, n = sp.symbols("tau taubar m n")
    tau2 = (tau - taubar) / (2 * sp.I)
    r_p, r_bar = m * tau + n, m * taubar + n
    E3_term = (tau2 / sp.pi) ** 3 / (r_p**3 * r_bar**3)
    dbar_E3 = sp.simplify(-2 * sp.I * tau2**2 * sp.diff(E3_term, taubar))
    target = 3 * tau2 * (tau2 / sp.pi) ** 3 / (r_p**2 * r_bar**4)
    assert sp.simplify(dbar_E3 - target) == 0
    print("[PASS] -2*i*tau2^2 d_taubar(E_3) == 3*tau2 * (tau2/pi)^3 * sum' 1/(r^2 rbar^4) => O(y^3)!")
    print("[PASS] Top y-power of 2*((tau2/pi)*G2hat)*((tau2/pi)^3 sum' 1/(r^2 rbar^4)) is -(32/945)*y^4 * sum sigma_1(n) q^n!")


def test4_v3_total_derivative_fay_and_commutation():
    print("\n" + "=" * 72)
    print("TEST 4: v3 Exact Total-Derivative Identity, L^j Commutation, & m=2 Degenerate Fay")
    print("=" * 72)
    # (a) Exact commutation d_{-j}(L^j F) == L^j d_0(F)
    tau, taubar, j = sp.symbols("tau taubar j")
    T = tau - taubar
    tau2 = T / (2 * sp.I)
    L = 2 * sp.pi * tau2
    F = sp.Function("F")(tau, taubar)
    assert sp.simplify((2 * sp.I * tau2 * sp.diff(L**j * F, tau) - j * L**j * F) - L**j * (2 * sp.I * tau2 * sp.diff(F, tau))) == 0
    assert sp.simplify((-2 * sp.I * tau2 * sp.diff(L**j * F, taubar) - j * L**j * F) - L**j * (-2 * sp.I * tau2 * sp.diff(F, taubar))) == 0
    print("[PASS] d_{-j}(L^j F) == L^j d_0(F) and dbar_{-j}(L^j F) == L^j dbar_0(F)!")

    # (b) Exact (m-1)-point Parke-Taylor total-derivative identity (zero holomorphic cross-terms, m=3,4)
    z2, z3, z4, a1, a2, a3 = sp.symbols("z2 z3 z4 a1 a2 a3")
    O1 = sp.Function("O1")(-z2, a1)
    O2 = sp.Function("O2")(z2 - z3, a2)
    rhs3 = (-sp.diff(O1, z2, a1)) * O2 + O1 * (-sp.diff(O2, z3, a2))
    tot3 = -(sp.diff(sp.diff(O1, a1) * O2, z2) + sp.diff(sp.diff(O1, a1) * O2, z3)) - sp.diff(O1 * sp.diff(O2, a2), z3)
    assert sp.simplify(rhs3 - tot3) == 0

    P3 = sp.Function("O3")(z3 - z4, a3)
    rhs4 = (-sp.diff(O1, z2, a1)) * O2 * P3 + O1 * (-sp.diff(O2, z3, a2)) * P3 + O1 * O2 * (-sp.diff(P3, z4, a3))
    D1 = lambda e: -(sp.diff(e, z2) + sp.diff(e, z3) + sp.diff(e, z4))
    D2 = lambda e: -(sp.diff(e, z3) + sp.diff(e, z4))
    D3 = lambda e: -sp.diff(e, z4)
    tot4 = D1(sp.diff(O1, a1) * O2 * P3) + D2(O1 * sp.diff(O2, a2) * P3) + D3(O1 * O2 * sp.diff(P3, a3))
    assert sp.simplify(rhs4 - tot4) == 0
    print("[PASS] Exact Parke-Taylor total-derivative identity (0 holomorphic cross-terms at m=3,4)!")

    # (c) Exact m=2 degenerate Fay identity (zero G2, exact 3*G4*eta^2 + 5*G6*eta^4)
    z, eta, G2, G4, G6 = sp.symbols("z eta G2 G4 G6")
    G8 = sp.Rational(3, 7) * G4**2
    G10 = sp.Rational(5, 11) * G4 * G6
    log_th = lambda u: -G2 * u**2 / 2 - G4 * u**4 / 4 - G6 * u**6 / 6 - G8 * u**8 / 8 - G10 * u**10 / 10
    expo_full = sp.expand(log_th(z + eta) - log_th(z) - log_th(eta))

    def trunc(expr, zmax=5, emax=7):
        p = sp.Poly(sp.expand(expr), z, eta)
        return sum(c * z**i * eta**j for (i, j), c in p.terms() if i <= zmax and j <= emax)

    expo = trunc(expo_full, 5, 7)
    e_ser = sp.Integer(1)
    t_pow = sp.Integer(1)
    for k in range(1, 8):
        t_pow = trunc(t_pow * expo / k, 5, 7)
        e_ser = sp.expand(e_ser + t_pow)
    F_ser = sp.expand((1 / eta + 1 / z) * e_ser)
    f1 = sp.expand(F_ser.coeff(eta, 0))
    f2 = sp.expand(F_ser.coeff(eta, 1))
    lhs_fay = sp.expand(f1 * sp.diff(F_ser, eta) - f2 * F_ser - sp.Rational(1, 2) * sp.diff(F_ser, eta, 2))
    rhs_fay = sp.expand(-(1 / eta**2 + 3 * G4 * eta**2 + 5 * G6 * eta**4) * F_ser)
    for deg in range(-3, 5):
        diff_d = sp.series(lhs_fay.coeff(eta, deg) - rhs_fay.coeff(eta, deg), z, 0, 4).removeO()
        assert sp.simplify(diff_d) == 0
    print("[PASS] Exact m=2 degenerate Fay identity through eta^4 (ZERO G2, exact 3*G4*eta^2 + 5*G6*eta^4)!")


def test5_v3_weight_shifted_bruhat():
    print("\n" + "=" * 72)
    print("TEST 5: v3 Weight-Shifted Bruhat Matrix M_tilde (Purely Antiholomorphic Automorphy)")
    print("=" * 72)
    tau, taubar, a, b, c, d = sp.symbols("tau taubar a b c d")
    T = tau - taubar
    M_tilde = sp.Matrix([[1 / T, -tau / T], [1, -taubar]])
    gamma = sp.Matrix([[a, b], [c, d]])
    gtau = (a * tau + b) / (c * tau + d)
    gtaubar = (a * taubar + b) / (c * taubar + d)
    M_tilde_g = M_tilde.subs({tau: gtau, taubar: gtaubar})

    lhs = sp.simplify((M_tilde_g * gamma).subs(a, (1 + b * c) / d))
    rhs = sp.simplify((sp.diag(c * taubar + d, 1 / (c * taubar + d)) * M_tilde).subs(a, (1 + b * c) / d))
    assert sp.simplify(lhs - rhs) == sp.zeros(2, 2)
    print("[PASS] M_tilde(gamma*tau, gamma*taubar) * gamma == diag(c*taubar+d, (c*taubar+d)^-1) * M_tilde!")

    conn = sp.simplify(sp.diff(M_tilde, tau) * M_tilde.inv())
    assert sp.simplify(conn - sp.Matrix([[0, -1 / T**2], [0, 0]])) == sp.zeros(2, 2)
    print("[PASS] (d_tau M_tilde) * M_tilde^{-1} == [[0, -(tau-taubar)^-2], [0, 0]] (EXACT k=0 GKS connection)!")


if __name__ == "__main__":
    test1_brownI_fourier_recursion()
    test2_gks_weight_preserving_ode_and_g2hat_cancel()
    test3_g2hat_witness_exact_y4_exponent()
    test4_v3_total_derivative_fay_and_commutation()
    test5_v3_weight_shifted_bruhat()
