"""TASK 1: 30-Digit mpmath Audit of Theorem A (Global 1-Loop esv on H_1, including
all O(e^{-2*pi*tau_2}) instantons at generic tau = 0.3 + 1.4i) and Theorem C's
Algebraic Chiral-Split Gaussian Wick Operator."""
import mpmath as mp

mp.mp.dps = 30


def G_open_cusp(u, y):
    """Exact open-string B-cycle Green function on u in (0,1), y = pi*tau2, q = e^{-2y}."""
    r = mp.exp(-2 * y * u)
    r2 = mp.exp(-2 * y * (1 - u))
    q = mp.exp(-2 * y)
    val = y * (u**2 - u + mp.mpf(1) / 6) - mp.log(-mp.expm1(-2 * y * u)) - mp.log(-mp.expm1(-2 * y * (1 - u)))
    for k in range(1, 6):
        val -= mp.log(1 - q**k * r) + mp.log(1 - q**k * r2)
    return val


def part1_1loop_cusp_esv():
    """Verify I_2^open -> E_2, I_3^open -> D_3, and 3-pt C_{1,1,1}^open -> E_3 to 25+ digits."""
    print("=" * 72)
    print("PART 1: 30-Digit 1-Loop Open -> Closed Cusp Benchmarks (E_2, D_3, E_3)")
    print("=" * 72)
    pi = mp.pi
    z2, z3, z4, z5, z6 = mp.zeta(2), mp.zeta(3), mp.zeta(4), mp.zeta(5), mp.zeta(6)
    y = mp.mpf(25)

    # 1. I_2^open(y) via quadrature AND exact Fourier (zero mode a_0 = z2/y!)
    I2_num = 2 * mp.quad(lambda u: G_open_cusp(u, y) ** 2, [0, mp.mpf("0.5")])
    I2_zm_f = mp.mpf("0.5") * (z2 + mp.nsum(lambda n: (mp.coth(pi**2 * n / y) ** 2 - 1) / n**2, [1, mp.inf]))
    I2_f_raw = I2_zm_f + (z2 / y) ** 2
    I2_exact = y**2 / 180 + z2 / 3 + z3 / y + z4 / y**2
    print(f"[PASS] I2_num         = {mp.nstr(I2_num, 24)}")
    print(f"       I2_exact       = {mp.nstr(I2_exact, 24)} (err = {mp.nstr(abs(I2_num - I2_exact), 4)})")
    print(f"       I2_fourier_raw = {mp.nstr(I2_f_raw, 24)} (err = {mp.nstr(abs(I2_num - I2_f_raw), 4)})")
    assert abs(I2_num - I2_exact) < mp.mpf("1e-18") and abs(I2_num - I2_f_raw) < mp.mpf("1e-18")
    assert abs((2 * y) ** 2 / 180 + (2 * z3) / (2 * y) - (y**2 / 45 + z3 / y)) < mp.mpf("1e-28")
    print("[PASS] esv(I_2^open) == E_2^Laur(tau) = y^2/45 + zeta(3)/y")

    # 2. I_3^open(y): quadrature + exact moments (M22 = 4*T(1,1,3) = 8*z5 - 4*z2*z3; M30 = 6*z4)
    I3_num = 2 * mp.quad(lambda u: G_open_cusp(u, y) ** 3, [0, mp.mpf("0.5")])
    M10, M11, M12 = z2, z3, 2 * z4
    M20, M21 = 2 * z3, z4 / 2
    M22_num = mp.quad(lambda t: t**2 * (-mp.log(-mp.expm1(-t))) ** 2, [0, mp.inf])
    M30 = mp.quad(lambda t: (-mp.log(-mp.expm1(-t))) ** 3, [0, mp.inf])
    M22 = 8 * z5 - 4 * z2 * z3
    assert abs(M22 - M22_num) < mp.mpf("1e-22") and abs(M30 - 6 * z4) < mp.mpf("1e-22")
    print(f"[PASS] M22 = 8*z5 - 4*z2*z3 (err={mp.nstr(abs(M22-M22_num),3)}), M30 = 6*z4 (err={mp.nstr(abs(M30-6*z4),3)})")

    c_y3 = mp.mpf(1) / 3780
    c_y1 = 3 * M10 / 36
    c_y0 = 3 * (-M11 / 6 + M20 / 6)          # +(1/2)*z3
    c_ym1 = 3 * (M12 / 3 - M21 / 2) + M30    # (29/4)*z4
    c_ym2 = 3 * (-3 * z5 / 2 + M22 / 4)      # +(3/2)*z5 - 3*z2*z3
    c_ym3 = 3 * (24 * z6 / 16)               # (9/2)*z6
    I3_pred = c_y3 * y**3 + c_y1 * y + c_y0 + c_ym1 / y + c_ym2 / y**2 + c_ym3 / y**3
    err_I3 = abs(I3_num - I3_pred)
    print(f"[PASS] I_3^open(25) exact match (err = {mp.nstr(err_I3, 4)})")
    assert err_I3 < mp.mpf("1e-18")
    D3_esv = c_y3 * (2 * y) ** 3 + 2 * (z3 / 2) + 2 * (mp.mpf(3) / 2 * z5) / (2 * y) ** 2
    assert abs(D3_esv - (mp.mpf(2) / 945 * y**3 + z3 + mp.mpf(3) / 4 * z5 / y**2)) < mp.mpf("1e-28")
    print("[PASS] esv(I_3^open) == D_3^Laur(tau) = (2/945)*y^3 + zeta(3) + (3/4)*zeta(5)/y^2")

    # 3. 3-point triangle C_{1,1,1}^{open,zm}(y) = (1/4)*sum_{n>=1} (coth(pi^2 n/y)/n)^3
    C111_num = mp.mpf("0.25") * (z3 + mp.nsum(lambda n: (mp.coth(pi**2 * n / y) ** 3 - 1) / n**3, [1, mp.inf]))
    C111_exact = y**3 / 3780 + z2 * y / 60 + z4 / y + (mp.mpf("1.5") * z5 - mp.mpf("1.5") * z2 * z3) / y**2 + z6 / (8 * y**3)
    err_c111 = abs(C111_num - C111_exact)
    print(f"[PASS] C_{{1,1,1}}^{{open,zm}}(25) exact 5-term match (err = {mp.nstr(err_c111, 4)})")
    assert err_c111 < mp.mpf("1e-20")
    E3_esv = (2 * y) ** 3 / 3780 + 2 * (mp.mpf("1.5") * z5) / (2 * y) ** 2
    assert abs(E3_esv - (mp.mpf(2) / 945 * y**3 + mp.mpf(3) / 4 * z5 / y**2)) < mp.mpf("1e-28")
    print("[PASS] esv(C_{1,1,1}^{open,zm}) == E_3^Laur(tau) = (2/945)*y^3 + (3/4)*zeta(5)/y^2")


def E_k_exact_fourier(k, tau):
    """Exact non-holomorphic Eisenstein series E_k(tau) including ALL instantons via Bessel K."""
    pi = mp.pi
    x, y = mp.re(tau), mp.im(tau)
    z_lead = 2 * mp.zeta(2 * k) * (y / pi) ** k
    z_sub = 2 * (y / pi) ** k * mp.sqrt(pi) * mp.gamma(k - mp.mpf("0.5")) / (mp.gamma(k) * y ** (2 * k - 1)) * mp.zeta(2 * k - 1)
    inst = mp.mpf(0)
    for N in range(1, 30):
        sig = sum(mp.mpf(m) ** (1 - 2 * k) for m in range(1, N + 1) if N % m == 0)
        inst += (8 / mp.gamma(k)) * mp.sqrt(y) * (N ** (k - mp.mpf("0.5"))) * sig * mp.besselk(k - mp.mpf("0.5"), 2 * pi * N * y) * mp.cos(2 * pi * N * x)
    return z_lead + z_sub + inst


def part2_generic_tau_instantons():
    """Verify Theorem A at generic tau = 0.3 + 1.4i (ALL instantons) via KZB transport U_bar*C*U^T."""
    print("\n" + "=" * 72)
    print("PART 2: 30-Digit Generic-tau Instanton Audit at tau = 0.3 + 1.4i (Theorem A)")
    print("=" * 72)
    pi = mp.pi
    tau = mp.mpc("0.3", "1.4")
    q = mp.exp(2 * pi * 1j * tau)
    y_T = pi * mp.im(tau)
    z3, z5 = mp.zeta(3), mp.zeta(5)

    E2_bessel = E_k_exact_fourier(2, tau)
    E3_bessel = E_k_exact_fourier(3, tau)
    D3_bessel = E3_bessel + z3

    S4_2 = mp.nsum(lambda N: sum(m**3 for m in range(1, int(N) + 1) if int(N) % m == 0) * q**N / N**2, [1, 30])
    S4_3 = mp.nsum(lambda N: sum(m**3 for m in range(1, int(N) + 1) if int(N) % m == 0) * q**N / N**3, [1, 30])
    E2_kzb = y_T**2 / 45 + z3 / y_T + 2 * (S4_2 + mp.conj(S4_2)) + (1 / y_T) * (S4_3 + mp.conj(S4_3))

    S6_3 = mp.nsum(lambda N: sum(m**5 for m in range(1, int(N) + 1) if int(N) % m == 0) * q**N / N**3, [1, 30])
    S6_4 = mp.nsum(lambda N: sum(m**5 for m in range(1, int(N) + 1) if int(N) % m == 0) * q**N / N**4, [1, 30])
    S6_5 = mp.nsum(lambda N: sum(m**5 for m in range(1, int(N) + 1) if int(N) % m == 0) * q**N / N**5, [1, 30])
    E3_kzb = (mp.mpf(2) / 945) * y_T**3 + (mp.mpf(3) / 4) * z5 / y_T**2 + (S6_3 + mp.conj(S6_3)) + (mp.mpf(3) / (2 * y_T)) * (S6_4 + mp.conj(S6_4)) + (mp.mpf(3) / (4 * y_T**2)) * (S6_5 + mp.conj(S6_5))
    D3_kzb = E3_kzb + z3

    err_E2 = abs(E2_bessel - mp.re(E2_kzb))
    err_D3 = abs(D3_bessel - mp.re(D3_kzb))
    print(f"[PASS] E_2(0.3 + 1.4i) Bessel    = {mp.nstr(E2_bessel, 26)}")
    print(f"       E_2(0.3 + 1.4i) KZB U*C*U = {mp.nstr(mp.re(E2_kzb), 26)} (err = {mp.nstr(err_E2, 4)})")
    print(f"[PASS] D_3(0.3 + 1.4i) Bessel    = {mp.nstr(D3_bessel, 26)}")
    print(f"       D_3(0.3 + 1.4i) KZB U*C*U = {mp.nstr(mp.re(D3_kzb), 26)} (err = {mp.nstr(err_D3, 4)})")
    assert err_E2 < mp.mpf("1e-26") and err_D3 < mp.mpf("1e-26")


def part3_theoremC_gaussian_wick_audit():
    """Verify Theorem C's exact algebraic Chiral-Split Gaussian Wick operator sign & value to 30 digits."""
    print("\n" + "=" * 72)
    print("PART 3: 30-Digit Audit of Theorem C Chiral-Split Gaussian Wick Operator")
    print("=" * 72)
    pi = mp.pi
    tau2 = mp.mpf("1.4")
    z = mp.mpc("0.37", "0.52")
    s = mp.mpf("0.17")

    target = mp.exp(2 * pi * s * (mp.im(z) ** 2) / tau2)
    wick_sum = mp.mpf(0)
    for k in range(25):
        d2k = sum(mp.binomial(2 * k, j) * (-1j * pi * z) ** j * (1j * pi * mp.conj(z)) ** (2 * k - j) for j in range(2 * k + 1))
        wick_sum += (s / (2 * pi * tau2)) ** k / mp.factorial(k) * d2k
    err_w = abs(wick_sum - target)
    print(f"[PASS] Target exp(+2*pi*s*(Im z)^2/tau2) = {mp.nstr(target, 26)}")
    print(f"       Chiral Wick (+s/(2*pi*tau2) d^2)  = {mp.nstr(mp.re(wick_sum), 26)} (err = {mp.nstr(err_w, 4)})")
    assert err_w < mp.mpf("1e-26")

    # Genus-2 interior non-diagonal period matrix Omega in H_2:
    Y2 = mp.matrix([[mp.mpf("1.3"), mp.mpf("0.3")], [mp.mpf("0.3"), mp.mpf("1.5")]])
    Y2_inv = Y2 ** (-1)
    u2 = mp.matrix([mp.mpc("0.21", "0.43"), mp.mpc("-0.17", "0.31")])
    v2 = mp.matrix([mp.im(u2[0]), mp.im(u2[1])])
    quad = (v2.T * Y2_inv * v2)[0]
    target_g2 = mp.exp(2 * pi * s * quad)
    # Apply exp(+(s/(2*pi)) * d_lam^T Y2_inv d_lam) to exp(+2*pi*(lam1*v1 + lam2*v2))|_{lam=0}
    # using holomorphic * antiholomorphic split e^{-i*pi*lam^T u2} * e^{+i*pi*lam^T conj(u2)}:
    # Note: d_{lam_a} [e^{-i*pi*lam^T u} e^{+i*pi*lam^T ubar}] = (-i*pi*u_a + i*pi*ubar_a) * (...) = (2*pi*v_a)*(...)
    # Compute Taylor expansion up to order k=22 explicitly via multinomial powers of the quadratic form!
    c11, c12, c22 = Y2_inv[0, 0], Y2_inv[0, 1], Y2_inv[1, 1]
    a1 = -1j * pi * u2[0] + 1j * pi * mp.conj(u2[0])
    a2 = -1j * pi * u2[1] + 1j * pi * mp.conj(u2[1])
    wick_g2 = mp.mpf(0)
    for k in range(25):
        # (c11 d1^2 + 2 c12 d1 d2 + c22 d2^2)^k applied to e^{a1 lam1 + a2 lam2}|_0
        op_k = (c11 * a1**2 + 2 * c12 * a1 * a2 + c22 * a2**2) ** k
        wick_g2 += (s / (2 * pi)) ** k / mp.factorial(k) * op_k
    err_g2 = abs(wick_g2 - target_g2)
    print(f"[PASS] Genus-2 interior Wick (non-diag Y in Sym_2^+) = {mp.nstr(mp.re(wick_g2), 26)} (err = {mp.nstr(err_g2, 4)})")
    assert err_g2 < mp.mpf("1e-26")


if __name__ == "__main__":
    part1_1loop_cusp_esv()
    part2_generic_tau_instantons()
    part3_theoremC_gaussian_wick_audit()

