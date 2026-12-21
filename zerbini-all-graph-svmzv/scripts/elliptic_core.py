import mpmath as mp

def set_dps(dps=60):
    mp.mp.dps = dps

def theta1(z, tau):
    nome = mp.exp(mp.pi * 1j * tau)
    return mp.jtheta(1, mp.pi * z, nome)

def theta1_prime0(tau):
    nome = mp.exp(mp.pi * 1j * tau)
    return mp.pi * mp.jtheta(1, 0, nome, derivative=1)

def kronecker_F(z, alpha, tau):
    """Kronecker-Eisenstein kernel F(z, alpha; tau) = theta1'(0) theta1(z+alpha) / (theta1(z) theta1(alpha))."""
    return theta1_prime0(tau) * theta1(z + alpha, tau) / (theta1(z, tau) * theta1(alpha, tau))

def g_coeffs_cauchy(z, tau, max_n=8, radius=None, n_pts=36):
    """
    Compute [g^(0)(z), g^(1)(z), ..., g^(max_n)(z)] where
    F(z, alpha; tau) = sum_{n>=0} g^(n)(z; tau) alpha^{n-1}
    using trapezoidal Cauchy integration on a circle |alpha| = radius.
    """
    if radius is None:
        radius = mp.mpf("0.04")
    # alpha * F(z, alpha; tau) is analytic around alpha = 0 (since F ~ 1/alpha)
    vals = []
    for k in range(n_pts):
        ang = 2 * mp.pi * k / n_pts
        a = radius * mp.exp(1j * ang)
        vals.append(a * kronecker_F(z, a, tau))
    res = []
    for n in range(max_n + 1):
        s = mp.mpc(0)
        for k in range(n_pts):
            ang = 2 * mp.pi * k / n_pts
            s += vals[k] * mp.exp(-1j * n * ang)
        res.append(s / (n_pts * (radius ** n)))
    return res

def g_fourier(n, z, tau, M=40):
    """
    Fourier/q-series check for g^(n)(z; tau) in the strip 0 < Im(z) < Im(tau) (or real z not in Z):
    F(z, alpha; tau) = pi*cot(pi*z) + pi*cot(pi*alpha) + 4*pi * sum_{m,k>=1} q^{mk} sin(2*pi*(m*z + k*alpha))  (for Im(z) small)
    Wait: use exact Lambert expansion for 0 < Im(z) < Im(tau):
    Wait - let's verify Zagier's exact series in phase0_verify.py!
    Here implement g^(1) and g^(n) via q-series for comparison.
    """
    q = mp.exp(2 * mp.pi * 1j * tau)
    if n == 0:
        return mp.mpc(1)
    if n == 1:
        s = mp.pi * mp.cot(mp.pi * z)
        for m in range(1, M + 1):
            qm = q ** m
            s += 4 * mp.pi * (qm / (1 - qm)) * mp.sin(2 * mp.pi * m * z)
        return s
    raise NotImplementedError("Use Zagier series or Cauchy for n >= 2")

def g_dz_derivs(z, tau, max_n=6, max_r=4, h_z=None, n_z_pts=24, radius=None, n_a_pts=36):
    """
    Compute (1/(2*pi*i) d/dz)^r g^(n)(z; tau) for 0 <= n <= max_n, 0 <= r <= max_r
    via Cauchy integral in z around z_0.
    """
    if h_z is None:
        h_z = mp.mpf("0.02")
    # Evaluate g_coeffs_cauchy at z + h_z * e^{i theta}
    grid = []
    for m in range(n_z_pts):
        ang = 2 * mp.pi * m / n_z_pts
        zw = z + h_z * mp.exp(1j * ang)
        grid.append(g_coeffs_cauchy(zw, tau, max_n=max_n, radius=radius, n_pts=n_a_pts))
    out = [[mp.mpc(0)] * (max_r + 1) for _ in range(max_n + 1)]
    two_pi_i = 2 * mp.pi * 1j
    for r in range(max_r + 1):
        fac = mp.factorial(r) / ((two_pi_i ** r) * n_z_pts * (h_z ** r))
        for n in range(max_n + 1):
            s = mp.mpc(0)
            for m in range(n_z_pts):
                ang = 2 * mp.pi * m / n_z_pts
                s += grid[m][n] * mp.exp(-1j * r * ang)
            out[n][r] = fac * s
    return out

def Omega(z, alpha, tau_val):
    return mp.exp(2 * mp.pi * 1j * alpha * (mp.im(z) / mp.im(tau_val))) * kronecker_F(z, alpha, tau_val)

def f_coeffs_cauchy(z, tau_val, max_n=6, radius=None, n_pts=36):
    if radius is None:
        radius = mp.mpf("0.04")
    vals = []
    for k in range(n_pts):
        ang = 2 * mp.pi * k / n_pts
        a = radius * mp.exp(1j * ang)
        vals.append(a * Omega(z, a, tau_val))
    res = []
    for n in range(max_n + 1):
        s = mp.mpc(0)
        for k in range(n_pts):
            ang = 2 * mp.pi * k / n_pts
            s += vals[k] * mp.exp(-1j * n * ang)
        res.append(s / (n_pts * (radius ** n)))
    return res

def E_nonhol(k, tau_val, M=25):
    x = mp.re(tau_val)
    yy = mp.im(tau_val)
    t0 = 2 * mp.zeta(2 * k) * ((yy / mp.pi) ** k)
    t1 = 2 * mp.sqrt(mp.pi) * mp.gamma(k - mp.mpf("0.5")) * mp.zeta(2 * k - 1) / ((mp.pi ** k) * mp.gamma(k)) * (yy ** (1 - k))
    s_bessel = mp.mpf(0)
    for N in range(1, M + 1):
        sig = sum(mp.mpf(d) ** (1 - 2 * k) for d in range(1, N + 1) if N % d == 0)
        s_bessel += (N ** (k - mp.mpf("0.5"))) * sig * mp.besselk(k - mp.mpf("0.5"), 2 * mp.pi * N * yy) * mp.cos(2 * mp.pi * N * x)
    t2 = (8 * mp.sqrt(yy) / mp.gamma(k)) * s_bessel
    return t0 + t1 + t2
