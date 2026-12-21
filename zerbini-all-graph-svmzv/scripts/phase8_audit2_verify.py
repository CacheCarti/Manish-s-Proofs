"""
Phase 8 Verification Script: Independently certifies Audit 2 fixes (I1, I2, I3, I7)
directly against Eq. (1.5) lattice sums and Eq. (1.2) 2D-FFT momentum sums.
"""

import mpmath as mp
import numpy as np

mp.mp.dps = 28


def B_smooth(a, u):
    return mp.bernpoly(a, u) + (mp.mpf(a) / 2) * (u ** (a - 1))


def G_a0_cusp(a, w, T):
    u = -mp.log(abs(w)) / (2 * T)
    c = (-2j * mp.pi) ** a
    return -(c / mp.factorial(a)) * B_smooth(a, u) + (c / mp.factorial(a - 1)) * (u ** (a - 1)) * (1 + w) / (2 * (1 - w))


def G_0b_cusp_fixed(b, w, T):
    return ((-1) ** b) * mp.conj(G_a0_cusp(b, w, T))


def direct_lattice_Gab(a, b, u, v, tau, M_max=35, N_max=4500):
    uf, vf, tf = float(u), float(v), complex(tau)
    W = a + b
    tot = complex(-((-2j * mp.pi) ** W / mp.factorial(W)) * mp.bernpoly(W, mp.mpf(uf % 1.0)))
    ns = np.arange(1, N_max + 1, dtype=np.float64)
    ep = np.exp(-2j * np.pi * ns * uf)
    em = np.conj(ep)
    for m in range(-M_max, M_max + 1):
        if m == 0:
            continue
        p0 = m * tf
        p_pos, p_neg = ns + p0, -ns + p0
        s_n = (p0 ** (-a)) * (np.conj(p0) ** (-b))
        s_n += np.sum(ep * (p_pos ** (-a)) * (np.conj(p_pos) ** (-b)) + em * (p_neg ** (-a)) * (np.conj(p_neg) ** (-b)))
        tot += np.exp(2j * np.pi * m * vf) * s_n
    return mp.mpc(tot.real, tot.imag)


def bloch_wigner(w):
    return mp.im(mp.polylog(2, w)) + mp.arg(1 - w) * mp.log(abs(w))


def P_re(m, w):
    lw = mp.log(abs(w))
    B_minus = lambda j: mp.mpf("-0.5") if j == 1 else mp.bernoulli(j)
    return mp.re(sum((mp.mpf(2) ** j * B_minus(j) / mp.factorial(j)) * (lw**j) * mp.polylog(m - j, w) for j in range(m)))


def ex23_formulas(w, T):
    lw = mp.log(abs(w))
    u = -lw / (2 * T)
    g11 = (mp.pi**2) * (mp.mpf(1) / 3 + lw**2 / (2 * T**2) + (lw - 2 * mp.log(abs(1 - w))) / T)
    g21 = (-4j * mp.pi**3) * (u**3 / 3 + u / 6 + (-(lw**2) + 2 * lw * mp.log(abs(1 - w)) + 2j * bloch_wigner(w)) / (8 * T**2))
    g22 = (mp.pi**4 / T**3) * (-mp.mpf(2) / 3 * (T**3) * B_smooth(4, u) + (P_re(3, w) - (lw**2 / 6) * (2 * P_re(1, w) + lw)))
    g10 = (-mp.pi * 1j / T) * lw - mp.pi * 1j * (1 + w) / (1 - w)
    g20 = (mp.pi**2) * (lw**2 / (2 * T**2) + mp.mpf(1) / 3 + (lw / T) * (1 + w) / (1 - w))
    return {(1, 1): g11, (2, 1): g21, (2, 2): g22, (1, 0): g10, (2, 0): g20}



def test_all():
    print("=" * 78)
    print("PHASE 8: CERTIFYING ALL AUDIT 2 FIXES (I1, I2, I3, I7)")
    print("=" * 78)

    y = mp.mpf("3.0")
    T = mp.pi * y
    print("\n[CHECK I1 & I3] G_{0,b}^cusp (b=1,2,3) & ALL 5 Example 2.3 formulas at tau=3i:")
    for u_val, v_val in [(mp.mpf("0.05"), mp.mpf("0.20")), (mp.mpf("-0.04"), mp.mpf("0.61"))]:
        w = mp.exp(-2 * T * u_val + 2j * mp.pi * v_val)
        print(f"  Point u={float(u_val):+.2f}, v={float(v_val):.2f}:")
        for b in [1, 2, 3]:
            gc = G_0b_cusp_fixed(b, w, T)
            gd = direct_lattice_Gab(0, b, u_val, v_val, 1j * y)
            rel = abs(gc - gd) / abs(gc)
            print(f"    (0,{b}): cusp={mp.nstr(gc, 9)} | rel_err={mp.nstr(rel, 4)}")
            assert rel < (mp.mpf("3e-3") if b == 1 else mp.mpf("1e-5"))
        for (a, b), gc in ex23_formulas(w, T).items():
            gd = direct_lattice_Gab(a, b, u_val, v_val, 1j * y)
            rel = abs(gc - gd) / abs(gc)
            print(f"    Ex2.3 ({a},{b}): cusp={mp.nstr(gc, 9)} | rel_err={mp.nstr(rel, 4)}")
            assert rel < (mp.mpf("3e-3") if a + b == 1 else mp.mpf("1e-5"))

    print("\n[CHECK I2] tau = x + i*y propagator shift w^{(x)} (x = 0.37, y = 3.0):")
    x_val = mp.mpf("0.37")
    tau_x = x_val + 1j * y
    u_val, v_val = mp.mpf("0.05"), mp.mpf("0.20")
    w_x = mp.exp(-2 * T * u_val + 2j * mp.pi * (v_val + x_val * u_val))
    for (a, b), gc in [
        ((1, 1), ex23_formulas(w_x, T)[(1, 1)]),
        ((2, 1), ex23_formulas(w_x, T)[(2, 1)]),
        ((1, 0), G_a0_cusp(1, w_x, T)),
        ((0, 1), G_0b_cusp_fixed(1, w_x, T)),
        ((2, 0), G_a0_cusp(2, w_x, T)),
    ]:
        gd = direct_lattice_Gab(a, b, u_val, v_val, tau_x)
        rel = abs(gc - gd) / abs(gc)
        print(f"  ({a},{b}) at tau=0.37+3i: rel_err = {mp.nstr(rel, 4)}")
        assert rel < (mp.mpf("3e-3") if a + b == 1 else mp.mpf("1e-5"))

    print("\n[CHECK I1 & I2] Direct 2D-FFT check of C[(3,0),(0,2),(0,1)] Eq.(7.3) fixed sign + x-independence:")
    def fft_30_02_01(xv, yv, R=100):
        ms = np.arange(-R, R + 1)
        M, N = np.meshgrid(ms, ms, indexing="ij")
        P = N.astype(np.complex128) + M.astype(np.complex128) * (xv + 1j * yv)
        mask = (M != 0) | (N != 0)
        Ps = np.where(mask, P, 1.0)
        K = 4 * R
        idx = ms % K
        A30 = np.zeros((K, K), dtype=np.complex128)
        A02 = np.zeros((K, K), dtype=np.complex128)
        A01 = np.zeros((K, K), dtype=np.complex128)
        A30[np.ix_(idx, idx)] = np.where(mask, Ps ** (-3), 0.0)
        A02[np.ix_(idx, idx)] = np.where(mask, np.conj(Ps) ** (-2), 0.0)
        A01[np.ix_(idx, idx)] = np.where(mask, np.conj(Ps) ** (-1), 0.0)
        val = np.mean(np.fft.fft2(A30) * np.fft.fft2(A02) * np.fft.fft2(A01))
        return ((yv / np.pi) ** 3) * val

    for xv, yv in [(0.0, 2.5), (0.37, 2.5), (0.0, 4.0), (0.37, 4.0)]:
        Tv = mp.pi * yv
        L_fixed = -(Tv**3) / 945 + mp.zeta(3) / 6 - mp.mpf(3) / 2 * mp.zeta(3) / Tv + mp.mpf(9) / 4 * mp.zeta(5) / (Tv**2)
        v_fft = fft_30_02_01(xv, yv, R=100)
        diff = abs(v_fft - complex(L_fixed))
        print(f"  tau={xv:.2f}+{yv:.1f}i: FFT={v_fft.real:+.8f}{v_fft.imag:+.2e}j | Eq.(7.3)={float(L_fixed):+.8f} | diff={diff:.3e}")
        assert diff < 2e-3

    print("\n[CHECK I7] Example 4.2 boundary limits at |w1| = e^{+-R}:")
    w2 = mp.mpc("0.43", "0.31")
    R_v = mp.mpf("20.0")
    P_phi1 = lambda u: mp.log(abs(u)) ** 2 - 2 * mp.log(abs(u)) * mp.log(abs(1 - u)) - 2j * bloch_wigner(u)
    e_p = abs(P_phi1(mp.exp(+R_v + 0.7j) / w2) - (-(R_v - mp.log(abs(w2))) ** 2))
    e_m = abs(P_phi1(mp.exp(-R_v + 0.7j) / w2) - (+(R_v + mp.log(abs(w2))) ** 2))
    print(f"  |P_phi1(e^{{+R}}/w2) - (-(R-ln|w2|)^2)| = {mp.nstr(e_p, 4)}")
    print(f"  |P_phi1(e^{{-R}}/w2) - (+(R+ln|w2|)^2)| = {mp.nstr(e_m, 4)}")
    assert e_p < mp.mpf("1e-5") and e_m < mp.mpf("1e-5")

    print("\n" + "=" * 78)
    print("ALL PHASE 8 CHECKS PASSED 100%!")
    print("=" * 78)


if __name__ == "__main__":
    test_all()

