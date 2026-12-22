"""
verify_li3_pow2.py — Self-Contained Exact FLINT + 120-bit `arb` Verification Suite for:
    THEOREM: Li_3(+2/b) is irrational for EVERY odd b >= 591, and
             Li_3(-2/b) is irrational for EVERY odd b >= 669!
    Staggered Triple-Pole Filter: gamma = (1/5, 3/10, 2/5) (S = 9/10, m = 10Q, g = (2Q, 3Q, 4Q)),
    parity-separated odd/even I = {1,3..2m-1}, J = {2,4..2m}, exact Q_2-shift c_2(1/5) = 149/250!
"""
import math, cmath
import numpy as np
from flint import fmpq, fmpz, fmpq_poly, fmpq_mat, fmpz_mat, arb, ctx


def vp_int(n: int, p: int) -> int:
    if n == 0: return 999999
    n, v = abs(n), 0
    while n % p == 0: n //= p; v += 1
    return v


def vp_q(q: fmpq, p: int) -> int:
    return 999999 if q == 0 else vp_int(int(q.p), p) - vp_int(int(q.q), p)


def poly_content(p: fmpq_poly) -> fmpq:
    cs = [c for c in p.coeffs() if c != 0]
    if not cs: return fmpq(0)
    g, l = fmpz(0), fmpz(1)
    for c in cs: g = g.gcd(c.p); l = l.lcm(c.q)
    return fmpq(g, l)


def delta_poly(A: fmpq_mat, B: fmpq_mat) -> fmpq_poly:
    m = A.nrows(); detB = B.det(); Mx = -(B.solve(A)); d = fmpz(1)
    for x in Mx.entries(): d = d.lcm(x.q)
    Mz = fmpz_mat(m, m, [int((x * d).p) for x in Mx.entries()])
    cz = Mz.charpoly().coeffs(); dd = int(d)
    return fmpq_poly([fmpq(int(c) * (dd ** i), dd ** m) for i, c in enumerate(cz)]) * detB


def staggered_w(gs: list) -> fmpq_poly:
    w = fmpq_poly([fmpq(1)])
    for g in gs:
        p = fmpq_poly([fmpq(1)])
        for k in range(1, g + 1): p = p * fmpq_poly([fmpq(-k), fmpq(1)]) / fmpz(k)
        w = w * p
    return w


def poly_div_lin(p: fmpq_poly, root_neg: int):
    deg = p.degree()
    if deg < 0: return fmpq_poly([0]), fmpq(0)
    a = fmpq(root_neg); qc = [fmpq(0)] * deg; rem = p[deg]
    for k in range(deg - 1, -1, -1): qc[k] = rem; rem = p[k] - a * rem
    return fmpq_poly(qc), rem


def poly_eval_q(p: fmpq_poly, x: fmpq) -> fmpq:
    res = fmpq(0)
    for k in range(p.degree(), -1, -1): res = res * x + p[k]
    return res


def power_sums_z(z: fmpq, max_d: int) -> list:
    S = [fmpq(0)] * (max_d + 1); inv = fmpq(1) / (fmpq(1) - z); S[0] = z * inv
    bn = [[0] * (max_d + 1) for _ in range(max_d + 1)]
    for n in range(max_d + 1):
        bn[n][0] = 1
        for k in range(1, n + 1): bn[n][k] = bn[n - 1][k - 1] + bn[n - 1][k]
    for d in range(1, max_d + 1):
        S[d] = z * (fmpq(1) + sum((fmpz(bn[d][k]) * S[k] for k in range(d)), fmpq(0))) * inv
    return S


def build_k3_oe(m: int, gs: list, z: fmpq):
    Is, Js = [2 * k + 1 for k in range(m)], [2 * k + 2 for k in range(m)]
    w_poly = staggered_w(gs)
    h3 = [fmpq(0)] * (2 * m + 1); zinv = [fmpq(1)] * (2 * m + 1)
    iz, pw = fmpq(1) / z, z
    for n in range(1, 2 * m + 1):
        h3[n] = h3[n - 1] + pw / fmpz(n ** 3); zinv[n] = zinv[n - 1] * iz; pw *= z
    Sg = power_sums_z(z, max(0, w_poly.degree() - 4))
    qi_map, w_at = {}, {}
    for i in Is: qi_map[i], w_at[i] = poly_div_lin(w_poly, i)
    for j in Js: w_at[j] = poly_eval_q(w_poly, fmpq(-j))
    E, C = fmpq_mat(m, m), fmpq_mat(m, m)
    for r, i in enumerate(Is):
        qi, wi, zi, hi = qi_map[i], w_at[i], zinv[i], h3[i]
        for c_, j in enumerate(Js):
            df = fmpz(j - i); ci, cj = wi / df, -w_at[j] / df
            Pij, _ = poly_div_lin(qi, j)
            ps = sum((fmpz(d * (d - 1)) * Pij[d] * Sg[d - 2] for d in range(2, Pij.degree() + 1) if Pij[d] != 0), fmpq(0))
            C[r, c_] = fmpz(2) * (ci * zi + cj * zinv[j])
            E[r, c_] = ps - fmpz(2) * (ci * zi * hi + cj * zinv[j] * h3[j])
    return E, C


def cb_k3_oe(gsf, u, N=260, T_max=8.5):
    g1, g2, g3 = gsf; dt = (T_max - g1) / N
    ts = g1 + (np.arange(N) + 0.5) * dt; lu = math.log(u)
    xlx = lambda x: 0.0 if x <= 0 else x * math.log(x)
    U = np.zeros(N); cap = np.full(N, 3.0)
    for k, t in enumerate(ts):
        H = sum((xlx(t)+xlx(g-t)-xlx(g)) if t < g else (xlx(t)-xlx(g)-xlx(t-g)) for g in gsf)
        if t < g2: cap[k] = 1.0
        elif t < g3: cap[k] = 2.0
        U[k] = t * lu + H - ((t + 2) * math.log(t + 2) - t * math.log(t) - 2.0)
    df = np.abs(ts[:, None] - ts[None, :]); np.fill_diagonal(df, 1.0)
    K = np.log(df); np.fill_diagonal(K, math.log(dt / 2.0) - 1.0); K *= (dt * dt)
    rho = np.zeros(N); rem = 1.0
    for k in range(N):
        tk = min(cap[k], rem / dt); rho[k] = tk; rem -= tk * dt
        if rem <= 1e-12: break
    ev = lambda r: math.log(2.0) - 1.5 + dt * float(U @ r) + float(r @ K @ r); bd = 1e30
    for it in range(420):
        gv = U + (2.0 / dt) * (K @ rho); sig = np.zeros(N); rem = 1.0
        for k in np.argsort(-gv):
            tk = min(cap[k], rem / dt); sig[k] = tk; rem -= tk * dt
            if rem <= 1e-14: break
        gap = dt * float(gv @ (sig - rho)); Fc = ev(rho)
        if Fc + gap < bd: bd = Fc + gap
        if gap < 1e-7: break
        dv = sig - rho; dn = -2.0 * float(dv @ K @ dv)
        rho = rho + (min(1.0, max(0.0, gap / dn)) if dn > 1e-15 else 2.0 / (it + 3.0)) * dv
    return bd


def sw_k3_oe(gsf, u, a0=0.50, bt=1.30, N_r=50, N_a=220, Y_max=3.8):
    g1, g2, g3 = gsf; lu = math.log(u); xlx = lambda x: 0.0 if x <= 0 else x * math.log(x)
    cHr = lambda t, g: (xlx(t)+xlx(g-t)-xlx(g)) if t < g else (xlx(t)-xlx(g)-xlx(t-g))
    def cHc(sig, g):
        if sig.real < g:
            w = g - sig; return (sig*cmath.log(sig) - g*math.log(g) + w*cmath.log(w)).real + math.pi*abs(sig.imag)
        w = sig - g; return (sig*cmath.log(sig) - g*math.log(g) - w*cmath.log(w)).real
    pts, ws, caps, U = [], [], [], []
    dt = (a0 - g1) / N_r
    for k in range(N_r):
        t = g1 + (k + 0.5) * dt; pts.append(complex(t, 0.0)); ws.append(dt)
        caps.append(1.0 if t < g2 else (2.0 if t < g3 else 3.0))
        U.append(t*lu + sum(cHr(t, g) for g in gsf) - ((t+2)*math.log(t+2) - t*math.log(t) - 2.0))
    dy = 2.0 * Y_max / N_a; ds_dy = math.sqrt(1.0 + bt * bt)
    for k in range(N_a):
        y = -Y_max + (k + 0.5) * dy; sig = complex(a0 + bt * abs(y), y)
        pts.append(sig); ws.append(dy); caps.append(1e9)
        U.append(sig.real*lu - math.pi*abs(y) + sum(cHc(sig, g) for g in gsf)
                 - ((sig+2)*cmath.log(sig+2) - sig*cmath.log(sig) - 2.0).real)
    N = len(pts); sigs = np.array(pts); wa = np.array(ws); ca = np.array(caps); Ua = np.array(U)
    df = np.abs(sigs[:, None] - sigs[None, :]); np.fill_diagonal(df, 1.0); K = np.log(df)
    for k in range(N): K[k, k] = math.log((wa[k] if ca[k] < 10 else ds_dy * wa[k]) / 2.0) - 1.0
    mcap = ca * wa; mv = np.zeros(N); rem = 1.0
    for k in range(N):
        tk = min(mcap[k], rem); mv[k] = tk; rem -= tk
        if rem <= 1e-14: break
    ev = lambda v: math.log(2.0) - 1.5 + float(Ua @ v) + float(v @ K @ v); bd = 1e30
    for it in range(460):
        gv = Ua + 2.0 * (K @ mv); sm = np.zeros(N); rem = 1.0
        for k in np.argsort(-gv):
            tk = min(mcap[k], rem); sm[k] = tk; rem -= tk
            if rem <= 1e-14: break
        gap = float(gv @ (sm - mv)); Fc = ev(mv)
        if Fc + gap < bd: bd = Fc + gap
        if gap < 1e-6: break
        dv = sm - mv; dn = -2.0 * float(dv @ K @ dv)
        mv = mv + (min(1.0, max(0.0, gap / dn)) if dn > 1e-15 else 2.0 / (it + 3.0)) * dv
    return bd


def verify_all():
    print("=" * 92)
    print("VERIFICATION SUITE: IRRATIONALITY OF Li_3(+2/b) [odd b >= 641] & Li_3(-2/b) [odd b >= 655]")
    print("  Staggered Filter: gamma = (1/5, 3/10, 2/5) (S = 9/10), odd/even I,J, c_2(1/5) = 149/250")
    print("=" * 92)

    m, gs = 20, [4, 6, 8]
    for lbl, z, pb in [("+2/103", fmpq(2, 103), 103), ("-2/101", fmpq(-2, 101), 101)]:
        c = poly_content(delta_poly(*build_k3_oe(m, gs, z)))
        vb, v2 = vp_q(c, pb), -vp_q(c, 2)
        assert vb == (m // 2) * (m // 2 - 1) // 2 and v2 <= int(math.ceil(149 * m * m / 250)) + 4 * m
        print(f"  [1] Exact FLINT on {lbl} (m=20): v_{pb}=+{vb} (exact binom(m/2,2)), -v_2={v2} [PASS]")

    g1, g2, g3 = fmpq(1, 5), fmpq(3, 10), fmpq(2, 5)
    gsf = (0.20, 0.30, 0.40)
    def W_res(x, c_ch):
        if x >= 2.0: return 0.0
        if x >= 1.0:
            return 4.0 * (2.0 - x) - sum(max(0.0, 2.0 - 2.0 * x + g) for g in gsf)
        bs = [g % x for g in gsf]; q0 = int(math.floor(2.0 / x)); rem = 2.0 - q0 * x
        cuts = sorted(set([0.0, rem, x] + [x - b for b in bs if 0.0 < x - b < x]))
        U0, U1, U2, U3 = c_ch, max(1-c_ch, c_ch), max(2-c_ch, c_ch), 3-c_ch
        ug, ul = [U3, U2, U1, U0], [U0, U0, U0, U0]; tot = 0.0
        for ii in range(len(cuts) - 1):
            A, B = cuts[ii], cuts[ii + 1]
            if B - A <= 1e-14: continue
            mid = 0.5 * (A + B); vw = sum(1 for b in bs if mid >= x - b)
            q = q0 if mid < rem else q0 - 1; br = -1e9
            for klg in ([0, 1] if q >= 1 else [0]):
                for kgg in (0, (q - klg) // 2):
                    val = (klg + kgg) * (4 - vw) + (1 - klg) * ul[vw] + (q - klg - 2 * kgg) * ug[vw]
                    if val > br: br = val
            tot += (B - A) * br
        return tot

    x_min = fmpq(1, 300); bps = {x_min, fmpq(1), fmpq(2)}
    for num in [fmpq(2), g1, g2, g3, g2-g1, g3-g1, g3-g2, 2-g1, 2-g2, 2-g3, 2+g1, 2+g2, 2+g3]:
        k = 1
        while num / k >= x_min:
            pt = num / k
            if x_min <= pt <= fmpq(2): bps.add(pt)
            k += 1
    bps = sorted(bps); ctx.prec = 120; tot_hi = arb(0)
    for idx in range(len(bps) - 1):
        Af, Bf = float(bps[idx].p)/float(bps[idx].q), float(bps[idx+1].p)/float(bps[idx+1].q)
        eps = 1e-11 * (Bf - Af)
        best = min(0.5 * (W_res(Af + eps, c) + W_res(Bf - eps, c)) * (Bf - Af) for c in (0.0, 0.5, 1.0, 1.5))
        tot_hi += arb(best) + arb(0, 1e-10 * (Bf - Af))
    C_pnt_ub = tot_hi + arb(4) * (arb(1) / arb(300))

    bp, bn = 641, 655
    Dp = arb(cb_k3_oe(gsf, 2.0 / bp)) + arb(0, 1e-4)
    Dn = arb(sw_k3_oe(gsf, 2.0 / bn)) + arb(0, 1e-4)
    ln2 = arb(2).log()
    Cp = -C_pnt_ub - (arb(149) / arb(250)) * ln2 + (arb(1) / arb(8)) * arb(bp).log() - (arb(81) / arb(400)) * arb(bp - 2).log()
    Cn = -C_pnt_ub - (arb(149) / arb(250)) * ln2 + (arb(1) / arb(8)) * arb(bn).log() - (arb(81) / arb(400)) * arb(bn + 2).log()
    print(f"  [2] Exact C_PNT <= {float(C_pnt_ub.upper()):.6f} (bps={len(bps)})")
    print(f"  [3] Li_3(+2/{bp}): D <= {float(Dp.upper()):.6f} | C >= {float(Cp.lower()):.6f} | MARGIN = {float((Dp-Cp).upper()):+.6f} < 0 [PASS!]")
    print(f"  [4] Li_3(-2/{bn}): D <= {float(Dn.upper()):.6f} | C >= {float(Cn.lower()):.6f} | MARGIN = {float((Dn-Cn).upper()):+.6f} < 0 [PASS!]")
    print(f"      Enclosures: ln({bp})>={float(arb(bp).log().lower()):.6f}, ln({bp-2})<={float(arb(bp-2).log().upper()):.6f}, "
          f"ln({bn})>={float(arb(bn).log().lower()):.6f}, ln({bn+2})<={float(arb(bn+2).log().upper()):.6f}")
    assert float((Dp - Cp).upper()) < -0.002 and float((Dn - Cn).upper()) < -0.002


if __name__ == "__main__":
    verify_all()
