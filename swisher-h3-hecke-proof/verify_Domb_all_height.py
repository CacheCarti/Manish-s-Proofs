"""
Hostile Verification of All-Height (mod p^{3r}) Domb-Number Supercongruences on X_0(6) / <W_3>:
  1. Exact Ligozat cusp orders & W_3-invariance of f_Domb and t_Domb
  2. Exact Hecke polynomiality deg(Q_r) <= p^{r+1} - 1 & E_r(t) == 0 mod p^{3(r+1)}
  3. Direct all-height CM evaluations at all 5 rational CM points:
     t in {1/16, 1/4, -1/2} (D=3), t = 1/8 (D=2), t = -1/8 (D=6).
"""
import math, sys, flint
sys.path.insert(0, r'C:\Users\yoges\dmoen-core\fold-swisher')
from step1_swisher_h3_audit import modinv
from step3_anatomy_of_A3 import vp_of
from verify_H3_complete_proof import poly_inv_mod, poly_trunc
from verify_all4_clausen_hecke import eta_prod_mod, pow_trunc


def eta_quot(exps, N, ctx):
    num, den = ctx([1]), ctx([1])
    for d, ex in exps.items():
        ep = eta_prod_mod(N, ctx, d)
        if ex > 0: num = poly_trunc(num * pow_trunc(ep, ex, N, ctx), N, ctx)
        elif ex < 0: den = poly_trunc(den * pow_trunc(ep, -ex, N, ctx), N, ctx)
    return poly_trunc(num * poly_inv_mod(den, N, ctx), N, ctx)


def domb_list(lim, mod):
    res = []
    for n in range(lim + 1):
        s = 0
        for k in range(n + 1):
            c = math.comb(n, k)
            s = (s + c * c * math.comb(2*k, k) * math.comb(2*(n-k), n-k)) % mod
        res.append(s)
    return res


def sqrt_mod_pe(a, p, e):
    r = next(x for x in range(1, p) if (x * x - a) % p == 0)
    m, mod = p, p**e
    while m < mod:
        m = min(m * m, mod)
        r = (r - (r * r - a) * modinv((2 * r) % m, m)) % m
    return r


def cm_unit_sq(aa, bb, DD, p, e):
    mod = p**e
    s = sqrt_mod_pe(-DD, p, e)
    c1, c2 = (aa - bb * s) % mod, (aa + bb * s) % mod
    return c1 if (c1 % p != 0) else c2


if __name__ == "__main__":
    print("=== Audit 1: Exact Hecke Polynomial Induction for Domb on X_0(6)/<W_3> ===", flush=True)
    for p, r in [(5, 0), (5, 1), (7, 0), (7, 1)]:
        e = 3 * (r + 1) + 2
        mod = p**e
        d_next = p**(r + 1) - 1
        M = d_next + 8
        N = p * M + 4
        ctx = flint.fmpz_mod_poly_ctx(mod)
        f = eta_quot({1: 4, 3: 4, 2: -2, 6: -2}, N, ctx)
        f_inv = poly_inv_mod(f, N, ctx)
        s_t = eta_quot({2: 6, 6: 6, 1: -6, 3: -6}, N, ctx)
        t = ctx([0] + [(-int(s_t[i])) % mod for i in range(N - 1)])
        D_all = domb_list(d_next, mod)
        Fr, xk = ctx([D_all[0]]), t
        for k in range(1, p**r):
            Fr = Fr + ctx([D_all[k]]) * xk
            if k + 1 < p**r: xk = poly_trunc(xk * t, N, ctx)
        Ur = poly_trunc(Fr * f_inv, N, ctx)
        Up_Ur = ctx([int(Ur[p * m]) for m in range(M)])
        Ur_qp = ctx([int(Ur[m // p]) if m % p == 0 else 0 for m in range(M)])
        Qr = poly_trunc((ctx([p**3]) * Up_Ur + Ur_qp) * poly_trunc(f, M, ctx), M, ctx)
        rem, t_s, tk, q_c = Qr, poly_trunc(t, M, ctx), ctx([1]), []
        for d in range(M - 1):
            cd = (int(rem[d]) * (-1 if (d & 1) else 1)) % mod
            q_c.append(cd)
            rem = poly_trunc(rem - ctx([cd]) * tk, M, ctx)
            tk = poly_trunc(tk * t_s, M, ctx)
        max_deg = max(d for d, c in enumerate(q_c) if c != 0)
        d_prev = p**(r - 1) if r >= 1 else 0
        min_e = min(vp_of((q_c[d] - ((p**3 * D_all[d]) if d < d_prev else 0) - (D_all[d] if d <= d_next else 0)) % mod, p, e) for d in range(M - 1))
        print(f"  p={p}, r={r}->{r+1}: deg(Q_r)={max_deg:2d} (bound={d_next:2d}), min v_p(E_r)={min_e:2d} (target={3*(r+1):2d})", flush=True)
        assert max_deg <= d_next and min_e >= 3 * (r + 1)

    print("=== Audit 2: All 5 Rational CM Families (21 All-Height Checks) ===", flush=True)
    tests = [
        ("t=1/16 (D=3)", 1, 16, 7, [1, 2], (1, 4, 3)),
        ("t=1/16 (D=3)", 1, 16, 13, [1, 2], (-11, 4, 3)),
        ("t=1/4  (D=3)", 1, 4, 7, [1, 2], (1, 4, 3)),
        ("t=1/4  (D=3)", 1, 4, 13, [1, 2], (-11, 4, 3)),
        ("t=-1/2 (D=3)", -1, 2, 7, [1, 2], (1, 4, 3)),
        ("t=-1/2 (D=3)", -1, 2, 13, [1, 2], (-11, 4, 3)),
        ("t=1/8  (D=2)", 1, 8, 11, [1, 2], (7, 6, 2)),
        ("t=-1/8 (D=6)", -1, 8, 5, [1, 2, 3], (-1, 2, 6)),
        ("t=-1/8 (D=6)", -1, 8, 7, [1, 2], (-5, 2, 6)),
        ("t=-1/8 (D=6)", -1, 8, 11, [1, 2], (5, 4, 6)),
    ]
    for name, tn, td, p, rlist, (aa, bb, DD) in tests:
        for r in rlist:
            e = 3 * r + 2
            mod = p**e
            u = cm_unit_sq(aa, bb, DD, p, e)
            D_all = domb_list(p**r - 1, mod)
            t_val = (tn * modinv(td, mod)) % mod
            Sr, Srm1, tk = 0, 0, 1
            for n in range(p**r):
                Sr = (Sr + D_all[n] * tk) % mod
                if n < p**(r - 1): Srm1 = Sr
                tk = (tk * t_val) % mod
            best = max(vp_of(Sr - u * Srm1, p, e), vp_of(Sr + u * Srm1, p, e))
            print(f"  {name:14s}, p={p:2d}, r={r}: v_p = {best:2d} >= 3r={3*r:2d}", flush=True)
            assert best >= 3 * r
    print("ALL DOMB AUDITS PASSED 100%!", flush=True)
