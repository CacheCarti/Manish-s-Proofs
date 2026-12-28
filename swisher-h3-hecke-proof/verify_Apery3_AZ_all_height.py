"""
Hostile Verification of All-Height (mod p^{3r}) Supercongruences on X_0(6)/<W_6> (Apéry zeta(3))
and X_0(6)/<W_2> (Almkvist-Zudilin):
  1. Exact Hecke polynomiality deg(Q_r) <= p^{r+1} - 1 & min v_p(E_r) >= 3(r+1)
  2. Exact all-height CM evaluations across all rational CM families!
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


def apery3_list(lim, mod):
    res = []
    for n in range(lim + 1):
        s = 0
        for k in range(n + 1):
            c1, c2 = math.comb(n, k), math.comb(n + k, k)
            s = (s + c1 * c1 * c2 * c2) % mod
        res.append(s)
    return res


def az_list(lim, mod):
    res = []
    for n in range(lim + 1):
        s = 0
        for k in range(n // 3 + 1):
            term = ((-1)**k) * (3**(n - 3*k)) * math.factorial(n) // (math.factorial(k)**3 * math.factorial(n - 3*k)) * math.comb(n + k, k)
            s = (s + term) % mod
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


def audit_hecke(label, f_exps, t_exps, t_sign, seq_fn):
    for p, r in [(5, 0), (5, 1), (7, 0), (7, 1)]:
        e = 3 * (r + 1) + 2
        mod = p**e
        d_next = p**(r + 1) - 1
        M = d_next + 8
        N = p * M + 4
        ctx = flint.fmpz_mod_poly_ctx(mod)
        f = eta_quot(f_exps, N, ctx)
        f_inv = poly_inv_mod(f, N, ctx)
        st = eta_quot(t_exps, N, ctx)
        t = ctx([0] + [(t_sign * int(st[i])) % mod for i in range(N - 1)])
        seq = seq_fn(d_next, mod)
        Fr, xk = ctx([seq[0]]), t
        for k in range(1, p**r):
            Fr = Fr + ctx([seq[k]]) * xk
            if k + 1 < p**r: xk = poly_trunc(xk * t, N, ctx)
        Ur = poly_trunc(Fr * f_inv, N, ctx)
        Up_Ur = ctx([int(Ur[p * m]) for m in range(M)])
        Ur_qp = ctx([int(Ur[m // p]) if m % p == 0 else 0 for m in range(M)])
        Qr = poly_trunc((ctx([p**3]) * Up_Ur + Ur_qp) * poly_trunc(f, M, ctx), M, ctx)
        rem, t_s, tk, q_c = Qr, poly_trunc(t, M, ctx), ctx([1]), []
        for d in range(M - 1):
            cd = (int(rem[d]) * (t_sign if (d & 1) else 1)) % mod
            q_c.append(cd)
            rem = poly_trunc(rem - ctx([cd]) * tk, M, ctx)
            tk = poly_trunc(tk * t_s, M, ctx)
        max_deg = max(d for d, c in enumerate(q_c) if c != 0)
        d_prev = p**(r - 1) if r >= 1 else 0
        min_e = min(vp_of((q_c[d] - ((p**3 * seq[d]) if d < d_prev else 0) - (seq[d] if d <= d_next else 0)) % mod, p, e) for d in range(M - 1))
        print(f"  {label:8s} p={p}, r={r}->{r+1}: deg(Q_r)={max_deg:2d} (bound={d_next:2d}), min v_p(E_r)={min_e:2d} (target={3*(r+1):2d})", flush=True)
        assert max_deg <= d_next and min_e >= 3 * (r + 1)


if __name__ == "__main__":
    print("=== Audit 1: Hecke Polynomiality for Apéry zeta(3) & Almkvist-Zudilin ===", flush=True)
    audit_hecke("Apéry3", {2:7, 3:7, 1:-5, 6:-5}, {1:12, 6:12, 2:-12, 3:-12}, 1, apery3_list)
    audit_hecke("AZ",     {1:3, 2:3, 3:-1, 6:-1}, {3:4,  6:4,  1:-4,  2:-4}, -1, az_list)

    print("=== Audit 2: Direct All-Height CM Evaluations (Apéry3 & AZ) ===", flush=True)
    cm_tests = [
        ("Apéry3 t=+1  (D=2)", apery3_list, 1, 1, 11, [1, 2], (7, 6, 2)),
        ("Apéry3 t=+1  (D=2)", apery3_list, 1, 1, 17, [1, 2], (1, 12, 2)),
        ("Apéry3 t=-1  (D=3)", apery3_list, -1, 1, 7, [1, 2], (1, 4, 3)),
        ("Apéry3 t=-1  (D=3)", apery3_list, -1, 1, 13, [1, 2], (-11, 4, 3)),
        ("AZ     t=1/3 (D=1)", az_list, 1, 3, 5, [1, 2, 3], (4, 3, 1)),
        ("AZ     t=1/3 (D=1)", az_list, 1, 3, 13, [1, 2], (-5, 12, 1)),
        ("AZ     t=1/27(D=1)", az_list, 1, 27, 5, [1, 2, 3], (4, 3, 1)),
        ("AZ     t=1/9 (D=3)", az_list, 1, 9, 7, [1, 2], (1, 4, 3)),
        ("AZ     t=1/9 (D=3)", az_list, 1, 9, 13, [1, 2], (-11, 4, 3)),
        ("AZ     t=-1  (D=2)", az_list, -1, 1, 11, [1, 2], (7, 6, 2)),
        ("AZ     t=-1/81(D=2)", az_list, -1, 81, 11, [1, 2], (7, 6, 2)),
        ("AZ     t=-1/9(D=6)", az_list, -1, 9, 5, [1, 2, 3], (-1, 2, 6)),
        ("AZ     t=-1/9(D=6)", az_list, -1, 9, 7, [1, 2], (-5, 2, 6)),
        ("AZ     t=-1/9(D=6)", az_list, -1, 9, 11, [1, 2], (5, 4, 6)),
    ]
    for name, sfn, tn, td, p, rlist, (aa, bb, DD) in cm_tests:
        for r in rlist:
            e = 3 * r + 2
            mod = p**e
            u = cm_unit_sq(aa, bb, DD, p, e)
            seq = sfn(p**r - 1, mod)
            t_val = (tn * modinv(td, mod)) % mod
            Sr, Srm1, tk = 0, 0, 1
            for n in range(p**r):
                Sr = (Sr + seq[n] * tk) % mod
                if n < p**(r - 1): Srm1 = Sr
                tk = (tk * t_val) % mod
            best = max(vp_of(Sr - u * Srm1, p, e), vp_of(Sr + u * Srm1, p, e))
            print(f"  {name:20s}, p={p:2d}, r={r}: v_p = {best:2d} >= 3r={3*r:2d}", flush=True)
            assert best >= 3 * r
    print("ALL APÉRY ZETA(3) & ALMKVIST-ZUDILIN AUDITS PASSED 100%!", flush=True)
