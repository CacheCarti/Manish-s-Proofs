import math, time
from fractions import Fraction
import mpmath as mp
import sympy as sp
from sympy import bernoulli as sp_bern

from phase5_zerbini_svmzv_cusp import sunset_stepC_sectors
from phase5_zerbini_exact import mzv2_eval, tornheim
from mgf_graph_engine_v3 import MGFEngineV3, SYM_PIY, SYM_G2S, SYM_G2Sb, SYM_G, SYM_Gb

mp.mp.dps = 42
U_MAX = 14
N0 = 160

print("=== PHASE 5F: GENERALIZED HURWITZ-SINGULARITY ZERBINI svMZV CAMPAIGN ===")
t_start = time.time()

# 1. Exact Singularity-Transfer & Hurwitz-Tail Engine for arbitrary Li_{e_j}(x)
B_ev = {2 * k: mp.mpf(sp_bern(2 * k).p) / sp_bern(2 * k).q for k in range(1, U_MAX // 2 + 3)}

def H_asymp_poly(r):
    p = {}
    if r == 1:
        p[(1, 0)] = mp.mpf(1)
        p[(0, 0)] = mp.euler
        p[(0, 1)] = mp.mpf("-0.5")
        for k in range(1, U_MAX // 2 + 1):
            if 2 * k <= U_MAX:
                p[(0, 2 * k)] = -B_ev[2 * k] / (2 * k)
    else:
        p[(0, 0)] = mp.zeta(r)
        if r - 1 <= U_MAX:
            p[(0, r - 1)] = p.get((0, r - 1), mp.mpf(0)) - mp.mpf(1) / (r - 1)
        if r <= U_MAX:
            p[(0, r)] = p.get((0, r), mp.mpf(0)) - mp.mpf("0.5")
        for k in range(1, U_MAX // 2 + 1):
            pw = 2 * k + r - 1
            if pw <= U_MAX:
                c = -mp.mpf(math.comb(2 * k + r - 2, 2 * k - 1)) * B_ev[2 * k] / (2 * k)
                p[(0, pw)] = p.get((0, pw), mp.mpf(0)) + c
    return p

def poly_lu_mul(P, Q, u_cap=U_MAX):
    out = {}
    for (l1, u1), v1 in P.items():
        for (l2, u2), v2 in Q.items():
            if u1 + u2 <= u_cap:
                k = (l1 + l2, u1 + u2)
                out[k] = out.get(k, mp.mpf(0)) + v1 * v2
    return {k: v for k, v in out.items() if abs(v) > mp.mpf("1e-58")}

def poly_lu_add(P, Q, scale=mp.mpf(1)):
    out = dict(P)
    for k, v in Q.items():
        out[k] = out.get(k, mp.mpf(0)) + scale * v
    return {k: v for k, v in out.items() if abs(v) > mp.mpf("1e-58")}

MAX_D = 6
H_as = {r: H_asymp_poly(r) for r in range(1, MAX_D + 1)}
F_as = {1: {(0, 1): mp.mpf(1)}}
for k in range(2, MAX_D + 1):
    m = k - 1
    c = [{(0, 0): mp.mpf(1)}] + [{} for _ in range(m)]
    for j in range(1, m + 1):
        acc = {}
        for r in range(1, j + 1):
            sgn = mp.mpf((-1) ** (r - 1))
            prod = poly_lu_mul(H_as[r], c[j - r])
            for key, val in prod.items():
                acc[key] = acc.get(key, mp.mpf(0)) + sgn * val
        c[j] = {key: val / j for key, val in acc.items()}
    fac = k * mp.factorial(m)
    F_as[k] = {(l, u + 1): val * fac for (l, u), val in c[m].items() if u + 1 <= U_MAX}

ln_m1 = {(1, 0): mp.mpf(1)}
for k in range(1, U_MAX + 1):
    ln_m1[(0, k)] = -mp.mpf(1) / k
ln_m1_pow = [{(0, 0): mp.mpf(1)}]
for l in range(1, MAX_D + 1):
    ln_m1_pow.append(poly_lu_mul(ln_m1_pow[-1], ln_m1))

u_m1_shift = {0: {(0, 0): mp.mpf(1)}}
for u in range(1, U_MAX + 1):
    u_m1_shift[u] = {(0, u + k): mp.mpf(math.comb(u + k - 1, k)) for k in range(0, U_MAX - u + 1)}

def backward_diff(P):
    out = dict(P)
    for (l, u), v in P.items():
        lp = ln_m1_pow[l]
        us = u_m1_shift[u]
        for (l1, u1), v1 in lp.items():
            for (l2, u2), v2 in us.items():
                if u1 + u2 <= U_MAX:
                    k = (l1 + l2, u1 + u2)
                    out[k] = out.get(k, mp.mpf(0)) - v * v1 * v2
    return {k: val for k, val in out.items() if abs(val) > mp.mpf("1e-50")}

Delta_F = {(d, 0): F_as[d] for d in range(1, MAX_D + 1)}
def get_Delta_F(d, alpha):
    if (d, alpha) not in Delta_F:
        Delta_F[(d, alpha)] = backward_diff(get_Delta_F(d, alpha - 1))
    return Delta_F[(d, alpha)]


# Singularity expansion Li_e(1-z) = A_e(z) + B_e(z) * (-ln z)
def ser_mul(a, b):
    c = [mp.mpf(0)] * (U_MAX + 1)
    for i in range(U_MAX + 1):
        if a[i] == 0:
            continue
        for j in range(U_MAX + 1 - i):
            c[i + j] += a[i] * b[j]
    return c

t_ser = [mp.mpf(0)] + [mp.mpf(1) / k for k in range(1, U_MAX + 1)]
u_ser = [mp.mpf(0)] + [mp.mpf(1) / (k + 1) for k in range(1, U_MAX + 1)]
ln_tz = [mp.mpf(0)] * (U_MAX + 1)
up = [mp.mpf(1)] + [mp.mpf(0)] * U_MAX
for k in range(1, U_MAX + 1):
    up = ser_mul(up, u_ser)
    sgn = mp.mpf((-1) ** (k - 1)) / k
    for i in range(U_MAX + 1):
        ln_tz[i] += sgn * up[i]

def zeta_int(n):
    if n >= 2:
        return mp.zeta(n)
    if n == 0:
        return mp.mpf("-0.5")
    m = -n
    b = sp_bern(m + 1)
    return -mp.mpf(b.p) / b.q / (m + 1)

_li_sing_cache = {}
def li_sing_poly(e):
    if e in _li_sing_cache:
        return _li_sing_cache[e]
    if e == 1:
        res = ([mp.mpf(0)] * (U_MAX + 1), [mp.mpf(1)] + [mp.mpf(0)] * U_MAX)
        _li_sing_cache[e] = res
        return res
    A = [mp.mpf(0)] * (U_MAX + 1)
    B = [mp.mpf(0)] * (U_MAX + 1)
    tp = [mp.mpf(1)] + [mp.mpf(0)] * U_MAX
    fac = mp.mpf(1)
    for r in range(0, U_MAX + 1):
        if r > 0:
            tp = ser_mul(tp, t_ser)
            fac *= r
        sgn_t = mp.mpf((-1) ** r) / fac
        if r == e - 1:
            H_em1 = sum(mp.mpf(1) / j for j in range(1, e))
            for i in range(U_MAX + 1):
                B[i] += sgn_t * tp[i]
                A[i] += sgn_t * tp[i] * H_em1
            sub = ser_mul(tp, ln_tz)
            for i in range(U_MAX + 1):
                A[i] -= sgn_t * sub[i]
        else:
            zv = zeta_int(e - r)
            for i in range(U_MAX + 1):
                A[i] += sgn_t * zv * tp[i]
    _li_sing_cache[e] = (A, B)
    return (A, B)

_prod_asymp_cache = {}
_prod_head_cache = {}
_Li_head_1d = {}

def get_Li_head_1d(e):
    if e not in _Li_head_1d:
        _Li_head_1d[e] = [mp.mpf(0)] + [mp.mpf(1) / (mp.mpf(m) ** e) for m in range(1, N0)]
    return _Li_head_1d[e]

def get_prod_Li_head(exps_tup):
    exps_tup = tuple(sorted(exps_tup))
    if exps_tup in _prod_head_cache:
        return _prod_head_cache[exps_tup]
    if len(exps_tup) == 1:
        res = get_Li_head_1d(exps_tup[0])
    else:
        prev = get_prod_Li_head(exps_tup[:-1])
        cur1 = get_Li_head_1d(exps_tup[-1])
        res = [mp.mpf(0)] * N0
        for i in range(1, N0):
            pi = prev[i]
            if pi == 0:
                continue
            for j in range(1, N0 - i):
                res[i + j] += pi * cur1[j]
    _prod_head_cache[exps_tup] = res
    return res

def get_prod_Li_asymp(exps_tup):
    exps_tup = tuple(sorted(exps_tup))
    if exps_tup in _prod_asymp_cache:
        return _prod_asymp_cache[exps_tup]
    L_poly = [[mp.mpf(1)] + [mp.mpf(0)] * U_MAX]
    for e in exps_tup:
        Ae, Be = li_sing_poly(e)
        nxt = [[mp.mpf(0)] * (U_MAX + 1) for _ in range(len(L_poly) + 1)]
        for d, Cd in enumerate(L_poly):
            pA = ser_mul(Cd, Ae)
            pB = ser_mul(Cd, Be)
            for i in range(U_MAX + 1):
                nxt[d][i] += pA[i]
                nxt[d + 1][i] += pB[i]
        L_poly = nxt
    as_poly = {}
    for d in range(1, len(L_poly)):
        Cd = L_poly[d]
        for alpha in range(0, U_MAX):
            cf = Cd[alpha]
            if abs(cf) > mp.mpf("1e-50"):
                as_poly = poly_lu_add(as_poly, get_Delta_F(d, alpha), scale=cf)
    _prod_asymp_cache[exps_tup] = as_poly
    return as_poly

Z_tail = {}
for b in range(2, U_MAX + 6):
    for a in range(0, 12):
        Z_tail[(a, b)] = mp.zeta(b, N0) if a == 0 else ((-1) ** a) * mp.zeta(b, N0, a)

def sum_s_exps_exact(exps, p_den):
    s = len(exps)
    pair_weights = {}
    for mask in range(1, (1 << s) - 1):
        ep = tuple(sorted(exps[j] for j in range(s) if (mask >> j) & 1))
        en = tuple(sorted(exps[j] for j in range(s) if not ((mask >> j) & 1)))
        pair_weights[(ep, en)] = pair_weights.get((ep, en), 0) + 1
    head = mp.mpf(0)
    tail_poly = {}
    for (ep, en), mult in pair_weights.items():
        hp = get_prod_Li_head(ep)
        hn = get_prod_Li_head(en)
        for m in range(1, N0):
            if hp[m] != 0 and hn[m] != 0:
                head += mult * hp[m] * hn[m] / ((2 * mp.mpf(m)) ** p_den)
        ap = get_prod_Li_asymp(ep)
        an = get_prod_Li_asymp(en)
        prod = poly_lu_mul(ap, an, u_cap=U_MAX)
        for (l, u), val in prod.items():
            b = u + p_den
            if b <= U_MAX + 4:
                tail_poly[(l, b)] = tail_poly.get((l, b), mp.mpf(0)) + mult * val
    tail = sum(val * Z_tail[(l, b)] for (l, b), val in tail_poly.items()) / (mp.mpf(2) ** p_den)
    return head + tail

if __name__ == "__main__":
    print(f"Engine precomputation complete in {time.time() - t_start:.2f}s.")
    print("\n1. Control Gates:")
    for tup_c in [(2, 1), (2, 2, 1), (3, 2, 1)]:
        h_arr = get_prod_Li_head(tup_c)
        a_poly = get_prod_Li_asymp(tup_c)
        M_test = N0 - 1
        L_M = mp.log(M_test)
        a_val = sum(v * (L_M ** l) * (mp.mpf(M_test) ** (-u)) for (l, u), v in a_poly.items())
        print(f"   |[x^{M_test}] Li_{tup_c} - asymp| = {mp.nstr(abs(h_arr[M_test] - a_val), 5)}")

    print("   |sum_s_exps((2,1,1), p=2) - exact Tornheim| =", mp.nstr(
        abs(sum_s_exps_exact((2, 1, 1), 2) - 2 * (mp.mpf(2)**(-2)) * (
            2 * sum(v * (mp.zeta(k[1]) if k[0] == 'z' else mzv2_eval(k[1], k[2])) for k, v in tornheim(2, 1, 3).items())
            + sum(v * (mp.zeta(k[1]) if k[0] == 'z' else mzv2_eval(k[1], k[2])) for k, v in tornheim(1, 1, 4).items())
        )), 5))


# 2. svMZV Basis & PSLQ Identifier (Weights 0..15)
z3, z5, z7, z9, z11, z13 = mp.zeta(3), mp.zeta(5), mp.zeta(7), mp.zeta(9), mp.zeta(11), mp.zeta(13)

def svmzv_basis(wt):
    if wt == 0: return [("1", mp.mpf(1))]
    if wt in (1, 2, 4): return []
    if wt == 3: return [("z3", z3)]
    if wt == 5: return [("z5", z5)]
    if wt == 6: return [("z3^2", z3 ** 2)]
    if wt == 7: return [("z7", z7)]
    if wt == 8: return [("z3*z5", z3 * z5)]
    if wt == 9: return [("z9", z9), ("z3^3", z3 ** 3)]
    if wt == 10: return [("z5^2", z5 ** 2), ("z3*z7", z3 * z7)]
    if wt == 11: return [("z11", z11), ("z3^2*z5", (z3 ** 2) * z5)]
    if wt == 12: return [("z3^4", z3 ** 4), ("z5*z7", z5 * z7), ("z3*z9", z3 * z9)]
    if wt == 13: return [("z13", z13), ("z3^2*z7", (z3 ** 2) * z7), ("z3*z5^2", z3 * (z5 ** 2))]
    if wt == 14: return [("z7^2", z7 ** 2), ("z5*z9", z5 * z9), ("z3*z11", z3 * z11), ("z3^3*z5", (z3 ** 3) * z5)]
    return []

def eval_sunset_stepC(a_tuple):
    lt = sunset_stepC_sectors(a_tuple)
    out = {}
    for pw in sorted(lt.keys(), reverse=True):
        val = mp.mpf(0)
        for s, exps, p_den, cf in lt[pw]:
            c_mp = mp.mpf(cf.numerator) / cf.denominator
            if s == 0:
                val += c_mp
            elif s == 2:
                val += c_mp * (mp.mpf(2) ** (1 - p_den)) * mp.zeta(sum(exps) + p_den)
            else:
                val += c_mp * sum_s_exps_exact(exps, p_den)
        out[pw] = (val, lt[pw])
    return out

def report_sunset(name, a_tuple):
    A = sum(a_tuple)
    res = eval_sunset_stepC(a_tuple)
    print(f"\n=== {name}: C_{a_tuple} (A={A}) ===")
    all_pure = True
    for pw, (val, raw) in res.items():
        wt = A - pw
        if abs(val) < mp.mpf("1e-32"):
            print(f"  (pi*y)^{pw:2d} [wt={wt:2d}]: 0  [EXACT CANCELLATION]")
            continue
        if pw == A and len(raw) == 1 and raw[0][0] == 0:
            print(f"  (pi*y)^{pw:2d} [wt= 0]: {raw[0][3]}  [EXACT RATIONAL]")
            continue
        bas = svmzv_basis(wt)
        if bas:
            rel = mp.pslq([val] + [b[1] for b in bas], tol=1e-24, maxcoeff=10**9)
            if rel is not None and rel[0] != 0:
                s_str = " + ".join(
                    f"({Fraction(-rel[i + 1], rel[0])})*{bas[i][0]}"
                    for i in range(len(bas)) if rel[i + 1] != 0
                )
                print(f"  (pi*y)^{pw:2d} [wt={wt:2d}]: {s_str}  [svMZV PURE!]")
                continue
        all_pure = False
        print(f"  (pi*y)^{pw:2d} [wt={wt:2d}]: {mp.nstr(val, 30)}  [HIGHER-DEPTH / UNRESOLVED]")
    return all_pure

if __name__ == "__main__":
    print("\n2. Multi-Loop Non-Unit & 6-Loop Sunset Zerbini svMZV Campaign:")
    for nm, tup in [
        ("3-loop non-unit", (2, 1, 1, 1)),
        ("3-loop non-unit", (2, 2, 1, 1)),
        ("3-loop non-unit", (3, 1, 1, 1)),
        ("4-loop non-unit", (2, 1, 1, 1, 1)),
        ("6-loop unit",     (1, 1, 1, 1, 1, 1, 1)),
    ]:
        report_sunset(nm, tup)


# ---------------------------------------------------------------------------
# 3. Non-Sunset Multi-Loop MGFs via MGFEngineV3 -> Step C Cusp Extraction
# ---------------------------------------------------------------------------
print("\n3. Non-Sunset Multi-Loop MGFs (MGFEngineV3 -> Step C Cusp Extraction):")

def sym_factor_to_yp_poly(expr):
    poly_expr = sp.expand(expr)
    def add_yp(d, py, pp, zi, cf):
        if cf == 0:
            return
        k = (py, pp, zi)
        nv = d.get(k, Fraction(0)) + cf
        if nv:
            d[k] = nv
        else:
            d.pop(k, None)

    def mul_yp(A, B):
        out = {}
        for (y1, p1, z1), v1 in A.items():
            for (y2, p2, z2), v2 in B.items():
                if z1 != 0 and z2 != 0:
                    raise ValueError("Unexpected zeta product inside coefficient")
                add_yp(out, y1 + y2, p1 + p2, z1 or z2, v1 * v2)
        return out

    def sym_atom(sym):
        if sym == SYM_PIY:
            return {(-1, 1, 0): Fraction(1)}
        if sym == SYM_G2S or sym == SYM_G2Sb:
            return {(0, 2, 0): Fraction(1, 3), (-1, 1, 0): Fraction(-1)}
        for k in range(2, 8):
            if sym == SYM_G[2 * k] or sym == SYM_Gb[2 * k]:
                b2k = sp_bern(2 * k)
                cf = Fraction((-1) ** (k - 1) * (2 ** (2 * k)) * b2k.p, b2k.q * math.factorial(2 * k))
                return {(0, 2 * k, 0): cf}
        raise ValueError(f"Unknown symbol: {sym}")

    tot = {}
    for term in sp.Add.make_args(poly_expr):
        cur = {(0, 0, 0): Fraction(1)}
        for fac in sp.Mul.make_args(term):
            if fac.is_Rational:
                cur = {k: v * Fraction(fac.p, fac.q) for k, v in cur.items()}
            elif fac.is_Symbol:
                cur = mul_yp(cur, sym_atom(fac))
            elif fac.is_Pow:
                base, exp = fac.as_base_exp()
                b_yp = sym_atom(base)
                for _ in range(int(exp)):
                    cur = mul_yp(cur, b_yp)
            else:
                raise ValueError(f"Unhandled factor: {fac}")
        for k, v in cur.items():
            add_yp(tot, k[0], k[1], k[2], v)
    return tot

def Eab_yp_poly(a, b):
    w2 = a + b
    if w2 % 2 == 1:
        return {}
    w = w2 // 2
    b2k = sp_bern(w2)
    cf0 = Fraction((-1) ** (w - 1) * (2 ** w2) * b2k.p, b2k.q * math.factorial(w2))
    res = {(0, w2, 0): cf0}
    if a >= 1 and b >= 1:
        sgn = (-1) ** (w + b)
        cf1 = Fraction(4 * sgn * math.comb(w2 - 2, b - 1), 2 ** (w2 - 1))
        res[(1 - w2, 1, w2 - 1)] = cf1
    return res

def evaluate_non_sunset_stepC(name, edges, w_tot):
    ol, irr = MGFEngineV3.reduce_all([(sp.Integer(1), edges)])
    print(f"\n=== {name} (weight=({w_tot},{w_tot}), 1-loop={len(ol)}, irred={len(irr)}) ===")
    if irr:
        print("  [Has irreducible 2-loop terms - skipped]")
        return
    tot = {}
    for (a, b), expr in ol.items():
        c_yp = sym_factor_to_yp_poly(expr)
        e_yp = Eab_yp_poly(a, b)
        for (y1, p1, z1), v1 in c_yp.items():
            for (y2, p2, z2), v2 in e_yp.items():
                if z1 != 0 and z2 != 0:
                    raise ValueError("zeta product")
                k = (y1 + y2 + w_tot, p1 + p2 - w_tot, z1 or z2)
                nv = tot.get(k, Fraction(0)) + v1 * v2
                if nv:
                    tot[k] = nv
                else:
                    tot.pop(k, None)
    by_pw = {}
    for (py, pp, zi), cf in tot.items():
        if py != pp:
            raise AssertionError(f"Stray pi factor! y^{py} pi^{pp} zeta({zi}) * {cf}")
        by_pw.setdefault(py, []).append((zi, cf))
    for pw in sorted(by_pw.keys(), reverse=True):
        wt = w_tot - pw
        terms = sorted(by_pw[pw])
        s = " + ".join(f"({cf})*" + ("1" if zi == 0 else f"z{zi}") for zi, cf in terms)
        print(f"  (pi*y)^{pw:2d} [wt={wt:2d}]: {s}  [EXACT svMZV!]")

if __name__ == "__main__":
    edges_m4 = [((1,0,0),2,0), ((1,0,-1),1,0), ((0,1,0),0,2), ((0,1,-1),0,1), ((0,0,1),3,3)]
    evaluate_non_sunset_stepC("4-loop REAL Double-Bubble M_{4,real}(2,1;2,1|3,3)", edges_m4, 6)

    edges_f3 = [
        ((1,0,0,0),2,0), ((1,0,0,-1),1,0),
        ((0,1,0,0),0,2), ((0,1,0,-1),0,1),
        ((0,0,1,0),2,0), ((0,0,1,-1),0,2),
        ((0,0,0,1),1,1),
    ]
    evaluate_non_sunset_stepC("4-loop Balanced 3-Petal Flower F_3^{bal}", edges_f3, 6)

    edges_f4 = [
        ((1,0,0,0,0),2,0), ((1,0,0,0,-1),1,0),
        ((0,1,0,0,0),0,2), ((0,1,0,0,-1),0,1),
        ((0,0,1,0,0),2,0), ((0,0,1,0,-1),2,0),
        ((0,0,0,1,0),0,2), ((0,0,0,1,-1),0,2),
        ((0,0,0,0,1),1,1),
    ]
    evaluate_non_sunset_stepC("5-loop REAL 4-Petal Flower F_4^{sym}", edges_f4, 8)

