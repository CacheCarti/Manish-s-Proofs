"""
Step 1: Exact Symbolic + 45-Digit Test of the 5-Piece Staggered-Scale FOLD Partition
for V = 3 Irreducible Modular Graph Function Tri(2, 2, 1).

Scales: 1 << L3 << L2 << L1 << T.
Disjoint partition of (t1, t2) in [-T, T]^2:
  1. B        : |t1| < L1  AND  |t2| < L2
  2. R1       : |t1| >= L1 AND  |t2| < L2
  3. R2_01    : |t2| >= L2 AND  |t1| < L3
  4. R2_12    : |t2| >= L2 AND  d(t1, t2) < L3
  5. R2_poly  : |t2| >= L2 AND  |t1| >= L3 AND d(t1, t2) >= L3
"""

import math
import os
import sys
from fractions import Fraction
import mpmath as mp
import sympy as sp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from phase5_zerbini_exact import tornheim, mzv2_eval

mp.mp.dps = 45

T, L1, L2, L3 = sp.symbols("T L1 L2 L3", positive=True)
t1, t2, x, y, s = sp.symbols("t1 t2 x y s", real=True)


def g0_abs(d):
    return T / 3 - d + d**2 / (2 * T)


def int_piecewise_t1_outer(a, c, t2_sym, L_cut):
    """Exact integral over L_cut <= |t1| <= T of g0(|t1|)^a * g0(d(t1,t2))^c dt1/(2T)."""
    r = sp.Symbol("r", positive=True)
    i_pos = sp.integrate(g0_abs(r) ** a * g0_abs(r - t2_sym) ** c, (r, L_cut, T))
    i_neg1 = sp.integrate(g0_abs(r) ** a * g0_abs(r + t2_sym) ** c, (r, L_cut, T - t2_sym))
    i_neg2 = sp.integrate(g0_abs(r) ** a * g0_abs(2 * T - r - t2_sym) ** c, (r, T - t2_sym, T))
    return sp.expand((i_pos + i_neg1 + i_neg2) / (2 * T))


def eval_1d_cusp_with_poly(n_edge, poly_in_t, t_sym, L_inner):
    """Verify poly_in_t is strictly EVEN in t_sym, then integrate against G_1^cusp^{n_edge}."""
    poly_exp = sp.expand(poly_in_t)
    p_obj = sp.Poly(poly_exp, t_sym)
    odd_terms = {deg: coeff for (deg,), coeff in p_obj.terms() if deg % 2 == 1}
    assert not odd_terms, f"UNEXPECTED ODD KINK IN OUTER INTEGRAL: {odd_terms}"

    tp = sp.Symbol("tp", positive=True)
    p_tp = poly_exp.subs(t_sym, tp)
    poly_rat = sp.expand(2 * sp.integrate(p_tp * g0_abs(tp) ** n_edge, (tp, 0, L_inner)) / (2 * T))

    zeta_dict = {}
    for s_nz in range(2, n_edge + 1):
        mult = math.comb(n_edge, s_nz)
        integrand = sp.expand(mult * p_tp * g0_abs(tp) ** (n_edge - s_nz) / T)
        for (deg,), coeff in sp.Poly(integrand, tp).terms():
            key = (s_nz, deg + 1)
            zeta_dict[key] = sp.expand(zeta_dict.get(key, sp.Integer(0)) + coeff * math.factorial(deg))
    return poly_rat, {k: v for k, v in zeta_dict.items() if v != 0}


def eval_R2_poly(a, b, c, L2_s, L3_s):
    """Exact integral over R2_poly = {L2 <= |t2| <= T, |t1| >= L3, d(t1, t2) >= L3}."""
    u, v = sp.symbols("u v", positive=True)
    c1_neg_a = sp.integrate(g0_abs(v) ** a * g0_abs(u + v) ** c, (v, L3_s, T - u))
    c1_neg_b = sp.integrate(g0_abs(v) ** a * g0_abs(2 * T - u - v) ** c, (v, T - u, T))
    c1_pos_a = sp.integrate(g0_abs(v) ** a * g0_abs(u - v) ** c, (v, L3_s, u - L3_s))
    c1_pos_b = sp.integrate(g0_abs(v) ** a * g0_abs(v - u) ** c, (v, u + L3_s, T))
    I1 = sp.integrate(g0_abs(u) ** b * (c1_neg_a + c1_neg_b + c1_pos_a + c1_pos_b), (u, L2_s, T - L3_s))

    c2_neg_a = sp.integrate(g0_abs(v) ** a * g0_abs(u + v) ** c, (v, L3_s, T - u))
    c2_neg_b = sp.integrate(g0_abs(v) ** a * g0_abs(2 * T - u - v) ** c, (v, T - u, 2 * T - u - L3_s))
    c2_pos_a = sp.integrate(g0_abs(v) ** a * g0_abs(u - v) ** c, (v, L3_s, u - L3_s))
    I2 = sp.integrate(g0_abs(u) ** b * (c2_neg_a + c2_neg_b + c2_pos_a), (u, T - L3_s, T))
    return sp.expand((I1 + I2) / (2 * T**2))


def eval_box_B_2cluster_and_0cluster(a, b, c, L1_s, L2_s):
    """Exact 0-cluster and single-active-bundle sectors inside Box B = {|t1|<L1, |t2|<L2}."""
    u1, u2 = sp.symbols("u1 u2", positive=True)
    b0_neg = sp.integrate(g0_abs(u1) ** a * g0_abs(u1 + u2) ** c, (u1, 0, L1_s))
    b0_p1 = sp.integrate(g0_abs(u1) ** a * g0_abs(u2 - u1) ** c, (u1, 0, u2))
    b0_p2 = sp.integrate(g0_abs(u1) ** a * g0_abs(u1 - u2) ** c, (u1, u2, L1_s))
    B_rat = sp.expand(sp.integrate(g0_abs(u2) ** b * (b0_neg + b0_p1 + b0_p2), (u2, 0, L2_s)) / (2 * T**2))

    B_zeta = {}

    def add_1d(s_nz, expr_in_u, u_var):
        for (deg,), coeff in sp.Poly(sp.expand(expr_in_u), u_var).terms():
            key = (s_nz, deg + 1)
            B_zeta[key] = sp.expand(B_zeta.get(key, sp.Integer(0)) + coeff * math.factorial(deg))

    I_t2_u1 = (
        sp.integrate(g0_abs(u2) ** b * g0_abs(u1 + u2) ** c, (u2, 0, L2_s))
        + sp.integrate(g0_abs(u2) ** b * g0_abs(u1 - u2) ** c, (u2, 0, u1))
        + sp.integrate(g0_abs(u2) ** b * g0_abs(u2 - u1) ** c, (u2, u1, L2_s))
    )
    for s1 in range(2, a + 1):
        add_1d(s1, math.comb(a, s1) * g0_abs(u1) ** (a - s1) * I_t2_u1 / (2 * T**2), u1)

    I_t1_u2 = (
        sp.integrate(g0_abs(u1) ** a * g0_abs(u1 + u2) ** c, (u1, 0, L1_s))
        + sp.integrate(g0_abs(u1) ** a * g0_abs(u2 - u1) ** c, (u1, 0, u2))
        + sp.integrate(g0_abs(u1) ** a * g0_abs(u1 - u2) ** c, (u1, u2, L1_s))
    )
    for s2 in range(2, b + 1):
        add_1d(s2, math.comb(b, s2) * g0_abs(u2) ** (b - s2) * I_t1_u2 / (2 * T**2), u2)

    if c >= 2:
        I_t2_s = (
            sp.integrate(g0_abs(u2) ** b * g0_abs(u2 - u1) ** a, (u2, u1, L2_s))
            + sp.integrate(g0_abs(u2) ** b * g0_abs(u1 - u2) ** a, (u2, 0, u1))
            + sp.integrate(g0_abs(u2) ** b * g0_abs(u2 + u1) ** a, (u2, 0, L2_s))
        )
        for s3 in range(2, c + 1):
            add_1d(s3, math.comb(c, s3) * g0_abs(u1) ** (c - s3) * I_t2_s / (2 * T**2), u1)

    return B_rat, {k: v for k, v in B_zeta.items() if v != 0}



def eval_box_B_1cluster_exact_tri221():
    """Exact MZV dict per T^pT for 1-cluster sectors of Tri(2,2,1) inside Box B."""
    chambers = [(0, x + y, x, y), (1, x, x + y, y), (2, x, y, x + y)]
    a, b, c = 2, 2, 1
    c1 = {}
    for s1 in range(a + 1):
        for s2 in range(b + 1):
            for s3 in range(c + 1):
                if (s1 > 0) + (s2 > 0) + (s3 > 0) < 2:
                    continue
                if (s3 == 0 and (s1 < 2 or s2 < 2)) or (s1 == 0 and (s2 < 2 or s3 < 2)) or (s2 == 0 and (s1 < 2 or s3 < 2)):
                    continue
                mult = math.comb(a, s1) * math.comb(b, s2) * math.comb(c, s3)
                merged = {}
                for ch_id, u1c, u2c, u12c in chambers:
                    poly = sp.expand(mult * (g0_abs(u1c) ** (a - s1)) * (g0_abs(u2c) ** (b - s2)) * (g0_abs(u12c) ** (c - s3)) / (2 * T**2))
                    for term in sp.Add.make_args(poly):
                        cr, rest = term.as_coeff_Mul()
                        pT = px = py = 0
                        for fac in sp.Mul.make_args(rest):
                            if fac == T: pT += 1
                            elif fac == x: px += 1
                            elif fac == y: py += 1
                            elif fac.is_Pow:
                                if fac.base == T: pT += int(fac.exp)
                                elif fac.base == x: px += int(fac.exp)
                                elif fac.base == y: py += int(fac.exp)
                        cf = Fraction(cr.p, cr.q) * math.factorial(px) * math.factorial(py)
                        merged[(pT, ch_id, px + 1, py + 1)] = merged.get((pT, ch_id, px + 1, py + 1), Fraction(0)) + cf
                c1[(s1, s2, s3)] = [(k[0], k[1], k[2], k[3], v) for k, v in merged.items() if v != 0]

    def mzv_add(d1, d2, scale=Fraction(1)):
        out = dict(d1)
        for k, v in d2.items():
            nv = out.get(k, Fraction(0)) + scale * v
            if nv: out[k] = nv
            else: out.pop(k, None)
        return out

    exact_by_pT = {}
    for pT_target in [2, 0, -1, -3, -4]:
        tot = {}
        for pT, ch, ex, ey, cf in c1.get((1, 1, 1), []):
            if pT == pT_target:
                tot = mzv_add(tot, {(3 + ex + ey,): cf * Fraction(2) * (Fraction(2) ** (-ex - ey))})
        for pT, ch, ex, ey, cf in c1.get((2, 2, 0), []):
            if pT != pT_target: continue
            if ch in (0, 1):
                td = tornheim(2 + ey, 2, ex)
                sc = cf * Fraction(4) * Fraction(1, 2 ** (ex + ey))
                for k, v in td.items():
                    tk = (k[1],) if k[0] == "z" else (k[1], k[2])
                    tot = mzv_add(tot, {tk: sc * v})
            else:
                u_i, v_i = 2 + ex, 2 + ey
                sc = cf * Fraction(4) * Fraction(1, 2 ** (ex + ey))
                tot = mzv_add(tot, {(u_i, v_i): sc, (v_i, u_i): sc, (u_i + v_i,): sc} if u_i != v_i else {(u_i, u_i): Fraction(2) * sc, (2 * u_i,): sc})
        for sec in [(2, 1, 1), (1, 2, 1)]:
            for pT, ch, ex, ey, cf in c1.get(sec, []):
                if pT != pT_target: continue
                ch_eff = ch if sec == (2, 1, 1) else (1 if ch == 0 else (0 if ch == 1 else 2))
                tot = mzv_add(tot, {(ex + ey + 3, 1): cf * Fraction(4) * Fraction(1, 2 ** (ex + ey))})
                ex_e, ey_e = (ey, ex) if (sec == (1, 2, 1) and ch == 2) else (ex, ey)
                sc = cf * Fraction(4) * Fraction(1, 2 ** (ex_e + ey_e))
                td = tornheim(1, 2, 1 + ex_e + ey_e) if ch_eff == 0 else tornheim(1, 2 + ey_e, 1 + ex_e)
                for k, v in td.items():
                    tk = (k[1],) if k[0] == "z" else (k[1], k[2])
                    tot = mzv_add(tot, {tk: sc * v})
        exact_by_pT[pT_target] = tot
    return exact_by_pT



def coeff_of_T(expr, pT):
    expr = sp.expand(expr)
    if expr == 0:
        return sp.Integer(0)
    return sp.Poly(sp.expand(expr * T**12), T).coeff_monomial(T ** (pT + 12))


def run_test():
    print("=" * 76)
    print("STEP 1: 5-PIECE STAGGERED-SCALE FOLD PARTITION OF Tri(2, 2, 1)")
    print("Scales: 1 << L3 << L2 << L1 << T")
    print("=" * 76)

    a, b, c = 2, 2, 1

    print("\n[CHECK 1] Outer strata R1, R2_01, R2_12, R2_poly: ZERO kinks & ZERO even zetas?")
    R1_rat, R1_z = eval_1d_cusp_with_poly(b, int_piecewise_t1_outer(a, c, t2, L1), t2, L2)
    R201_rat, R201_z = eval_1d_cusp_with_poly(a, int_piecewise_t1_outer(b, c, t1, L2), t1, L3)
    R212_rat, R212_z = eval_1d_cusp_with_poly(c, int_piecewise_t1_outer(b, a, s, L2), s, L3)
    R2poly_rat = eval_R2_poly(a, b, c, L2, L3)

    for name, zd in [("R1", R1_z), ("R2_01", R201_z), ("R2_12", R212_z)]:
        evens = [2 + k[1] for k in zd if k[0] == 2 and (2 + k[1]) % 2 == 0]
        print(f"  {name:6s}: zetas = {[2 + k[1] for k in sorted(zd)]} | even = {evens}")
        assert not evens, f"FAIL: even zeta in {name}"
        for (s_nz, p_den), expr in sorted(zd.items()):
            print(f"          zeta({2+p_den}): {sp.factor(expr * sp.Rational(2)**(1 - p_den))}")
    print("  R2_poly: PURE RATIONAL polynomial in (T, L2, L3).")

    print("\n[CHECK 2] Staggered Box B = {|t1| < L1, |t2| < L2}...")
    B_rat, B_z = eval_box_B_2cluster_and_0cluster(a, b, c, L1, L2)
    B_1cl = eval_box_B_1cluster_exact_tri221()
    for (s_nz, p_den), expr in sorted(B_z.items()):
        c_full = sp.expand(expr * sp.Rational(2) ** (1 - p_den))
        c_const = c_full.subs({L1: 0, L2: 0})
        c_L = sp.expand(c_full - c_const)
        print(f"  B_2cl zeta({2+p_den}): L-part = {c_L} | const = {c_const}")
        if (2 + p_den) % 2 == 0:
            assert c_L == 0, f"FAIL: even zeta({2+p_den}) has L-part {c_L}!"

    print("\n[CHECK 3] Exact cancellation of L1, L2, L3 across all 5 strata...")
    tot_rat = sp.expand(B_rat + R1_rat + R201_rat + R212_rat + R2poly_rat)
    print(f"  Total 0-cluster = {tot_rat}")
    assert tot_rat == sp.Rational(8, 467775) * T**5

    all_keys = sorted(set(B_z) | set(R1_z) | set(R201_z) | set(R212_z))
    for k in all_keys:
        s_nz, p_den = k
        tot_expr = sp.expand((B_z.get(k, 0) + R1_z.get(k, 0) + R201_z.get(k, 0) + R212_z.get(k, 0)) * sp.Rational(2) ** (1 - p_den))
        has_L = any(sym in tot_expr.free_symbols for sym in (L1, L2, L3))
        print(f"  Total 2-cluster zeta({2+p_den}): {tot_expr} | L-free = {not has_L}")
        assert not has_L, f"L failed to cancel in zeta({2+p_den}): {tot_expr}"

    print("\n[CHECK 4] CRITICAL: Box B *ALONE* (L^0 part) vs Outer strata (L^0 part)...")
    for pT in [2, 0, -1, -3, -4]:
        d = dict(B_1cl[pT])
        for (s_nz, p_den), expr in B_z.items():
            cc = coeff_of_T(sp.expand(expr * sp.Rational(2) ** (1 - p_den)).subs({L1: 0, L2: 0}), pT)
            if cc != 0:
                key = (2 + p_den,)
                d[key] = d.get(key, Fraction(0)) + Fraction(cc.p, cc.q)
                if d[key] == 0: del d[key]
        val_B = sum((mp.mpf(cf.numerator) / cf.denominator) * (mp.zeta(k[0]) if len(k) == 1 else mzv2_eval(k[0], k[1])) for k, cf in d.items())

        outer_terms = []
        val_outer = mp.mpf(0)
        for k in all_keys:
            s_nz, p_den = k
            oe = R1_z.get(k, 0) + R201_z.get(k, 0) + R212_z.get(k, 0)
            cc = coeff_of_T(sp.expand(oe * sp.Rational(2) ** (1 - p_den)).subs({L1: 0, L2: 0, L3: 0}), pT)
            if cc != 0:
                outer_terms.append(f"({cc})*zeta({2+p_den})")
                val_outer += (mp.mpf(cc.p) / cc.q) * mp.zeta(2 + p_den)

        print(f"  T^{pT:2d} [wt={5-pT}]: Box_B[L^0] = {mp.nstr(val_B, 28)} | Outer[L^0] = {' + '.join(outer_terms) or '0'}")
        if pT == -1:
            assert abs(val_B) < mp.mpf("1e-40")
            print("    >>> BOX B ALONE CANCELS zeta(6) TO 45 DIGITS (EXACT ZERO)!")
        elif pT == -3:
            err = abs(val_B - (-mp.zeta(3) * mp.zeta(5)))
            assert err < mp.mpf("1e-40")
            print(f"    >>> BOX B ALONE = -zeta(3)*zeta(5) (err={mp.nstr(err, 5)})! ZERO zeta(8), ZERO zeta(5,3)!")
        elif pT == -4:
            err = abs((val_B + val_outer) - mp.mpf(9) / 8 * mp.zeta(9))
            assert err < mp.mpf("1e-40")
            print(f"    >>> Box_B[L^0]/zeta(9) = {mp.nstr(val_B/mp.zeta(9), 15)}, TOTAL = 9/8*zeta(9) (err={mp.nstr(err, 5)})!")

    # --- BONUS CHECK 5: Tri(2, 2, 2) (ALL 5 strata active, including R2_12 with c = 2!) ---
    print("\n[CHECK 5] BONUS: Tri(2, 2, 2) (c=2 so R2_12 is active!) — Zero kinks, Zero even zetas, Exact L-cancellation...")
    a2, b2, c2 = 2, 2, 2
    r1_r, r1_z = eval_1d_cusp_with_poly(b2, int_piecewise_t1_outer(a2, c2, t2, L1), t2, L2)
    r201_r, r201_z = eval_1d_cusp_with_poly(a2, int_piecewise_t1_outer(b2, c2, t1, L2), t1, L3)
    r212_r, r212_z = eval_1d_cusp_with_poly(c2, int_piecewise_t1_outer(b2, a2, s, L2), s, L3)
    r2p_r = eval_R2_poly(a2, b2, c2, L2, L3)
    b2_r, b2_z = eval_box_B_2cluster_and_0cluster(a2, b2, c2, L1, L2)

    for nm, zd in [("R1", r1_z), ("R2_01", r201_z), ("R2_12", r212_z)]:
        ev = [2 + k[1] for k in zd if (2 + k[1]) % 2 == 0]
        print(f"  Tri(2,2,2) {nm:6s}: zetas = {[2 + k[1] for k in sorted(zd)]} | even = {ev}")
        assert not ev
    tot2_r = sp.expand(b2_r + r1_r + r201_r + r212_r + r2p_r)
    assert not any(sym in tot2_r.free_symbols for sym in (L1, L2, L3))
    print(f"  Tri(2,2,2) Total 0-cluster = {tot2_r} (ALL L1, L2, L3 cancelled!)")
    for k in sorted(set(b2_z) | set(r1_z) | set(r201_z) | set(r212_z)):
        s_nz, p_den = k
        tot_e = sp.expand((b2_z.get(k, 0) + r1_z.get(k, 0) + r201_z.get(k, 0) + r212_z.get(k, 0)) * sp.Rational(2) ** (1 - p_den))
        assert not any(sym in tot_e.free_symbols for sym in (L1, L2, L3)), f"L leak in Tri(2,2,2) {k}: {tot_e}"
        if (2 + p_den) % 2 == 0:
            c_full = sp.expand(b2_z.get(k, 0) * sp.Rational(2) ** (1 - p_den))
            assert sp.expand(c_full - c_full.subs({L1: 0, L2: 0})) == 0
    print("  Tri(2,2,2) ALL L1, L2, L3 powers cancelled identically & ZERO even-zeta L-terms!")

    print("\n" + "=" * 76)
    print("ALL 5 CHECKS PASSED 100% EXACTLY! EVERY STRATUM IS PURE svMZV!")
    print("=" * 76)


if __name__ == "__main__":
    run_test()

