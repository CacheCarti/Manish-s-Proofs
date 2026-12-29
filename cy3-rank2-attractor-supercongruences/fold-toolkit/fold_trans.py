"""
fold_trans.py — FOLD-TRANS (Engine 16: Smooth Parallel-Transported Crystals & Attractors)

Pure-Python (stdlib only) exact-arithmetic engine for constructing smooth
p-adic Frobenius crystals M(z0) = F(z0) * P(z0^p, z0) at smooth rational
points z0 != 0, 1 (such as rank-two Calabi-Yau threefold attractors), where
z0^p != z0 but |z0^p - z0|_p <= p^{-1} < p^{-1/(p-1)} ensures elementary
holomorphic parallel transport P(z0^p, z0) in GL_n(Z_p).
"""

from fractions import Fraction
from typing import Dict, List, Optional

from .fold_dual import compute_lagrange_concomitant_balanced
from .fold_peel import vp_int


def _poly_mul_frac(a: List[Fraction], b: List[Fraction]) -> List[Fraction]:
    res = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x == 0:
            continue
        for j, y in enumerate(b):
            res[i + j] += x * y
    return res


def _poly_add_frac(a: List[Fraction], b: List[Fraction]) -> List[Fraction]:
    L = max(len(a), len(b))
    return [
        (a[i] if i < len(a) else Fraction(0)) + (b[i] if i < len(b) else Fraction(0))
        for i in range(L)
    ]


def _frac_mod(q: Fraction, m: int) -> int:
    return (q.numerator * pow(q.denominator, -1, m)) % m


def _mat_mul_frac(A: List[List[Fraction]], B: List[List[Fraction]]) -> List[List[Fraction]]:
    n = len(A)
    return [
        [sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)]
        for i in range(n)
    ]


def _mat_mul_mod(A: List[List[int]], B: List[List[int]], m: int) -> List[List[int]]:
    n = len(A)
    return [
        [sum(A[i][k] * B[k][j] for k in range(n)) % m for j in range(n)]
        for i in range(n)
    ]


def _mat_transpose(A: List[List]) -> List[List]:
    n = len(A)
    return [[A[j][i] for j in range(n)] for i in range(n)]


def _mat_inv_frac(A: List[List[Fraction]]) -> List[List[Fraction]]:
    n = len(A)
    aug = [
        list(A[i]) + [Fraction(1 if i == j else 0) for j in range(n)]
        for i in range(n)
    ]
    for col in range(n):
        piv = next(r for r in range(col, n) if aug[r][col] != 0)
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [x / pv for x in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                f = aug[r][col]
                aug[r] = [aug[r][c] - f * aug[col][c] for c in range(2 * n)]
    return [row[n:] for row in aug]


def rational_reconstruct(a: int, m: int) -> Fraction:
    """Extended Euclidean rational reconstruction of a mod m."""
    r0, r1 = m, a % m
    t0, t1 = 0, 1
    while r1 * r1 > m // 2:
        q = r0 // r1
        r0, r1 = r1, r0 - q * r1
        t0, t1 = t1, t0 - q * t1
    if t1 < 0:
        r1, t1 = -r1, -t1
    return Fraction(r1, t1)


def q_poly_from_alphas(alphas: List[Fraction]) -> List[Fraction]:
    """Return Q(theta) = prod_{s=1}^n (theta + alpha_s) as [Q_0, Q_1, ..., Q_n]."""
    Q = [Fraction(1)]
    for a in alphas:
        Q = _poly_mul_frac(Q, [a, Fraction(1)])
    return Q


def companion_parallel_transport_series(
    alphas: List[Fraction],
    z0: Fraction,
    order: int,
) -> List[List[List[Fraction]]]:
    """Exact Taylor coeffs P_0..P_order of P(z0*(1+t), z0) solving theta_w P = A(w) P."""
    n = len(alphas)
    Q = q_poly_from_alphas(alphas)
    c0, c1, c2 = 1 - z0, 1 - 2 * z0, -z0

    B0 = [[Fraction(0)] * n for _ in range(n)]
    B1 = [[Fraction(0)] * n for _ in range(n)]
    for i in range(n - 1):
        B0[i][i + 1] = 1 - z0
        B1[i][i + 1] = -z0
    for j in range(n):
        B0[n - 1][j] = z0 * Q[j]
        B1[n - 1][j] = z0 * Q[j]

    P_coeffs = [[[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]]
    for k in range(order):
        rhs = _mat_mul_frac(B0, P_coeffs[k])
        if k >= 1:
            b1p = _mat_mul_frac(B1, P_coeffs[k - 1])
            rhs = [
                [rhs[i][j] + b1p[i][j] - c1 * k * P_coeffs[k][i][j] for j in range(n)]
                for i in range(n)
            ]
        if k >= 2:
            rhs = [
                [rhs[i][j] - c2 * (k - 1) * P_coeffs[k - 1][i][j] for j in range(n)]
                for i in range(n)
            ]
        P_coeffs.append([[rhs[i][j] / (c0 * (k + 1)) for j in range(n)] for i in range(n)])
    return P_coeffs



def eval_parallel_transport_mod_p(
    alphas: List[Fraction],
    z0: Fraction,
    p: int,
    prec: int,
    order: Optional[int] = None,
) -> List[List[int]]:
    """Evaluate P(z0^p, z0) mod p^prec at t = z0^{p-1} - 1 in p Z_p."""
    n = len(alphas)
    if order is None:
        order = int(prec * (p - 1) / max(1, p - 2)) + 6
    mod = p ** prec
    P_coeffs = companion_parallel_transport_series(alphas, z0, order)
    t_val = z0 ** (p - 1) - 1
    P_mat = [[0] * n for _ in range(n)]
    tp = Fraction(1)
    for k in range(order + 1):
        for i in range(n):
            for j in range(n):
                val = P_coeffs[k][i][j] * tp
                if val != 0:
                    P_mat[i][j] = (P_mat[i][j] + _frac_mod(val, mod)) % mod
        tp *= t_val
    return P_mat


def theta_reduction_polys_u(
    alphas: List[Fraction],
    D_max: int,
) -> List[List[List[Fraction]]]:
    """Exact polynomials Ctilde[d][j](u) in u = w/(1-w) reducing theta_w^d mod L_n(w)."""
    n = len(alphas)
    Q = q_poly_from_alphas(alphas)

    def theta_u(poly: List[Fraction]) -> List[Fraction]:
        res = [Fraction(0)] * (len(poly) + 1)
        for k, a in enumerate(poly):
            if k > 0 and a != 0:
                res[k] += k * a
                res[k + 1] += k * a
        return res

    Ctilde: List[List[List[Fraction]]] = [
        [[Fraction(1 if j == d else 0)] for j in range(n)]
        for d in range(min(n, D_max + 1))
    ]
    for d in range(n, D_max + 1):
        prev = Ctilde[d - 1]
        nxt = [[Fraction(0)] for _ in range(n)]
        for j in range(n):
            nxt[j] = _poly_add_frac(nxt[j], theta_u(prev[j]))
            if j < n - 1:
                nxt[j + 1] = _poly_add_frac(nxt[j + 1], prev[j])
            else:
                up = [Fraction(0)] + list(prev[n - 1])
                for m in range(n):
                    nxt[m] = _poly_add_frac(nxt[m], [x * Q[m] for x in up])
        Ctilde.append(nxt)
    return Ctilde


def _compute_vr_mod_p(
    alphas: List[Fraction],
    z_val: Fraction,
    p: int,
    max_r: int,
    mod: int,
    m_mult: int = 1,
) -> List[List[int]]:
    """Return [v_{m*p^r}(z_val) mod mod] for r = 0, 1, ..., max_r."""
    n = len(alphas)
    targets = {m_mult * (p ** r): r for r in range(max_r + 1)}
    out: List[Optional[List[int]]] = [None] * (max_r + 1)
    ck = Fraction(1)
    zp = Fraction(1)
    sums = [0] * n
    N_lim = m_mult * (p ** max_r)
    for k in range(N_lim):
        if k > 0:
            num = Fraction(1)
            for a in alphas:
                num *= (a + k - 1)
            ck = ck * num / Fraction(k ** n)
            zp *= z_val
        term_m = _frac_mod(ck * zp, mod)
        for i in range(n):
            sums[i] = (sums[i] + pow(k, i, mod) * term_m) % mod
        if (k + 1) in targets:
            out[targets[k + 1]] = list(sums)
    return out  # type: ignore[return-value]


def build_smooth_crystal_mod_p(
    alphas: List[Fraction],
    z0: Fraction,
    p: int,
    prec: int = 12,
    D_max: Optional[int] = None,
    max_r: int = 2,
    m_mult: int = 1,
) -> Dict[str, object]:
    """Construct M(z0) = F(z0) * P(z0^p, z0) mod p^prec and audit all smooth-crystal identities."""
    n = len(alphas)
    if D_max is None:
        D_max = prec + 2
    vp_fact_D, tmp = 0, D_max
    while tmp >= p:
        tmp //= p
        vp_fact_D += tmp
    mod = p ** prec
    mod_hi = p ** (prec + vp_fact_D + 2)

    P_mat = eval_parallel_transport_mod_p(alphas, z0, p, prec)

    c_list = [Fraction(1)]
    for k in range(1, p * D_max + p):
        num = Fraction(1)
        for a in alphas:
            num *= (a + k - 1)
        c_list.append(c_list[-1] * num / Fraction(k ** n))

    S_vals = [[0] * (D_max + 1) for _ in range(n)]
    for m in range(D_max + 1):
        for j in range(p):
            ratio = _frac_mod((c_list[p * m + j] / c_list[m]) * (z0 ** j), mod_hi)
            for i in range(n):
                S_vals[i][m] = (S_vals[i][m] + pow(p * m + j, i, mod_hi) * ratio) % mod_hi

    S1 = [[0] * (D_max + 1) for _ in range(D_max + 1)]
    S1[0][0] = 1
    for k in range(1, D_max + 1):
        for d in range(1, k + 1):
            S1[k][d] = S1[k - 1][d - 1] - (k - 1) * S1[k - 1][d]

    c_id = [[0] * (D_max + 1) for _ in range(n)]
    for i in range(n):
        diff = list(S_vals[i])
        mahler = [diff[0]]
        for k in range(1, D_max + 1):
            diff = [(diff[t + 1] - diff[t]) % mod_hi for t in range(len(diff) - 1)]
            mahler.append(diff[0])
        for d in range(D_max + 1):
            fact = 1
            for k in range(1, d):
                fact *= k
            for k in range(d, D_max + 1):
                if k > 0:
                    fact *= k
                mk, fk = mahler[k], fact
                while fk % p == 0:
                    if mk % p != 0:
                        raise ArithmeticError(f"Precision loss at i={i}, d={d}, k={k}")
                    mk //= p
                    fk //= p
                c_id[i][d] = (c_id[i][d] + mk * S1[k][d] * pow(fk, -1, mod)) % mod

    Ctilde = theta_reduction_polys_u(alphas, D_max)
    u_m = _frac_mod((z0 ** p) / (1 - z0 ** p), mod)

    def eval_u(poly: List[Fraction]) -> int:
        s, xp = 0, 1
        for a in poly:
            if a != 0:
                s = (s + _frac_mod(a, mod) * xp) % mod
            xp = (xp * u_m) % mod
        return s

    F_mat = [
        [
            sum(c_id[i][d] * eval_u(Ctilde[d][j]) for d in range(D_max + 1)) % mod
            for j in range(n)
        ]
        for i in range(n)
    ]
    M_mat = _mat_mul_mod(F_mat, P_mat, mod)

    J_z0_exact = compute_lagrange_concomitant_balanced(alphas, z=z0)
    J_z0p_exact = compute_lagrange_concomitant_balanced(alphas, z=z0 ** p)
    J_z0_m = [[_frac_mod(x, mod) for x in row] for row in J_z0_exact]
    J_z0p_m = [[_frac_mod(x, mod) for x in row] for row in J_z0p_exact]
    P_symp_ok = _mat_mul_mod(_mat_mul_mod(_mat_transpose(P_mat), J_z0p_m, mod), P_mat, mod) == J_z0_m
    M_lhs = _mat_mul_mod(_mat_mul_mod(_mat_transpose(M_mat), J_z0_m, mod), M_mat, mod)
    M_rhs = [[((p ** (n - 1)) * J_z0_m[i][j]) % mod for j in range(n)] for i in range(n)]
    M_symp_ok = (M_lhs == M_rhs)

    col_vals = [[vp_int(M_mat[i][j], p) for j in range(n)] for i in range(n)]
    col_val_ok = all(col_vals[i][j] >= j for i in range(n) for j in range(n))

    v_z0 = _compute_vr_mod_p(alphas, z0, p, max_r, mod, m_mult=m_mult)
    v_z0p = _compute_vr_mod_p(alphas, z0 ** p, p, max(0, max_r - 1), mod, m_mult=m_mult)
    vm = vp_int(m_mult, p)

    transport_checks = []
    for r in range(1, max_r):
        Pv = [sum(P_mat[i][j] * v_z0[r][j] for j in range(n)) % mod for i in range(n)]
        vals = [vp_int((v_z0p[r][i] - Pv[i]) % mod, p) for i in range(n)]
        targets = [min(prec, n * (r + vm) + (n - i)) for i in range(n)]
        transport_checks.append({"r": r, "valuations": vals, "targets": targets, "ok": all(v >= t for v, t in zip(vals, targets))})

    crystal_checks = []
    for r in range(1, max_r + 1):
        Mv = [sum(M_mat[i][j] * v_z0[r - 1][j] for j in range(n)) % mod for i in range(n)]
        vals = [vp_int((v_z0[r][i] - Mv[i]) % mod, p) for i in range(n)]
        target = min(prec, n * (r + vm))
        crystal_checks.append({"r": r, "valuations": vals, "target": target, "ok": all(v >= target for v in vals)})

    return {
        "p": p, "z0": z0, "prec": prec, "F_mat": F_mat, "P_mat": P_mat, "M_mat": M_mat,
        "J_z0_exact": J_z0_exact, "P_symplectic_ok": P_symp_ok, "M_symplectic_ok": M_symp_ok,
        "col_valuations": col_vals, "col_val_ok": col_val_ok, "v_z0": v_z0,
        "transport_checks": transport_checks, "crystal_checks": crystal_checks,
    }


def extract_attractor_projector(
    M_mat: List[List[int]],
    J_z0_exact: List[List[Fraction]],
    ap4: int,
    p: int,
    prec: int,
) -> Dict[str, object]:
    """Extract exact rational symplectic projector Pi_{3,0} onto M(f4) and audit Row-0 annihilation."""
    mod = p ** prec
    trM = sum(M_mat[i][i] for i in range(4)) % mod
    pap2_m = (trM - ap4) % mod
    pap2_signed = pap2_m - mod if pap2_m > mod // 2 else pap2_m
    ap2_exact = Fraction(pap2_signed, p)

    Jinv_exact = _mat_inv_frac(J_z0_exact)
    J_m = [[_frac_mod(x, mod) for x in row] for row in J_z0_exact]
    Ji_m = [[_frac_mod(x, mod) for x in row] for row in Jinv_exact]
    p3Minv = _mat_mul_mod(_mat_mul_mod(Ji_m, _mat_transpose(M_mat), mod), J_m, mod)

    inv_den = pow((ap4 - pap2_m) % mod, -1, mod)
    Pi_mod = [
        [((M_mat[i][j] - (pap2_m if i == j else 0) + p3Minv[i][j]) * inv_den) % mod for j in range(4)]
        for i in range(4)
    ]
    Pi_rat = [[rational_reconstruct(x, mod) for x in row] for row in Pi_mod]

    M2 = _mat_mul_mod(M_mat, M_mat, mod)
    row0_ann = [(M2[0][j] - ap4 * M_mat[0][j] + (p ** 3 if j == 0 else 0)) % mod for j in range(4)]

    return {
        "ap4": ap4, "ap2": ap2_exact, "Pi_mod": Pi_mod, "Pi_rat": Pi_rat,
        "idempotent_ok": _mat_mul_frac(Pi_rat, Pi_rat) == Pi_rat,
        "symplectic_ok": _mat_mul_frac(_mat_transpose(Pi_rat), J_z0_exact) == _mat_mul_frac(J_z0_exact, Pi_rat),
        "commutes_ok": _mat_mul_mod(Pi_mod, M_mat, mod) == _mat_mul_mod(M_mat, Pi_mod, mod),
        "row0_ann_ok": all(x == 0 for x in row0_ann),
        "row0_valuations": [vp_int(M_mat[0][j], p) for j in range(4)],
    }

