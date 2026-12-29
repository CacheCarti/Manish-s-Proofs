"""
FOLD Phase 1 Lab: High-Precision p-Adic Frobenius Constant Extractor (CdlOvS Conjecture)
Uses python-flint for exact multi-term MUM operators of arbitrary order d >= 4.
"""
from fractions import Fraction
from math import comb
import sys
import flint

def compute_discriminant_P0(Q_list):
    return [Q_list[m][-1] for m in range(len(Q_list))]


def vp_int(x, p):
    if x == 0:
        return 10**9
    v, x = 0, abs(x)
    while x % p == 0:
        x //= p
        v += 1
    return v


def fmpq_mod(x, mod):
    return (int(x.p) * pow(int(x.q), -1, mod)) % mod


def zeta_p_odd(k, p, prec):
    """
    Fast exact Kubota-Leopoldt p-adic zeta value zeta_p(k) = L_p(k, omega^{1-k}) mod p^prec
    for odd k >= 3, p >= 5 (Washington Thm. 5.11, O(p * prec) time).
    """
    assert k >= 3 and k % 2 == 1 and p >= 5
    J = prec + 4
    # Sum_{a=1}^{p-1} sum_{j=0}^J C(1-k, j) * B_j * p^{j-1} * a^{1-k-j} / (k-1)
    # Use fmpq exact arithmetic up to J terms (instant for J <= 30)
    total = flint.fmpq(0)
    binom = flint.fmpq(1)
    for j in range(J + 1):
        Bj = flint.fmpq.bernoulli(j)
        if Bj != 0:
            s_a = flint.fmpq(0)
            exp_a = k - 1 + j  # a^{-(k-1+j)}
            for a in range(1, p):
                s_a += flint.fmpq(1, a**exp_a)
            term = binom * Bj * (flint.fmpq(p) ** (j - 1)) * s_a
            total += term
        binom = binom * flint.fmpq(1 - k - j, j + 1)
    total = total / flint.fmpq(k - 1)
    return fmpq_mod(total, p**prec)


def recognize_rational_mod(val, mod, max_den=5000):
    from math import gcd
    val %= mod
    if val == 0:
        return Fraction(0, 1)
    r0, r1, t0, t1 = mod, val, 0, 1
    limit = int((mod // 2) ** 0.5)
    while r1 > limit:
        q = r0 // r1
        r0, r1 = r1, r0 - q * r1
        t0, t1 = t1, t0 - q * t1
    if abs(t1) <= min(max_den, limit) and abs(r1) <= limit and gcd(abs(t1), mod) == 1:
        if t1 < 0:
            r1, t1 = -r1, -t1
        if (r1 * pow(t1, -1, mod)) % mod == val:
            return Fraction(r1, t1)
    return None


def find_pf_operator_flint(seq, order, max_deg=8):
    """Exact MUM PF operator finder using flint.fmpq_mat.rref."""
    N_seq = len(seq)
    for deg in range(1, max_deg + 1):
        n_vars = deg * (order + 1)
        if N_seq - 1 < n_vars + 6:
            continue
        n_rows = min(N_seq - 1, n_vars + 8)
        mat_data = []
        for n in range(1, n_rows + 1):
            row = [flint.fmpq(0)] * (n_vars + 1)
            for j in range(1, deg + 1):
                if n - j >= 0:
                    anj = flint.fmpq(seq[n - j])
                    pn = 1
                    for i in range(order + 1):
                        row[(j - 1) * (order + 1) + i] = anj * pn
                        pn *= (n - j)
            row[n_vars] = flint.fmpq(-seq[n] * (n**order))
            mat_data.append(row)
        R, _ = flint.fmpq_mat(mat_data).rref()
        pivots, consistent = [], True
        for r in range(n_rows):
            piv = next((c for c in range(n_vars + 1) if R[r, c] != 0), None)
            if piv is None:
                continue
            if piv == n_vars:
                consistent = False
                break
            pivots.append((r, piv))
        if not consistent:
            continue
        sol = [flint.fmpq(0)] * n_vars
        for r, piv in pivots:
            sol[piv] = R[r, n_vars]
        Q = [[Fraction(0)] * order + [Fraction(1)]]
        for j in range(1, deg + 1):
            Q.append([Fraction(int(x.p), int(x.q))
                      for x in sol[(j - 1) * (order + 1): j * (order + 1)]])
        ok = True
        for n in range(1, N_seq):
            val = Fraction(seq[n] * (n**order))
            for j in range(1, deg + 1):
                if n - j >= 0:
                    pn, sj = 1, Fraction(0)
                    for i in range(order + 1):
                        sj += Q[j][i] * pn
                        pn *= (n - j)
                    val += sj * seq[n - j]
            if val != 0:
                ok = False
                break
        if ok:
            return Q
    return None


def solve_linear_mod_pk(A_rows, b_vec, p, prec):
    m, n, mod = len(A_rows), len(A_rows[0]), p**prec
    mat = [[A_rows[i][j] % mod for j in range(n)] + [b_vec[i] % mod] for i in range(m)]
    piv_rows, cur_r, loss = [], 0, 0
    for col in range(n):
        best_r, best_v = None, prec + 1
        for r in range(cur_r, m):
            v = vp_int(mat[r][col], p) if mat[r][col] != 0 else prec
            if v < best_v:
                best_v, best_r = v, r
                if v == 0:
                    break
        if best_r is None or best_v >= prec:
            return None, 0
        mat[cur_r], mat[best_r] = mat[best_r], mat[cur_r]
        loss = max(loss, best_v)
        inv_pv = pow(mat[cur_r][col] // (p**best_v), -1, mod)
        for c in range(col, n + 1):
            mat[cur_r][c] = (mat[cur_r][c] * inv_pv) % mod
        pv_full = p**best_v
        for r in range(m):
            if r != cur_r and mat[r][col] != 0:
                f = (mat[r][col] // pv_full) % mod
                for c in range(col, n + 1):
                    mat[r][c] = (mat[r][c] - f * mat[cur_r][c]) % mod
        piv_rows.append((cur_r, col, best_v))
        cur_r += 1
    eff_prec = prec - loss
    if eff_prec <= 0:
        return None, 0
    eff_mod = p**eff_prec
    x = [0] * n
    for r, col, v in piv_rows:
        x[col] = (mat[r][n] // (p**v)) % eff_mod
    return x, eff_prec


def extract_frob_constants(Q_list, p, prec=6, e_p=None, K_series=None, odd_only=False):
    """Extract lambda_k (F_0 = D(I + sum lam_k N^k)) via P_0(z^p)^e_p tail vanishing."""
    M, d = len(Q_list) - 1, len(Q_list[0]) - 1
    P0 = compute_discriminant_P0(Q_list)
    if e_p is None:
        e_p = prec + 2
    deg_lim = M * p * e_p + 2 * M * p
    ks = [k for k in range(3, d) if (not odd_only or k % 2 == 1)]
    if K_series is None:
        K_series = deg_lim + max(20, 4 * len(ks) + 10)
    flint.ctx.cap = K_series

    u = [[flint.fmpq(1)] + [flint.fmpq(0)] * (d - 1)] + [None] * (K_series - 1)
    for n in range(1, K_series):
        rhs = [flint.fmpq(0)] * d
        for m in range(1, min(n, M) + 1):
            nm = n - m
            qj = [flint.fmpq(0)] * d
            for r, coef in enumerate(Q_list[m]):
                if coef == 0:
                    continue
                c = flint.fmpq(int(coef.numerator), int(coef.denominator))
                for s in range(min(r, d - 1) + 1):
                    qj[s] += c * comb(r, s) * (nm ** (r - s))
            unm = u[n - m]
            for i in range(d):
                if qj[i] != 0:
                    for j in range(d - i):
                        rhs[i + j] -= qj[i] * unm[j]
        nd = flint.fmpq(n**d)
        un = [flint.fmpq(0)] * d
        for s in range(d):
            val = rhs[s]
            for j in range(1, s + 1):
                val -= comb(d, j) * (n ** (d - j)) * un[s - j]
            un[s] = val / nd
        u[n] = un

    W0 = [flint.fmpq_series([u[n][j] for n in range(K_series)]) for j in range(d)]
    Wp = [
        [
            flint.fmpq_series([
                sum((comb(i, j - k) * ((n // p) ** (i - (j - k))) * u[n // p][k]
                     for k in range(max(0, j - i), j + 1)), flint.fmpq(0))
                if n % p == 0 else flint.fmpq(0)
                for n in range(K_series)
            ])
            for j in range(d)
        ]
        for i in range(d)
    ]
    aug = [list(Wp[i]) + [flint.fmpq_series([1 if i == 0 else 0])] for i in range(d)]
    for col in range(d):
        inv_pv = flint.fmpq_series([1]) / aug[col][col]
        aug[col] = [x * inv_pv for x in aug[col]]
        for r in range(d):
            if r != col:
                f = aug[r][col]
                aug[r] = [aug[r][c] - f * aug[col][c] for c in range(d + 1)]
    Wp_inv_col0 = [aug[i][d] for i in range(d)]

    P0p_c = [flint.fmpq(0)] * (M * p + 1)
    for m, c in enumerate(P0):
        P0p_c[m * p] = flint.fmpq(int(c.numerator), int(c.denominator))
    Q_clear = flint.fmpq_series(P0p_c) ** e_p

    H_base = Q_clear * sum((W0[j] * flint.fmpq(p**j) * Wp_inv_col0[j] for j in range(d)), flint.fmpq_series([0]))
    H_ks = [
        Q_clear * sum((W0[j - k] * flint.fmpq(p ** (j - k)) * Wp_inv_col0[j] for j in range(k, d)), flint.fmpq_series([0]))
        for k in ks
    ]

    mod = p**prec
    A_rows, b_vec = [], []
    for n in range(deg_lim + 1, K_series):
        vals = [Hk[n] for Hk in H_ks] + [H_base[n]]
        min_v = min((vp_int(int(x.p), p) - vp_int(int(x.q), p) for x in vals if x != 0), default=0)
        scale = flint.fmpq(p ** (-min_v)) if min_v < 0 else flint.fmpq(1)
        A_rows.append([fmpq_mod(Hk[n] * scale, mod) for Hk in H_ks])
        b_vec.append((-fmpq_mod(H_base[n] * scale, mod)) % mod)
    sol, eff_prec = solve_linear_mod_pk(A_rows, b_vec, p, prec)
    if sol is None:
        return {"ok": False, "ks": ks}
    eff_mod = p**eff_prec
    tail_ok = all(sum(A_rows[i][j] * sol[j] for j in range(len(ks))) % eff_mod == b_vec[i] % eff_mod
                  for i in range(len(A_rows)))
    return {"ok": True, "tail_ok": tail_ok, "eff_prec": eff_prec, "p": p,
            "lam": {k: val for k, val in zip(ks, sol)}}


def banana_seq(L, N_terms):
    a = [1] * N_terms
    for _ in range(L):
        a_new = [0] * N_terms
        for n in range(N_terms):
            s = 0
            for k in range(n + 1):
                c = comb(n, k)
                s += c * c * a[k]
            a_new[n] = s
        a = a_new
    return a
