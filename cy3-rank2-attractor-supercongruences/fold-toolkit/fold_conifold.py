"""
fold_conifold.py — FOLD-CONIFOLD (Engine 13)

Pole-free direct conifold Morita-Frobenius crystal builder for ANY balanced
Dwork-invariant hypergeometric Picard-Fuchs operator:
    L_n = theta^n - z * prod_{j=1}^n (theta + alpha_j)
at the conifold z = +1 (bypassing (1 - z)^(-1) poles completely).
"""

from fractions import Fraction
from typing import Dict, List, Tuple

from .fold_peel import vp_int


def _to_frac(x) -> Fraction:
    if isinstance(x, Fraction):
        return x
    if isinstance(x, int):
        return Fraction(x, 1)
    if isinstance(x, tuple) and len(x) == 2:
        return Fraction(x[0], x[1])
    return Fraction(x)


def _poly_mul_frac(a: List[Fraction], b: List[Fraction]) -> List[Fraction]:
    res = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                res[i + j] += ai * bj
    return res


def _poly_mul_mod(a: List[int], b: List[int], m: int) -> List[int]:
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                res[i + j] = (res[i + j] + ai * bj) % m
    return res


def _poly_pow_mod(a: List[int], e: int, m: int) -> List[int]:
    res = [1]
    base = a[:]
    while e:
        if e & 1:
            res = _poly_mul_mod(res, base, m)
        base = _poly_mul_mod(base, base, m)
        e >>= 1
    return res


def conifold_polynomial_Pk(alphas: List, k: int) -> List[Fraction]:
    """Exact P_k(theta) = (theta^k L_n)|_{w=1} = theta^{k+n} - (theta+1)^k prod(theta+alpha_j)."""
    al = [_to_frac(a) for a in alphas]
    n = len(al)
    prod = [Fraction(1)]
    for a in al:
        prod = _poly_mul_frac(prod, [a, Fraction(1)])
    for _ in range(k):
        prod = _poly_mul_frac(prod, [Fraction(1), Fraction(1)])
    pk = [-c for c in prod]
    pk[k + n] += 1
    assert pk[k + n] == 0
    return pk[: k + n]


def indicial_exponents_at_one(alphas: List) -> List[Fraction]:
    """Local exponents at s = 1 - z = 0: {0, 1, ..., n-2, (n-1) - sum(alphas)}."""
    al = [_to_frac(a) for a in alphas]
    n = len(al)
    gamma = Fraction(n - 1) - sum(al, Fraction(0))
    return sorted([Fraction(i) for i in range(n - 1)] + [gamma])


def mahler_conifold_threshold(n: int, p: int, d_max: int = 30) -> Dict[str, object]:
    """Check d - v_p(d!) - v_p((d - (n - 3))!) >= n for d = n..d_max."""
    shift = n - 3
    vals = {}
    failing = []
    for d in range(n, d_max + 1):
        fd = sum(d // (p ** e) for e in range(1, 20) if p ** e <= d)
        ds = max(0, d - shift)
        fds = sum(ds // (p ** e) for e in range(1, 20) if p ** e <= ds)
        lb = d - fd - fds
        vals[d] = lb
        if lb < n:
            failing.append((d, lb))
    return {
        "n": n,
        "p": p,
        "min_val_for_d_ge_n": min(vals.values()),
        "failing_degrees": failing,
        "sample_vals": {d: vals[d] for d in range(n, min(d_max, n + 6) + 1)},
    }


def _dwork_permutes_multiset(alphas: List[Fraction], p: int) -> bool:
    def dwork_shift(a: Fraction) -> Fraction:
        if a.denominator % p == 0:
            raise ValueError(f"Prime p={p} divides denominator of {a}")
        r = (-a.numerator * pow(a.denominator, -1, p)) % p
        return (a + r) / p

    return sorted(dwork_shift(a) for a in alphas) == sorted(alphas)



def _assemble_and_check_crystal(
    al: List[Fraction], n: int, dim: int, p: int, prec: int,
    mod: int, mod_hi: int, pad: int, D_max: int, max_r: int,
    reduce_at_1, u_a: List[int], v_a: List[int],
) -> Dict[str, object]:
    """Interpolate stratified p-block sums, assemble F_con(1), and check Y_r(1)."""
    N_pts = D_max + 1
    fall_poly = [[1]]
    for deg in range(1, N_pts):
        prev = fall_poly[-1]
        nxt = [0] * (deg + 1)
        for d, val in enumerate(prev):
            nxt[d + 1] = (nxt[d + 1] + val) % mod_hi
            nxt[d] = (nxt[d] - val * (deg - 1)) % mod_hi
        fall_poly.append(nxt)

    def interp(vals: List[int]) -> List[int]:
        cur = vals[:]
        diffs = [cur[0]]
        for _ in range(1, N_pts):
            cur = [(cur[m + 1] - cur[m]) % mod_hi for m in range(len(cur) - 1)]
            diffs.append(cur[0])
        coeffs = [0] * N_pts
        fact = 1
        for deg in range(N_pts):
            if deg > 0:
                fact *= deg
            vf = vp_int(fact, p)
            sc = ((diffs[deg] // (p ** vf)) * pow((fact // (p ** vf)) % mod_hi, -1, mod_hi)) % mod_hi
            for d in range(deg + 1):
                coeffs[d] = (coeffs[d] + sc * fall_poly[deg][d]) % mod_hi
        return [x % mod_hi for x in coeffs]

    cuts = [((-a.numerator * pow(a.denominator, -1, p)) % p, a) for a in al]
    alpha_by_cut = [(rc, a, (a + rc) / p) for rc, a in cuts]
    m_first = min(rc for rc, _a, _ap in alpha_by_cut)

    strata_red: Dict[Tuple[Fraction, ...], List[List[int]]] = {}
    strata_vals: Dict[Tuple[Fraction, ...], List[List[int]]] = {}
    for j in range(p):
        active = tuple(sorted(ap for rc, _a, ap in alpha_by_cut if rc < j))
        if active not in strata_red:
            sp = [1]
            for ap in active:
                c0 = (ap.numerator * pow(ap.denominator, -1, mod_hi)) % mod_hi
                sp = _poly_mul_mod(sp, [c0, 1], mod_hi)
            strata_red[active] = [reduce_at_1([0] * d + sp) for d in range(D_max + 1)]
            strata_vals[active] = [[0] * N_pts for _ in range(dim)]
        e_j = len(active)
        for m in range(N_pts):
            k = p * m + j
            vd = v_a[k] - v_a[m] - e_j
            ud = (u_a[k] * pow(u_a[m], -1, mod_hi)) % mod_hi
            for ap in active:
                num = ap.numerator + ap.denominator * m
                vn = vp_int(num, p)
                vd -= vn
                ud = (ud * ap.denominator * pow((num // (p ** vn)) % mod_hi, -1, mod_hi)) % mod_hi
            assert vd >= 0, f"Unexpected negative valuation {vd} at j={j}, m={m}"
            wt = (ud * pow(p, vd, mod_hi)) % mod_hi if vd < (prec + pad) else 0
            pw = 1
            for i in range(dim):
                strata_vals[active][i][m] = (strata_vals[active][i][m] + pw * wt) % mod_hi
                pw = (pw * k) % mod_hi

    Fc = [[0] * dim for _ in range(dim)]
    for active, vals_i in strata_vals.items():
        pe, red = pow(p, len(active), mod_hi), strata_red[active]
        for i in range(dim):
            coeffs = interp(vals_i[i])
            for col in range(dim):
                s = sum(coeffs[d] * red[d][col] for d in range(N_pts)) % mod_hi
                Fc[i][col] = (Fc[i][col] + pe * s) % mod_hi
    for i in range(dim):
        for col in range(dim):
            assert Fc[i][col] % (p ** pad) == 0, f"Pad check failed at ({i},{col})"
            Fc[i][col] = (Fc[i][col] // (p ** pad)) % mod

    m_cuts = [0]
    for _ in range(max_r):
        m_cuts.append(p * m_cuts[-1] + m_first)
    cut_map: Dict[int, List[int]] = {}
    for r, mc in enumerate(m_cuts):
        cut_map.setdefault(mc, []).append(r)
    Y: Dict[int, List[int]] = {}
    cur = [0] * dim
    for k in range(m_cuts[-1] + 1):
        if v_a[k] < prec:
            ak = (pow(p, v_a[k], mod) * u_a[k]) % mod
            pw = 1
            for i in range(dim):
                cur[i] = (cur[i] + ak * pw) % mod
                pw = (pw * k) % mod
        if k in cut_map:
            for r in cut_map[k]:
                Y[r] = cur[:]

    checks = [
        {
            "r": r, "N_r": m_cuts[r], "target": n * r,
            "valuations": [
                min(prec, vp_int((Y[r][i] - sum(Fc[i][j] * Y[r - 1][j] for j in range(dim))) % mod, p))
                for i in range(dim)
            ],
        }
        for r in range(1, max_r + 1)
    ]
    # Full-block verification N_r = p^r - 1 (valid even when alpha_j have distinct cutoffs!)
    full_cuts = [p ** r - 1 for r in range(max_r + 1)]
    full_map = {fc: r for r, fc in enumerate(full_cuts)}
    Y_full: Dict[int, List[int]] = {}
    cur_f = [0] * dim
    for k in range(full_cuts[-1] + 1):
        if v_a[k] < prec:
            ak = (pow(p, v_a[k], mod) * u_a[k]) % mod
            pw = 1
            for i in range(dim):
                cur_f[i] = (cur_f[i] + ak * pw) % mod
                pw = (pw * k) % mod
        if k in full_map:
            Y_full[full_map[k]] = cur_f[:]

    full_checks = [
        {
            "r": r, "N_r": full_cuts[r], "target": n * r,
            "valuations": [
                min(prec, vp_int((Y_full[r][i] - sum(Fc[i][j] * Y_full[r - 1][j] for j in range(dim))) % mod, p))
                for i in range(dim)
            ],
        }
        for r in range(1, max_r + 1)
    ]

    return {
        "alphas": al, "n": n, "dim": dim, "p": p, "prec": prec,
        "m_first": m_first, "F_con": Fc, "Y": Y, "checks": checks,
        "Y_full": Y_full, "full_checks": full_checks,
    }


def build_conifold_crystal_mod_p(
    alphas: List,
    p: int,
    prec: int = 16,
    D_max: int = 20,
    max_r: int = 3,
    pad: int = 12,
) -> Dict[str, object]:
    """Build exact pole-free (n-1)x(n-1) F_con(1) mod p^prec for any Dwork-invariant L_n."""
    al = [_to_frac(a) for a in alphas]
    n, dim = len(al), len(al) - 1
    alpha_sum = sum(al, Fraction(0))
    if not _dwork_permutes_multiset(al, p):
        raise ValueError(f"Multiset {al} is not Dwork-invariant at p={p}")

    prec_hi = prec + pad
    mod, mod_hi = p ** prec, p ** prec_hi
    for a in al:
        if a.denominator % p == 0:
            raise ValueError(f"Bad prime p={p} divides denominator of {a}")

    base = [1]
    for a in al:
        c0 = (a.numerator * pow(a.denominator, -1, mod_hi)) % mod_hi
        base = _poly_mul_mod(base, [c0, 1], mod_hi)

    P, leads = [], []
    for k in range(D_max + n):
        prod = _poly_mul_mod(_poly_pow_mod([1, 1], k, mod_hi), base, mod_hi)
        pk = [(-x) % mod_hi for x in prod]
        pk[k + n] = (pk[k + n] + 1) % mod_hi
        P.append(pk[: k + n])
        leads.append(-(Fraction(k) + alpha_sum))

    def reduce_at_1(poly: List[int]) -> List[int]:
        rem = [(x * (p ** pad)) % mod_hi for x in poly]
        if len(rem) < dim:
            rem += [0] * (dim - len(rem))
        for deg in range(len(rem) - 1, dim - 1, -1):
            k = deg - dim
            lead = leads[k]
            assert lead != 0, f"Zero leading coeff at k={k}"
            ln, ld = lead.numerator, lead.denominator
            if ld % p == 0:
                raise ValueError(f"Prime p={p} divides denominator of lead {lead}")
            vl = vp_int(ln, p)
            assert rem[deg] % (p ** vl) == 0
            inv_lead = (ld * pow((ln // (p ** vl)) % mod_hi, -1, mod_hi)) % mod_hi
            coeff = ((rem[deg] // (p ** vl)) * inv_lead) % mod_hi
            for j in range(deg + 1):
                rem[j] = (rem[j] - coeff * P[k][j]) % mod_hi
        return rem[:dim]

    k_max = max(p * D_max + (p - 1), p ** max_r - 1)
    u_a, v_a = [1] * (k_max + 1), [0] * (k_max + 1)
    for k in range(1, k_max + 1):
        u_cur, v_cur = u_a[k - 1], v_a[k - 1]
        vk = vp_int(k, p)
        v_cur -= n * vk
        u_cur = (u_cur * pow(pow((k // (p ** vk)) % mod_hi, -1, mod_hi), n, mod_hi)) % mod_hi
        for a in al:
            num = a.numerator + a.denominator * (k - 1)
            vn = vp_int(num, p)
            v_cur += vn
            u_cur = (u_cur * (num // (p ** vn)) * pow(a.denominator % mod_hi, -1, mod_hi)) % mod_hi
        u_a[k], v_a[k] = u_cur, v_cur

    return _assemble_and_check_crystal(
        al, n, dim, p, prec, mod, mod_hi, pad, D_max, max_r, reduce_at_1, u_a, v_a
    )
