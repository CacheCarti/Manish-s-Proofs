import math
import mpmath as mp
import numpy as np
import sympy as sp
from collections import defaultdict
from elliptic_core import set_dps

set_dps(35)
tau = mp.mpc("0.17", "0.91")
y = mp.im(tau)
q = mp.exp(2 * mp.pi * 1j * tau)

def G_hol(k, qval, M=70):
    return 2 * mp.zeta(k) + 2 * ((2 * mp.pi * 1j) ** k) / mp.factorial(k - 1) * sum(
        (r ** (k - 1)) * (qval ** r) / (1 - qval ** r) for r in range(1, M + 1)
    )

G_even_num = {k: complex(G_hol(k, q)) for k in range(2, 16, 2)}
piy_num = float(mp.pi / y)
ypi_num = float(y / mp.pi)
G2s_num = G_even_num[2] - piy_num

# Symbolic ring variables for exact theorem output!
SYM_PIY = sp.Symbol("pi_over_y")
SYM_G2S = sp.Symbol("G2_star")
SYM_G2Sb = sp.Symbol("G2_star_bar")
SYM_G = {k: sp.Symbol(f"G_{k}") for k in range(4, 16, 2)}
SYM_Gb = {k: sp.Symbol(f"Gb_{k}") for k in range(4, 16, 2)}

def sym_eval_map():
    m = {SYM_PIY: piy_num, SYM_G2S: G2s_num, SYM_G2Sb: np.conj(G2s_num)}
    for k in range(4, 16, 2):
        m[SYM_G[k]] = G_even_num[k]
        m[SYM_Gb[k]] = np.conj(G_even_num[k])
    return m

def S_ab_sym(a, b, conj=False):
    """Exact symbolic S_{a,b}(q) in {G2_star, G_2k, pi_over_y}."""
    d = defaultdict(lambda: sp.Integer(0))
    G2_expr = (SYM_G2Sb + SYM_PIY) if conj else (SYM_G2S + SYM_PIY)
    G_dict = SYM_Gb if conj else SYM_G
    def add(qh, qa, expr):
        key = (qa, qh) if conj else (qh, qa)
        d[key] += expr
    add(a + b, 0, sp.Integer(-math.comb(a + b, a)))
    if a + b >= 3:
        add(a + b - 2, 0, -sp.Integer(math.comb(a + b - 2, a - 1)) * SYM_PIY)
    add(a + b - 1, -1, sp.Integer(math.comb(a + b - 2, a - 1)) * SYM_PIY)
    for two_k in range(2, a + 1, 2):
        m = a + b - two_k
        if m >= 1:
            g_sym = G2_expr if two_k == 2 else G_dict[two_k]
            add(m, 0, sp.Integer(math.comb(m - 1, b - 1)) * g_sym)
    for two_k in range(2, b + 1, 2):
        m = a + b - two_k
        if m >= 1:
            g_sym = G2_expr if two_k == 2 else G_dict[two_k]
            add(m, 0, sp.Integer(math.comb(m - 1, a - 1)) * g_sym)
    return {k: sp.simplify(v) for k, v in d.items() if sp.simplify(v) != 0}

class MGFEngineV3:
    @staticmethod
    def canon_edge(vec, a, b):
        for v in vec:
            if v != 0:
                if v < 0:
                    return (-1) ** (a + b), (tuple(-x for x in vec), a, b)
                return 1, (tuple(vec), a, b)
        raise ValueError("Zero momentum edge")

    @staticmethod
    def normalize_term(coeff, edges):
        edge_map = defaultdict(lambda: [0, 0])
        sgn_tot = 1
        for vec, a, b in edges:
            if a == 0 and b == 0:
                continue
            s, (cvec, ca, cb) = MGFEngineV3.canon_edge(vec, a, b)
            sgn_tot *= s
            edge_map[cvec][0] += ca
            edge_map[cvec][1] += cb
        new_edges = tuple(sorted((vec, ab[0], ab[1]) for vec, ab in edge_map.items() if ab[0] != 0 or ab[1] != 0))
        return sp.simplify(coeff * sgn_tot), new_edges

    @staticmethod
    def substitute_zero_vec(edges, zvec):
        """Enforce zvec . k == 0 in edges; returns None if any edge vanishes."""
        L = len(zvec)
        piv = next((i for i, x in enumerate(zvec) if x != 0), None)
        if piv is None or abs(zvec[piv]) != 1:
            return None
        out = []
        for ev, ea, eb in edges:
            fac = ev[piv] // zvec[piv] if ev[piv] != 0 else 0
            nev = tuple(ev[t] - fac * zvec[t] for t in range(L))
            if not any(nev):
                return None
            out.append((nev, ea, eb))
        return out

    @staticmethod
    def find_contractible_star(edges):
        if len(edges) < 2:
            return None
        L = len(edges[0][0])
        ns_all_dim = len(sp.Matrix([list(ev) for ev, _, _ in edges]).nullspace())
        from itertools import combinations
        for m_size in [2, 3]:
            if len(edges) < m_size:
                continue
            for comb in combinations(range(len(edges)), m_size):
                sub = [edges[i] for i in comb]
                is_hol = all(eb == 0 and ea >= 1 for _, ea, eb in sub)
                is_anti = all(ea == 0 and eb >= 1 for _, ea, eb in sub)
                if not (is_hol or is_anti):
                    continue
                rem = [edges[k] for k in range(len(edges)) if k not in comb]
                if not rem:
                    continue
                ns = sp.Matrix([list(ev) for ev, _, _ in rem]).nullspace()
                if len(ns) == ns_all_dim + 1:
                    for cand in ns:
                        lcm_d = sp.ilcm(*[x.q for x in cand])
                        u = [int(x * lcm_d) for x in cand]
                        g = math.gcd(*[abs(x) for x in u])
                        u = [x // g for x in u]
                        dots = [sum(u[t] * ev[t] for t in range(L)) for ev, _, _ in sub]
                        if all(abs(d) == 1 for d in dots):
                            return (m_size, comb, is_hol, u, dots, rem)
        return None

    @staticmethod
    def reduce_all(terms, max_steps=16):
        one_loop = defaultdict(lambda: sp.Integer(0))
        irred = defaultdict(lambda: sp.Integer(0))
        queue = list(terms)
        for _ in range(max_steps):
            if not queue:
                break
            next_q_map = defaultdict(lambda: sp.Integer(0))
            for coeff, edges in queue:
                coeff, edges = MGFEngineV3.normalize_term(coeff, edges)
                if coeff == 0:
                    continue
                if not edges:
                    one_loop[(0, 0)] += coeff
                    continue
                if len(edges) == 1:
                    one_loop[(edges[0][1], edges[0][2])] += coeff
                    continue
                if sum(a + b for _, a, b in edges) % 2 == 1:
                    continue
                hit = MGFEngineV3.find_contractible_star(edges)
                if hit is None:
                    irred[edges] += coeff
                    continue
                m_size, comb, is_hol, u, dots, rem = hit
                if m_size == 2:
                    (v1, a1, b1), (v2, a2, b2) = edges[comb[0]], edges[comb[1]]
                    d1, d2 = dots
                    s1 = 1 if d1 > 0 else (-1) ** (a1 + b1)
                    v1n = tuple(x * d1 for x in v1)
                    s2 = 1 if d2 < 0 else (-1) ** (a2 + b2)
                    v2n = tuple(x * (-d2) for x in v2)
                    qvec = tuple(x + y for x, y in zip(v1n, v2n))
                    sdict = S_ab_sym(a1, a2, conj=False) if is_hol else S_ab_sym(b1, b2, conj=True)
                    q_in_rem = any(
                        MGFEngineV3.canon_edge(ev, 0, 0)[1][0] == MGFEngineV3.canon_edge(qvec, 0, 0)[1][0]
                        for ev, _, _ in rem
                    ) if any(qvec) else False
                    for (qh, qa), sval in sdict.items():
                        _, ned = MGFEngineV3.normalize_term(1, rem + [(qvec, qh, qa)])
                        next_q_map[ned] += coeff * s1 * s2 * sval
                    if not q_in_rem and (a1 + b1 + a2 + b2) % 2 == 0 and any(qvec):
                        w_s = a1 + b1 + a2 + b2
                        g_sym = (SYM_G2Sb if not is_hol else SYM_G2S) if w_s == 2 else (SYM_Gb[w_s] if not is_hol else SYM_G[w_s])
                        s0 = ((-1) ** (a2 if is_hol else b2)) * g_sym
                        sub_e = MGFEngineV3.substitute_zero_vec(rem, qvec)
                        if sub_e is not None:
                            _, ned0 = MGFEngineV3.normalize_term(1, sub_e)
                            next_q_map[ned0] += coeff * s1 * s2 * s0
                else:
                    (v1, a1, b1), (v2, a2, b2) = edges[comb[0]], edges[comb[1]]
                    d1, d2 = dots[0], dots[1]
                    s1 = 1 if d1 > 0 else (-1) ** (a1 + b1)
                    p1 = tuple(x * d1 for x in v1)
                    s2 = 1 if d2 > 0 else (-1) ** (a2 + b2)
                    p2 = tuple(x * d2 for x in v2)
                    Delta = tuple(p2[t] - p1[t] for t in range(len(p1)))
                    other = [edges[k] for k in range(len(edges)) if k not in (comb[0], comb[1])]
                    a_use1, a_use2 = (a1, a2) if is_hol else (b1, b2)
                    for j in range(1, a_use1 + 1):
                        cf = ((-1) ** (a_use1 - j)) * math.comb(a_use1 + a_use2 - j - 1, a_use2 - 1)
                        wD = a_use1 + a_use2 - j
                        ed = [(Delta, wD, 0) if is_hol else (Delta, 0, wD), (p1, j, 0) if is_hol else (p1, 0, j)]
                        _, ned = MGFEngineV3.normalize_term(1, other + ed)
                        next_q_map[ned] += coeff * s1 * s2 * sp.Integer(cf)
                    for k in range(1, a_use2 + 1):
                        cf = ((-1) ** a_use1) * math.comb(a_use1 + a_use2 - k - 1, a_use1 - 1)
                        wD = a_use1 + a_use2 - k
                        ed = [(Delta, wD, 0) if is_hol else (Delta, 0, wD), (p2, k, 0) if is_hol else (p2, 0, k)]
                        _, ned = MGFEngineV3.normalize_term(1, other + ed)
                        next_q_map[ned] += coeff * s1 * s2 * sp.Integer(cf)
                    d_in_other = any(
                        MGFEngineV3.canon_edge(ev, 0, 0)[1][0] == MGFEngineV3.canon_edge(Delta, 0, 0)[1][0]
                        for ev, _, _ in other
                    ) if any(Delta) else True
                    if not d_in_other:
                        merged = (p1, a1 + a2, b1 + b2)
                        sub_e = MGFEngineV3.substitute_zero_vec(other + [merged], Delta)
                        if sub_e is not None:
                            _, ned0 = MGFEngineV3.normalize_term(1, sub_e)
                            next_q_map[ned0] += coeff * s1 * s2
            queue = [(sp.simplify(v), k) for k, v in next_q_map.items() if sp.simplify(v) != 0]
        ol_clean = {k: sp.simplify(v) for k, v in one_loop.items() if sp.simplify(v) != 0}
        irr_clean = {k: sp.simplify(v) for k, v in irred.items() if sp.simplify(v) != 0}
        return ol_clean, irr_clean

