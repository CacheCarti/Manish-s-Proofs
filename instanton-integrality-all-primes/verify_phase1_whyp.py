from fractions import Fraction
from math import factorial, lcm
from collections import defaultdict
import sys
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from probe_14_cy3 import RAW14, minimal_C, v_p

def true_F1_exact(idx):
    name, nums, dens, _ = RAW14[idx]
    als = [Fraction(a, b) for a, b in zip(nums, dens)]
    C = minimal_C(als)
    poly = [Fraction(C), Fraction(0), Fraction(0), Fraction(0)]
    for a in als:
        out = [Fraction(0)]*4
        for i in range(4):
            out[i] += poly[i]*a
            if i+1 < 4: out[i+1] += poly[i]
        poly = out
    for _ in range(4):
        out = [Fraction(0)]*4; out[0] = poly[0]
        for i in range(1, 4): out[i] = poly[i] - out[i-1]
        poly = out
    return name, poly

def poly_mul(p1, p2):
    out = [Fraction(0)]*(len(p1)+len(p2)-1)
    for i, a in enumerate(p1):
        for j, b in enumerate(p2): out[i+j] += a*b
    return out

def poly_div_exact(num, den):
    num = list(num); den = list(den)
    while len(den) > 1 and den[-1] == 0: den.pop()
    while len(num) > 1 and num[-1] == 0: num.pop()
    q = [Fraction(0)]*(len(num) - len(den) + 1)
    for i in range(len(q) - 1, -1, -1):
        c = num[i + len(den) - 1] / den[-1]; q[i] = c
        for j in range(len(den)): num[i + j] -= c * den[j]
    assert all(x == 0 for x in num), f'Rem {num}/{den}'
    return q

def test_whyp_exact(idx, ws, p, max_k=4):
    d = 1 + sum(ws)
    w1, w2, w3, w4 = ws
    L = lcm(w1, w2, w3, w4)
    m1, m2, m3, m4 = L//w1, L//w2, L//w3, L//w4

    def red_general(k, e, a):
        s_pos = sum(x for x in e if x > 0)
        s_neg = sum(-x for x in e if x < 0)
        m_end = k - a - s_pos + s_neg
        assert m_end >= 0, f'm_end={m_end} < 0 for k={k}, e={e}, a={a}'
        num = [Fraction(1)]
        for t in range(1, m_end + 1): num = poly_mul(num, [Fraction(t), Fraction(d)])
        for r in range(a): num = poly_mul(num, [Fraction(-r), Fraction(1)])
        for wi, ei in zip(ws, e):
            if ei > 0:
                for j in range(ei): num = poly_mul(num, [Fraction(-j), Fraction(wi)])
        den = [Fraction(1)]
        for wi, ei in zip(ws, e):
            if ei < 0:
                for s in range(1, -ei + 1): den = poly_mul(den, [Fraction(s), Fraction(wi)])
        q = poly_div_exact(num, den)
        assert all(c.denominator == 1 for c in q), f'Non-int {q}'
        return q

    def mul_ex(A, B):
        out = defaultdict(int)
        for (a1,a2,a3,a4,b1), v1 in A.items():
            for (c1,c2,c3,c4,b2), v2 in B.items():
                g1,g2,g3,g4,b = a1+c1, a2+c2, a3+c3, a4+c4, b1+b2
                mx = 0
                if g1 < 0:
                    t = -g1*m1
                    if t > mx: mx = t
                if g2 < 0:
                    t = -g2*m2
                    if t > mx: mx = t
                if g3 < 0:
                    t = -g3*m3
                    if t > mx: mx = t
                if g4 < 0:
                    t = -g4*m4
                    if t > mx: mx = t
                if b*L - mx <= L:
                    out[(g1,g2,g3,g4,b)] += v1*v2
        return {k: v for k, v in out.items() if v != 0}

    def C_p(A):
        out = defaultdict(int)
        for (a1,a2,a3,a4,b), v in A.items():
            if a1%p==0 and a2%p==0 and a3%p==0 and a4%p==0:
                out[(a1//p, a2//p, a3//p, a4//p, b)] += v
        return {k: v for k, v in out.items() if v != 0}

    f = {(0,0,0,0,0): 1, (1,0,0,0,0): -1, (0,1,0,0,0): -1, (0,0,1,0,0): -1, (0,0,0,1,0): -1, (-w1,-w2,-w3,-w4,1): -1}
    fp_1 = {(0,0,0,0,0): 1}
    for _ in range(p - 1): fp_1 = mul_ex(fp_1, f)
    fp = mul_ex(fp_1, f)
    fsig = {(0,0,0,0,0): 1, (p,0,0,0,0): -1, (0,p,0,0,0): -1, (0,0,p,0,0): -1, (0,0,0,p,0): -1, (-p*w1,-p*w2,-p*w3,-p*w4,p): -1}
    G = defaultdict(int, fsig)
    for k, v in fp.items(): G[k] -= v
    G = {k: v // p for k, v in G.items() if v != 0}
    name, F1_true = true_F1_exact(idx)
    print(f'\n=== {name} ws={ws} d={d} at p={p} ===', flush=True)
    cur = fp_1
    tot = [[Fraction(0), Fraction(0)] for _ in range(4)]
    for k in range(max_k + 1):
        if k > 0: cur = mul_ex(cur, G)
        Qk = C_p(cur)
        pref = Fraction(p**k, factorial(k))
        for (e1,e2,e3,e4,b), v in Qk.items():
            a = b // p
            c = b - p * a
            if c not in (0, 1): continue
            e_shift = (e1 + a*w1, e2 + a*w2, e3 + a*w3, e4 + a*w4)
            poly = red_general(k, e_shift, a)
            for j in range(min(4, len(poly))): tot[j][c] += pref * v * poly[j]
        a3_est = tot[3][0] / (p**3)
        diffs = [v_p(tot[j][1]/(p**j) - (F1_true[j] + (a3_est*F1_true[0] if j==3 else 0)), p) for j in range(4)]
        print(f'  k={k}: v_{p}(A_j[1]-TRUE)={diffs} | alpha_j v_{p}={[v_p(tot[j][0]/(p**j), p) for j in range(4)]}', flush=True)

test_whyp_exact(5, (1,1,1,2), 5, max_k=4)  # X6 at p=5
test_whyp_exact(6, (1,1,1,4), 5, max_k=4)  # X8 at p=5
test_whyp_exact(7, (1,1,2,5), 5, max_k=4)  # X10 at p=5
