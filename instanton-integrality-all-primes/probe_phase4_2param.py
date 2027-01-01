"""Phase 4A Live Diagnostic: 2-Parameter Batyrev-Borisov CY3s."""
from fractions import Fraction
from math import factorial, gcd

def v_p(f, p):
    if f == 0: return 10**9
    v = 0; n, d = abs(f.numerator), f.denominator
    while n % p == 0: n //= p; v += 1
    while d % p == 0: d //= p; v -= 1
    return v

def mobius(n):
    if n == 1: return 1
    p, cnt = 2, 0
    while p * p <= n:
        if n % p == 0:
            n //= p; cnt += 1
            if n % p == 0: return 0
        p += 1
    if n > 1: cnt += 1
    return -1 if cnt % 2 else 1

JET_MONS = [(0,0), (1,0), (0,1), (2,0), (1,1), (0,2), (3,0), (2,1), (1,2), (0,3)]
JET_IDX = {m: i for i, m in enumerate(JET_MONS)}

def j_mul(a, b):
    out = [Fraction(0)] * 10
    for i, (x1, y1) in enumerate(JET_MONS):
        if a[i] == 0: continue
        for j, (x2, y2) in enumerate(JET_MONS):
            if b[j] == 0: continue
            if x1 + x2 + y1 + y2 <= 3:
                out[JET_IDX[(x1 + x2, y1 + y2)]] += a[i] * b[j]
    return out

def j_inv(a):
    inv0 = Fraction(1) / a[0]
    u = [Fraction(0)] + [-a[i] * inv0 for i in range(1, 10)]
    u2 = j_mul(u, u); u3 = j_mul(u2, u)
    out = [Fraction(1)] + [u[i] + u2[i] + u3[i] for i in range(1, 10)]
    return [x * inv0 for x in out]

def poch_jet(c1, c2, M):
    cur = [Fraction(0)] * 10; cur[0] = Fraction(1)
    for k in range(1, M + 1):
        fac = [Fraction(0)] * 10
        fac[0] = Fraction(k); fac[1] = Fraction(c1); fac[2] = Fraction(c2)
        cur = j_mul(cur, fac)
    return cur

def inv_poch_jet(c1, c2, M):
    if M >= 0: return j_inv(poch_jet(c1, c2, M))
    cur = [Fraction(0)] * 10; cur[0] = Fraction(1)
    for k in range(0, -M):
        fac = [Fraction(0)] * 10
        fac[0] = Fraction(-k); fac[1] = Fraction(c1); fac[2] = Fraction(c2)
        cur = j_mul(cur, fac)
    return cur

def compute_2param_cy3(name, d_forms, l_forms, kappa, D_max=6):
    C_jet = {}
    for n1 in range(D_max + 1):
        for n2 in range(D_max + 1 - n1):
            jet = [Fraction(0)] * 10; jet[0] = Fraction(1)
            for d1, d2 in d_forms: jet = j_mul(jet, poch_jet(d1, d2, d1 * n1 + d2 * n2))
            for l1, l2 in l_forms: jet = j_mul(jet, inv_poch_jet(l1, l2, l1 * n1 + l2 * n2))
            if any(x != 0 for x in jet): C_jet[(n1, n2)] = jet

    def s_mul(A, B):
        out = {}
        for (a1, a2), va in A.items():
            for (b1, b2), vb in B.items():
                if a1 + b1 + a2 + b2 <= D_max:
                    k = (a1 + b1, a2 + b2)
                    out[k] = out.get(k, Fraction(0)) + va * vb
        return {k: v for k, v in out.items() if v != 0}

    def s_inv(A):
        inv = {(0, 0): Fraction(1)}
        for tot in range(1, D_max + 1):
            for n1 in range(tot + 1):
                n2 = tot - n1; s = Fraction(0)
                for (a1, a2), va in A.items():
                    if (a1, a2) != (0, 0) and a1 <= n1 and a2 <= n2:
                        s += va * inv.get((n1 - a1, n2 - a2), Fraction(0))
                if s != 0: inv[(n1, n2)] = -s
        return inv

    def s_exp(A):
        out = {(0, 0): Fraction(1)}; cur = {(0, 0): Fraction(1)}
        for k in range(1, D_max + 1):
            cur = s_mul(cur, A); fac = Fraction(1, factorial(k))
            for key, val in cur.items(): out[key] = out.get(key, Fraction(0)) + fac * val
        return {k: v for k, v in out.items() if v != 0}

    def s_comp(S, Z1, Z2):
        p1 = [{(0, 0): Fraction(1)}]; p2 = [{(0, 0): Fraction(1)}]
        for _ in range(D_max):
            p1.append(s_mul(p1[-1], Z1)); p2.append(s_mul(p2[-1], Z2))
        out = {}
        for (a1, a2), v in S.items():
            if v == 0: continue
            prod = s_mul(p1[a1], p2[a2])
            for k, pv in prod.items(): out[k] = out.get(k, Fraction(0)) + v * pv
        return {k: v for k, v in out.items() if v != 0}

    F0 = {k: j[0] for k, j in C_jet.items() if j[0] != 0}
    F0_inv = s_inv(F0)
    tau1 = s_mul({k: j[1] for k, j in C_jet.items() if j[1] != 0}, F0_inv)
    tau2 = s_mul({k: j[2] for k, j in C_jet.items() if j[2] != 0}, F0_inv)
    E1 = s_exp(tau1); E2 = s_exp(tau2)
    Z1 = {(1, 0): Fraction(1)}; Z2 = {(0, 1): Fraction(1)}
    for _ in range(D_max):
        E1_inv = s_inv(s_comp(E1, Z1, Z2)); E2_inv = s_inv(s_comp(E2, Z1, Z2))
        Z1 = {(k[0] + 1, k[1]): v for k, v in E1_inv.items() if k[0] + k[1] + 1 <= D_max}
        Z2 = {(k[0], k[1] + 1): v for k, v in E2_inv.items() if k[0] + k[1] + 1 <= D_max}

    R = [s_mul({k: j[m] for k, j in C_jet.items() if j[m] != 0}, F0_inv) for m in range(10)]
    t11 = s_mul(tau1, tau1); t12 = s_mul(tau1, tau2); t22 = s_mul(tau2, tau2)
    em = [
        {(0,0): Fraction(1)}, {k: -v for k, v in tau1.items()}, {k: -v for k, v in tau2.items()},
        {k: v/2 for k, v in t11.items()}, t12, {k: v/2 for k, v in t22.items()},
        {k: -v/6 for k, v in s_mul(t11, tau1).items()}, {k: -v/2 for k, v in s_mul(t11, tau2).items()},
        {k: -v/2 for k, v in s_mul(t12, tau2).items()}, {k: -v/6 for k, v in s_mul(t22, tau2).items()},
    ]
    G = [{} for _ in range(10)]
    for i, (x1, y1) in enumerate(JET_MONS):
        for j, (x2, y2) in enumerate(JET_MONS):
            if x1 + x2 + y1 + y2 <= 3:
                m = JET_IDX[(x1 + x2, y1 + y2)]
                for k, v in s_mul(R[i], em[j]).items(): G[m][k] = G[m].get(k, Fraction(0)) + v

    V3_z = {}
    for m_idx, k_key in [(6, (1,1,1)), (7, (1,1,2)), (8, (1,2,2)), (9, (2,2,2))]:
        kv = kappa[k_key]
        if kv == 0: continue
        for k, v in G[m_idx].items(): V3_z[k] = V3_z.get(k, Fraction(0)) + kv * v
    V3_q = s_comp(V3_z, Z1, Z2)

    print(f"\n=== {name} (D_max = {D_max}) ===")
    gv = {}
    for tot in range(1, D_max + 1):
        for d1 in range(tot + 1):
            d2 = tot - d1; g = gcd(d1, d2); val = Fraction(0)
            for k in range(1, g + 1):
                if g % k == 0:
                    val += mobius(k) * (-V3_q.get((d1 // k, d2 // k), Fraction(0)) / 2) / (k**3)
            gv[(d1, d2)] = val
    sample = [(k, gv[k]) for k in [(1,0), (0,1), (1,1), (2,0), (0,2), (2,1), (1,2), (3,0), (2,2)] if k in gv]
    print("  Sample GV n_{d1,d2}:", [(k, int(v) if v.denominator==1 else str(v)) for k, v in sample])
    print("  ALL n_{d1,d2} IN Z?", all(v.denominator == 1 for v in gv.values()))
    for p in (2, 3, 5):
        vs = []
        for (d1, d2), val in V3_q.items():
            if (d1, d2) == (0, 0): continue
            prev = V3_q.get((d1 // p, d2 // p), Fraction(0)) if (d1 % p == 0 and d2 % p == 0) else Fraction(0)
            vs.append(v_p(val - prev / (p**3), p))
        print(f"  p={p}: min v_{p}(psi_3(q1, q2)) = {min(vs)}  (need >= {'1' if p==2 else '0'})")

compute_2param_cy3("P^4_{1,1,2,2,2}[8]", [(4,0)], [(0,1),(0,1),(1,0),(1,0),(1,0),(1,-2)],
                   {(1,1,1): 8, (1,1,2): 4, (1,2,2): 0, (2,2,2): 0}, D_max=6)
compute_2param_cy3("P^4_{1,1,1,6,9}[18]", [(6,0)], [(0,1),(0,1),(0,1),(2,0),(3,0),(1,-3)],
                   {(1,1,1): 9, (1,1,2): 3, (1,2,2): 1, (2,2,2): 0}, D_max=6)
