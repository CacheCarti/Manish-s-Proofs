"""HOSTILE REFEREE AUDIT PART 2 (Zero project imports!)"""
from fractions import Fraction
from math import factorial, comb

def v_p(f, p):
    if f == 0: return 10**9
    v = 0; n, d = abs(f.numerator), f.denominator
    while n % p == 0: n //= p; v += 1
    while d % p == 0: d //= p; v -= 1
    return v

def m3(x): return (x.numerator * pow(x.denominator, -1, 3)) % 3

def p_mul(A, B, N):
    out = [Fraction(0)] * (N + 1)
    for i in range(N + 1):
        if A[i] == 0: continue
        for j in range(N + 1 - i): out[i + j] += A[i] * B[j]
    return out

def p_inv(A, N):
    inv0 = Fraction(1) / A[0]; inv = [Fraction(0)] * (N + 1); inv[0] = inv0
    for n in range(1, N + 1): inv[n] = -inv0 * sum(A[k] * inv[n - k] for k in range(1, n + 1))
    return inv

def p_exp(A, N):
    out = [Fraction(0)] * (N + 1); out[0] = Fraction(1)
    cur = [Fraction(0)] * (N + 1); cur[0] = Fraction(1)
    for k in range(1, N + 1):
        cur = p_mul(cur, A, N); fac = Fraction(1, factorial(k))
        for n in range(N + 1): out[n] += fac * cur[n]
    return out

def p_comp(A, B, N):
    out = [Fraction(0)] * (N + 1); cur = [Fraction(0)] * (N + 1); cur[0] = Fraction(1)
    for k in range(N + 1):
        if A[k] != 0:
            for n in range(N + 1): out[n] += A[k] * cur[n]
        if k < N: cur = p_mul(cur, B, N)
    return out

def p_rev(Q, N):
    Z = [Fraction(0)] * (N + 1); Z[1] = Fraction(1)
    for n in range(2, N + 1): Z[n] = -p_comp(Q, Z, n)[n]
    return Z

CY14 = [
    ("01 Quintic",    [(1,5),(2,5),(3,5),(4,5)],    3125,    [5],       [1,1,1,1,1]),
    ("02 CI(2,4)",    [(1,2),(1,2),(1,4),(3,4)],    1024,    [2,4],     [1,1,1,1,1,1]),
    ("03 CI(3,3)",    [(1,3),(1,3),(2,3),(2,3)],    729,     [3,3],     [1,1,1,1,1,1]),
    ("04 CI(2,2,3)",  [(1,2),(1,2),(1,3),(2,3)],    432,     [2,2,3],   [1,1,1,1,1,1,1]),
    ("05 CI(2,2,2,2)",[(1,2),(1,2),(1,2),(1,2)],    256,     [2,2,2,2], [1,1,1,1,1,1,1,1]),
    ("06 Sextic X6",  [(1,6),(1,3),(2,3),(5,6)],    11664,   [6],       [1,1,1,1,2]),
    ("07 Octic X8",   [(1,8),(3,8),(5,8),(7,8)],    65536,   [8],       [1,1,1,1,4]),
    ("08 X10",        [(1,10),(3,10),(7,10),(9,10)],800000,  [10],      [1,1,1,2,5]),
    ("09 X4,3",       [(1,4),(1,3),(2,3),(3,4)],    1728,    [3,4],     [1,1,1,1,1,2]),
    ("10 X6,2",       [(1,6),(1,2),(1,2),(5,6)],    6912,    [2,6],     [1,1,1,1,1,3]),
    ("11 X4,4",       [(1,4),(1,4),(3,4),(3,4)],    4096,    [4,4],     [1,1,1,1,2,2]),
    ("12 X6,4",       [(1,6),(1,4),(3,4),(5,6)],    27648,   [4,6],     [1,1,1,2,2,3]),
    ("13 X6,6",       [(1,6),(1,6),(5,6),(5,6)],    186624,  [6,6],     [1,1,2,2,3,3]),
    ("14 X2,12",      [(1,12),(5,12),(7,12),(11,12)],2985984,[2,12],    [1,1,1,1,4,6]),
]

def get_F(als_tups, C, N):
    als = [Fraction(a, b) for a, b in als_tups]
    F = [[Fraction(0)] * (N + 1) for _ in range(4)]
    for n in range(N + 1):
        poly = [Fraction(C**n), Fraction(0), Fraction(0), Fraction(0)]
        for k in range(n):
            for a in als:
                out = [Fraction(0)] * 4
                for i in range(4):
                    out[i] += poly[i] * (a + k)
                    if i + 1 < 4: out[i + 1] += poly[i]
                poly = out
            for _ in range(4):
                inv0 = Fraction(1, 1 + k); out = [Fraction(0)] * 4; out[0] = poly[0] * inv0
                for i in range(1, 4): out[i] = poly[i] * inv0 - inv0 * out[i - 1]
                poly = out
        for j in range(4): F[j][n] = poly[j]
    return F


M_B = 130
B = [Fraction(0)] * (M_B + 1); B[0] = Fraction(1)
for m in range(1, M_B + 1):
    if m > 1 and m % 2 == 1: continue
    B[m] = -sum(comb(m + 1, k) * B[k] for k in range(m)) / (m + 1)

def run_attack_1B(r_pow):
    N_z = 6; N_M = 16; C = 3125
    F = get_F([(1,5),(2,5),(3,5),(4,5)], C, N_z)
    c1, b1 = Fraction(120), Fraction(1250)
    R1 = [Fraction(0)] * (N_M + 1); R1[0] = c1; R1[1] = 2 * (-4 * c1 + b1)
    for M in range(2, N_M + 1):
        R1[M] = (2**M) * ((-1)**M) * (c1 * comb(M + 3, 3) - b1 * comb(M + 1, 2) + C * (M - 1))
    logP0 = [Fraction(0)] * (N_M + 1)
    for m in range(3, N_M + 1, 2):
        n_b = (2**r_pow) - (m - 1)
        zm = -(1 - Fraction(2**(n_b - 1))) * B[n_b] / n_b
        logP0[m] = -zm * Fraction(5**m - 5, m) * (2**m)
    P0 = p_exp(logP0, N_M); P1 = p_mul(R1, P0, N_M)
    NW = 3
    den_w = p_inv([Fraction(1), Fraction(-3125), Fraction(0), Fraction(0)], NW)
    R4_w = [[Fraction(0)] + [c * den_w[k] for k in range(NW)] for c in (120, 1250, 4375, 6250)]
    th_pows = []
    cur = [[Fraction(1 if (r == 0 and k == 0) else 0) for k in range(NW + 1)] for r in range(4)]
    for M in range(N_M + 1):
        th_pows.append(cur)
        nxt = [[Fraction(0)] * (NW + 1) for _ in range(4)]
        for r in range(4):
            for k in range(NW + 1): nxt[r][k] += k * cur[r][k]
            if r < 3:
                for k in range(NW + 1): nxt[r + 1][k] += cur[r][k]
            else:
                for j in range(4):
                    pr = p_mul(cur[3], R4_w[j], NW)
                    for k in range(NW + 1): nxt[j][k] += pr[k]
        cur = nxt
    A_P2 = [[Fraction(0)] * (N_z + 1) for _ in range(4)]
    for M in range(N_M + 1):
        for j in range(4):
            for k in range(NW + 1):
                if 2 * k <= N_z: A_P2[j][2 * k] += P0[M] * th_pows[M][j][k] / (2**j)
                if 2 * k + 1 <= N_z: A_P2[j][2 * k + 1] += P1[M] * th_pows[M][j][k] / (2**j)
    U = [[[Fraction(0)] * (N_z + 1) for _ in range(4)] for _ in range(4)]
    U[0] = [F[j][:] for j in range(4)]
    for r in range(1, 4):
        for j in range(4): U[r][j] = [n * U[r-1][j][n] + (U[r-1][j-1][n] if j > 0 else 0) for n in range(N_z + 1)]
    Up = [[[U[i][j][n // 2] if n % 2 == 0 else Fraction(0) for n in range(N_z + 1)] for j in range(4)] for i in range(4)]
    Up_inv = [[[Fraction(1 if (i == j and n == 0) else 0) for n in range(N_z + 1)] for j in range(4)] for i in range(4)]
    for n in range(1, N_z + 1):
        for i in range(4):
            for j in range(4):
                Up_inv[i][j][n] = -sum(Up[i][k][m] * Up_inv[k][j][n - m] for k in range(4) for m in range(1, n + 1))
    a3_val = P0[3] / 8
    print(f"=== ATTACK 1B-HIGH (r={r_pow}, 2^r={2**r_pow}) ===")
    for j in range(4):
        Aj_t = [Fraction(0)] * (N_z + 1)
        for i in range(4):
            pr = p_mul(U[0][i], Up_inv[i][j], N_z)
            for n in range(N_z + 1): Aj_t[n] += (2**i) * pr[n] / (2**j)
        if j == 3:
            sh = p_mul(F[0], Up_inv[3][3], N_z)
            for n in range(N_z + 1): Aj_t[n] += a3_val * sh[n]
        print(f"  j={j}: v_2(diff)[0..6] = {[v_p(A_P2[j][n] - Aj_t[n], 2) for n in range(N_z + 1)]}")

run_attack_1B(6)
run_attack_1B(7)

# ATTACK 2 (Phase 2, p=3): Verify 3*A_3^{ex}(z) == A_0(z)*(u + h(z)^3)/w(z)^3 (mod 3) on ALL 14 CY3s!
# ATTACK 3 (Phase 3, p=2): Verify v_2(xi(z)) and v_2(K-1) and v_2(a3*(...)) on ALL 14 CY3s!
print("\n=== ATTACK 2 (p=3 ALL 14) & ATTACK 3 (p=2 ALL 14) ===")
N = 12
ok2_all = True; ok3_all = True
for name, als_tups, C, ds, ws in CY14:
    F = get_F(als_tups, C, N)
    F0_inv = p_inv(F[0], N)
    r1 = p_mul(F[1], F0_inv, N); r2 = p_mul(F[2], F0_inv, N)
    E = p_exp(r1, N); Q = [Fraction(0)] + E[:N]; Z = p_rev(Q, N)
    V2 = p_comp([r2[i] - p_mul(r1, r1, N)[i] / 2 for i in range(N + 1)], Z, N)
    K = [Fraction(1)] + [n * n * V2[n] for n in range(1, N + 1)]
    cd = sum(d**3 for d in ds) - sum(w**3 for w in ws)
    # p = 3 check:
    u3 = (-(cd // 3)) % 3 if cd % 9 != 0 else 0
    Q3 = p_mul(p_mul(Q, Q, N), Q, N); z_sig3 = p_comp(Z, Q3, N)
    u_rat3 = [z_sig3[n + 3] if n + 3 <= N else Fraction(0) for n in range(N + 1)]
    h3 = [(u_rat3[n] - (1 if n == 0 else 0)) / 3 for n in range(N + 1)]
    th_zs3 = [n * z_sig3[n] for n in range(N + 1)]
    w3 = [x / 3 for x in p_mul([th_zs3[n + 3] if n + 3 <= N else Fraction(0) for n in range(N + 1)], p_inv(u_rat3, N), N)]
    F0_z3 = [F[0][n // 3] if n % 3 == 0 else Fraction(0) for n in range(N + 1)]
    A0_z = p_mul(F[0], p_inv(F0_z3, N), N)
    h3_3 = p_mul(p_mul(h3, h3, N), h3, N); w3_3 = p_mul(p_mul(w3, w3, N), w3, N)
    lhs_p3 = p_mul(A0_z, p_mul([(u3 if n == 0 else 0) + h3_3[n] for n in range(N + 1)], p_inv(w3_3, N), N), N)
    g = [Z[n + 1] if n + 1 <= N else Fraction(0) for n in range(N + 1)]
    thz_z = p_mul([(n + 1) * g[n] for n in range(N + 1)], p_inv(g, N), N)
    thz_z_3 = p_mul(p_mul(thz_z, thz_z, N), thz_z, N)
    K_q3 = [K[n // 3] if n % 3 == 0 else Fraction(0) for n in range(N + 1)]
    F0_q = p_comp(F[0], Z, N); F0_q3 = [F0_q[n // 3] if n % 3 == 0 else Fraction(0) for n in range(N + 1)]
    rhs_p3 = p_comp(p_mul(p_mul(F0_q, p_inv(F0_q3, N), N), p_mul(thz_z_3, p_inv(K_q3, N), N), N), Q, N)
    p3_ok = all(m3(lhs_p3[n]) == (u3 * m3(rhs_p3[n])) % 3 for n in range(N - 2))
    # p = 2 check:
    Q2 = p_mul(Q, Q, N); z_sig2 = p_comp(Z, Q2, N)
    u_rat2 = [z_sig2[n + 2] if n + 2 <= N else Fraction(0) for n in range(N + 1)]
    v2_xi = min(v_p(u_rat2[n], 2) for n in range(1, N - 1))
    v2_a3 = v_p(Fraction(cd), 2) - 2
    p2_ok = (v2_a3 >= 1 and v2_xi >= 2) or (v2_a3 < 1 and v2_a3 + v2_xi - 1 >= 1)
    if not p3_ok: ok2_all = False
    if not p2_ok: ok3_all = False
    print(f"  {name:15s} | p=3 ex-id:{str(p3_ok):5s} | p=2 v2(a3)={v2_a3:2d} v2(xi)={v2_xi:2d} lift_ok:{p2_ok}")
print("ATTACK 2 ALL 14 PASS:", ok2_all, "| ATTACK 3 ALL 14 PASS:", ok3_all)
