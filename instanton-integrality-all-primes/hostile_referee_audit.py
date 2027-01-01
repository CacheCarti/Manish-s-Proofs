"""HOSTILE REFEREE INDEPENDENT AUDIT (Zero imports from project files!)"""
from fractions import Fraction
from math import factorial, comb

def v_p(f, p):
    if f == 0: return 10**9
    v = 0; n, d = abs(f.numerator), f.denominator
    while n % p == 0: n //= p; v += 1
    while d % p == 0: d //= p; v -= 1
    return v

def p_mul(A, B, N):
    out = [Fraction(0)] * (N + 1)
    for i in range(N + 1):
        if A[i] == 0: continue
        for j in range(N + 1 - i): out[i + j] += A[i] * B[j]
    return out

def p_inv(A, N):
    inv0 = Fraction(1) / A[0]
    inv = [Fraction(0)] * (N + 1); inv[0] = inv0
    for n in range(1, N + 1):
        inv[n] = -inv0 * sum(A[k] * inv[n - k] for k in range(1, n + 1))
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

M_B = 100
B = [Fraction(0)] * (M_B + 1); B[0] = Fraction(1)
for m in range(1, M_B + 1):
    if m > 1 and m % 2 == 1: continue
    B[m] = -sum(comb(m + 1, k) * B[k] for k in range(m)) / (m + 1)

def zeta_p_odd(p, m):
    r = 1
    while 1 - m + (p - 1) * (p**(r + 1)) <= M_B: r += 1
    n = 1 - m + (p - 1) * (p**r)
    return -(1 - Fraction(p**(n - 1))) * B[n] / n

# ATTACK 1B: P_2 mod L^sig vs TRUE A_0..A_3(z) UP TO z^6 ON QUINTIC AT p = 2!
print("=== ATTACK 1B: P_2 (mod L^sig) VS TRUE A_0..A_3(z) ON QUINTIC AT p=2 (z^0..z^6) ===")
N_z = 6; N_M = 14; C = 3125
als = [Fraction(1,5), Fraction(2,5), Fraction(3,5), Fraction(4,5)]
F = [[Fraction(0)] * (N_z + 1) for _ in range(4)]
for n in range(N_z + 1):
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

c1 = Fraction(120); b1 = Fraction(1250)
R1 = [Fraction(0)] * (N_M + 1); R1[0] = c1; R1[1] = 2 * (-4 * c1 + b1)
for M in range(2, N_M + 1):
    R1[M] = (2**M) * ((-1)**M) * (c1 * comb(M + 3, 3) - b1 * comb(M + 1, 2) + C * (M - 1))
logP0 = [Fraction(0)] * (N_M + 1)
for m in range(3, N_M + 1, 2): logP0[m] = -zeta_p_odd(2, m) * Fraction(5**m - 5, m) * (2**m)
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

A_from_P2 = [[Fraction(0)] * (N_z + 1) for _ in range(4)]
for M in range(N_M + 1):
    for j in range(4):
        for k in range(NW + 1):
            if 2 * k <= N_z: A_from_P2[j][2 * k] += P0[M] * th_pows[M][j][k] / (2**j)
            if 2 * k + 1 <= N_z: A_from_P2[j][2 * k + 1] += P1[M] * th_pows[M][j][k] / (2**j)

U = [[[Fraction(0)] * (N_z + 1) for _ in range(4)] for _ in range(4)]
U[0] = [F[j][:] for j in range(4)]
for r in range(1, 4):
    for j in range(4):
        U[r][j] = [n * U[r-1][j][n] + (U[r-1][j-1][n] if j > 0 else 0) for n in range(N_z + 1)]
Up = [[[U[i][j][n // 2] if n % 2 == 0 else Fraction(0) for n in range(N_z + 1)] for j in range(4)] for i in range(4)]
Up_inv = [[[Fraction(1 if (i == j and n == 0) else 0) for n in range(N_z + 1)] for j in range(4)] for i in range(4)]
for n in range(1, N_z + 1):
    for i in range(4):
        for j in range(4):
            Up_inv[i][j][n] = -sum(Up[i][k][m] * Up_inv[k][j][n - m] for k in range(4) for m in range(1, n + 1))

a3_val = P0[3] / 8
for j in range(4):
    Aj_true = [Fraction(0)] * (N_z + 1)
    for i in range(4):
        pr = p_mul(U[0][i], Up_inv[i][j], N_z)
        for n in range(N_z + 1): Aj_true[n] += (2**i) * pr[n] / (2**j)
    if j == 3:
        sh = p_mul(F[0], Up_inv[3][3], N_z)
        for n in range(N_z + 1): Aj_true[n] += a3_val * sh[n]
    diffs = [v_p(A_from_P2[j][n] - Aj_true[n], 2) for n in range(N_z + 1)]
    print(f"  j={j}: v_2(P2_mod_L - TRUE)[z^0..z^6] = {diffs} (min={min(diffs)})")

# ==============================================================================
# ATTACK 4A: Can R_r(th1, th2) have a 1/p POLE on 2-param CY3s at p >= 5?!
# Test (i) P^4_{1,1,1,6,9}[18] at p = 5, 7 (has L_5 = 3*n1 -> L_5(r) up to 3*(p-1)!)
# Test (ii) P^4_{1,1,2,2,6}[12] (d = (6,0), l = (0,1),(0,1),(1,0),(1,0),(3,0),(1,-2)) at p = 5, 7
# Test (iii) Smooth toric blowup CY3 with L_i = n1 + n2:
#            Bl_pt P^4 anticanonical hypersurface!
#            Mori cone: l^(1) = (-5; 1, 1, 1, 1, 0, 1), l^(2) = (-3; 0, 0, 0, 0, 1, 2)?
#            Check Bl_pt P^4: rays e1,e2,e3,e4, -(e1+e2+e3+e4), +(e1+e2+e3+e4)? Wait:
#            Standard Bl_pt P^4: exceptional divisor E with charge (-1; 0,0,0,0,1,-1)?
#            Exact Mori cone of Bl_pt P^4 (CY3 hypersurface in Bl_pt P^4, H^3=5, E^3=1, -K = 5H - 3E):
#              C_1 = line in E (~P^3): H.C1=0, E.C1=-1 -> no, line through pt: l^(1) = (-2; 0,0,0,0, 1, 1)?
#              Wait: take P^1-bundle over P^3: P(O + O(2)) -> rays: e1,e2,e3, -(e1+e2+e3)+2e4, e4, -e4.
#              Linear relations:
#                l^(1) = (-4; 1, 1, 1, 1, -2, 0)  [no, sum = 2, wait: (-2; 1,1,1,1,-2,0) -> sum = 2]
#                l^(2) = (-2; 0, 0, 0, 0, 1, 1)   [sum = 2]
#              Take P(O + O(1)) over P^3 (Bl_pt P^4!):
#                l^(1) = (-3; 1, 1, 1, 1, -1, 0)  [sum = 3! Wait: D = 3*n1 + 2*n2!]
#                l^(2) = (-2; 0, 0, 0, 0, 1, 1)   [sum = 2!]
#              Check c_{n1,n2} = (3*n1 + 2*n2)! / ((n1!)^4 * (n2 - n1)! * n2!) -> L_5 = n2 - n1 (can be < 0), ALL coeffs <= 1!
#              What about a 2-param CY3 WITH L_i = n1 + n2?!
#              Take P(O + O(1)) with flipped basis: n2' = n2 - n1 >= 0 -> n2 = n1 + n2'!
#              Then: D = 5*n1 + 2*n2',  L = (n1, n1, n1, n1, n2', n1 + n2')!!
#              CHECK CY CONDITION: 5*n1 + 2*n2' = 4*n1 + n2' + (n1 + n2')!  EXACT!!
#              AND L_6 = n1 + n2' HAS POSITIVE CHARGE (1, 1), SO AT r1 = p-1, r2 = p-1: L_6(r) = 2p - 2 >= p!!
# ==============================================================================
print("\n=== ATTACK 4A: CHECK R_r(th1, th2) FOR 1/p POLES AT p = 5, 7 ===")
def p2_mul(A, B, M=4):
    out = {}
    for (i1,j1), v1 in A.items():
        for (i2,j2), v2 in B.items():
            if i1+j1+i2+j2 <= M:
                k = (i1+i2, j1+j2); out[k] = out.get(k, Fraction(0)) + v1*v2
    return {k: v for k, v in out.items() if v != 0}

def p2_inv(A, M=4):
    i0 = Fraction(1) / A[(0,0)]; inv = {(0,0): i0}
    for tot in range(1, M+1):
        for i in range(tot+1):
            j = tot - i; s = Fraction(0)
            for (a,b), va in A.items():
                if (a,b) != (0,0) and a <= i and b <= j: s += va * inv.get((i-a,j-b), Fraction(0))
            if s != 0: inv[(i,j)] = -s * i0
    return inv

def test_Rr_poles(name, d_forms, l_forms, primes=(5, 7)):
    for p in primes:
        min_v = 10**9; worst_r = None
        for r1 in range(p):
            for r2 in range(p):
                if r1 == 0 and r2 == 0: continue
                num = {(0,0): Fraction(1)}
                for d1, d2 in d_forms:
                    for k in range(1, d1*r1 + d2*r2 + 1):
                        num = p2_mul(num, {(0,0): Fraction(k), (1,0): Fraction(p*d1), (0,1): Fraction(p*d2)})
                den = {(0,0): Fraction(1)}
                for l1, l2 in l_forms:
                    cnt = l1*r1 + l2*r2
                    if cnt >= 0:
                        for k in range(1, cnt + 1):
                            den = p2_mul(den, {(0,0): Fraction(k), (1,0): Fraction(p*l1), (0,1): Fraction(p*l2)})
                    else:
                        for k in range(0, -cnt):
                            num = p2_mul(num, {(0,0): Fraction(-k), (1,0): Fraction(p*l1), (0,1): Fraction(p*l2)})
                Rr = p2_mul(num, p2_inv(den))
                for (i,j), val in Rr.items():
                    vv = v_p(val, p) - (i + j)
                    if vv < min_v: min_v = vv; worst_r = (r1, r2, i, j, val)
        print(f"  {name:28s} p={p}: min v_p(R_r in Z_p[[p*th]]) = {min_v:3d} | worst={worst_r}")

test_Rr_poles("P^4_{1,1,1,6,9}[18]", [(6,0)], [(0,1),(0,1),(0,1),(2,0),(3,0),(1,-3)], (5, 7))
test_Rr_poles("Bl_pt P^4 (L_6 = n1+n2')", [(5,2)], [(1,0),(1,0),(1,0),(1,0),(0,1),(1,1)], (5, 7))

# ==============================================================================
# ATTACK 4B: TEST THE NORMAL-ORDERING POLE BUG IN PHASE 4's ZERO-PF MASTER IDENTITY AT p = 5!!
# Take 1-parameter Quintic at p = 5 (where we know EVERYTHING exactly!) and check:
#   In P_5(th_{z^5}) = P^{(0)}(th_{z^5}) + sum_{r=1}^4 z^r R_r(th_{z^5}) P^{(0)}(th_{z^5}),
#   WITHOUT reducing mod L^sig, rewrite P^{(0)}(th_{z^5}) = sum c_M (th_z)^M in q-coords:
#     th_z = M(q) * th_q  where M(q) = z / (theta_q z) = 1 + 770*q + ...
#   Compute the ACTUAL normal-ordered coeff C_3(q) of th_q^3 from the M=5 term:
#     c_5 * (M(q) * th_q)^5  where c_5 = [th_z^5] P^{(0)}(th_z / 5) = -(zeta_5(5)/5) * (5^5 - 5)!!
#   WAIT A SECOND!! CHECK v_5(c_5) ON QUINTIC vs ON CI(2,4) (where 5 !| (d^5 - w^5)!!) AT p = 5!!
# ==============================================================================
print("\n=== ATTACK 4B: NORMAL-ORDERING POLE CHECK IN PHASE 4 ZERO-PF MASTER IDENTITY AT p = 5 ===")
z5_5 = zeta_p_odd(5, 5)
print(f"  v_5(zeta_5(5)) = {v_p(z5_5, 5)},  v_5(zeta_5(5)/5) = {v_p(z5_5 / 5, 5)}")
for name, d5_w5 in [
    ("Quintic (5^5 - 5)", 5**5 - 5),
    ("CI(2,4) (2^5 + 4^5 - 6)", 2**5 + 4**5 - 6),
    ("P^4_{1,1,2,2,2}[8] (4^5 - 4)", 4**5 - 4),
    ("P^4_{1,1,1,6,9}[18] (6^5 - 2^5 - 3^5 - 1)", 6**5 - 2**5 - 3**5 - 1),
    ("Bl_pt P^4 (5^5 - 5)", 5**5 - 5),
]:
    c5 = -(z5_5 / 5) * d5_w5
    print(f"  {name:42s}: d^5-w^5 = {d5_w5:6d} (v_5={v_p(Fraction(d5_w5),5)}) | v_5(c_5) = {v_p(c5, 5)}")
