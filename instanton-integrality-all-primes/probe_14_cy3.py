from fractions import Fraction

RAW14 = [
    ('01 Quintic (1/5,2/5,3/5,4/5)',     [1,2,3,4], [5,5,5,5], 5),
    ('02 CI(2,4) (1/2,1/2,1/4,3/4)',     [1,1,1,3], [2,2,4,4], 8),
    ('03 CI(3,3) (1/3,1/3,2/3,2/3)',     [1,1,2,2], [3,3,3,3], 9),
    ('04 CI(2,2,3) (1/2,1/2,1/3,2/3)',   [1,1,1,2], [2,2,3,3], 12),
    ('05 CI(2,2,2,2) (1/2)^4',           [1,1,1,1], [2,2,2,2], 16),
    ('06 Sextic X6 (1/6,1/3,2/3,5/6)',   [1,1,2,5], [6,3,3,6], 3),
    ('07 Octic X8 (1/8,3/8,5/8,7/8)',    [1,3,5,7], [8,8,8,8], 2),
    ('08 X10 (1/10,3/10,7/10,9/10)',     [1,3,7,9], [10,10,10,10], 1),
    ('09 X4,3 (1/4,1/3,2/3,3/4)',        [1,1,2,3], [4,3,3,4], 6),
    ('10 X6,2 (1/6,1/2,1/2,5/6)',        [1,1,1,5], [6,2,2,6], 4),
    ('11 X4,4 (1/4,1/4,3/4,3/4)',        [1,1,3,3], [4,4,4,4], 4),
    ('12 X6,4 (1/6,1/4,3/4,5/6)',        [1,1,3,5], [6,4,4,6], 2),
    ('13 X6,6 (1/6,1/6,5/6,5/6)',        [1,1,5,5], [6,6,6,6], 1),
    ('14 X12 (1/12,5/12,7/12,11/12)',    [1,5,7,11],[12,12,12,12], 1),
]

def v_p(f, p):
    if f == 0:
        return 10**9
    v = 0
    n, d = abs(f.numerator), f.denominator
    while n % p == 0:
        n //= p; v += 1
    while d % p == 0:
        d //= p; v -= 1
    return v

def minimal_C(alphas):
    C = 1
    for p in (2, 3, 5, 7, 11):
        need = 0
        for n in range(1, 13):
            c = Fraction(1)
            for k in range(n):
                for a in alphas:
                    c *= (a + k)
                c /= (1 + k)**4
            vp = v_p(c, p)
            if vp < 0:
                need = max(need, (-vp + n - 1) // n)
        C *= p**need
    return C

def mobius(k):
    if k == 1:
        return 1
    m = 1; d = 2; t = k
    while d * d <= t:
        if t % d == 0:
            t //= d
            if t % d == 0:
                return 0
            m = -m
        d += 1
    if t > 1:
        m = -m
    return m

def p_mul(A, B, N):
    out = [Fraction(0)] * (N + 1)
    for i in range(N + 1):
        if A[i] == 0:
            continue
        for j in range(N + 1 - i):
            out[i + j] += A[i] * B[j]
    return out

def p_inv(A, N):
    out = [Fraction(0)] * (N + 1)
    out[0] = Fraction(1) / A[0]
    for n in range(1, N + 1):
        out[n] = -sum(A[k] * out[n - k] for k in range(1, n + 1)) * out[0]
    return out

def p_exp(A, N):
    out = [Fraction(0)] * (N + 1)
    out[0] = Fraction(1)
    for n in range(1, N + 1):
        out[n] = sum(k * A[k] * out[n - k] for k in range(1, n + 1)) / n
    return out

def p_comp(A, B, N):
    out = [Fraction(0)] * (N + 1)
    out[0] = A[0]
    Bp = [Fraction(0)] * (N + 1)
    Bp[0] = Fraction(1)
    for k in range(1, N + 1):
        Bp = p_mul(Bp, B, N)
        ak = A[k]
        if ak == 0:
            continue
        for i in range(k, N + 1):
            out[i] += ak * Bp[i]
    return out

def p_rev(Q, N):
    Z = [Fraction(0)] * (N + 1)
    Z[1] = Fraction(1)
    for n in range(2, N + 1):
        Z[n] = -p_comp(Q, Z, N)[n]
    return Z

N = 20
print(f"{'Name':30s} | {'C':>10s} | {'H3':>2s} | {'n_d':>9s} | {'p=2 (K,A2,A3)':>15s} | {'p=3 (K,A2,A3)':>15s} | {'p=5 (K,A2,A3)':>15s} | {'p=7 (K,A2,A3)':>15s}")
print("-" * 135)
for name, nums, dens, deg_H3 in RAW14:
    alphas = [Fraction(a, b) for a, b in zip(nums, dens)]
    C = minimal_C(alphas)
    F = [[Fraction(0)] * (N + 1) for _ in range(4)]
    for n in range(N + 1):
        p = [Fraction(C**n), Fraction(0), Fraction(0), Fraction(0)]
        for k in range(n):
            for a in alphas:
                out = [Fraction(0)] * 4
                for i in range(4):
                    out[i] += p[i] * (a + k)
                    if i + 1 < 4:
                        out[i + 1] += p[i]
                p = out
            for _ in range(4):
                inv0 = Fraction(1) / (1 + k)
                out = [Fraction(0)] * 4
                out[0] = p[0] * inv0
                for i in range(1, 4):
                    out[i] = p[i] * inv0 - inv0 * out[i - 1]
                p = out
        for j in range(4):
            F[j][n] = p[j]
    F0_inv = p_inv(F[0], N)
    r1 = p_mul(F[1], F0_inv, N)
    r2 = p_mul(F[2], F0_inv, N)
    r3 = p_mul(F[3], F0_inv, N)
    E = p_exp(r1, N)
    Q = [Fraction(0)] + E[:N]
    Z = p_rev(Q, N)
    r1_2 = p_mul(r1, r1, N)
    r1_3 = p_mul(r1_2, r1, N)
    V2 = p_comp([r2[i] - r1_2[i] / 2 for i in range(N + 1)], Z, N)
    r2r1 = p_mul(r2, r1, N)
    V3 = p_comp([r3[i] - r2r1[i] + r1_3[i] / 3 for i in range(N + 1)], Z, N)
    K = [Fraction(1)] + [n * n * V2[n] for n in range(1, N + 1)]
    A_lam = [Fraction(0)] * (N + 1)
    for n in range(1, N + 1):
        A_lam[n] = sum(mobius(d) * K[n // d] for d in range(1, n + 1) if n % d == 0)
    nd = [deg_H3 * A_lam[n] / (n**3) for n in range(1, N + 1)]
    nd_int = all(x.denominator == 1 for x in nd)
    raw_int = all((A_lam[n] / (n**3)).denominator == 1 for n in range(1, N + 1))
    cols = []
    for p in (2, 3, 5, 7):
        psi3 = [Fraction(0)] + [V3[n] - (V3[n // p] / p**3 if n % p == 0 else 0) for n in range(1, N + 1)]
        psi2 = [Fraction(0)] + [V2[n] - (V2[n // p] / p**2 if n % p == 0 else 0) for n in range(1, N + 1)]
        Kp = [K[n // p] if n % p == 0 else Fraction(0) for n in range(N + 1)]
        thKp = [(n // p) * K[n // p] if (n > 0 and n % p == 0) else Fraction(0) for n in range(N + 1)]
        Kp_inv = p_inv(Kp, N)
        A3 = p_mul(psi3, Kp_inv, N)
        A3_thKp = p_mul(A3, thKp, N)
        num2 = [psi2[i] - p * A3_thKp[i] for i in range(N + 1)]
        A2 = p_mul(num2, Kp_inv, N)
        vpK = min(v_p(K[n], p) for n in range(1, N + 1))
        vpA2 = min(v_p(A2[n], p) for n in range(1, N + 1))
        vpA3 = min(v_p(A3[n], p) for n in range(1, N + 1))
        cols.append(f"({vpK:2d},{vpA2:2d},{vpA3:2d})")
    tag = "INT(raw)" if raw_int else ("INT(H3)" if nd_int else "NO")
    print(f"{name:30s} | {C:10d} | {deg_H3:2d} | {tag:>9s} | {cols[0]:>15s} | {cols[1]:>15s} | {cols[2]:>15s} | {cols[3]:>15s}")
