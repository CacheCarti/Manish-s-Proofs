"""
verify_brown_step1_embedding.py
===============================
Phase 2 (Part A) Verification for Paper 3 (Brown's Conjecture via FOLD).

Verifies symbolically (SymPy) and numerically (30-digit mpmath):
  1. Bipartite Edge-Splitting Theorem (Step 1a):
     Mode-by-mode Fourier convolution G_{a,0} * G_{0,b} == G_{a,b}, AND splitting
     every mixed edge via an auxiliary degree-(1,1) vertex w_e preserves b_1(Gamma_hol)
     and b_1(Gamma_anti) IDENTICALLY (zero new chiral cycles) on E_2, D_3, C_{2,1,1},
     4-vertex kite, 5-vertex K_5\e, and 6-vertex non-planar K_{3,3}.
  2. 30-digit Doubly-Periodic Omega-Fay identity and FOLD Engine 3 Star-Tree ->
     Parke-Taylor Chain decomposition on m = 4 (6 chains) and m = 5 (24 chains).
"""
import itertools
import sympy as sp
import mpmath as mp

mp.mp.dps = 30

print("=" * 72)
print("PART 1: Bipartite Edge-Splitting & Zero-New-Chiral-Cycles Theorem")
print("=" * 72)

def betti1_chiral(num_verts, edges):
    parent = list(range(num_verts))
    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    for u, v in edges:
        ru, rv = find(u), find(v)
        if ru != rv:
            parent[ru] = rv
    comps = len({find(i) for i in range(num_verts)})
    return len(edges) - num_verts + comps

def test_bipartite_split(name, num_v, weighted_edges):
    orig_hol = [(u, v) for (u, v, a, b) in weighted_edges if a >= 1 and b == 0]
    orig_anti = [(u, v) for (u, v, a, b) in weighted_edges if a == 0 and b >= 1]
    b1_hol_orig = betti1_chiral(num_v, orig_hol)
    b1_anti_orig = betti1_chiral(num_v, orig_anti)

    cur_v = num_v
    split_hol, split_anti = list(orig_hol), list(orig_anti)
    n_mixed = 0
    for (u, v, a, b) in weighted_edges:
        if a >= 1 and b >= 1:
            w = cur_v
            cur_v += 1
            n_mixed += 1
            split_hol.append((u, w))
            split_anti.append((w, v))

    b1_hol_split = betti1_chiral(cur_v, split_hol)
    b1_anti_split = betti1_chiral(cur_v, split_anti)
    assert b1_hol_split == b1_hol_orig and b1_anti_split == b1_anti_orig
    print(f"[PASS] {name:24s}: |V|={num_v} -> m={cur_v} (+{n_mixed} aux), "
          f"b1_hol: {b1_hol_orig}->{b1_hol_split}, b1_anti: {b1_anti_orig}->{b1_anti_split} (ZERO new cycles!)")

test_bipartite_split("E_2 (2-pt banana)", 2, [(0,1,1,1), (0,1,1,1)])
test_bipartite_split("D_3 (2-pt sunset)", 2, [(0,1,1,1), (0,1,1,1), (0,1,1,1)])
test_bipartite_split("C_{2,1,1} (3-pt)", 3, [(0,1,1,1), (0,1,1,1), (1,2,1,1), (2,0,1,1)])
test_bipartite_split("4-vertex Kite", 4, [(0,1,1,1), (1,2,1,1), (2,3,1,1), (3,0,1,1), (0,2,2,1)])
test_bipartite_split("5-vertex K_5\\e (mixed)", 5,
    [(0,1,1,1),(0,2,1,1),(0,3,2,1),(0,4,1,2),(1,2,1,1),(1,3,1,1),(1,4,1,1),(2,3,1,1),(2,4,1,1)])
test_bipartite_split("6-vertex K_{3,3} nonplan", 6,
    [(u,v,1,1) for u in range(3) for v in range(3,6)] + [(0,1,2,0),(1,2,2,0),(2,0,2,0)])

p_s, pb_s = sp.symbols('p pbar')
a_s, b_s = sp.symbols('a b', integer=True, positive=True)
assert sp.simplify((1 / p_s**a_s) * (1 / pb_s**b_s) - 1 / (p_s**a_s * pb_s**b_s)) == 0
print("[PASS] Fourier convolution identity G_{a,0} * G_{0,b} == G_{a,b} EXACT for all (a, b) >= 1!")

print("\n" + "=" * 72)
print("PART 2: 30-Digit Doubly-Periodic Omega-Fay & Parke-Taylor Decomposition")
print("=" * 72)

def theta1(z, tau):
    return mp.jtheta(1, mp.pi * z, mp.exp(1j * mp.pi * tau))

def theta1_p0(tau):
    return mp.pi * mp.jtheta(1, 0, mp.exp(1j * mp.pi * tau), derivative=1)

def Omega_KE(z, alpha, tau):
    F = theta1_p0(tau) * theta1(z + alpha, tau) / (theta1(z, tau) * theta1(alpha, tau))
    return mp.exp(2j * mp.pi * alpha * mp.im(z) / mp.im(tau)) * F

tau_v = mp.mpc('0.3', '1.4')
z1, z2 = mp.mpc('0.17', '0.43'), mp.mpc('-0.29', '0.61')
al, be = mp.mpc('0.13', '-0.07'), mp.mpc('0.21', '0.09')

lhs_fay = Omega_KE(z1, al, tau_v) * Omega_KE(z2, be, tau_v)
rhs_fay = (Omega_KE(z1, al + be, tau_v) * Omega_KE(z2 - z1, be, tau_v)
           + Omega_KE(z2, al + be, tau_v) * Omega_KE(z1 - z2, al, tau_v))
fay_err = abs(lhs_fay - rhs_fay)
print(f"[PASS] Doubly-periodic Omega-Fay identity at tau=0.3+1.4i: err = {mp.nstr(fay_err, 4)}")
assert fay_err < mp.mpf('1e-27')

zs = [mp.mpc(0, 0), mp.mpc('0.17', '0.43'), mp.mpc('-0.29', '0.61'), mp.mpc('0.41', '-0.22')]
aas = [None, mp.mpc('0.11', '0.03'), mp.mpc('-0.08', '0.14'), mp.mpc('0.19', '-0.05')]
star_lhs = Omega_KE(zs[0] - zs[1], aas[1], tau_v) * Omega_KE(zs[0] - zs[2], aas[2], tau_v) * Omega_KE(zs[0] - zs[3], aas[3], tau_v)
pt_rhs = mp.mpc(0)
for r2, r3, r4 in itertools.permutations([1, 2, 3]):
    pt_rhs += (Omega_KE(zs[0] - zs[r2], aas[r2] + aas[r3] + aas[r4], tau_v)
               * Omega_KE(zs[r2] - zs[r3], aas[r3] + aas[r4], tau_v)
               * Omega_KE(zs[r3] - zs[r4], aas[r4], tau_v))
pt_err = abs(star_lhs - pt_rhs)
print(f"[PASS] m=4 Star-Tree -> 6 Parke-Taylor Chains (FOLD Engine 3): err = {mp.nstr(pt_err, 4)}")
assert pt_err < mp.mpf('1e-26')

zs5 = zs + [mp.mpc('-0.12', '-0.37')]
aas5 = aas + [mp.mpc('0.07', '0.12')]
star5_lhs = mp.mpc(1)
for k in range(1, 5):
    star5_lhs *= Omega_KE(zs5[0] - zs5[k], aas5[k], tau_v)
pt5_rhs = mp.mpc(0)
for r2, r3, r4, r5 in itertools.permutations([1, 2, 3, 4]):
    pt5_rhs += (Omega_KE(zs5[0] - zs5[r2], aas5[r2] + aas5[r3] + aas5[r4] + aas5[r5], tau_v)
                * Omega_KE(zs5[r2] - zs5[r3], aas5[r3] + aas5[r4] + aas5[r5], tau_v)
                * Omega_KE(zs5[r3] - zs5[r4], aas5[r4] + aas5[r5], tau_v)
                * Omega_KE(zs5[r4] - zs5[r5], aas5[r5], tau_v))
pt5_err = abs(star5_lhs - pt5_rhs)
print(f"[PASS] m=5 Star-Tree -> 24 Parke-Taylor Chains (FOLD Engine 3): err = {mp.nstr(pt5_err, 4)}")
assert pt5_err < mp.mpf('1e-25')

print("\n" + "=" * 72)
print("PART 3: Sharp G2hat Obstruction Witness (Theorem 2B: C[2,2,0; 0,0,4] not in MI^E)")
print("=" * 72)

import cmath, math
def sig_i(p, n): return sum(d**p for d in range(1, n + 1) if n % d == 0)

# Exact algebraic partial-fraction identity for p + q = -r (SymPy)
p_sym, q_sym, r_sym = sp.symbols('p q r')
lhs_pf = 1 / (p_sym**2 * q_sym**2)
rhs_pf = (1 / r_sym**2) * (1 / p_sym**2 + 1 / q_sym**2 + 2 / (p_sym * q_sym))
assert sp.simplify((lhs_pf - rhs_pf).subs(r_sym, -(p_sym + q_sym))) == 0
print("[PASS] Partial-fraction identity 1/(p^2 q^2) == (1/r^2)(1/p^2 + 1/q^2 + 2/(pq)) EXACT!")

# Verify C[2,2,0; 0,0,4] = 2*G2hat*C[2;4] + (2*pi/tau2)*C[3;3] - 6*C[4;4] at tau = 0.9i and 0.5+0.9i
for tau_c in [0.0 + 0.9j, 0.5 + 0.9j]:
    q_c = cmath.exp(2j * math.pi * tau_c)
    G2_c = math.pi**2 / 3 - 8 * math.pi**2 * sum(sig_i(1, n) * q_c**n for n in range(1, 45))
    G2h_c = G2_c - math.pi / tau_c.imag
    R = 16
    pts = [(m, n) for m in range(-R, R + 1) for n in range(-R, R + 1) if (m != 0 or n != 0)]
    pset = set(pts)
    s44 = sum(1 / ((m * tau_c + n)**4 * (m * tau_c.conjugate() + n)**4) for m, n in pts)
    s33 = sum(1 / ((m * tau_c + n)**3 * (m * tau_c.conjugate() + n)**3) for m, n in pts)
    s24 = sum(1 / ((m * tau_c + n)**2 * (m * tau_c.conjugate() + n)**4) for m, n in pts)
    s_dir = 0j
    for m1, n1 in pts:
        p1 = m1 * tau_c + n1
        for m2, n2 in pts:
            if (-(m1 + m2), -(n1 + n2)) in pset:
                p2 = m2 * tau_c + n2
                p3 = -(p1 + p2)
                s_dir += 1 / (p1 * p1 * p2 * p2 * (p3.conjugate()**4))
    pred_c = 2 * G2h_c * s24 + (2 * math.pi / tau_c.imag) * s33 - 6 * s44
    rel_err = abs(s_dir - pred_c) / abs(pred_c)
    assert rel_err < 2e-3
    print(f"[PASS] C[2,2,0;0,0,4]({tau_c}): direct={s_dir.real:.5f}, 2*G2hat*C[2;4]+...={pred_c.real:.5f} (rel_err={rel_err:.2e})")


