"""
verify_e23_h4_full.py — 100% Independent Verification of e_23[h_4](x_1..x_5)
for BOTH Monomial SNP AND Schur-Support (Plethysm-Coefficient) SNP!
Also searches for the smallest possible a < 23 in e_a[h_4](x_1..x_5).
"""
import itertools, random
from collections import defaultdict

# 1. Generate all 70 monomials of h_4(x_1..x_5)
Delta4 = []
for a in range(5):
    for b in range(5 - a):
        for c in range(5 - a - b):
            for d in range(5 - a - b - c):
                e = 4 - a - b - c - d
                Delta4.append((a, b, c, d, e))
assert len(Delta4) == 70

# 2. Permute coordinates so c = (4, 0, -2, -3, -5) is STRICTLY DECREASING!
#    Original c = (0, -5, -2, 4, -3):
#    old idx 3 -> 4 (new 0)
#    old idx 0 -> 0 (new 1)
#    old idx 2 -> -2 (new 2)
#    old idx 4 -> -3 (new 3)
#    old idx 1 -> -5 (new 4)
c_dec = (4, 0, -2, -3, -5)
L = -2

W_above = [w for w in Delta4 if sum(c_dec[i]*w[i] for i in range(5)) > L]
W_eq    = [w for w in Delta4 if sum(c_dec[i]*w[i] for i in range(5)) == L]
W_below = [w for w in Delta4 if sum(c_dec[i]*w[i] for i in range(5)) < L]

assert len(W_above) + len(W_eq) + len(W_below) == 70
v0 = tuple(sum(w[i] for w in W_above) for i in range(5))
a_deg = len(W_above) + 2
M_max = sum(c_dec[i]*v0[i] for i in range(5)) + 2*L

print(f"=== EXACT VERIFICATION OF e_{a_deg}[h_4](x_1, x_2, x_3, x_4, x_5) ===")
print(f"Strictly decreasing c = {c_dec}, level L = {L}")
print(f"|W_above| = {len(W_above)}, |W_eq| = {len(W_eq)}, |W_below| = {len(W_below)} (total = 70)")
print(f"v0 = {v0} (strictly dominant? {all(v0[i] >= v0[i+1] for i in range(4))})")
print(f"W_eq = {W_eq}")
print(f"Global max <c, alpha> over all C(70, {a_deg}) subsets = {M_max}")

# Exact exposed face:
face = defaultdict(int)
for i in range(len(W_eq)):
    for j in range(i + 1, len(W_eq)):
        alpha = tuple(v0[t] + W_eq[i][t] + W_eq[j][t] for t in range(5))
        face[alpha] += 1

print("\nALL 6 monomials on the exposed face {<c, alpha> == M_max}:")
for alpha, coeff in sorted(face.items(), reverse=True):
    dom = all(alpha[i] >= alpha[i+1] for i in range(4))
    print(f"  alpha = {alpha} | coeff = {coeff} | dominant partition? {dom} | <c,alpha> = {sum(c_dec[i]*alpha[i] for i in range(5))}")

# Check p, q, mid in decreasing coordinates:
p = tuple(v0[t] + W_eq[0][t] + W_eq[3][t] for t in range(5))
# Find the exact midpoint pair automatically:
flist = list(face.keys())
for i in range(len(flist)):
    for j in range(i + 1, len(flist)):
        p1, p2 = flist[i], flist[j]
        if all((p1[t] + p2[t]) % 2 == 0 for t in range(5)):
            mid = tuple((p1[t] + p2[t]) // 2 for t in range(5))
            if mid not in face:
                dom1 = all(p1[t] >= p1[t+1] for t in range(4))
                dom2 = all(p2[t] >= p2[t+1] for t in range(4))
                domm = all(mid[t] >= mid[t+1] for t in range(4))
                print(f"\n>>> EXACT MIDPOINT HOLE CERTIFIED <<<")
                print(f"  nu_1    = {p1}  (dominant={dom1}, [x^nu_1] = <e_{a_deg}[h_4], s_nu_1> = {face[p1]})")
                print(f"  nu_2    = {p2}  (dominant={dom2}, [x^nu_2] = <e_{a_deg}[h_4], s_nu_2> = {face[p2]})")
                print(f"  nu_hole = {mid} (dominant={domm}, [x^nu_hole] = <e_{a_deg}[h_4], s_nu_hole> = 0 !!)")
                assert dom1 and dom2 and domm, "Not all dominant!"
                print("  ALL THREE ARE STRICTLY DOMINANT PARTITIONS => DISPROVES BOTH MONOMIAL SNP AND SCHUR-SUPPORT SNP!!")

# 3. Quick hunt for SMALLEST a < 23 on h_4 (k = 5) with strictly decreasing c!
rng = random.Random(2026122577)
best_a = a_deg
best_info = None
for _ in range(15000):
    c = tuple(sorted([rng.randint(-12, 12) for _ in range(5)], reverse=True))
    if len(set(c)) < 5:
        continue
    by_L = defaultdict(list)
    for w in Delta4:
        by_L[sum(c[i]*w[i] for i in range(5))].append(w)
    n_above = 0
    for L_val in sorted(by_L.keys(), reverse=True):
        wl = by_L[L_val]
        neq = len(wl)
        if 4 <= neq <= 10 and n_above + 2 < best_a:
            # Check r = 2 midpoint
            supp = set()
            for i in range(neq):
                for j in range(i + 1, neq):
                    supp.add(tuple(wl[i][t] + wl[j][t] for t in range(5)))
            sl = list(supp)
            for i in range(len(sl)):
                for j in range(i + 1, len(sl)):
                    if all(((sl[i][t] + sl[j][t]) & 1) == 0 for t in range(5)):
                        mid = tuple((sl[i][t] + sl[j][t]) >> 1 for t in range(5))
                        if mid not in supp:
                            best_a = n_above + 2
                            best_info = (best_a, c, L_val, n_above, neq, sl[i], sl[j], mid, wl)
                            print(f"  [SMALLER!] e_{best_a}[h_4] (deg={4*best_a}): c={c}, L={L_val}, n_>={n_above}, n_eq={neq}", flush=True)
                            break
                if best_a == n_above + 2:
                    break
        n_above += neq
        if n_above + 2 >= best_a:
            break
if best_info:
    print("SMALLEST FOUND:", best_info[:8])
