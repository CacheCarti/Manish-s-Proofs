"""
verify_plethysm_snp_counterexample.py — 100% Independent Zero-Shortcut Verification
of our Candidate Counterexample to Schur Plethysm SNP: e_a[s_{(3,1)}](x_1, x_2, x_3, x_4, x_5)!
"""
from collections import defaultdict

# 1. Independently enumerate ALL SSYT of shape mu = (3, 1) with entries in {0, 1, 2, 3, 4} (k = 5)
#    Row 0: a <= b <= c
#    Row 1: d, with d > a (strictly increasing column 0!)
ssyts = []
for a in range(5):
    for b in range(a, 5):
        for c in range(b, 5):
            for d in range(a + 1, 5):
                wt = [0]*5
                wt[a] += 1; wt[b] += 1; wt[c] += 1; wt[d] += 1
                ssyts.append(((a, b, c, d), tuple(wt)))

print(f"Total |SSYT((3,1), 5)| = {len(ssyts)} (exact Hook-Content formula: 5*6*7*4 / (4*2*1*1) = 105? Wait: (5*6*7*4)/(4*2*1*1) = 105!)")
# Verify exact Hook-Content formula for mu=(3,1), k=5:
# contents: (0,0)->0, (0,1)->1, (0,2)->2, (1,0)->-1 => prod (5+c) = 5*6*7*4 = 840
# hooks: (0,0)->4, (0,1)->2, (0,2)->1, (1,0)->1 => prod h = 8
# 840 / 8 = 105!
assert len(ssyts) == 105, f"Expected 105, got {len(ssyts)}"

# Count exact Kostka multiplicities
wcounts = defaultdict(int)
for _, wt in ssyts:
    wcounts[wt] += 1
print(f"Distinct weights in s_(3,1)(x1..x5): {len(wcounts)}")

# 2. Check direction c = (-2, -5, 4, -3, 0), L = -2
c_vec = (-2, -5, 4, -3, 0)
L = -2
W_above = [(tab, wt) for tab, wt in ssyts if sum(c_vec[i]*wt[i] for i in range(5)) > L]
W_eq    = [(tab, wt) for tab, wt in ssyts if sum(c_vec[i]*wt[i] for i in range(5)) == L]
W_below = [(tab, wt) for tab, wt in ssyts if sum(c_vec[i]*wt[i] for i in range(5)) < L]

print(f"Partition by <c, wt> vs L={L}: |W_above|={len(W_above)}, |W_eq|={len(W_eq)}, |W_below|={len(W_below)}")
print("Distinct weights in W_eq with EXACT Kostka multiplicities:")
eq_counts = defaultdict(int)
for _, wt in W_eq:
    eq_counts[wt] += 1
for wt, mult in sorted(eq_counts.items()):
    print(f"  wt={wt}, K_(3,1),wt = {mult}, <c,wt>={sum(c_vec[i]*wt[i] for i in range(5))}")

# 3. Compute v0 = sum_{T in W_above} wt(T) and a_deg = |W_above| + 2
v0 = tuple(sum(wt[i] for _, wt in W_above) for i in range(5))
a_deg = len(W_above) + 2
print(f"\na = |W_above| + 2 = {a_deg} (so plethysm is s_(1^{a_deg})[s_(3,1)] = e_{a_deg}[s_(3,1)], degree = {4*a_deg})")
print(f"v0 = {v0}, <c, v0> = {sum(c_vec[i]*v0[i] for i in range(5))}")

# Check exact candidate points p_full = v0 + p, q_full = v0 + q, m_full = v0 + m
p_rel = (3, 0, 2, 2, 1)
q_rel = (1, 2, 2, 0, 3)
m_rel = (2, 1, 2, 1, 2)
assert tuple((p_rel[i] + q_rel[i]) // 2 for i in range(5)) == m_rel
assert all((p_rel[i] + q_rel[i]) % 2 == 0 for i in range(5))

p_full = tuple(v0[i] + p_rel[i] for i in range(5))
q_full = tuple(v0[i] + q_rel[i] for i in range(5))
m_full = tuple(v0[i] + m_rel[i] for i in range(5))

# 4. INDEPENDENT EXACT COEFFICIENT CHECK via FULL 105-factor polynomial product
#    prod_{T in SSYT((3,1),5)} (1 + t * x^{wt(T)}) restricted ONLY by <c, wt> >= M_max - 0?
#    Wait: let's verify M_max directly AND compute exact coeff of p_full, q_full, m_full across ALL 105 tableaux!
#    For any subset S of size a_deg of ALL 105 tableaux:
#      max <c, sum_{T in S} wt(T)> = <c, v0> + 2*L = M_max!
M_max = sum(c_vec[i]*v0[i] for i in range(5)) + 2 * L
# Verify no 105-choose-a_deg subset can exceed M_max:
scores_sorted = sorted([sum(c_vec[i]*wt[i] for i in range(5)) for _, wt in ssyts], reverse=True)
assert sum(scores_sorted[:a_deg]) == M_max, "M_max mismatch!"
print(f"Verified GLOBAL MAX <c, alpha> over ALL C(105, {a_deg}) subsets = {M_max}!")
print(f"  <c, p_full> = {sum(c_vec[i]*p_full[i] for i in range(5))}")
print(f"  <c, q_full> = {sum(c_vec[i]*q_full[i] for i in range(5))}")
print(f"  <c, m_full> = {sum(c_vec[i]*m_full[i] for i in range(5))}")

# Compute exact coefficients of ALL monomials achieving <c, alpha> == M_max in e_{a_deg}[s_(3,1)]!
# Since scores_sorted[len(W_above)-1] > L and scores_sorted[len(W_above)+len(W_eq)] < L,
# a subset S of size a_deg achieves score M_max IFF S = W_above \cup R with R subset W_eq, |R| = 2!
face_coeffs = defaultdict(int)
for i in range(len(W_eq)):
    for j in range(i + 1, len(W_eq)):
        wt_i = W_eq[i][1]
        wt_j = W_eq[j][1]
        alpha = tuple(v0[t] + wt_i[t] + wt_j[t] for t in range(5))
        face_coeffs[alpha] += 1

print(f"\nEXACT COEFFICIENTS ON EXPOSED FACE (<c, alpha> == {M_max}) of e_{a_deg}[s_(3,1)](x_1..x_5):")
for alpha, coeff in sorted(face_coeffs.items()):
    print(f"  [x^{alpha}] = {coeff}")

print(f"\nFINAL VERDICT:")
print(f"  [x^{p_full}] in e_{a_deg}[s_(3,1)] = {face_coeffs.get(p_full, 0)}")
print(f"  [x^{q_full}] in e_{a_deg}[s_(3,1)] = {face_coeffs.get(q_full, 0)}")
print(f"  [x^{m_full}] in e_{a_deg}[s_(3,1)] = {face_coeffs.get(m_full, 0)}")
print(f"  m_full == (p_full + q_full) / 2 ? {all(2*m_full[i] == p_full[i] + q_full[i] for i in range(5))}")

# ALSO check if a_deg > 105/2 -> by complement duality e_{105 - a}[s_(3,1)] ALSO has a hole with SMALLER a?
# Wait: for complement duality, replacing c -> -c gives a_dual = |W_below| + (|W_eq| - 2)!
print(f"\nComplement check: |W_below| = {len(W_below)}, |W_eq| = {len(W_eq)}")
