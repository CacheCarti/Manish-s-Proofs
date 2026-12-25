"""
hunt_ea_hm_smallest.py — Test e_a[h_m](x_1..x_k) and e_a[e_m](x_1..x_k) for m = 2, 3, 4, 5 in k = 4, 5, 6!
Note: h_m(x_1..x_k) has ALL monomials of degree m in k variables, EACH with multiplicity EXACTLY 1!
      e_m(x_1..x_k) has ALL squarefree monomials of degree m in k variables, EACH with multiplicity 1!
"""
import itertools, random, time
from collections import defaultdict

def gen_hm(m, k):
    # All weak compositions of m into k parts (each mult 1)
    pts = []
    def rec(idx, rem, cur):
        if idx == k - 1:
            pts.append(tuple(cur + [rem]))
            return
        for v in range(rem + 1):
            rec(idx + 1, rem - v, cur + [v])
    rec(0, m, [])
    return pts

def gen_em(m, k):
    pts = []
    for comb in itertools.combinations(range(k), m):
        w = [0]*k
        for i in comb: w[i] = 1
        pts.append(tuple(w))
    return pts

def scan_family(label, pts, k, n_dirs=3000, c_bound=6, rng=None):
    M = len(pts)
    D = sum(pts[0])
    best = None
    for _ in range(n_dirs):
        c = tuple(rng.randint(-c_bound, c_bound) for _ in range(k))
        if len(set(c)) < 3:
            continue
        by_L = defaultdict(list)
        for wt in pts:
            L = sum(c[i]*wt[i] for i in range(k))
            by_L[L].append(wt)
        n_above = 0
        for L in sorted(by_L.keys(), reverse=True):
            wlist = by_L[L]
            n_eq = len(wlist)
            if 4 <= n_eq <= 14:
                for r in (2, 3):
                    if r >= n_eq or (r == 3 and n_eq > 10):
                        continue
                    a_raw = n_above + r
                    a_min = min(a_raw, M - a_raw)
                    tot_deg = a_min * D
                    if best is not None and tot_deg >= best[0]:
                        continue
                    supp = set()
                    for comb in itertools.combinations(wlist, r):
                        supp.add(tuple(sum(comb[t][i] for t in range(r)) for i in range(k)))
                    slist = list(supp)
                    ms = len(slist)
                    found = None
                    for i in range(ms):
                        p = slist[i]
                        for j in range(i + 1, ms):
                            q = slist[j]
                            if all(((p[t] + q[t]) & 1) == 0 for t in range(k)):
                                mid = tuple((p[t] + q[t]) >> 1 for t in range(k))
                                if mid not in supp:
                                    found = (mid, p, q)
                                    break
                        if found:
                            break
                    if found:
                        best = (tot_deg, label, k, a_min, a_raw, M, r, c, L, n_above, n_eq, found, wlist)
            n_above += n_eq
    if best:
        print(f"HIT {label:12s} (k={k}, M={M:3d}): SMALLEST deg={best[0]:3d} -> e_{best[3]}[{label}] (raw a={best[4]}, r={best[6]}, n_eq={best[10]}) | c={best[7]}, L={best[8]} | mid={best[11][0]}", flush=True)
    else:
        print(f"--- {label:12s} (k={k}, M={M:3d}): no midpoint hole in {n_dirs} dirs", flush=True)
    return best

rng = random.Random(2026122599)
t0 = time.time()
all_hits = []
for k in [4, 5, 6]:
    for m in [2, 3, 4]:
        if k == 6 and m == 4: continue
        h = scan_family(f"h_{m}", gen_hm(m, k), k, n_dirs=2500, c_bound=6, rng=rng)
        if h: all_hits.append(h)
    for m in [2, 3]:
        if m < k:
            h = scan_family(f"e_{m}", gen_em(m, k), k, n_dirs=2500, c_bound=6, rng=rng)
            if h: all_hits.append(h)

print(f"\n[DONE in {time.time()-t0:.2f}s] Total families broken: {len(all_hits)}")
if all_hits:
    all_hits.sort(key=lambda x: x[0])
    b = all_hits[0]
    print("\n=== ABSOLUTE SMALLEST COUNTEREXAMPLE ===")
    print(f"  Polynomial: e_{b[3]}[{b[1]}](x_1, ..., x_{b[2]})  [raw a={b[4]}, M={b[5]}, degree={b[0]}]")
    print(f"  c = {b[7]}, L = {b[8]}, n_above = {b[9]}, r = {b[6]}, n_eq = {b[10]}")
    print(f"  mid = {b[11][0]}, p = {b[11][1]}, q = {b[11][2]}")
    print(f"  W_{{=L}} = {b[12]}")
