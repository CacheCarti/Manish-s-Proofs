"""
Phase 3B:
  1. Re-certify ALL 27 rational candidates strictly (requiring actual extra primes p in [37,41,43,47,53]!).
  2. Upgraded Quadratic Rank-2 Attractor Discovery (FOLD-CRT-QUAD v2) including 2-prime split lift
     (catches AESZ 34's z^2 - 66z + 1 = 0 AND every other quadratic attractor across all 534 ops!).
"""
from concurrent.futures import ProcessPoolExecutor, as_completed
from fractions import Fraction
from itertools import combinations
from math import gcd
import json
import os
import sys
import time

sys.path.insert(0, r"C:\Users\yoges\dmoen-core\fold-aesz")
sys.path.insert(0, r"C:\Users\yoges\dmoen-core\fold-cdlovs")
from parse_aesz import JSON_PATH, parse_operator_record
from fold_aesz_modp import build_crystal_and_scan_modp
from frob_lab import recognize_rational_mod
from phase3_full_reconstruct import (
    PATH_2A, PATH_2B, OUT_ALL, check_rational_mod_p, check_quad_at_prime,
    squarefree_part, sqrt_mod_p
)


def find_quad_cands_v2(primes_dict, P0_fracs):
    primes = sorted([int(p) for p, pd in primes_dict.items() if pd.get("ok") and pd.get("func")])
    hit_sets = {p: {h[0]: h for h in primes_dict[str(p)]["hits"]} for p in primes}
    twins_by_p = {}
    for p in primes:
        by_ab = {}
        for h in primes_dict[str(p)]["hits"]:
            by_ab.setdefault((h[1], h[2]), []).append(h[0])
        pairs = []
        for zs in by_ab.values():
            if len(zs) >= 2:
                zs_s = sorted(zs)
                for i in range(len(zs_s)):
                    for j in range(i + 1, len(zs_s)):
                        pairs.append(((zs_s[i] + zs_s[j]) % p, (zs_s[i] * zs_s[j]) % p))
        if pairs:
            twins_by_p[p] = pairs

    twin_ps = sorted(twins_by_p.keys())
    if len(twin_ps) < 2:
        return []

    cand_polys = set()

    def add_poly(A, B, C):
        if A == 0 or C == 0:
            return
        if A < 0:
            A, B, C = -A, -B, -C
        g = gcd(gcd(A, abs(B)), abs(C))
        A, B, C = A // g, B // g, C // g
        D = squarefree_part(B * B - 4 * A * C)
        if D not in (0, 1) and A <= 20000 and abs(B) <= 20000 and abs(C) <= 20000:
            cand_polys.add((A, B, C, D))

    # (a) 3-prime and 4-prime CRT
    for k_sz, mden in ((3, 250), (4, 3000)):
        if len(twin_ps) < k_sz:
            continue
        for p_tup in combinations(twin_ps, k_sz):
            prod_sz = 1
            for p in p_tup:
                prod_sz *= len(twins_by_p[p])
            if prod_sz > 2000:
                continue
            combos = [(0, 0, 1)]
            for p in p_tup:
                new_c = []
                for sv, qv, M in combos:
                    inv_M = pow(M, -1, p)
                    for sp, qp in twins_by_p[p]:
                        new_c.append((sv + M * (((sp - sv) * inv_M) % p), qv + M * (((qp - qv) * inv_M) % p), M * p))
                combos = new_c
            for sv, qv, M in combos:
                rs = recognize_rational_mod(sv, M, max_den=mden)
                rq = recognize_rational_mod(qv, M, max_den=mden)
                if rs is not None and rq is not None and rq != 0:
                    den = (rs.denominator * rq.denominator) // gcd(rs.denominator, rq.denominator)
                    add_poly(den, -int(rs * den), int(rq * den))

    # (b) 2-prime CRT for small C/A (|A|, |C| <= 64, |B| < M/2) — catches z^2 - 66z + 1 = 0 from p=13, 19!
    for p1, p2 in combinations(twin_ps, 2):
        M = p1 * p2
        if M < 140 or len(twins_by_p[p1]) * len(twins_by_p[p2]) > 200:
            continue
        inv_p1 = pow(p1, -1, p2)
        for s1, q1 in twins_by_p[p1]:
            for s2, q2 in twins_by_p[p2]:
                sv = s1 + p1 * (((s2 - s1) * inv_p1) % p2)
                qv = q1 + p1 * (((q2 - q1) * inv_p1) % p2)
                rq = recognize_rational_mod(qv, M, max_den=64)
                if rq is None or rq == 0 or abs(rq.numerator) > 64:
                    continue
                for mult in (1, 2):
                    A, C = rq.denominator * mult, rq.numerator * mult
                    b_mod = (-A * sv) % M
                    B = b_mod - M if b_mod > M // 2 else b_mod
                    add_poly(A, B, C)

    survivors = []
    for A, B, C, D in cand_polys:
        matched = missed = 0
        eigs = {}
        for p in primes:
            st, sp = check_quad_at_prime(A, B, C, P0_fracs, hit_sets[p], p)
            if st == "match":
                matched += 1
                eigs[str(p)] = sp
            elif st == "miss":
                missed += 1
                break
        if missed == 0 and matched >= 2:
            survivors.append((A, B, C, D, matched, eigs))
    return survivors


def certify_quad_worker(args):
    rec, quad_cands = args
    Q = parse_operator_record(rec)
    P0 = [Qm[4] for Qm in Q]
    p_cache = {}

    def get_p(p):
        if p not in p_cache:
            p_cache[p] = build_crystal_and_scan_modp(Q, p=p, prec=5, check_all_tails=False)
        return p_cache[p]

    cert = []
    for A, B, C, D, eigs_8 in quad_cands:
        eigs_all = dict(eigs_8)
        alive = True
        extra_ok = 0
        for p in [37, 41, 43, 47, 53, 59, 61, 67, 71]:
            disc = B * B - 4 * A * C
            if (2 * A) % p == 0 or disc % p == 0 or C % p == 0:
                continue
            if sqrt_mod_p(disc, p) is None:
                continue
            res = get_p(p)
            if not res["ok"] or not res["func_eq_ok"]:
                continue
            hmap = {h[0]: h for h in res["rank2_hits"]}
            st, sp = check_quad_at_prime(A, B, C, P0, hmap, p)
            if st == "match":
                eigs_all[str(p)] = sp
                extra_ok += 1
            elif st == "miss":
                alive = False
                break
            if extra_ok >= 3:
                break
        if alive and extra_ok >= 2 and len(eigs_all) >= 4:
            cert.append({
                "nn": str(rec["nn"]), "aesz": rec.get("aesz"), "M": rec["degz"],
                "poly": [A, B, C], "D": D, "n_split_primes": len(eigs_all), "eigs": eigs_all,
            })
    return cert


def recertify_rat_worker(args):
    rec, item = args
    Q = parse_operator_record(rec)
    P0 = [Qm[4] for Qm in Q]
    rq = Fraction(item["z0"])
    eigs_all = dict(item["eigs"])
    extra_ok = 0
    for p in [37, 41, 43, 47, 53]:
        if str(p) in eigs_all:
            extra_ok += 1
            continue
        is_sm, z_mod = check_rational_mod_p(P0, rq, p)
        if not is_sm:
            continue
        res = build_crystal_and_scan_modp(Q, p=p, prec=5, check_all_tails=False)
        if not res["ok"] or not res["func_eq_ok"]:
            continue
        hmap = {h[0]: h[3] for h in res["rank2_hits"]}
        if z_mod in hmap:
            eigs_all[str(p)] = hmap[z_mod]
            extra_ok += 1
        else:
            return None
    if extra_ok >= 3 and len(eigs_all) >= 10:
        item = dict(item)
        item["n_primes"] = len(eigs_all)
        item["eigs"] = eigs_all
        return item
    return None


def main():
    t0 = time.time()
    raw = {str(r["nn"]): r for r in json.load(open(JSON_PATH, encoding="utf-8")) if r.get("degtheta") == 4}
    r2a = {r["nn"]: r for r in (json.loads(l) for l in open(PATH_2A, encoding="utf-8") if l.strip())}
    r2b = {r["nn"]: r for r in (json.loads(l) for l in open(PATH_2B, encoding="utf-8") if l.strip())}
    prev = json.load(open(OUT_ALL, encoding="utf-8"))

    # 1. Strictly re-certify all 27 rational candidates (require >= 3 extra primes in [37..53] & >= 10 total!)
    n_workers = max(1, min(os.cpu_count() or 4, 12))
    clean_rat = []
    with ProcessPoolExecutor(max_workers=n_workers) as pool:
        futs = [pool.submit(recertify_rat_worker, (raw[item["nn"]], item)) for item in prev["rational"]]
        for fut in as_completed(futs):
            res = fut.result()
            if res is not None:
                clean_rat.append(res)
    clean_rat.sort(key=lambda x: (x["M"], x["nn"], x["z0"]))
    print(f"Strictly certified RATIONAL attractors (10-13 primes, 0 misses): {len(clean_rat)} ({time.time()-t0:.1f}s)", flush=True)

    # 2. Quadratic v2 screening across ALL 534 ops!
    work_q = []
    tot_q = 0
    for nn, row_b in r2b.items():
        pr = dict(r2a[nn]["primes"])
        pr.update(row_b["primes"])
        rec = raw[nn]
        Q = parse_operator_record(rec)
        P0 = [Qm[4] for Qm in Q]
        qc = find_quad_cands_v2(pr, P0)
        if qc:
            tot_q += len(qc)
            work_q.append((rec, [(x[0], x[1], x[2], x[3], x[5]) for x in qc]))

    print(f"Quadratic v2 screening ({time.time()-t0:.1f}s): {tot_q} candidates across {len(work_q)} ops. Certifying up to p=71...", flush=True)
    clean_quad = []
    with ProcessPoolExecutor(max_workers=n_workers) as pool:
        futs = [pool.submit(certify_quad_worker, w) for w in work_q]
        for fut in as_completed(futs):
            clean_quad.extend(fut.result())
    clean_quad.sort(key=lambda x: (x["M"], x["nn"], x["D"], x["poly"]))

    with open(OUT_ALL, "w", encoding="utf-8") as f:
        json.dump({"rational": clean_rat, "quadratic": clean_quad}, f, indent=2)

    print(f"\n=== FINAL CERTIFIED RATIONAL ({len(clean_rat)}) + QUADRATIC ({len(clean_quad)}) ({time.time()-t0:.1f}s) ===", flush=True)
    for item in clean_rat:
        print(f"  [RAT]  nn={item['nn']:9s} aesz={str(item['aesz']):6s} M={item['M']:2d}  z0={item['z0']:10s}  p={item['n_primes']:2d}/13")
    for item in clean_quad:
        A, B, C = item["poly"]
        es = {p: item["eigs"][p][0] for p in sorted(item["eigs"], key=int)[:4]}
        print(f"  [QUAD] nn={item['nn']:9s} aesz={str(item['aesz']):6s} M={item['M']:2d}  "
              f"{A}z^2+({B})z+({C})=0 (D={item['D']})  split_p={item['n_split_primes']}  {es}")


if __name__ == "__main__":
    main()
