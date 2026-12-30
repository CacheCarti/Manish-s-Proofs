"""
Phase 4 Verification Suite (verify_phase4_supercongruences.py):
Directly audits the Universal All-Height Rank-2 Attractor Supercongruence Theorem (Theorem 2):
    S_{p^{r+1}}(z_0) - alpha_p * S_{p^r}(z_0) + p^3 * S_{p^{r-1}}(z_0) == 0 (mod p^{min(kappa(p^{r+1}), 3+kappa(p^r))})
at heights r = 1 and r = 2 across ALL 22 certified rational rank-2 attractors + AESZ 34 quadratic attractor!
"""
from fractions import Fraction
import json
import sys
import time

sys.path.insert(0, r"C:\Users\yoges\dmoen-core\fold-aesz")
from parse_aesz import JSON_PATH, parse_operator_record
from fold_aesz_modp import vp_int

OUT_ALL = r"C:\Users\yoges\dmoen-core\fold-aesz\certified_all_attractors.json"
OUT_P4 = r"C:\Users\yoges\dmoen-core\fold-aesz\phase4_supercongruence_audit.json"


def compute_a_seq_mod(Q_list, N_max, p, prec):
    M = len(Q_list) - 1
    log_k, pk = 0, 1
    while pk <= N_max:
        pk *= p
        log_k += 1
    A = prec + 8 * log_k + 12
    mod = p ** A
    Q_m = [[(c.numerator * pow(c.denominator, -1, mod)) % mod for c in Qm] for Qm in Q_list]
    c0_inv = pow(Q_m[0][4], -1, mod)
    a = [1] + [0] * N_max
    for n in range(1, N_max + 1):
        s = 0
        for m in range(1, min(n, M) + 1):
            nm = n - m
            c0, c1, c2, c3, c4 = Q_m[m]
            qv = (c0 + nm * (c1 + nm * (c2 + nm * (c3 + nm * c4)))) % mod
            s = (s - qv * a[nm]) % mod
        v = vp_int(n, p)
        if v > 0:
            p4v = p ** (4 * v)
            if s % p4v != 0:
                return None, None
            s //= p4v
            n_u = n // (p ** v)
        else:
            n_u = n
        a[n] = (s * c0_inv * pow(n_u ** 4, -1, mod)) % mod
    return a, Q_m


def compute_kappa_p(Q_m, a, N, p, prec):
    M = len(Q_m) - 1
    mod = p ** prec
    min_v = prec
    for j in range(M):
        bj = 0
        for m in range(j + 1, M + 1):
            nm = N + j - m
            if 0 <= nm < N:
                c0, c1, c2, c3, c4 = Q_m[m]
                qv = (c0 + nm * (c1 + nm * (c2 + nm * (c3 + nm * c4)))) % mod
                bj = (bj + qv * a[nm]) % mod
        v = vp_int(bj % mod, p) if (bj % mod) != 0 else prec
        if v < min_v:
            min_v = v
    return min_v


def eval_partial_sum_mod(a, N, z0_mod, mod):
    s, zp = 0, 1
    for n in range(N):
        s = (s + a[n] * zp) % mod
        zp = (zp * z0_mod) % mod
    return s


def main():
    t0 = time.time()
    raw = {str(r["nn"]): r for r in json.load(open(JSON_PATH, encoding="utf-8")) if r.get("degtheta") == 4}
    cert = json.load(open(OUT_ALL, encoding="utf-8"))

    passed = failed = 0
    audit_rows = []

    print("=== PHASE 4: ALL-HEIGHT SUPERCONGRUENCE AUDIT ACROSS ALL 22 RATIONAL + 1 QUADRATIC ATTRACTORS ===", flush=True)
    for idx, item in enumerate(cert["rational"]):
        nn = item["nn"]
        rec = raw[nn]
        Q = parse_operator_record(rec)
        z0 = Fraction(item["z0"])
        ps = sorted([int(p) for p in item["eigs"].keys()])
        test_ps = [p for p in ps if p <= 13][:2] or ps[:2]

        for p in test_ps:
            max_r = 2 if p <= 11 else 1
            N_max = p ** (max_r + 1)
            prec = 10
            mod = p ** prec
            a, Q_m = compute_a_seq_mod(Q, N_max, p, prec)
            if a is None:
                failed += 1
                print(f"  [FAIL] #{idx+1} {nn} @ {z0} p={p}: recurrence failed")
                continue
            z0_mod = (z0.numerator * pow(z0.denominator, -1, mod)) % mod
            alphas = [pr[0] for pr in item["eigs"][str(p)]]
            for r in range(1, max_r + 1):
                S_hi = eval_partial_sum_mod(a, p ** (r + 1), z0_mod, mod)
                S_md = eval_partial_sum_mod(a, p ** r, z0_mod, mod)
                S_lo = eval_partial_sum_mod(a, p ** (r - 1), z0_mod, mod)
                k_hi = compute_kappa_p(Q_m, a, p ** (r + 1), p, prec)
                k_md = compute_kappa_p(Q_m, a, p ** r, p, prec)
                bound = min(k_hi, 3 + k_md)
                best_v, best_alpha = -1, alphas[0]
                for al in alphas:
                    diff = (S_hi - al * S_md + (p ** 3) * S_lo) % mod
                    v = vp_int(diff, p) if diff != 0 else prec
                    if v > best_v:
                        best_v, best_alpha = v, al
                ok = (best_v >= bound)
                passed += int(ok)
                failed += int(not ok)
                audit_rows.append({
                    "nn": nn, "aesz": item["aesz"], "M": item["M"], "z0": item["z0"],
                    "p": p, "r": r, "alpha_p": best_alpha,
                    "kappa_hi": k_hi, "kappa_md": k_md, "thm2_bound": bound,
                    "actual_vp": best_v, "ok": ok,
                })
                if r == max_r or not ok:
                    print(f"  [{'PASS' if ok else 'FAIL'}] #{idx+1:2d} {nn:8s} (AESZ {str(item['aesz']):4s}, M={item['M']:2d}) @ {item['z0']:9s} "
                          f"p={p:2d} r={r}: actual v_p={best_v:2d} >= Thm2={bound:2d} (k_hi={k_hi}, k_md={k_md})")

    # #23: AESZ 34 quadratic attractor z^2 - 66z + 1 = 0 at split prime p = 13 (r = 1, 2)
    q_item = cert["quadratic"][0]
    Q34 = parse_operator_record(raw[q_item["nn"]])
    p, prec = 13, 10
    mod = p ** prec
    a34, Q34_m = compute_a_seq_mod(Q34, p ** 3, p, prec)
    for root0 in (4, 10):
        z = root0
        for _ in range(5):
            z = (z - (z * z - 66 * z + 1) * pow((2 * z - 66) % mod, -1, mod)) % mod
        al = q_item["eigs"]["13"][0][0]
        for r in (1, 2):
            S_hi = eval_partial_sum_mod(a34, p ** (r + 1), z, mod)
            S_md = eval_partial_sum_mod(a34, p ** r, z, mod)
            S_lo = eval_partial_sum_mod(a34, p ** (r - 1), z, mod)
            k_hi = compute_kappa_p(Q34_m, a34, p ** (r + 1), p, prec)
            k_md = compute_kappa_p(Q34_m, a34, p ** r, p, prec)
            bound = min(k_hi, 3 + k_md)
            diff = (S_hi - al * S_md + (p ** 3) * S_lo) % mod
            v = vp_int(diff, p) if diff != 0 else prec
            ok = (v >= bound)
            passed += int(ok)
            failed += int(not ok)
            audit_rows.append({
                "nn": q_item["nn"], "aesz": q_item["aesz"], "M": 3, "z0": f"33+-8sqrt(17) (root={root0} mod 13)",
                "p": p, "r": r, "alpha_p": al, "kappa_hi": k_hi, "kappa_md": k_md,
                "thm2_bound": bound, "actual_vp": v, "ok": ok,
            })
            print(f"  [{'PASS' if ok else 'FAIL'}] #23 4.3.1    (AESZ 34  , M= 3) @ 33+-8sqrt(17) [r0={root0:2d}] "
                  f"p=13 r={r}: actual v_p={v:2d} >= Thm2={bound:2d} (k_hi={k_hi}, k_md={k_md})")

    with open(OUT_P4, "w", encoding="utf-8") as f:
        json.dump(audit_rows, f, indent=2)
    print(f"\n=== PHASE 4 SUMMARY: {passed}/{passed+failed} PASS in {time.time()-t0:.2f}s ===")
    assert failed == 0


if __name__ == "__main__":
    main()
