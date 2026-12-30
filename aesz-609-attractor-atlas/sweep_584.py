"""
Phase 2: Full Multi-Core Sweep of ALL 584 Symplectic AESZ Calabi-Yau 3-Fold Operators!
- Stage 2A: p in [7, 11, 13, 17, 19] (all 584 operators) + full CdlOvS alpha_3/zeta_p(3) census!
- Stage 2B: p in [23, 29, 31] (extending all 584 operators to 8 primes, CRT modulus > 6.6e9)!
Streams results incrementally to fold-aesz/sweep_584_results.jsonl.
"""
from concurrent.futures import ProcessPoolExecutor, as_completed
import json
import os
import sys
import time

sys.path.insert(0, r"C:\Users\yoges\dmoen-core\fold-aesz")
sys.path.insert(0, r"C:\Users\yoges\dmoen-core\fold-cdlovs")
from parse_aesz import JSON_PATH, parse_operator_record, check_weighted_symplectic
from fold_aesz_modp import build_crystal_and_scan_modp, vp_int
from frob_lab import zeta_p_odd, recognize_rational_mod

OUT_JSONL = r"C:\Users\yoges\dmoen-core\fold-aesz\sweep_584_results.jsonl"


def process_one_operator(args):
    """Worker: run Engine 19 across requested primes for one symplectic AESZ operator."""
    rec, primes, zps = args
    nn = str(rec["nn"])
    aesz = rec.get("aesz")
    M = rec["degz"]
    Q = parse_operator_record(rec)

    t0 = time.time()
    prime_data = {}
    cdlovs = {}
    for p in primes:
        # Use prec=5 for p <= 19, prec=5 (check_all_tails=False, func_eq still checked on ALL smooth pts!) for p >= 23
        check_tails = (p <= 19)
        try:
            res = build_crystal_and_scan_modp(Q, p=p, prec=5, check_all_tails=check_tails)
        except Exception as exc:
            res = {"ok": False, "reason": f"exc:{exc}"}
        if not res["ok"]:
            prime_data[str(p)] = {"ok": False, "reason": res.get("reason")}
            continue
        # Extract compact rank-2 hits and CdlOvS ratio
        ep = res["eff_prec"]
        lam3 = res["lam3"]
        v3 = vp_int(lam3, p)
        if p in zps and v3 >= 3 and ep >= 5:
            m2 = p ** (ep - 3)
            rat = ((lam3 // (p ** 3)) * pow(zps[p] % m2, -1, m2)) % m2
            cdlovs[str(p)] = {"rat_mod": rat, "mod": m2}
        # Save only compact summary + rank2_hits (keep euler_table out of JSONL to stay small & fast,
        # OR save euler_table only for hits - wait: rank2_hits already has (z0_bar, ap, bp, splits)!)
        prime_data[str(p)] = {
            "ok": True,
            "eff": ep,
            "tail": res["tail_ok"],
            "func": res["func_eq_ok"],
            "smooth": res["n_smooth"],
            "lam3": lam3,
            "hits": [[z, ap, bp, sp] for (z, ap, bp, sp) in res["rank2_hits"]],
        }

    # Combine CdlOvS across primes via CRT if we have >= 2 primes!
    cdlovs_rat = None
    if len(cdlovs) >= 2:
        # CRT across available primes
        M_crt, val_crt = 1, 0
        for ps, info in cdlovs.items():
            m_i, r_i = info["mod"], info["rat_mod"]
            # Solve val_crt + M_crt * k = r_i (mod m_i)
            k = ((r_i - val_crt) * pow(M_crt, -1, m_i)) % m_i
            val_crt += M_crt * k
            M_crt *= m_i
        rq = recognize_rational_mod(val_crt, M_crt, max_den=5000)
        if rq is not None:
            cdlovs_rat = str(rq)

    return {
        "nn": nn,
        "aesz": aesz,
        "M": M,
        "c3": rec.get("c3"),
        "h3": rec.get("h3"),
        "cdlovs_alpha3_over_zp3": cdlovs_rat,
        "primes": prime_data,
        "dt": round(time.time() - t0, 3),
    }


def main():
    stage = sys.argv[1] if len(sys.argv) > 1 else "2A"
    if stage == "2A":
        primes = [7, 11, 13, 17, 19]
    elif stage == "2B":
        primes = [23, 29, 31]
    else:
        primes = [int(x) for x in stage.split(",")]

    zps = {p: zeta_p_odd(3, p, 8) for p in primes}
    data = json.load(open(JSON_PATH, encoding="utf-8"))
    ops4 = [r for r in data if r.get("degtheta") == 4]
    symp_ops = [r for r in ops4 if check_weighted_symplectic(parse_operator_record(r))[0]]
    if stage == "2B":
        # Filter to the 535 genuine CY3s that passed func_eq_ok in Stage 2A!
        p2a = OUT_JSONL.replace(".jsonl", "_2A.jsonl")
        good_nns = set()
        for line in open(p2a, encoding="utf-8"):
            if not line.strip():
                continue
            row = json.loads(line)
            if any(pd.get("ok") and pd.get("func") for pd in row["primes"].values()):
                if not any(pd.get("ok") and not pd.get("func") for pd in row["primes"].values()):
                    good_nns.add(row["nn"])
        symp_ops = [r for r in symp_ops if str(r["nn"]) in good_nns]
    # Sort by M DESCENDING for optimal multiprocessing bin-packing (LPT scheduling)
    symp_ops.sort(key=lambda r: r["degz"], reverse=True)

    out_path = OUT_JSONL.replace(".jsonl", f"_{stage}.jsonl")
    done_nns = set()
    if os.path.exists(out_path):
        for line in open(out_path, encoding="utf-8"):
            if line.strip():
                done_nns.add(json.loads(line)["nn"])

    todo = [r for r in symp_ops if str(r["nn"]) not in done_nns]
    n_workers = max(1, min(os.cpu_count() or 4, 12))
    print(f"=== Phase 2 ({stage}): {len(todo)}/{len(symp_ops)} symplectic AESZ ops x primes={primes} on {n_workers} workers ===", flush=True)

    t_start = time.time()
    completed = len(done_nns)
    ok_primes_cnt = 0
    total_primes_cnt = 0
    func_fail_cnt = 0

    with open(out_path, "a", encoding="utf-8") as fout:
        with ProcessPoolExecutor(max_workers=n_workers) as pool:
            futs = [pool.submit(process_one_operator, (r, primes, zps)) for r in todo]
            for fut in as_completed(futs):
                row = fut.result()
                fout.write(json.dumps(row) + "\n")
                fout.flush()
                completed += 1
                for p_str, pd in row["primes"].items():
                    total_primes_cnt += 1
                    if pd.get("ok"):
                        ok_primes_cnt += 1
                        if not pd.get("func"):
                            func_fail_cnt += 1
                if completed % 50 == 0 or completed == len(symp_ops):
                    elapsed = time.time() - t_start
                    print(f"  [{completed:3d}/{len(symp_ops)}] elapsed={elapsed:6.1f}s | "
                          f"ok_prime_runs={ok_primes_cnt}/{total_primes_cnt} | func_eq_fails={func_fail_cnt} | "
                          f"last={row['nn']} (M={row['M']}, {row['dt']}s)", flush=True)

    print(f"\n=== DONE Phase 2 ({stage}) in {time.time()-t_start:.1f}s! Output -> {out_path} ===", flush=True)


if __name__ == "__main__":
    main()
