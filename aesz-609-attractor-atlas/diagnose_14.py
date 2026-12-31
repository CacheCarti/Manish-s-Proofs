"""Diagnose the exact weight mu(z) and charpoly of the 14 (tail=True, func=False) AESZ operators!"""
import json
import sys
import flint

sys.path.insert(0, r"C:\Users\yoges\dmoen-core\fold-aesz")
from parse_aesz import JSON_PATH, parse_operator_record
from fold_aesz_modp import (
    _compute_U_recurrence, _build_W_poly_matrix, _build_J_mat_small,
    _poly_mat_mul, _subst_zp, _charpoly_4x4_mod, centered_mod, vp_int, vp_factorial
)

r2a = {r["nn"]: r for r in (json.loads(l) for l in open(r"C:\Users\yoges\dmoen-core\fold-aesz\sweep_584_results_2A.jsonl") if l.strip())}
raw = {str(r["nn"]): r for r in json.load(open(JSON_PATH, encoding="utf-8")) if r.get("degtheta") == 4}
tw = sorted(nn for nn, r in r2a.items() if any(pd.get("ok") and pd.get("tail") and not pd.get("func") for pd in r["primes"].values()))

print(f"=== Diagnosing all {len(tw)} (tail=True, func=False) operators ===")
for nn in tw:
    rec = raw[nn]
    Q = parse_operator_record(rec)
    M = len(Q) - 1
    P0 = flint.fmpq_poly([flint.fmpq(Q[m][4].numerator, Q[m][4].denominator) for m in range(M + 1)])
    R3 = flint.fmpq_poly([flint.fmpq(Q[m][3].numerator, Q[m][3].denominator) for m in range(M + 1)])
    Z = flint.fmpq_poly([0, 1])
    # Exact log-derivative of mu: theta(mu)/mu = R3 / (2*P0)
    # Check 2*theta(P0) - R3 vs P0 (residue at roots of P0 gives exponent of mu!)
    D = 2 * Z * P0.derivative() - R3
    # Compute quotient/gcd info
    print(f"\n  {nn} (aesz={rec.get('aesz')}, M={M}):")
    print(f"    P0 = {P0}")
    print(f"    D  = 2*z*P0' - R3 = {D}")
    # Check actual mu = P0 / A_s via series exponent
    # Check whether (P0 * R3' / ...) no, check first 4 terms of mu(z) = exp(int R3/(2*z*P0))
    flint.ctx.cap = 2 * M + 4
    P0_s = flint.fmpq_series(P0.coeffs())
    D_s = flint.fmpq_series(D.coeffs())
    g_s = flint.fmpq_series([D_s[k + 1] for k in range(2 * M + 3)]) / (flint.fmpq(2) * P0_s)
    int_g = flint.fmpq_series([flint.fmpq(0)] + [g_s[k - 1] / flint.fmpq(k) for k in range(1, 2 * M + 2)])
    A_s = int_g.exp()
    # Check small powers A_s^k for k in (1, 2, 3, 4, 6) -> is A_s^k rational (small poly)?
    found_k = None
    for k in (1, 2, 3, 4, 6, -2, -3, -4):
        if k > 0:
            Ak = A_s ** k
        else:
            Ak = (flint.fmpq_series([1]) / A_s) ** (-k)
        nz = max((j for j in range(2 * M + 1) if Ak[j] != 0), default=0)
        if nz <= M + 2:
            found_k = (k, flint.fmpq_poly([Ak[j] for j in range(nz + 1)]))
            break
    print(f"    A_s^k poly match: {found_k}")
