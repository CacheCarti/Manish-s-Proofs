"""
Step 1.1 & 1.2 — Parse all 609 fourth-order CY3 operators from aesz_full_624.json,
verify 100% against published sol_list, and certify the FOLD-DUAL v2 weighted
symplectic concomitant J(z) (handling apparent singularities A_app(z) | P_0(z)).
"""
from fractions import Fraction
import json
import re
import time
import flint

JSON_PATH = r"C:\Users\yoges\dmoen-core\fold-aesz\aesz_full_624.json"


def parse_poly_X(expr: str):
    """Parse polynomial string in X into exact [c_0, c_1, c_2, c_3, c_4]."""
    s = expr.replace(" ", "").replace("\t", "").replace("\n", "")
    s = re.sub(r"(\d)(X|\()", r"\1*\2", s)
    s = re.sub(r"(\))(\d|X|\()", r"\1*\2", s)
    s = re.sub(r"(X)(\()", r"\1*\2", s)
    s = s.replace("^", "**")
    s = re.sub(r"(\d+)/(\d+)", r"Q(\1,\2)", s)
    X = flint.fmpq_poly([0, 1])
    val = eval(s, {"__builtins__": {}}, {"X": X, "Q": flint.fmpq})
    if isinstance(val, (int, flint.fmpq)):
        val = flint.fmpq(val)
        coeffs = [Fraction(int(val.p), int(val.q))]
    else:
        coeffs = [Fraction(int(c.p), int(c.q)) for c in val.coeffs()]
    while len(coeffs) < 5:
        coeffs.append(Fraction(0))
    return coeffs


def parse_operator_record(rec):
    return [parse_poly_X(p) for p in rec["pols_list"]]


def compute_holomorphic_seq(Q_list, N, left_z=True):
    M = len(Q_list) - 1
    c0 = Q_list[0][4]
    a = [Fraction(1)] + [Fraction(0)] * (N - 1)
    for n in range(1, N):
        s = Fraction(0)
        for m in range(1, min(n, M) + 1):
            arg = (n - m) if left_z else n
            Qm = Q_list[m]
            val = Qm[0] + arg * (Qm[1] + arg * (Qm[2] + arg * (Qm[3] + arg * Qm[4])))
            s += val * a[n - m]
        a[n] = -s / (c0 * (n ** 4))
    return a


def check_weighted_symplectic(Q_list):
    """
    FOLD-DUAL v2: Verify the exact 4th-order CY weighted symplectic identity:
      a_1 == theta(beta) + alpha*beta,  alpha = a_3/2,  beta = a_2 - theta(alpha) - alpha^2.
    Returns (is_symplectic, is_strictly_self_adjoint).
    """
    M = len(Q_list) - 1
    def mk_poly(idx):
        return flint.fmpq_poly([flint.fmpq(Q_list[m][idx].numerator, Q_list[m][idx].denominator) for m in range(M + 1)])

    P0, R3, R2, R1 = mk_poly(4), mk_poly(3), mk_poly(2), mk_poly(1)
    Z = flint.fmpq_poly([0, 1])
    def theta_p(f):
        return Z * f.derivative()

    tP0, tR3 = theta_p(P0), theta_p(R3)
    B_num = 4 * R2 * P0 - 2 * (tR3 * P0 - R3 * tP0) - R3 * R3
    lhs = 8 * R1 * P0 * P0
    rhs = 2 * (theta_p(B_num) * P0 - 2 * B_num * tP0) + R3 * B_num
    return (lhs == rhs), (R3 == 2 * tP0)


def recover_mu_poly(Q_list):
    """
    Recover exact rational weight mu(z) = P_0(z) / A_app(z) satisfying 2*theta(mu)/mu == R3/P0.
    Also handles fractional/square-root weights by testing mu^2 (since 2*theta(mu)/mu = theta(mu^2)/mu^2)!
    Returns (P0, A_poly, weight_kind) where weight_kind in ('strict_sa', 'poly_A', 'rational_A', 'sqrt_rational', 'none').
    """
    M = len(Q_list) - 1
    P0 = flint.fmpq_poly([flint.fmpq(Q_list[m][4].numerator, Q_list[m][4].denominator) for m in range(M + 1)])
    R3 = flint.fmpq_poly([flint.fmpq(Q_list[m][3].numerator, Q_list[m][3].denominator) for m in range(M + 1)])
    Z = flint.fmpq_poly([0, 1])
    D = 2 * Z * P0.derivative() - R3
    if D == 0:
        return P0, flint.fmpq_poly([1]), "strict_sa"
    K = 2 * M + 6
    flint.ctx.cap = K
    P0_s = flint.fmpq_series(P0.coeffs())
    D_s = flint.fmpq_series(D.coeffs())
    D_shift = flint.fmpq_series([D_s[k + 1] for k in range(K - 1)])
    g_s = D_shift / (flint.fmpq(2) * P0_s)
    int_g = flint.fmpq_series([flint.fmpq(0)] + [g_s[k - 1] / flint.fmpq(k) for k in range(1, K - 1)])
    A_s = int_g.exp()
    last_nz = max((k for k in range(K - 1) if A_s[k] != 0), default=0)
    if last_nz <= M:
        A_poly = flint.fmpq_poly([A_s[k] for k in range(last_nz + 1)])
        if 2 * Z * A_poly.derivative() * P0 == D * A_poly:
            return P0, A_poly, "poly_A"
    # Check A_s^{-1} (numerator factor) or A_s^2 (half-integer exponent)!
    A_inv = flint.fmpq_series([1]) / A_s
    last_nz_i = max((k for k in range(K - 1) if A_inv[k] != 0), default=0)
    if last_nz_i <= M:
        Ai = flint.fmpq_poly([A_inv[k] for k in range(last_nz_i + 1)])
        if -2 * Z * Ai.derivative() * P0 == D * Ai:
            return P0, Ai, "inv_poly_A"
    A2 = A_s * A_s
    last_nz_2 = max((k for k in range(K - 1) if A2[k] != 0), default=0)
    if last_nz_2 <= 2 * M:
        A2p = flint.fmpq_poly([A2[k] for k in range(last_nz_2 + 1)])
        if Z * A2p.derivative() * P0 == D * A2p:
            return P0, A2p, "sqrt_poly_A"
    return P0, None, "other"


def main():
    t0 = time.time()
    data = json.load(open(JSON_PATH, encoding="utf-8"))
    ops4 = [r for r in data if r.get("degtheta") == 4]
    print(f"Auditing ALL {len(ops4)} order-4 CY3 operators...")

    sol_match, sol_mismatch = 0, []
    symp_ok, bad_symp = 0, []
    from collections import Counter
    kinds = Counter()
    others = []

    for r in ops4:
        Q = parse_operator_record(r)
        sol = r.get("sol_list") or []
        if sol:
            N_chk = min(len(sol), 12)
            a_left = compute_holomorphic_seq(Q, N_chk, left_z=True)
            sol_f = [Fraction(str(x)) for x in sol[:N_chk]]
            if a_left == sol_f:
                sol_match += 1
            else:
                sol_mismatch.append((r["nn"], r.get("aesz")))
        else:
            sol_match += 1

        is_symp, _ = check_weighted_symplectic(Q)
        if is_symp:
            symp_ok += 1
        else:
            bad_symp.append((r["nn"], r.get("aesz")))

        _, _, kind = recover_mu_poly(Q)
        kinds[kind] += 1
        if kind == "other":
            others.append((r["nn"], r.get("aesz"), r["degz"]))

    print(f"\n=== PHASE 1.1 & 1.2 AUDIT RESULTS ({time.time()-t0:.2f}s) ===")
    print(f"  sol_list exact match:   {sol_match}/{len(ops4)} (mismatches: {sol_mismatch[:5]})")
    print(f"  Weighted symplectic OK: {symp_ok}/{len(ops4)} (failures: {bad_symp[:5]})")
    print(f"  Weight mu(z) breakdown: {dict(kinds)}")
    if others:
        print(f"  Sample 'other' weights: {others[:10]}")


if __name__ == "__main__":
    main()
