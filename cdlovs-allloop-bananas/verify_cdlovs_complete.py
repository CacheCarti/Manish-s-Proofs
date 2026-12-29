"""
FOLD Paper 8 Verification Suite (verify_cdlovs_complete.py)
Verifies:
  1. Exact combinatorial identity: a_n^{oct(L+1)} == C(2n,n) * a_n^{ban(L)} for L=2..8, n<25
  2. Exact eps-multiplicativity Lemma 1: u_n^{L1*L2}(eps) == u_n^{L1}(eps) * u_n^{L2}(eps)
  3. All-Loop Equal-Mass Banana CdlOvS Theorem (L=4, 5, 6 across multiple primes)
  4. Universal Hadamard-Frobenius Additivity Law across 17 hypergeometric & non-hypergeometric
     Hadamard products (including k=5 on d=6: b2*ban4 -> -14/3, -62/5 and oct(6) -> -8/3, -32/5).
"""
from fractions import Fraction
from math import comb, factorial
import time
import flint
from frob_lab import (
    zeta_p_odd, recognize_rational_mod, find_pf_operator_flint,
    extract_frob_constants, banana_seq, vp_int
)

PASSED = 0
FAILED = 0


def check(cond, label):
    global PASSED, FAILED
    if cond:
        PASSED += 1
        print(f"  [PASS] {label}")
    else:
        FAILED += 1
        print(f"  [FAIL] {label}")


def oct_seq_direct(s, N):
    flint.ctx.cap = N
    I0 = flint.fmpq_series([flint.fmpq(1, factorial(k)**2) for k in range(N)])
    P = I0 ** s
    return [int((P[n] * factorial(2 * n)).p) for n in range(N)]


def eps_series(Q, N, K_eps):
    M, d = len(Q) - 1, len(Q[0]) - 1
    u = [[flint.fmpq(1)] + [flint.fmpq(0)] * (K_eps - 1)] + [None] * (N - 1)
    for n in range(1, N):
        rhs = [flint.fmpq(0)] * K_eps
        for m in range(1, min(n, M) + 1):
            nm = n - m
            qj = [flint.fmpq(0)] * K_eps
            for r, coef in enumerate(Q[m]):
                if coef == 0:
                    continue
                c = flint.fmpq(int(coef.numerator), int(coef.denominator))
                for s in range(min(r, K_eps - 1) + 1):
                    qj[s] += c * comb(r, s) * (nm ** (r - s))
            unm = u[n - m]
            for i in range(K_eps):
                if qj[i] != 0:
                    for j in range(K_eps - i):
                        rhs[i + j] -= qj[i] * unm[j]
        nd = flint.fmpq(n**d)
        un = [flint.fmpq(0)] * K_eps
        for s in range(K_eps):
            val = rhs[s]
            for j in range(1, min(s, d) + 1):
                val -= comb(d, j) * (n ** (d - j)) * un[s - j]
            un[s] = val / nd
        u[n] = un
    return u


def verify_constants(name, Q, p, prec, expected_dict, odd_only=True):
    zps = {k: zeta_p_odd(k, p, prec + 4) for k in expected_dict if k % 2 == 1 and k >= 3}
    r = extract_frob_constants(Q, p=p, prec=prec, odd_only=odd_only)
    check(r["ok"] and r["tail_ok"], f"{name} (p={p}): overconvergent tail_ok=True (eff={r.get('eff_prec')})")
    if not r["ok"]:
        return
    ep = r["eff_prec"]
    for k, exp_rat in expected_dict.items():
        v = r["lam"][k]
        if exp_rat == 0:
            check(v % (p**ep) == 0, f"{name} (p={p}): lambda_{k} == 0 mod {p}^{ep}")
        else:
            vk = vp_int(v, p)
            mk = p ** (ep - k)
            rat = ((v // (p**k)) * pow(zps[k] % mk, -1, mk)) % mk
            got = recognize_rational_mod(rat, mk, max_den=500)
            check(vk >= k and got == exp_rat,
                  f"{name} (p={p}): alpha_{k}/zeta_p({k}) == {exp_rat} (got {got}, mod {p}^{ep-k})")


if __name__ == "__main__":
    t_start = time.time()
    print("=== SECTION 1: Combinatorial Identity a_n^{oct(L+1)} == C(2n,n) * a_n^{ban(L)} ===")
    for L in range(2, 9):
        ban = banana_seq(L, 25)
        oct_d = oct_seq_direct(L + 1, 25)
        check(all(oct_d[n] == comb(2 * n, n) * ban[n] for n in range(25)),
              f"L={L}: oct({L+1}) == C(2n,n) * ban({L}) for 0<=n<25")

    print("\n=== SECTION 2: Exact eps-Multiplicativity (Lemma 1) ===")
    N_seq = 50
    c1 = [comb(2 * n, n) for n in range(N_seq)]
    b2 = [comb(2 * n, n)**2 for n in range(N_seq)]
    ap_ell = [sum(comb(n, k)**2 * comb(n + k, k) for k in range(n + 1)) for n in range(N_seq)]
    ban4 = banana_seq(4, N_seq)
    Q_c1 = find_pf_operator_flint(c1, 1, 2)
    Q_b2 = find_pf_operator_flint(b2, 2, 2)
    Q_ap = find_pf_operator_flint(ap_ell, 2, 3)
    Q_b4 = find_pf_operator_flint(ban4, 4, 4)
    Q_o5 = find_pf_operator_flint([x * y for x, y in zip(c1, ban4)], 5, 4)
    Q_b2ap = find_pf_operator_flint([x * y for x, y in zip(b2, ap_ell)], 4, 4)
    for label, Q1, Q2, Q12, Ke in [
        ("c1 * ban4 == oct5 (mod eps^6)", Q_c1, Q_b4, Q_o5, 6),
        ("b2 * ap_ell (mod eps^6)", Q_b2, Q_ap, Q_b2ap, 6),
    ]:
        u1, u2, u12 = eps_series(Q1, 15, Ke), eps_series(Q2, 15, Ke), eps_series(Q12, 15, Ke)
        ok = all([sum(u1[n][i] * u2[n][s - i] for i in range(s + 1)) for s in range(Ke)] == u12[n] for n in range(15))
        check(ok, f"Lemma 1: {label} for all 0<=n<15")

    print("\n=== SECTION 3: All-Loop Equal-Mass Banana CdlOvS Theorem (L=4, 5, 6) ===")
    ban5 = banana_seq(5, 55)
    ban6 = banana_seq(6, 70)
    Q_b5 = find_pf_operator_flint(ban5, 5, 5)
    Q_b6 = find_pf_operator_flint(ban6, 6, 6)
    for p in [7, 11, 13]:
        verify_constants("Banana L=4 (AESZ 34)", Q_b4, p, 8, {3: Fraction(-2, 3)})
    for p in [5, 7, 11]:
        verify_constants("Banana L=5 (CY4)", Q_b5, p, 8, {3: Fraction(-2, 3), 4: Fraction(0)}, odd_only=False)
    for p, pr in [(7, 14), (11, 12)]:
        verify_constants("Banana L=6 (CY5)", Q_b6, p, pr, {3: Fraction(-2, 3), 5: Fraction(-2, 5)})

    print("\n=== SECTION 4: Hadamard-Frobenius Additivity Law (17 Families) ===")
    N2 = 75
    c1 = [comb(2 * n, n) for n in range(N2)]
    b2 = [comb(2 * n, n)**2 for n in range(N2)]
    c2 = [comb(3 * n, n) * comb(2 * n, n) for n in range(N2)]
    d2_4 = [comb(4 * n, 2 * n) * comb(2 * n, n) for n in range(N2)]
    d2_6 = [factorial(6 * n) // (factorial(3 * n) * factorial(2 * n) * factorial(n)) for n in range(N2)]
    ap_ell = [sum(comb(n, k)**2 * comb(n + k, k) for k in range(n + 1)) for n in range(N2)]
    ap_k3 = [sum(comb(n, k)**2 * comb(n + k, k)**2 for k in range(n + 1)) for n in range(N2)]
    franel = [sum(comb(n, k)**3 for k in range(n + 1)) for n in range(N2)]
    ban2 = banana_seq(2, N2)
    ban3 = banana_seq(3, N2)
    ban4 = banana_seq(4, N2)
    ban5 = banana_seq(5, N2)

    hadamard_cases = [
        ("b2*b2 (C(2n,n)^4)", [x * x for x in b2], 4, 2, {3: Fraction(-8)}, 8),
        ("b2*c2", [x * y for x, y in zip(b2, c2)], 4, 2, {3: Fraction(-12)}, 8),
        ("b2*ap_ell", [x * y for x, y in zip(b2, ap_ell)], 4, 4, {3: Fraction(-6)}, 8),
        ("ap_ell*ap_ell (AESZ 17)", [x * x for x in ap_ell], 4, 6, {3: Fraction(-4)}, 8),
        ("d2_4*ap_ell", [x * y for x, y in zip(d2_4, ap_ell)], 4, 4, {3: Fraction(-20)}, 8),
        ("d2_6*ap_ell", [x * y for x, y in zip(d2_6, ap_ell)], 4, 4, {3: Fraction(-62)}, 8),
        ("b2*franel", [x * y for x, y in zip(b2, franel)], 4, 4, {3: Fraction(-5)}, 8),
        ("franel*franel", [x * x for x in franel], 4, 6, {3: Fraction(-2)}, 8),
        ("b2*ban2", [x * y for x, y in zip(b2, ban2)], 4, 4, {3: Fraction(-14, 3)}, 8),
        ("ban2*ban2", [x * x for x in ban2], 4, 6, {3: Fraction(-4, 3)}, 8),
        ("c1*ban3 (oct 4)", [x * y for x, y in zip(c1, ban3)], 4, 4, {3: Fraction(-8, 3)}, 8),
        ("c1*ban4 (oct 5)", [x * y for x, y in zip(c1, ban4)], 5, 4, {3: Fraction(-8, 3)}, 8),
        ("c1*ban5 (oct 6, k=3,5)", [x * y for x, y in zip(c1, ban5)], 6, 4, {3: Fraction(-8, 3), 5: Fraction(-32, 5)}, 13),
        ("b2*ban3 (b2*Domb)", [x * y for x, y in zip(b2, ban3)], 5, 4, {3: Fraction(-14, 3)}, 9),
        ("c1*ap_k3", [x * y for x, y in zip(c1, ap_k3)], 4, 4, {3: Fraction(-29, 6)}, 8),
        ("b2*ap_k3", [x * y for x, y in zip(b2, ap_k3)], 5, 4, {3: Fraction(-41, 6)}, 9),
        ("b2*ban4 (d=6, k=3,5)", [x * y for x, y in zip(b2, ban4)], 6, 4, {3: Fraction(-14, 3), 5: Fraction(-62, 5)}, 13),
    ]
    for label, seq, d, md, exp, pr in hadamard_cases:
        Q = find_pf_operator_flint(seq, d, md)
        check(Q is not None, f"{label}: PF operator found (d={d})")
        if Q is not None:
            for p in [7, 11]:
                if d >= 6 and p == 11:
                    continue
                verify_constants(label, Q, p, pr, exp)

    print(f"\n=== SUMMARY: {PASSED}/{PASSED+FAILED} PASS ({time.time()-t_start:.2f}s) ===")
    assert FAILED == 0
