"""
Phase 3.3 — Exact Offline Classification of ALL 23 Certified AESZ Rank-2 Attractors:
  1. Bad-prime conductors from P_0(z_0).
  2. Exact Isogeny & Quadratic-Twist Equivalence Classes.
  3. CM discriminant detection for (f_4, f_2).
  4. Exact weight-4 & weight-2 eta-quotient matching (up to quadratic twist!).
"""
from fractions import Fraction
import json
import sys

sys.path.insert(0, r"C:\Users\yoges\dmoen-core\fold-aesz")
from parse_aesz import JSON_PATH, parse_operator_record

OUT_ALL = r"C:\Users\yoges\dmoen-core\fold-aesz\certified_all_attractors.json"


def prime_factors(n: int):
    n = abs(n)
    if n <= 1:
        return []
    facs = set()
    d = 2
    while d * d <= n:
        while n % d == 0:
            facs.add(d)
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        facs.add(n)
    return sorted(facs)


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    r = pow(a, (p - 1) // 2, p)
    return -1 if r == p - 1 else r


def detect_cm(eigs_dict, idx):
    zero_ps = [int(p) for p, prs in eigs_dict.items() if all(pr[idx] == 0 for pr in prs)]
    if len(zero_ps) < 2:
        return None
    for D in [-3, -4, -7, -8, -11, -15, -19, -20, -24, -35, -40, -43, -51, -52, -67]:
        inert_ok, n_inert = True, 0
        for p_str, prs in eigs_dict.items():
            p = int(p_str)
            if D % p == 0:
                continue
            if legendre(D, p) == -1:
                n_inert += 1
                if not any(pr[idx] == 0 for pr in prs):
                    inert_ok = False
                    break
        if inert_ok and n_inert >= 3:
            return D
    return None


def find_twist_relation(eigs1, eigs2):
    shared = sorted(set(eigs1.keys()) & set(eigs2.keys()), key=int)
    if len(shared) < 6:
        return None
    for D in [1, -1, 2, -2, 3, -3, 5, -5, 6, -6, 7, -7, 10, -10, 11, -11, 13, -13, 14, -14, 15, -15, 17, 21, 30, -30]:
        ok4 = ok2 = True
        for ps in shared:
            p = int(ps)
            if D != 1 and abs(D) % p == 0:
                continue
            chi = 1 if D == 1 else legendre(D, p)
            if not any(p1[0] == chi * p2[0] for p1 in eigs1[ps] for p2 in eigs2[ps]):
                ok4 = False
            if not any(p1[1] == chi * p2[1] for p1 in eigs1[ps] for p2 in eigs2[ps]):
                ok2 = False
            if not ok4 and not ok2:
                break
        if ok4 and ok2:
            return ("isog" if D == 1 else f"twist(D={D})")
    return None


def eta_q_expansion(specs, N):
    num = sum(d * e for d, e in specs)
    assert num == 24
    def sigma1(m):
        s, i = 0, 1
        while i * i <= m:
            if m % i == 0:
                s += i + (0 if i * i == m else m // i)
            i += 1
        return s
    S = [sum(e * d * sigma1(k // d) for d, e in specs if k % d == 0) for k in range(N)]
    c = [0] * N
    c[0] = 1
    for n in range(1, N):
        c[n] = -sum(S[k] * c[n - k] for k in range(1, n + 1)) // n
    return [0] + c[: N - 1]


def build_eta_library(N=65):
    w4_specs = {
        "5.4.a.a":  [(1, 4), (5, 4)],
        "6.4.a.a":  [(1, 2), (2, 2), (3, 2), (6, 2)],
        "8.4.a.a":  [(2, 4), (4, 4)],
        "9.4.a.a":  [(3, 8)],
        "12.4.a.a": [(2, 6), (6, 2)],
    }
    w2_specs = {
        "11.2.a.a": [(1, 2), (11, 2)],
        "14.2.a.a": [(1, 1), (2, 1), (7, 1), (14, 1)],
        "15.2.a.a": [(1, 1), (3, 1), (5, 1), (15, 1)],
        "20.2.a.a": [(2, 2), (10, 2)],
        "24.2.a.a": [(2, 1), (4, 1), (6, 1), (12, 1)],
        "27.2.a.a": [(3, 2), (9, 2)],
        "32.2.a.a": [(4, 2), (8, 2)],
        "36.2.a.a": [(6, 4)],
    }
    return ({k: eta_q_expansion(v, N) for k, v in w4_specs.items() if sum(d * e for d, e in v) == 24},
            {k: eta_q_expansion(v, N) for k, v in w2_specs.items() if sum(d * e for d, e in v) == 24})


def main():
    raw = {str(r["nn"]): r for r in json.load(open(JSON_PATH, encoding="utf-8")) if r.get("degtheta") == 4}
    cert = json.load(open(OUT_ALL, encoding="utf-8"))
    all_items = cert["rational"] + cert["quadratic"]
    lib4, lib2 = build_eta_library(N=65)

    print(f"=== COMPLETE CLASSIFICATION OF ALL {len(all_items)} CERTIFIED AESZ RANK-2 ATTRACTORS ===\n")
    for idx, item in enumerate(all_items):
        nn = item["nn"]
        rec = raw[nn]
        Q = parse_operator_record(rec)
        P0 = [Qm[4] for Qm in Q]
        cm4, cm2 = detect_cm(item["eigs"], 0), detect_cm(item["eigs"], 1)

        m4, m2 = [], []
        for lib, target, col in ((lib4, m4, 0), (lib2, m2, 1)):
            for nm, a in lib.items():
                for D in [1, -1, 2, -2, 3, -3, 5, -5, 6, -6, 7, -7, 10, -10, 14, -14]:
                    if all(any(pr[col] == (1 if D == 1 else legendre(D, int(ps))) * a[int(ps)] for pr in prs)
                           for ps, prs in item["eigs"].items() if (D == 1 or abs(D) % int(ps) != 0) and int(ps) < len(a)):
                        target.append(nm if D == 1 else f"{nm} x chi_{D}")
                        break

        if "z0" in item:
            z0 = Fraction(item["z0"])
            val = sum(c * (z0 ** m) for m, c in enumerate(P0))
            bp = sorted(set(prime_factors(val.numerator) + prime_factors(val.denominator) + prime_factors(z0.numerator) + prime_factors(z0.denominator)))
            loc = f"z0={item['z0']:10s}"
        else:
            A, B, C = item["poly"]
            bp = prime_factors(A * C * (B * B - 4 * A * C))
            loc = f"{A}z^2+{B}z+{C}=0 (D={item['D']})"

        print(f"#{idx+1:2d} nn={nn:8s} aesz={str(item['aesz']):5s} M={item['M']:2d} {loc:26s} | "
              f"bad_p={str(bp[:6]):18s} | CM=({cm4},{cm2}) | eta4={m4[:1]} eta2={m2[:1]}")

    print("\n=== ISOGENY & QUADRATIC-TWIST PAIRS AMONG THE 23 ATTRACTORS ===")
    for i in range(len(all_items)):
        for j in range(i + 1, len(all_items)):
            rel = find_twist_relation(all_items[i]["eigs"], all_items[j]["eigs"])
            if rel:
                a, b = all_items[i], all_items[j]
                la = a.get("z0", str(a.get("poly")))
                lb = b.get("z0", str(b.get("poly")))
                print(f"  #{i+1:2d} ({a['nn']}/AESZ {a['aesz']} @ {la})  <-- {rel:13s} -->  #{j+1:2d} ({b['nn']}/AESZ {b['aesz']} @ {lb})")


if __name__ == "__main__":
    main()
