"""
verify_CY3_attractors.py — Comprehensive p-adic audit of hypergeometric CY3
rank-two attractor supercongruences (Paper 4) using FOLD-TRANS (Engine 16).
"""

from fractions import Fraction
import importlib
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

fold_trans = importlib.import_module("fold-toolkit.fold_trans")
fold_peel = importlib.import_module("fold-toolkit.fold_peel")


def unit_root_mod_p(ap: int, p: int, prec: int) -> int:
    mod = p ** prec
    g = ap % p
    assert g != 0
    cur = p
    while cur < mod:
        nxt = min(mod, cur * cur)
        f = (g * g - ap * g + p ** 3) % nxt
        df = (2 * g - ap) % nxt
        g = (g - f * pow(df, -1, nxt)) % nxt
        cur = nxt
    assert (g * g - ap * g + p ** 3) % mod == 0
    return g


ATTRACTORS = [
    {
        "name": "X_{3,3}(1^6) [Mirror Bicubic, z0 = -1/8]",
        "alphas": [Fraction(1, 3), Fraction(2, 3), Fraction(1, 3), Fraction(2, 3)],
        "z0": Fraction(-1, 8),
        "expected_Pi": [
            [Fraction(1), Fraction(0), Fraction(0), Fraction(0)],
            [Fraction(-1, 6), Fraction(0), Fraction(0), Fraction(0)],
            [Fraction(1, 54), Fraction(0), Fraction(0), Fraction(0)],
            [Fraction(1, 162), Fraction(11, 162), Fraction(5, 18), Fraction(1)],
        ],
        "primes": [
            (5, 3, None, 12, 3),
            (7, 29, None, 12, 3),
            (11, -57, None, 10, 2),
            (13, 20, None, 10, 2),
            (17, -72, None, 8, 1),
            (19, -106, None, 8, 1),
        ],
    },
    {
        "name": "X_{4,3}(1^5, 2) [BKSZ Attractor #2, z0 = -4]",
        "alphas": [Fraction(1, 4), Fraction(3, 4), Fraction(1, 3), Fraction(2, 3)],
        "z0": Fraction(-4, 1),
        "expected_Pi": [
            [Fraction(1), Fraction(0), Fraction(0), Fraction(0)],
            [Fraction(-1, 5), Fraction(0), Fraction(0), Fraction(0)],
            [Fraction(1, 30), Fraction(0), Fraction(0), Fraction(0)],
            [Fraction(7, 180), Fraction(13, 36), Fraction(1), Fraction(1)],
        ],
        "primes": [
            (7, 2, None, 12, 3),
            (11, 30, None, 10, 2),
            (13, -4, None, 10, 2),
            (17, 90, None, 8, 1),
            (19, -28, None, 8, 1),
        ],
    },
]


def main():
    total, passed = 0, 0
    for att in ATTRACTORS:
        print(f"\n================ {att['name']} ================")
        for p, ap4, ap2_exp, prec, max_r in att["primes"]:
            total += 1
            res = fold_trans.build_smooth_crystal_mod_p(
                att["alphas"], att["z0"], p=p, prec=prec, max_r=max_r, m_mult=1
            )
            proj = fold_trans.extract_attractor_projector(
                res["M_mat"], res["J_z0_exact"], ap4=ap4, p=p, prec=prec
            )
            assert res["P_symplectic_ok"] and res["M_symplectic_ok"] and res["col_val_ok"]
            assert all(c["ok"] for c in res["transport_checks"])
            assert all(c["ok"] for c in res["crystal_checks"])
            assert proj["idempotent_ok"] and proj["symplectic_ok"] and proj["commutes_ok"]
            assert proj["row0_ann_ok"]
            assert proj["Pi_rat"] == att["expected_Pi"], (p, proj["Pi_rat"])
            assert proj["ap2"].denominator == 1, (p, proj["ap2"])
            if ap2_exp is not None:
                assert proj["ap2"] == Fraction(ap2_exp), (p, proj["ap2"], ap2_exp)
            assert all(v >= 3 for v in proj["row0_valuations"][1:])
            assert (res["M_mat"][0][0] - ap4) % (p ** 3) == 0

            mod = p ** prec
            F_vals = [v[0] for v in res["v_z0"]]
            v3 = []
            for r in range(1, max_r + 1):
                prev2 = F_vals[r - 2] if r >= 2 else 0
                d = (F_vals[r] - ap4 * F_vals[r - 1] + (p ** 3) * prev2) % mod
                vr = fold_peel.vp_int(d, p)
                target = 3 if r == 1 else min(prec, 4 * r - 1)
                assert vr >= target, (p, r, vr, target)
                v3.append(vr)

            gp = unit_root_mod_p(ap4, p, prec)
            vu = []
            for r in range(1, max_r + 1):
                ratio = (F_vals[r] * pow(F_vals[r - 1], -1, mod)) % mod
                ur = fold_peel.vp_int((ratio - gp) % mod, p)
                assert ur >= min(prec, 3 * r), (p, r, ur)
                vu.append(ur)

            passed += 1
            print(
                f"  [PASS] p={p:2d}: ap4={ap4:4d}, ap2={int(proj['ap2']):3d}, "
                f"row0_vals={proj['row0_valuations']}, 3term_v={v3}, unit_v={vu}"
            )

    print("\n=== General-m (m = 1..5) All-Height Audit on X_{3,3}(1^6) at p = 5 ===")
    att0 = ATTRACTORS[0]
    p, ap4, prec = 5, 3, 14
    mod = p ** prec
    for m in [1, 2, 3, 4, 5]:
        total += 1
        res_m = fold_trans.build_smooth_crystal_mod_p(
            att0["alphas"], att0["z0"], p=p, prec=prec, max_r=2, m_mult=m
        )
        assert all(c["ok"] for c in res_m["transport_checks"])
        assert all(c["ok"] for c in res_m["crystal_checks"])
        F_m = [v[0] for v in res_m["v_z0"]]
        v1 = fold_peel.vp_int((F_m[1] - ap4 * F_m[0]) % mod, p)
        v2 = fold_peel.vp_int((F_m[2] - ap4 * F_m[1] + p ** 3 * F_m[0]) % mod, p)
        vm = fold_peel.vp_int(m, p)
        assert v1 >= 3 and v2 >= 4 * (2 + vm) - 1, (m, v1, v2)
        passed += 1
        print(f"  [PASS] m={m} (v_5(m)={vm}): r=1 -> v_5={v1} (>=3), r=2 -> v_5={v2} (>={4*(2+vm)-1})")

    print(f"\nALL {passed}/{total} CY3 RANK-TWO ATTRACTOR AUDITS PASSED 100%!")


if __name__ == "__main__":
    main()
