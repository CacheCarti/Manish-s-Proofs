"""
End-to-end smoke test for fold-toolkit (Engines 12-15).
Run from C:\\Users\\yoges\\dmoen-core:
    python -m fold-toolkit.test_fold_toolkit
or directly:
    python fold-toolkit/test_fold_toolkit.py
"""

from fractions import Fraction
import os
import sys

# Allow direct execution as well as module execution
HERE = os.path.dirname(os.path.abspath(__file__))
PARENT = os.path.dirname(HERE)
if PARENT not in sys.path:
    sys.path.insert(0, PARENT)

import importlib
fold_dual = importlib.import_module("fold-toolkit.fold_dual")
fold_conifold = importlib.import_module("fold-toolkit.fold_conifold")
fold_peel = importlib.import_module("fold-toolkit.fold_peel")
fold_cert = importlib.import_module("fold-toolkit.fold_cert")


def test_fold_dual():
    print("=== [Engine 12] FOLD-DUAL ===")
    # 1. A.3 (L_5, z=-1, self-dual a_u = 1/4, symmetric)
    J5 = fold_dual.compute_lagrange_concomitant(5, Fraction(1, 4), sign=-1)
    assert fold_dual.is_symmetric(J5)
    assert fold_dual.matrix_rank(J5) == 5
    J5_odd = fold_dual.submatrix(J5, [1, 3])
    info = fold_dual.analyze_2x2_block(J5_odd, scale=(Fraction(1, 4), Fraction(1, 64)))
    assert info["J_eta_inv"] == [[Fraction(0), Fraction(-128)], [Fraction(-128), Fraction(256)]]
    assert info["isotropic_lines_of_J_inv"] == [(Fraction(1), Fraction(0)), (Fraction(1), Fraction(1))]
    mum5 = fold_dual.check_mum_duality(5, p=5)
    assert mum5["N_transpose_J_eq_minus_J_N"] and mum5["D_J_D_eq_p_pow_n_minus_1_J"]
    print("  [PASS] A.3 (L_5): sym rank-5 J, hyperbolic lines (1,0) & (1,1) -> mu=1, MUM duality OK")

    # 2. Quintic CY3 (L_4, z=-1, self-dual a_u = 1/4, symplectic GSp_4!)
    J4 = fold_dual.compute_lagrange_concomitant(4, Fraction(1, 4), sign=-1)
    assert fold_dual.is_skew_symmetric(J4)
    assert fold_dual.matrix_rank(J4) == 4
    mum4 = fold_dual.check_mum_duality(4, p=7)
    assert mum4["is_skew_symmetric"] and mum4["N_transpose_J_eq_minus_J_N"]
    print("  [PASS] Quintic CY3 (L_4): skew-sym rank-4 GSp_4 pairing, MUM duality OK")

    # 3. D.3 (L_6 vs L_6_bar, z=+1, a_u = 1/6, b_v = 1/3)
    J6 = fold_dual.compute_lagrange_concomitant(6, Fraction(1, 6), Fraction(1, 3), sign=1)
    assert fold_dual.matrix_rank(J6) == 4
    assert J6[1][3] == 0 and J6[3][3] == 0
    print("  [PASS] D.3 (L_6 vs L_6_bar at z=+1): rank-4 conifold pairing, col 3 identically 0")


def test_fold_conifold():
    print("=== [Engine 13] FOLD-CONIFOLD ===")
    # 1. D.3 (L_6, n=6, alpha=(1/3)^6) at p=7
    d3_alphas = [Fraction(1, 3)] * 6
    assert fold_conifold.indicial_exponents_at_one(d3_alphas) == [0, 1, 2, 3, 3, 4]
    th = fold_conifold.mahler_conifold_threshold(6, 7, 25)
    assert th["min_val_for_d_ge_n"] == 6 and not th["failing_degrees"]
    res_d3 = fold_conifold.build_conifold_crystal_mod_p(d3_alphas, p=7, prec=18, D_max=20, max_r=2)
    for chk in res_d3["checks"]:
        assert all(v >= chk["target"] for v in chk["valuations"]), chk
    print(f"  [PASS] D.3 at p=7: indicial={fold_conifold.indicial_exponents_at_one(d3_alphas)}, checks={res_d3['checks']}")

    # 2. Quintic CY3 (L_4, n=4, alpha=(1/5, 2/5, 3/5, 4/5)) at p=11!
    q_alphas = [Fraction(1, 5), Fraction(2, 5), Fraction(3, 5), Fraction(4, 5)]
    exps_q = fold_conifold.indicial_exponents_at_one(q_alphas)
    assert exps_q == [0, 1, 1, 2], exps_q
    th_q = fold_conifold.mahler_conifold_threshold(4, 11, 25)
    assert th_q["min_val_for_d_ge_n"] == 4 and not th_q["failing_degrees"]
    res_q = fold_conifold.build_conifold_crystal_mod_p(q_alphas, p=11, prec=14, D_max=16, max_r=2)
    for chk in res_q["full_checks"]:
        assert all(v >= chk["target"] for v in chk["valuations"]), chk
    print(f"  [PASS] Quintic CY3 at p=11: indicial={exps_q}, full_checks={res_q['full_checks']}")


def test_fold_peel():
    print("=== [Engine 14] FOLD-PEEL ===")
    rows, bad = {}, {}
    for q in [7, 13, 19]:
        r, b = fold_peel.d3_dougall_q_row(q)
        rows[q] = r
        bad[q] = b
    rep = fold_peel.audit_q_probe_rows(rows, bad)
    assert rep["gcd_numerators"] == 563576832
    assert rep["joint_exceptions"] == [7, 13, 19, 31]
    print(f"  [PASS] D.3 q in {{7,13,19}}: gcd={rep['gcd_numerators']} = {rep['gcd_factors']}, joint_exc={rep['joint_exceptions']}")


def test_fold_cert():
    print("=== [Engine 15] FOLD-CERT ===")
    w = fold_cert.emit_lean_gcd_witness([24, 36, 60], "demo_gcd")
    assert "((24 : Int) = 12 * 2)" in w and "((12 : Nat) = 2 ^ 2 * 3)" in w
    p1 = os.path.join(PARENT, "fold-swisher", "Paper1_Swisher_H3_Complete_AllHeight.tex")
    p2 = os.path.join(PARENT, "fold-swisher", "Paper2_Swisher_A3_D3_Morita_Crystals.tex")
    for p in (p1, p2):
        r = fold_cert.lint_tex_file(p)
        assert r["non_ascii_count"] == 0 and not r["missing_refs"] and not r["missing_cites"] and r["balanced_envs"], r
        print(f"  [PASS] Linted {os.path.basename(p)}: {r['lines']} lines, 0 non-ASCII, 0 missing refs/cites, {len(r['red_flags'])} flags")


if __name__ == "__main__":
    test_fold_dual()
    test_fold_conifold()
    test_fold_peel()
    test_fold_cert()
    print("\nALL FOLD-TOOLKIT (ENGINES 12-15) SMOKE TESTS PASSED 100%!")
