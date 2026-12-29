"""
fold-toolkit: Additive FOLD Engines 12-15 (pure Python stdlib, zero dependencies).

Does NOT modify any existing FOLD or dmoen-core code. Provides reusable,
exact-arithmetic building blocks extracted from the referee-proof Swisher
(H.3), (A.3), and (D.3) manuscripts:

  - fold_dual     (Engine 12: FOLD-DUAL)     Lagrange bilinear concomitant J(t)
                                              & hyperbolic / symplectic duality
  - fold_conifold (Engine 13: FOLD-CONIFOLD) Pole-free P_k(theta) conifold
                                              Morita-Frobenius crystal F_con(1)
  - fold_peel     (Engine 14: FOLD-PEEL)     Multi-level base-p peel & q-probe
                                              determinant / bad-prime auditor
  - fold_cert     (Engine 15: FOLD-CERT)     Lean 4.37 Bezout-witness emitter
                                              & clean-room LaTeX referee linter
  - fold_trans    (Engine 16: FOLD-TRANS)    Smooth parallel-transported crystals
                                              M(z0) = F(z0) P(z0^p, z0) & CY3 attractors
"""

from .fold_dual import (
    compute_lagrange_concomitant,
    compute_lagrange_concomitant_balanced,
    check_mum_duality,
    analyze_2x2_block,
    is_skew_symmetric,
    is_symmetric,
)
from .fold_conifold import (
    conifold_polynomial_Pk,
    indicial_exponents_at_one,
    mahler_conifold_threshold,
    build_conifold_crystal_mod_p,
)
from .fold_peel import (
    vp_int,
    vp_frac,
    egcd,
    factor_int,
    audit_q_probe_rows,
    d3_dougall_q_row,
)
from .fold_cert import (
    emit_lean_coprime_witness,
    emit_lean_gcd_witness,
    lint_tex_file,
)
from .fold_trans import (
    companion_parallel_transport_series,
    eval_parallel_transport_mod_p,
    theta_reduction_polys_u,
    build_smooth_crystal_mod_p,
    extract_attractor_projector,
)

__all__ = [
    "compute_lagrange_concomitant",
    "compute_lagrange_concomitant_balanced",
    "check_mum_duality",
    "analyze_2x2_block",
    "is_skew_symmetric",
    "is_symmetric",
    "conifold_polynomial_Pk",
    "indicial_exponents_at_one",
    "mahler_conifold_threshold",
    "build_conifold_crystal_mod_p",
    "vp_int",
    "vp_frac",
    "egcd",
    "factor_int",
    "audit_q_probe_rows",
    "d3_dougall_q_row",
    "emit_lean_coprime_witness",
    "emit_lean_gcd_witness",
    "lint_tex_file",
    "companion_parallel_transport_series",
    "eval_parallel_transport_mod_p",
    "theta_reduction_polys_u",
    "build_smooth_crystal_mod_p",
    "extract_attractor_projector",
]
