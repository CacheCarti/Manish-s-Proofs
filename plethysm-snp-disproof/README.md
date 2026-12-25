# Disproof of the Schur Plethysm SNP Question (Panova–Zhao 2025)

**Author:** Manish Kumbham (New York University)  
**Date:** December 25, 2026

## Main Result

We resolve in the negative the open question of **Panova and Zhao** (*Combinatorial Theory* **5**(3), 2025, `arXiv:2311.10276`)—posed within the Saturated Newton Polytope (SNP) program of **Monical, Tokcan, and Yong** (*Selecta Math.* **25** (2019), Art. 66, `arXiv:1703.02583`)—asking whether every Schur plethysm $s_\lambda[s_\mu](x_1, \dots, x_k)$ has a **Saturated Newton Polytope (SNP)**, simultaneously refuting both **monomial-support SNP** and **Schur-support (plethysm-coefficient) SNP** in the full ring of symmetric functions $\Lambda$.

### Explicit Counterexample (`Theorem 1.1`)
- **Polynomial:** $e_{23}[h_4](x_1, x_2, x_3, x_4, x_5) = s_{(1^{23})}[s_{(4)}](x_1, \dots, x_5)$ (degree $92$, $70$ monomials in $h_4$).
- **Strictly Decreasing Functional:** $c = (4, 0, -2, -3, -5)$, global maximum $M_{\max} = 87$.
- **Exposed 3D Octahedron Face:** Consists of exactly $6$ dominant partitions (each with exact monomial and Schur coefficient $1$), whose three opposite pairs all average to the exact same missing strictly dominant center:
  $$\nu_{\mathrm{hole}} = (42, 23, 12, 9, 6), \qquad [x^{\nu_{\mathrm{hole}}}]\, e_{23}[h_4] = \langle e_{23}[h_4], s_{\nu_{\mathrm{hole}}}\rangle = 0.$$

### 3-Parameter Infinite Family (`Theorem 1.2`) & Non-Row Hook Witness (`Proposition 1.3`)
- For every $b \ge 1$, every $m \ge 4$, and every $k \ge 5$, $s_{(b, 1^{22})}[s_{(m)}](x_1, \dots, x_k)$ fails both monomial SNP and Schur-support SNP at
  $$\nu_{\mathrm{hole}}(b, m) = \bigl(42 + 23(m - 4) + (b - 1)m,\; 23,\; 12,\; 9,\; 6\bigr).$$
- For $e_{33}[s_{(3,1)}](x_1, \dots, x_5)$ (degree $132$, $105$ SSYTs), under $c = (4,0,-2,-3,-5)$ ($M_{\max} = 89$), the strictly dominant partitions $p' = (56,30,21,16,9)$ (coeff $2$) and $q' = (56,32,19,14,11)$ (coeff $1$) average to the missing strictly dominant midpoint $m' = (56,31,20,15,10)$ (coeff $0$), refuting both monomial and Schur-support SNP.

## Files

| File | Description |
| :--- | :--- |
| `Newton_Polytopes_of_Schur_Plethysms_Are_Not_Saturated.tex` | Complete AMS `pdfLaTeX` manuscript (including full 21-row hand-verifiable table & FOLD Hyperplane-Slice Localization methodology) |
| `PlethysmSNPDisproof.lean` | Standalone Lean 4.37.0 zero-`sorry`, zero-`native_decide`, zero-extra-axiom formalization certifying `score_le_87`, `S1_valid`..`S6_valid`, `exposed_face_characterization` (exact coefficient-1 uniqueness for all 6 vertices), `nuHole_all_three_midpoints`, and `main_no_23subset_hits_nuHole` |
| `verify_e23_h4_full.py` | Independent Python verification of $e_{23}[h_4](x_1,\dots,x_5)$ |
| `verify_infinite_family.py` | Independent Python verification of the infinite family $s_{(b,1^{22})}[s_{(m)}]$ ($m = 4..10$) |
| `verify_plethysm_snp_counterexample.py` | Independent Python verification of the non-row hook witness $e_{33}[s_{(3,1)}](x_1,\dots,x_5)$ |
| `hunt_ea_hm_smallest.py` | FOLD Hyperplane-Slice Localization discovery script |

## Reproduce Lean 4 Kernel Verification

```bash
lean PlethysmSNPDisproof.lean
```

Expected `#print axioms` output (zero `sorryAx`, strictly standard Lean axioms):
```text
'PlethysmSNPDisproof.score_le_87' depends on axioms: [propext, Classical.choice, Quot.sound]
'PlethysmSNPDisproof.exposed_face_characterization' depends on axioms: [propext, Classical.choice, Quot.sound]
'PlethysmSNPDisproof.main_no_23subset_hits_nuHole' depends on axioms: [propext, Classical.choice, Quot.sound]
'PlethysmSNPDisproof.nuHole_all_three_midpoints' does not depend on any axioms
```
