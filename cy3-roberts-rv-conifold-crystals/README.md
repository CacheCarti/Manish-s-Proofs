# Pole-Free Symplectic Conifold Crystals and All-Height Supercongruences for All Fourteen Hypergeometric Calabi–Yau Threefolds

**Author:** Manish Kumbham (New York University)  
**Date:** December 28, 2026  

## Summary

Settles the all-height **Roberts–Rodriguez Villegas supercongruence conjecture** (`arXiv:1803.10834`, Conjecture 1) at the conifold point $t = 1$ for **all fourteen rigid hypergeometric Calabi–Yau threefold families** (including the quintic threefold), and proves a strictly stronger all-height 3-term Hecke–Frobenius supercongruence valid uniformly at **both ordinary and non-ordinary ($p \mid a_p$) odd good primes $p \ge 3$**:

- **Theorem 1.1 (All-Height 3-Term Conifold Supercongruence, Ordinary + Non-Ordinary):**  
  For all 14 CY3s, all odd primes $p \ge 3$ with $p \nmid m$, and all $r \ge 2$:
  $$F_r(\boldsymbol{\alpha}, 1^4 \mid 1) - a_p(f_N) F_{r-1}(\boldsymbol{\alpha}, 1^4 \mid 1) + p^3 F_{r-2}(\boldsymbol{\alpha}, 1^4 \mid 1) \equiv 0 \pmod{p^{\kappa_p(r)}}$$
  with $\kappa_p(r) = 4r - 2$ for $p \ge 5$ (upgraded to $4r - 1$ whenever $p \nmid (\theta^2 F_1(1) + s_3 \theta F_1(1))$), and $\kappa_3(2) = 6$, $\kappa_3(r) = 4r - 3$ ($r \ge 3$) at $p = 3$.
- **Theorem 1.2 (Roberts–Rodriguez Villegas Conjecture 1 at $t = 1$):**  
  For all 14 CY3s, all odd ordinary primes $p \ge 3$ with $p \nmid m a_p(f_N)$, and all $r \ge 1$:
  $$\frac{F_r(\boldsymbol{\alpha}, 1^4 \mid 1)}{F_{r-1}(\boldsymbol{\alpha}, 1^4 \mid 1)} \equiv \gamma_p \pmod{p^{3r}}.$$

## Files

- `Paper3_14CY3_RobertsRV_Conifold_Crystals.tex` — Complete referee-hardened manuscript.
- `lean/CY3ConifoldCert.lean` — Lean 4.37.0 certification (`12/12` theorems proved, `0 sorry`, strictly `[propext, Classical.choice, Quot.sound]`, including full symbolic certification of the Lagrange differential identity $u L_4(v) - L_4(u)v = \theta(\mathbf{u}(z)^T J(z)\mathbf{v}(z))$ and exact Pochhammer rational certification of all 6 families at $p = 3$, $r = 1, 2$).
- `verify_14_CY3_conifolds.py` — Exact $p$-adic verification suite (32/32 crystal & all-height audits passing across all 14 CY3s at $p \in \{3, 5, 7\}$, including 3 non-ordinary prime witnesses `#5, #6 (a_5 = 0), #8` at $p = 5$).
- `fold-toolkit/` — Pure Python 3.11 stdlib FOLD Engines 12–15 (`fold_dual.py`, `fold_conifold.py`, `fold_peel.py`, `fold_cert.py`).
