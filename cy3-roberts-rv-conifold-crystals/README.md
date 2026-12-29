# Pole-Free Symplectic Conifold Crystals and All-Height Supercongruences for All Fourteen Hypergeometric Calabi–Yau Threefolds

**Author:** Manish Kumbham (New York University)  
**Date:** December 28, 2026  

## Summary

Settles the odd-prime case of the all-height **Roberts–Rodriguez Villegas supercongruence conjecture** (`arXiv:1803.10834`, Conjecture 1) at the conifold point $t = 1$ for **all fourteen rigid hypergeometric Calabi–Yau threefold families** (including the quintic threefold), and proves a strictly stronger all-height 3-term Hecke–Frobenius supercongruence valid uniformly at **both ordinary and non-ordinary ($p \mid a_p$) odd good primes $p \ge 3$**:

- **Theorem 1.1 (All-Height 3-Term Conifold Supercongruence, Ordinary + Non-Ordinary):**  
  For all 14 CY3s (with LMFDB newforms `8.4.a.a`, `36.4.a.a`, `16.4.a.a`, `72.4.a.b`, `27.4.a.a`, `9.4.a.a`, `108.4.a.a`, `32.4.a.a`, `144.4.a.f`, `216.4.a.c`, `25.4.a.b`, `128.4.a.b`, `200.4.a.f`, `864.4.a.a`), all odd primes $p \ge 3$ with $p \nmid m$, $F_1(1) \equiv a_p(f_N) \pmod{p^3}$, and for all $r \ge 2$:
  $$F_r(\boldsymbol{\alpha}, 1^4 \mid 1) - a_p(f_N) F_{r-1}(\boldsymbol{\alpha}, 1^4 \mid 1) + p^3 F_{r-2}(\boldsymbol{\alpha}, 1^4 \mid 1) \equiv 0 \pmod{p^{\kappa_p(r)}}$$
  with $\kappa_p(r) = 4r - 2$ for $p \ge 5$ (upgraded to $4r - 1$ whenever $p \nmid (\theta^2 F_1(1) + s_3 \theta F_1(1))$), and $\kappa_3(2) = 6$, $\kappa_3(r) = 4r - 3$ ($r \ge 3$) at $p = 3$.
- **Theorem 1.2 (Odd-Prime Roberts–Rodriguez Villegas Conjecture 1 at $t = 1$):**  
  For all 14 CY3s, all odd ordinary primes $p \ge 3$ with $p \nmid m a_p(f_N)$, and all $r \ge 1$:
  $$\frac{F_r(\boldsymbol{\alpha}, 1^4 \mid 1)}{F_{r-1}(\boldsymbol{\alpha}, 1^4 \mid 1)} \equiv \gamma_p \pmod{p^{3r}}.$$

## Files

- `Paper3_14CY3_RobertsRV_Conifold_Crystals.tex` — Complete v3 referee-hardened manuscript (with normalized companion proof via Miyatani 2020 + Kedlaya Companions I + Abe 2018 + Deligne sign-elimination, logarithmic lift transport, and corrected Table 1 LMFDB orbits).
- `lean/CY3ConifoldCert.lean` — Lean 4.37.0 certification (`13/13` theorems proved, `0 sorry`, strictly `[propext, Classical.choice, Quot.sound]`), certifying the algebraic proof skeletons and finite congruence certificates: symbolic Lagrange differential identity, symplectic quotient determinant, Cayley–Hamilton Row-0 annihilation, 3-term error decomposition, generic commutative-ring (`CRing R`) unit-root induction, exponent/Legendre bounds, $\mathbb{P}^1$ degree bound, 14-family self-duality/$s_3$, exact $p = 3$ ($r = 1, 2$, 6 families), and exact $p = 5$ ($r = 1$, 12 families).
- `verify_14_CY3_conifolds.py` — Non-circular $p$-adic verification suite (32/32 crystal & exact rational $r = 1, 2, 3$ audits passing across all 14 CY3s at $p \in \{3, 5, 7\}$, sourcing every $a_p(f_N)$ independently from published $\eta$-products and LMFDB, including 3 non-ordinary prime witnesses `#5 (27.4.a.a)`, `#6 (9.4.a.a, a_5 = 0)`, `#8 (32.4.a.a)` at $p = 5$).
- `fold-toolkit/` — Pure Python 3.11 stdlib FOLD Engines 12–15 (`fold_dual.py`, `fold_conifold.py`, `fold_peel.py`, `fold_cert.py`).
