# Universal Fontaine–Laffaille Crystals, Artin–Schreier Column Jumps, and the Roberts–Rodriguez Villegas Supercongruence Conjecture in Arbitrary Dimension

**Author:** Manish Kumbham (New York University)  
**Date:** December 29, 2026  

## Main Results

Establishes **Roberts–Rodriguez Villegas Conjecture 1 (`arXiv:1803.10834`)** in **arbitrary dimension $d \ge 2$**, for **arbitrary self-dual hypergeometric data $(\boldsymbol{\alpha}, 1^d; \tau)$ over $\mathbb{Q}$** at **both $\tau = -1$ and $\tau = +1$**, **arbitrary submotive degree $k = \deg(A) \ge 2$**, **arbitrary Hodge gap $r \in \{1, \dots, d - 1\}$**, and **every good prime $p \ge d + 1$ ($p \nmid m$)**:

1. **Theorem 1.1 (Full Roberts–RV Conjecture 1 for $p \ge d + 1$):** Whenever $D_{\mathrm{cris}}(H(\boldsymbol{\alpha}, 1^d \mid \tau)^{I_\tau}) \twoheadrightarrow A$ has $h^{0, d-1}(A) = 1$ and Hodge gap $r$, proves both:
   - Height-1 trace congruence (ordinary & non-ordinary): $F_1(\boldsymbol{\alpha}, 1^d \mid \tau) \equiv a_p(A) \pmod{p^r}$;
   - All-height unit-root supercongruence (ordinary, arbitrary $k = \deg(A) \ge 2$): $F_s(\tau)/F_{s-1}(\tau) \equiv \gamma_p \pmod{p^{rs}}$ for all $s \ge 1$.
2. **Corollary 1.2 (UNCONDITIONAL Resolution of `1803.10834` §3: $d = 6$, $\boldsymbol{\alpha} = (\tfrac{1}{2})^6$, $\tau = +1$, $r = 5$):** For all $p \ge 7$ and $s \ge 1$, proves $F_1(1) \equiv a_p(f_{\mathsf{8.6.a.a}}) \pmod{p^5}$, sharp three-term $F_s(1) - a_p F_{s-1}(1) + p^5 F_{s-2}(1) \equiv 0 \pmod{p^{6s - 1}}$ ($s \ge 2$, ordinary & non-ordinary), and $F_s(1)/F_{s-1}(1) \equiv \gamma_p \pmod{p^{5s}}$.
3. **Corollary 1.3 (UNCONDITIONAL Resolution of `1803.10834` §4 Remark (ii): Involution Family $\boldsymbol{\alpha} = (\tfrac{1}{2})^d$, $\tau = (-1)^d$, ALL $d \ge 3$ including $d \ge 7$, $r = 2$, non-modular $\deg(A_+) \ge 4$):** Proves $F_s((-1)^d)/F_{s-1}((-1)^d) \equiv \gamma_p \pmod{p^{2s}}$ unconditionally via balanced-basis parity splitting + `FOLD-BLOCK`.

## Contents

- `Paper5_Full_RobertsRV_Conjecture.tex` — Complete self-contained LaTeX manuscript (`323` lines, pure 7-bit ASCII, FOLD-CERT v2 clean).
- `lean/RRVFullCert.lean` — Lean 4.37.0 certification (`10/10` theorems proved, `0 sorry`, axioms strictly within `[propext, Classical.choice, Quot.sound]`).
- `scripts/verify_RRV_full.py` — Pure-Python (`fold-toolkit`) audit suite (`12/12` passing audits across $d = 4, 5, 6, 7, 8$, both $\tau = \pm 1$).
