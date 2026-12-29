# Multi-Term Dwork--Fontaine--Laffaille Crystals and All-Height Supercongruences for Non-Hypergeometric Calabi--Yau Operators

**Author:** Manish Kumbham (New York University)  
**Date:** December 29, 2026  

## Summary of Results

1. **Universal Multi-Term Smooth Dwork--Fontaine--Laffaille Crystal Theorem (Theorem 1.1):** Extends `FOLD-DUAL`, `FOLD-TRANS`, `FOLD-FL-QUOT`, and `FOLD-BLOCK` from two-term hypergeometric equations to arbitrary $M$-term ($M \ge 1$) self-adjoint MUM Laurent-polynomial Picard--Fuchs operators $L = \sum_{m=0}^M z^m Q_m(\theta)$ ($Q_0 = \theta^d$, $L^* = (-1)^d L$, discriminant $P_0(z) = \sum c_m z^m$), proving $\det J(z) = +P_0(z)^d$, intrinsic strong divisibility of $\mathcal{M}(z_0) = \mathcal{F}(z_0) P(z_0^p, z_0)$ in $\mathcal{MF}_{[0, d-1]}^{\mathrm{tor\text{-}free}}$, and the sharp multi-term truncation law $\mathbf{v}_{N_0 p^r}(z_0) \equiv \mathcal{M}(z_0) \mathbf{v}_{N_0 p^{r-1}}(z_0) \pmod{p^{\kappa_p(N_0 p^r)}}$.
2. **Candelas--de la Ossa `AESZ 34` (Hulek--Verrill, 5-Propagator Banana CY3, Corollary 1.2):** Covers both the rational rank-two attractor $z_0 = -1/7$ ($f_4 \in S_4(\Gamma_0(14))$, all good $p \ge 5, p \neq 7$) and quadratic attractors $z_0 = 33 \pm 8\sqrt{17}$ (good split primes), proving universal $\kappa_p(p^r) \ge 2r$ (sharp at $p = 19$ where $v_{19}(c_{18}) = 0$) and enhanced $\kappa_p(p^r) \ge 3r - 1$ whenever $p \mid c_{p-1}$ ($p = 5, 11, 13, 17$).
3. **Unified 3-Term $\mathrm{GO}_5$ Non-Hypergeometric $1/\pi^2$ Family $L_{A, B, C}$ (Corollary 1.3):** Lifts Almkvist--Guillera's $32/\pi^2$ ($z_0 = 1/1024$) and Zhi-Wei Sun's Domb $24/\pi^2$ ($z_0 = -1/256$) and Zudilin-$U_n$ $4\sqrt{2}/\pi^2$ ($z_0 = -1/8192$) conjectures from height-1 $\bmod\, p^3$ to all heights $\bmod\, p^{3(r + v_p(N_0))}$, plus divergent $\mathrm{Domb}^2$ ($z_0 = 1/64$) and Domb K3 ($d = 3, M = 2$).

## Verification & Files

- `Paper7_NonHypergeometric_CY_Crystals.tex` — Clean-room manuscript (`FOLD-CERT v2`: `0` red flags, `0` non-ASCII, `0` missing refs/cites).
- `verify_nonhyp_cy.py` — Exact arithmetic audit across `AESZ 34`, `L_Domb`, `L_AG`, `L_U`, `Domb^2`, and Domb K3 (**63/63 PASS**).
- `NonHypCYCert.lean` — Pure Lean 4.37.0 formal certification (**10/10 theorems, `0 sorry`**, foundational axioms only).
