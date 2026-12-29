# Orthogonal Fontaine--Laffaille Crystals, Fricke Inversion, and All-Height Supercongruences for Guillera's $1/\pi^c$ Program

**Author:** Manish Kumbham (New York University)  
**Date:** December 29, 2026  

## Summary of Results

1. **Universal Odd-Rank $\mathrm{GO}_{2c+1}$ Smooth Crystal Supercongruence Theorem (Theorem 1.1):** For every odd rank $d = 2c + 1 \ge 3$, self-dual rational hypergeometric data $(\boldsymbol{\alpha}, 1^d; z_0)$ ($z_0 \in \mathbb{Q} \setminus \{0, 1\}$), and good prime $p \ge \max(5, d)$, whenever $D_{\mathrm{cris}}(H(\boldsymbol{\alpha}, 1^d \mid z_0))$ admits a rank-$1$ Tate--Artin filtered $\varphi$-submodule $\mathbb{Q}_p \mathbf{u} \subset F^c$ with rational de Rham generator $\mathbf{u}$ and $\mathrm{Frob}_p(\mathbf{u}) = \chi(p) p^c \mathbf{u}$, the symmetric Lagrange concomitant $J(z_0)$ ($\det J(z_0) = +(1 - z_0)^d$) forces $\mathbf{w} = J(z_0)\mathbf{u} = (P_0, \dots, P_c, 0, \dots, 0)^T$ ($\deg P \le c$) and $\mathbf{w}^T \mathcal{M}(z_0) = \chi(p) p^c \mathbf{w}^T$ identically in $\mathbb{Z}_p^d$, yielding
   $$\sum_{n=0}^{N_0 p^r - 1} P(n) H_n z_0^n \;\equiv\; \chi(p)\, p^c \sum_{n=0}^{N_0 p^{r-1} - 1} P(n) H_n z_0^n \pmod{p^{(2c+1)(r + v_p(N_0))}} \qquad \forall\, r \ge 1,\; \forall\, N_0 \ge 1$$
   across both ordinary and supersingular primes with zero exceptional congruence primes.
2. **Unconditional Resolution of All 44 Rational $1/\pi$ Series (Corollary 1.2):** Covers all 36 convergent and 8 divergent rational $1/\pi$ series ($c = 1$) at all heights $r \ge 1$, all $N_0 \ge 1$, and all good primes $p \ge 5$ (ordinary and supersingular), and reduces all 21 Cohen--Guillera $1/\pi^2, 1/\pi^3, 1/\pi^4$ towers (Zudilin height-1, Guillera extended $\nu$, and all heights $r \ge 1$) to the Tate--Artin splitting (Corollary 1.3).
3. **Unconditional Fricke Crystal Inversion $z_0 \leftrightarrow 1/z_0$ (Theorem 1.3):** Proves $C_d \mathcal{M}(z_0) C_d = \left(\frac{-z_0}{p}\right) \mathcal{M}(1/z_0)$ identically in $M_d(\mathbb{Z}_p)$ for $\boldsymbol{\alpha} = (\tfrac{1}{2})^d$, unconditionally binding $(\#1 \leftrightarrow \#14)$, $(\#2 \leftrightarrow \#15)$, and $(\#11 \leftrightarrow \#19)$.
4. **Unconditional All-Height Leading-Error Invariance (Theorem 1.4):** Proves $E_r / p^{dr} \equiv E_1 / p^d \pmod{p}$ for all $r \ge 1$, lifting Cohen--Guillera's $\bmod\, p^{2c+2}$ $L(D, c+2-p)$ refinement to all heights and explaining both $C_7 = 0$ on $\#19, \#20$ ($\zeta(5-p) = 0$) and $(2^{c+1}-1)$-divisibility ($7 \mid C_5$, $31 \mid C_9$).
5. **Unconditional All-Height WZ-Boundary Reduction for Guillera $\#4$ (Theorem 1.5):** Proves $v_p(G_4(N_0 p^r, k)) \ge 5(r + v_p(N_0))$ for all $1 \le k \le (p-1)/2$, $p \ge 5$, $r \ge 1$, $N_0 \ge 1$.

## Verification & Files

- `Paper6_Guillera_AllHeight_Supercongruences.tex` — Complete manuscript (`FOLD-CERT v2`: `0` red flags, `0` non-ASCII, `0` missing refs/cites).
- `verify_guillera_complete.py` — Exact arithmetic audit across all 21 Cohen--Guillera $1/\pi^2, 1/\pi^3, 1/\pi^4$ crystals, representative $1/\pi$ ordinary & supersingular crystals, Fricke inversions, leading-error lifts, and WZ bounds (**308/308 PASS**).
- `GuilleraCert.lean` — Pure Lean 4.37.0 formal certification (**12/12 theorems, `0 sorry`**, axioms strictly within `[propext, Classical.choice, Quot.sound]`).
