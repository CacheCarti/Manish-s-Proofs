# Smooth Symplectic Frobenius Crystals, Fontaine–Laffaille Quotients, and All-Height Supercongruences at Rank-Two Calabi–Yau Threefold Attractors

**Author:** Manish Kumbham (New York University)  
**Date:** December 29, 2026  

## Main Results

For any of the fourteen self-dual hypergeometric Calabi–Yau threefold Picard–Fuchs operators $L_4 = \theta^4 - z\prod_{s=1}^4(\theta + \alpha_s)$ and any smooth rank-two attractor point $z_0 \in \mathbb{Q} \setminus \{0, 1\}$ with motivic splitting $H^3(X_{z_0}) \cong M(f_4) \oplus M(f_2)(-1)$, for **every good prime $p \ge 5$**, **every integer $N_0 \ge 1$**, and **every height $r \ge 1$**:

1. **Height 1 (general $N_0 \ge 1$):** $F_{N_0 p}(z_0) \equiv a_p(f_4)\, F_{N_0}(z_0) \pmod{p^3}$.
2. **All-height three-term supercongruence (ordinary & non-ordinary primes):**
   $$F_{N_0 p^r}(z_0) - a_p(f_4)\, F_{N_0 p^{r-1}}(z_0) + p^3\, F_{N_0 p^{r-2}}(z_0) \equiv 0 \pmod{p^{4(r + v_p(N_0)) - 1}} \qquad (r \ge 2).$$
3. **All-height Dwork–Roberts–Rodriguez Villegas unit-root congruence (ordinary $p \nmid a_p(f_4)$):**
   $$F_{p^r}(z_0) / F_{p^{r-1}}(z_0) \equiv \gamma_p \pmod{p^{3r}}.$$

Combined with Chen–Scheidegger (`arXiv:2611.30234`, Nov. 2026), this settles **Beukers's conjecture for the mirror bicubic $X_{3,3}(1^6)$ at $z_0 = -1/8$ (`f_4 = 54.4.a.c`) unconditionally at all heights $r \ge 1$, all $N_0 \ge 1$, and all primes $p \ge 5$** (lifting Shvets's Dec. 2026 height-$1$ result to $\bmod\, p^{4(r+v_p(N_0))-1}$ with zero exceptional primes), and establishes the parallel all-height theorem for the second BKSZ hypergeometric attractor $X_{4,3}(1^5, 2)$ at $z_0 = -4$ ($p \ge 7$).

## Contents

- `Paper4_CY3_Rank2_Attractor_Supercongruences.tex` — Complete self-contained LaTeX manuscript (`412` lines, pure 7-bit ASCII, FOLD-CERT v2 clean).
- `lean/CY3AttractorCert.lean` — Lean 4.37.0 machine certification (`10/10` theorems proved, `0 sorry`, axioms strictly within `[propext, Classical.choice, Quot.sound]`, including universal symplectic attractor projector $\Pi_{3,0}$ and axiom-free certification of both explicit BKSZ projectors with denominators `162 = 2·3⁴` and `180 = 2²·3²·5`).
- `scripts/verify_CY3_attractors.py` — Pure-Python (`fold-toolkit` Engine 16 `fold_trans.py`) verification suite (`16/16` passing multi-prime, multi-height, and general-$N_0$ audits).
