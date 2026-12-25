# All-Genus Single-Valued MZV Degenerations of Modular Graph Functions via FOLD

**Author:** Manish Kumbham (New York University, `mk9654@stern.nyu.edu`)  
**Date:** December 25, 2026

## Main Result

We prove that the boundary degenerations of arbitrary scalar Arakelov–Bergman Modular Graph Functions (MGFs) $C_{\Gamma,\sigma}(\Omega)$ on compact Riemann surfaces $\Sigma_h$ of **arbitrary genus $h \ge 2$** close strictly over Brown's $\mathbb{Q}$-algebra $\mathbb{Q}[\zeta^{\mathrm{sv}}]$ of **single-valued multiple zeta values**, free of all $\zeta(2)$ contamination.

Bypassing Siegel modular differential equations and higher-genus derivation algebras altogether, we lift the real-space **Finite Orbit-Lattice Decomposition (FOLD)** architecture from genus one to arbitrary genus $h \ge 2$ via four pillars:

1. **Metric-Graph Cantor-Window Engine (Blueprint E):** Produces pinned-junction Bell-number partitions $\Sigma_h^N = \bigsqcup_{\Pi} R_\Pi(\boldsymbol{\Lambda})$ with tight-path forest tail bounds and finite-difference free-multiplier annihilation $\prod_m(1 - \tau_{c_m})$ of all cutoff parameters $\Lambda_m = c_m T^{\mu_m}$ ($c_m \in (\frac{1}{2}, 2)$).
2. **Uniform Plumbing Remainder Theorem:** Combines Yamada–Fay contracting sewing, exact vanishing $Y_0(\Delta) \equiv 0$ of the $O(1)$ imaginary period constant for all $h \ge 2$ under canonical $S_3$-rigid coordinates $(z, 1 - z, 1/z)$, exact $O(1/T)$ Bergman potentials $\Phi_v$ and harmonic slope potentials $\psi_v, H_{v,\mathrm{ext}}$, $y$-adaptive gluing bands, and an explicit polynomial-in-$T$ $L^2 \to L^\infty$ Sobolev bound $\|R\|_{L^\infty} = O(T^{9/2} e^{-\frac{\pi}{2}L_{\min}T})$.
3. **The Rigid $3$-Punctured $\mathbb{CP}^1$ Miracle:** On any connected trivalent maximally degenerate genus-$h$ curve $\Delta = (V, E, L)$ ($2h - 2$ junctions, $3h - 3$ plumbing tubes), every irreducible component $P_v \cong \mathbb{CP}^1 \setminus \{0, 1, \infty\}$ has exact valency $3$. By $\mathrm{PSL}(2, \mathbb{C})$, its three nodal punctures are fixed rigidly at $\{0, 1, \infty\}$ with **zero free complex cross-ratio moduli**. Consequently:
   - Every $m$-vertex junction cluster integrates over $\mathcal{M}_{0,m+3}$ strictly into $\mathbb{Q}(i)[\zeta^{\mathrm{sv}}]$;
   - Every free tube cluster is literally identical to our already-proved genus-one cluster integral;
   - Macroscopic tube centers integrate piecewise-quadratic polynomials over simplices purely into $\mathbb{Q}[L, \Psi_\Delta(L)^{-1}]$.
4. **Three Fundamental Degeneration Theorems:**
   - **Theorem 1 (All-Genus Maximal/Tropical Closure):** As $\widehat{T} = \pi T \to \infty$, $C_{\Gamma,\sigma}(\Omega) = \sum_{k=0}^{2w+N} c_k(L)\,\widehat{T}^{\,w-k} + O(e^{-c\widehat{T}^\alpha})$ with $c_k(L) \in \mathbb{Q}[\zeta^{\mathrm{sv}}][L, \Psi_\Delta(L)^{-1}]$, $\operatorname{wt}(c_k) \le k$, and Kirchhoff denominators $\Psi_\Delta(L)^{-k}$.
   - **Theorem 2 (All-Order Non-Separating Step-Down $h \to h - 1$):** Handle pinch $\xi_a\xi_b = q \to 0$ expands into $2$-punctured genus-$(h-1)$ MGFs $\otimes\,\mathbb{Q}[\zeta^{\mathrm{sv}}]$.
   - **Theorem 3 (All-Graph Separating Factorization $h = h_1 + h_2$):** Neck pinch $\xi_1\xi_2 = v \to 0$ expands into $\sum_{j=0}^w P_j\,\widehat{T}_{\mathrm{sep}}^j$ with strictly non-negative powers, zero collar $\zeta(3)$, and explicit off-diagonal ($\sigma \neq \mathrm{id}$) Bergman-tensor block factorization.
   - **Corollary 5.3 (Nested-Limit Commutation on $\overline{\mathcal{M}}_2$):** Non-separating step-down followed by $\tau_2 \to \infty$ commutes term-by-term with maximal degeneration on the Sunset graph $\Theta$ in the corner $L_1 \gg L_2, L_3$.

## Benchmark Verifications (Genus-Two Sunset $\Theta$)

| Observable | Verified Formula / Value | Certification |
| :--- | :--- | :--- |
| **Sunset $\tilde{g}_\kappa, C_\Theta, \sum\rho_e = 2$** | $\int_\Theta \tilde{g}_\kappa\,d\kappa_{\mathrm{trop}} \equiv 0$, zero Kirchhoff flux at vertices $A, B$ | SymPy + Lean 4 (0 `sorry`) |
| **Kawazumi–Zhang $\varphi(\Omega)$** | $\frac{\pi T}{6}(L_1+L_2+L_3-5R_{AB}) + \frac{5\zeta(3)}{4\pi^2 T^2\Psi_\Theta}$ | SymPy + 30-digit `mpmath` + Lean 4 |
| **16-Component Junction Tensor $J_{IL;KJ}$** | $J_{11;22}=J_{12;12}=-2\pi^2\zeta(3)$, $J_{12;21}=+4\pi^2\zeta(3)$ ($6$ nonzero) | 30-digit `mpmath` ($< 10^{-25}$) |
| **Banana $B_2^{\mathrm{trop}}(1, 1, 1)$** | $\frac{8\pi^2}{135}T^2$ (general denominator $720\,\Psi_\Theta^2$) | Exact SymPy |
| **Audited $B_{2,-1}^{\mathrm{total}}(L)$ (3 Strata)** | $\frac{\zeta(3)}{16\pi T\Psi_\Theta}\bigl(7(L_1+L_2+L_3)+R_{AB}\bigr)$; $\frac{4\zeta(3)}{9\pi T}$ at $(1,1,1)$ | SymPy + Lean 4 (0 `sorry`) |
| **Nested $B_2$ Commutation ($L_1 \to \infty$)** | $\frac{1}{4} - \frac{1}{48} + \frac{5}{24} = \frac{7}{16} = \frac{11}{24} - \frac{1}{48}$ | Exact SymPy + `mpmath` |
| **Exact $\zeta(4) = 0$ Cancellation in $B_2$** | $-\frac{3}{16}\zeta(4) - \frac{3}{16}\zeta(4) + \frac{3}{8}\zeta(4) = 0$ | `mpmath` ($< 10^{-18}$) |
| **Weight-3 $B_3^{\mathrm{trop}}, C_{1,1,1}^{\mathrm{trop}}$ at $(1, 1, 1)$** | $\frac{88\pi^3}{5103}T^3$ and $\frac{64\pi^3}{8505}T^3$; $\zeta(5)$ coefficients $\frac{3}{16}, \frac{3}{32}$ | Exact SymPy |

## Repository Files

| File | Description |
| :--- | :--- |
| [`Paper_AllGenus_Zerbini_DGP_Conjecture_FOLD.tex`](./Paper_AllGenus_Zerbini_DGP_Conjecture_FOLD.tex) | Complete 587-line / 75 KB AMS-LaTeX publication monograph (~21–25 compiled `amsart` pages, full proofs, 58 labels, 39 refs, 10 bibitems) |
| [`CertAllGenusZerbini.lean`](./CertAllGenusZerbini.lean) | Standalone Lean 4.37.0 zero-`sorry`, zero-extra-axiom formalization certifying Kirchhoff/Foster sum law, vertex values, 16-component junction contraction, and three-stratum $B_{2,-1}^{\mathrm{total}}$ unification |
| [`verify_sunset_symbolic.py`](./verify_sunset_symbolic.py) | SymPy symbolic verification suite (zero hand-copied numbers) |
| [`verify_genus2_mpmath.py`](./verify_genus2_mpmath.py) | 30-digit `mpmath` numerical audit suite |

## Reproduce Verification

### 1. Python Verification Suite (SymPy + 30-Digit mpmath)

```bash
python verify_sunset_symbolic.py
python verify_genus2_mpmath.py
```

### 2. Lean 4 Kernel Verification

Requires Lean `v4.37.0`:

```bash
lean CertAllGenusZerbini.lean
```

Expected `#print axioms` output (zero `sorryAx`, strictly standard Lean axioms):
```text
'AllGenusZerbiniCert.sunset_foster_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'AllGenusZerbiniCert.sunset_vertex_values_num' depends on axioms: [propext, Classical.choice, Quot.sound]
'AllGenusZerbiniCert.sunset_junction_phi_m2_num' depends on axioms: [propext, Classical.choice, Quot.sound]
'AllGenusZerbiniCert.sunset_B2_m1_total_unification_num' depends on axioms: [propext, Classical.choice, Quot.sound]
'AllGenusZerbiniCert.sunset_B2_m1_sym_point' depends on axioms: [propext, Classical.choice, Quot.sound]
```
