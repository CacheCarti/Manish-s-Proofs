# All-Genus Single-Valued MZV Degenerations of Modular Graph Functions via FOLD

**Author:** Manish Kumbham (New York University, `mk9654@stern.nyu.edu`)  
**Date:** December 25, 2026

## Main Result

We prove that the boundary degenerations of arbitrary scalar Arakelov–Bergman Modular Graph Functions (MGFs) $C_{\Gamma,\sigma}(\Omega)$ on compact Riemann surfaces $\Sigma_h$ of **arbitrary genus $h \ge 2$** close strictly over Brown's $\mathbb{Q}$-algebra $\mathbb{Q}[\zeta^{\mathrm{sv}}]$ of **single-valued multiple zeta values**, free of all $\zeta(2)$ contamination.

Bypassing Siegel modular differential equations and higher-genus derivation algebras altogether, we lift the real-space **Finite Orbit-Lattice Decomposition (FOLD)** architecture from genus one to arbitrary genus $h \ge 2$ via four pillars:

1. **Radial Metric-Graph Cantor-Window Engine (Blueprint E):** Uses the purely radial plumbing pseudometric $d_T^{\mathrm{rad}}$ to produce exact circular-domain Bell-number partitions $\Sigma_h^N = \bigsqcup_{\Pi} R_\Pi(\mathbf{\Lambda})$ with strong-induction single-valued Stokes tail bounds and finite-difference free-multiplier annihilation of all cutoff parameters $\Lambda_m = c_m T^{\mu_m}$ ($c_m \in (\frac{1}{2}, 2)$).
2. **Uniform Plumbing Remainder Theorem (Bridgeless + Separating Bridge Reduction):** Combines Yamada–Fay contracting sewing, exact vanishing $Y_0(\Delta) \equiv 0$ of the $O(1)$ imaginary period constant for all $h \ge 2$ under canonical coordinates $(z, 1 - z, 1/z)$, complete four-chart model Green functions $G_{\mathrm{model}}$ incorporating $\Phi_v, \psi_v, H_{v,\mathrm{ext}}$, and the exact $O(1/T)$ bilinear harmonic cross-term $H_{\mathrm{cross}}^{(v,v')}$ (zero gluing jump verified in SymPy), $y$-adaptive gluing bands, and an explicit $T^{5/2}$ $L^2 \to L^\infty$ Sobolev bound $\|R\|_{L^\infty} = O(T^{9/2} e^{-\frac{\pi}{2}L_{\min}T})$ on bridgeless components (with separating bridges factored via Theorem 1.3).
3. **The Rigid $3$-Punctured $\mathbb{CP}^1$ Miracle:** On any connected trivalent maximally degenerate genus-$h$ curve $\Delta = (V, E, L)$ ($2h - 2$ junctions, $3h - 3$ plumbing tubes), every irreducible component $P_v \cong \mathbb{CP}^1 \setminus \{0, 1, \infty\}$ has exact valency $3$. By $\mathrm{PSL}(2, \mathbb{C})$, its three nodal punctures are fixed rigidly at $\{0, 1, \infty\}$ with **zero free complex cross-ratio moduli**.
4. **Four Fundamental Theorems (Self-Contained via Appendix A):**
   - **Theorem 1.1 (All-Genus Maximal/Tropical Closure):** As $\widehat{T} = \pi T \to \infty$, $C_{\Gamma,\sigma}(\Omega) = \sum_{k=0}^{3w+N} c_k(L)\,\widehat{T}^{\,w-k} + O(e^{-c\widehat{T}^\alpha})$ with $c_k(L) \in \mathbb{Q}[\zeta^{\mathrm{sv}}][L, \Psi_\Delta(L)^{-1}]$, $\mathrm{wt}(c_k) \le k$, and Kirchhoff denominators dividing powers of $\Psi_\Delta(L)$.
   - **Theorem 1.2 (All-Order Non-Separating Step-Down $h \to h - 1$):** Handle pinch $\xi_a\xi_b = q \to 0$ expands into $\mathrm{Coeff}_{\mathbf{\Lambda}^0}$-regularized $2$-punctured genus-$(h-1)$ Arakelov–Bergman integrals $\otimes\,\mathbb{Q}[\zeta^{\mathrm{sv}}]$ (with zero gluing jump verified in SymPy).
   - **Theorem 1.3 (All-Graph Separating Factorization $h = h_1 + h_2$):** Neck pinch $\xi_1\xi_2 = v \to 0$ split at the exact equator $|\xi_1| = |\xi_2| = |v|^{1/2}$ expands into $\sum_{j=0}^w P_j\,\widehat{T}_{\mathrm{sep}}^j$ with strictly non-negative powers, zero collar $\zeta(3)$, and explicit off-diagonal ($\sigma \neq \mathrm{id}$) Bergman-tensor block factorization.
   - **Theorem 7.1 (First-Derivative DHS Tensors):** Extends closure to $\sum_{e\in E(S)}(a_e+b_e) < 2(|S|-1)$ (forcing $a_e + b_e \le 1$, globally well-defined $1$-forms with $W^{3,2}\hookrightarrow C^1$ remainder).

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
| [`Paper_AllGenus_Zerbini_DGP_Conjecture_FOLD.tex`](./Paper_AllGenus_Zerbini_DGP_Conjecture_FOLD.tex) | Complete 643-line self-contained AMS-LaTeX publication monograph (Appendix A proves all core Stokes/tube/Hepp lemmas; 69 labels, 47 refs, 11 bibitems) |
| [`CertAllGenusZerbini.lean`](./CertAllGenusZerbini.lean) | Standalone Lean 4.37.0 rational-algebra certificates (zero `sorryAx`, standard kernel axioms) certifying Sunset Kirchhoff/Foster, vertex values, junction contraction, and three-stratum $B_{2,-1}^{\mathrm{total}}$ unification |
| [`verify_sunset_symbolic.py`](./verify_sunset_symbolic.py) | SymPy symbolic verification suite (zero hand-copied numbers) |
| [`verify_paper1_repairs.py`](./verify_paper1_repairs.py) | SymPy exact zero-gluing-jump audit for $G_{\mathrm{model}}$ (with $H_{\mathrm{cross}}^{(v,v')}$ across all 6 $\Theta$ exits) and $G_{\mathrm{model}}^{\mathrm{non\text{-}sep}}$ (both exits $p_a, p_b$) |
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
