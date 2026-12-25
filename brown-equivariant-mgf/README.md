# Unconditional Closure of Modular Graph Functions in Brown's Differential Eisenstein Algebra $\mathcal{MI}(E)$, All-Instanton Zerbini Closure, and Sharp $\widehat{G}_2$-Dichotomy via FOLD

Companion repository to **Paper 3 (v2, clean-room hardened)** of the FOLD Modular Graph Form & Single-Valued Period program, proving:

- **Theorem 1.1 (Universal All-Graph GKS Embedding):** Every absolutely convergent genus-one Modular Graph Form $\mathcal{C}_\Gamma(\tau)$ with acyclic purely chiral subgraphs ($b_1(\Gamma_{\mathrm{hol}}) = b_1(\Gamma_{\mathrm{anti}}) = 0$---including every Modular Graph Function and every all-mixed MGF) embeds via joint-$L^1$ **Bipartite Edge-Splitting** ($G_{a,b} = G_{a,0} * G_{0,b}$, creating zero new chiral cycles, justified by MST Hepp-sector power-counting), dummy $f^{(0)} = [\eta^{-1}]\Omega$ spanning-tree completion, and ordered Parke--Taylor expansion into finite-order Laurent coefficients of the $s=0$ $m$-point rescaled GKS generating series $\mathbf{Y}_m^\tau|_{s=0}$ ($m = |V| + |E_{\mathrm{mixed}}|$).
- **Theorem 1.2(A) (Unconditional Brown I $\mathcal{MI}(E)_{\mathbb{Q}[\zeta^{\mathrm{sv}}]}$ Closure):** Every absolutely convergent Modular Graph Function---and every absolutely convergent MGF with $b_1(\Gamma_{\mathrm{hol}}) = b_1(\Gamma_{\mathrm{anti}}) = 0$---lies unconditionally inside Brown I's differential Eisenstein algebra $\mathcal{MI}(E)_{m-1} \cap \mathcal{MI}(E)_{\mathbb{Q}[\zeta^{\mathrm{sv}}]}$ (`arXiv:1707.01230`, Def. 3.9), with **zero** iterated integrals of holomorphic cusp forms $S_{2k}(\mathrm{SL}_2(\mathbb{Z}))$ at all modular depths, weights, and vertex counts, proved by lexicographic $(m, B)$-induction on the exact weight-preserving GKS Cauchy--Riemann equation (carrying the mandatory $(\tau-\bar\tau)^{2k-2} G_{2k}(\tau)$ factors) combined with the FOLD radial-annulus cusp lock and Brown I's exact Fourier recursion $a_{m,n}^{(k)} = -2m\,b_{m,n}^{(k-1)} + (r+k)\,b_{m,n}^{(k)}$ ($L = 2\pi\tau_2$).
- **Theorem 1.2(B) (Sharp $\widehat{G}_2$-Dichotomy for General Convergent MGFs):** Every absolutely convergent MGF (arbitrary $b_1(\Gamma_{\mathrm{hol}}), b_1(\Gamma_{\mathrm{anti}}) \ge 0$) satisfies $\mathcal{C}_\Gamma(\tau) \in \mathcal{MI}(E)_{\mathbb{Q}[\zeta^{\mathrm{sv}}]}[\widehat{G}_2, \overline{\widehat{G}_2}]$, and adjunction of $\widehat{G}_2 = G_2 - \pi/\tau_2$ is **strictly necessary**, witnessed explicitly by the absolutely convergent scalar dihedral MGFs $\mathcal{C}[\begin{smallmatrix} 1 & 2 & 0 \\ 0 & 0 & 3 \end{smallmatrix}] \notin \mathcal{MI}(E)$ and $\mathcal{C}[\begin{smallmatrix} 2 & 2 & 0 \\ 0 & 0 & 4 \end{smallmatrix}] \notin \mathcal{MI}(E)$ (exact top $y$-power $-\frac{32}{945} y^4 \sum \sigma_1(n) q^n$).
- **Theorem 1.2(C) (Unconditional Brown II $\mathcal{MI}^E$ Containment at $m=2$ and Depth $\le 2$):** Every convergent acyclic-chiral MGF of modular depth $\le 2$ (arbitrary $|V|, |E|$) and every entry of $\mathbf{Y}_2^\tau$ at arbitrary $s$-order and arbitrary depth $d \ge 1$ lies strictly inside Brown II's geometric $\mathfrak{u}^{\mathrm{geom}}$-subalgebra $\mathcal{MI}^E \subset \mathcal{MI}(E)$ (via the unstripped full-Bruhat gauge dictionary and integer echelonized Victor Miller basis). Remark 4.3 honestly records the higher-depth $m \ge 3$ refinement $\mathcal{MI}(E)_k \stackrel{?}{=} \mathcal{MI}^E_k \otimes \mathbb{C}$ ($\mathfrak{t}_{1,m} \to \mathfrak{u}^{\mathrm{geom}}$) as an explicit open problem.
- **Corollary 1.3 (All-Instanton Zerbini Conjecture):** Every $q^m\bar{q}^n$ Fourier coefficient ($m, n \ge 0$) of **every** absolutely convergent genus-one MGF lies strictly in $\mathbb{Q}[\zeta^{\mathrm{sv}}][L^{\pm 1}]$ ($L = 2\pi\tau_2$).

## Files

| File | Description |
| :--- | :--- |
| `Paper_Brown_Equivariant_MGF_Conjecture_FOLD.tex` | Complete AMS-LaTeX monograph (v2, 405 lines, clean-room hardened, `pdflatex`-ready) |
| `verify_brown_v2_repairs.py` | `SymPy` audit of Brown I eq. (3.5) recursion, exact weight-preserving GKS ODE, $\widehat{G}_2$-cancellation in $\nabla^2\mathcal{C}[\begin{smallmatrix}1&1&2\\1&1&2\end{smallmatrix}]$, and exact $y^4$ exponent in Prop. 5.1 |
| `verify_brown_step4_quotient.py` | `SymPy` Bruhat dictionary + 35-digit `mpmath` audit of $E_k(0.3+1.4i)$ ($k=2,3,4,5$, $<8\times 10^{-37}$), unipotent $\mathbf{M}_k^{\mathrm{sv}} \to E_k$ (`0.0` at $k=2$, $<6\times 10^{-37}$ at $k=3,4$), and $\tau$-invariance of $\mathbf{H}(\bar\tau)$ ($<10^{-37}$) |
| `verify_brown_step1_embedding.py` | Zero-new-chiral-cycles check ($E_2, D_3, C_{2,1,1}$, 4-v kite, 5-v $K_5\setminus e$, 6-v non-planar $K_{3,3}$), 30-digit $\Omega$-Fay & $m=4,5$ Parke--Taylor chains ($<10^{-27}$), and direct lattice-sum verification of $\mathcal{C}[\begin{smallmatrix} 2 & 2 & 0 \\ 0 & 0 & 4 \end{smallmatrix}]$ |
| `verify_brown_depth3_cusp_cancel.py` | Exact `SymPy` proof of weight-12 Pollack relation $[\epsilon_4,\epsilon_{10}] - 3[\epsilon_6,\epsilon_8] = 0$ (all 93 noncommutative words in $\mathrm{Der}^0(\mathfrak{f}_2)$) + Victor Miller integer echelonization of $M_w(\mathrm{SL}_2(\mathbb{Z}))$ ($w \le 24$) |
| `CertBrownMGF.lean` | Standalone Lean `v4.37.0` algebraic certificates (6 theorems, 0 `sorryAx`; zero axioms for `victor_miller_M12_echelonization`, standard 3 axioms for the other 5) |

## Quick Verification

```bash
python verify_brown_v2_repairs.py
python verify_brown_step4_quotient.py
python verify_brown_step1_embedding.py
python verify_brown_depth3_cusp_cancel.py
lean CertBrownMGF.lean
```
