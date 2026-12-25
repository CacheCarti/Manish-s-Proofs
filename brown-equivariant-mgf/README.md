# Proof of Brown's Equivariant Iterated Eisenstein Integral Conjecture for Modular Graph Functions & Sharp $\widehat{G}_2$-Dichotomy via FOLD

Companion repository to **Paper 3** of the FOLD Modular Graph Form & Single-Valued Period program, proving:

- **Theorem 1 (Universal All-Graph GKS Embedding):** Every absolutely convergent genus-one Modular Graph Form $\mathcal{C}_\Gamma(\tau)$ with acyclic purely chiral subgraphs ($b_1(\Gamma_{\mathrm{hol}}) = b_1(\Gamma_{\mathrm{anti}}) = 0$---including every Modular Graph Function and every all-mixed MGF) embeds via **Bipartite Edge-Splitting** ($G_{a,b} = G_{a,0} * G_{0,b}$, creating zero new chiral cycles), dummy $f^{(0)} = [\eta^{-1}]\Omega$ spanning-tree completion, and FOLD Engine 3 Parke--Taylor expansion into finite-order Laurent/Taylor coefficients of the $m$-point GKS generating series $\mathbf{Y}_m$ ($m = |V| + |E_{\mathrm{mixed}}|$).
- **Theorem 2A (Full Proof of Brown's Conjecture for Acyclic-Chiral MGFs):** Every absolutely convergent Modular Graph Function---and every absolutely convergent MGF with $b_1(\Gamma_{\mathrm{hol}}) = b_1(\Gamma_{\mathrm{anti}}) = 0$---lies strictly inside Brown's algebra $\mathcal{MI}^E$ of equivariant iterated Eisenstein integrals (zero cusp-form iterated integrals at all depths, weights, and vertex counts), proved via Bruhat gauge dictionary, pushforward of Brown II's unconditional $\mathbb{I}^{\mathrm{eqv}}$ along $\mathfrak{u}^{\mathrm{geom}}$, holomorphic quotient collapse $\partial_\tau \mathbf{H}_m^{(D)} \equiv 0$, $\mathrm{SL}_2(\mathbb{Z})$-diagonalization via $\{v_+(\tau)^a v_-(\bar\tau)^b\}$, and $q^0\bar{q}^n$ Victor Miller arithmetic locking from the FOLD cusp boundary value.
- **Theorem 2B (Sharp $\widehat{G}_2$-Dichotomy for General Convergent MGFs):** Every absolutely convergent MGF (arbitrary $b_1(\Gamma_{\mathrm{hol}}), b_1(\Gamma_{\mathrm{anti}}) \ge 0$) satisfies $\mathcal{C}_\Gamma(\tau) \in \mathcal{MI}^E[\widehat{G}_2, \overline{\widehat{G}_2}]$, and adjunction of $\widehat{G}_2 = G_2 - \pi/\tau_2$ is **strictly necessary**, witnessed explicitly by the absolutely convergent scalar dihedral MGFs $\mathcal{C}[\begin{smallmatrix} 1 & 2 & 0 \\ 0 & 0 & 3 \end{smallmatrix}] \notin \mathcal{MI}^E$ and $\mathcal{C}[\begin{smallmatrix} 2 & 2 & 0 \\ 0 & 0 & 4 \end{smallmatrix}] \notin \mathcal{MI}^E$.
- **Corollary 3 (All-Instanton Zerbini Conjecture):** Every $q^m\bar{q}^n$ Fourier coefficient ($m, n \ge 0$) of **every** absolutely convergent genus-one MGF lies strictly in $\mathbb{Q}[\zeta^{\mathrm{sv}}][y^{\pm 1}]$.

## Files

| File | Description |
| :--- | :--- |
| `Paper_Brown_Equivariant_MGF_Conjecture_FOLD.tex` | Complete AMS-LaTeX monograph (409 lines, Hexagon/Overleaf `pdflatex`-ready) |
| `verify_brown_step4_quotient.py` | `SymPy` Bruhat dictionary + 35-digit `mpmath` audit of $E_k(0.3+1.4i)$ ($k=2,3,4,5$, $<8\times 10^{-37}$), unipotent $\mathbf{M}_k^{\mathrm{sv}} \to E_k$ (`0.0` at $k=2$, $<6\times 10^{-37}$ at $k=3,4$), and $\tau$-invariance of $\mathbf{H}(\bar\tau)$ ($<10^{-37}$) |
| `verify_brown_step1_embedding.py` | Zero-new-chiral-cycles check ($E_2, D_3, C_{2,1,1}$, 4-v kite, 5-v $K_5\setminus e$, 6-v non-planar $K_{3,3}$), 30-digit $\Omega$-Fay & $m=4,5$ Parke--Taylor chains ($<10^{-27}$), and direct lattice-sum verification of $\mathcal{C}[\begin{smallmatrix} 2 & 2 & 0 \\ 0 & 0 & 4 \end{smallmatrix}]$ |
| `verify_brown_depth3_cusp_cancel.py` | Exact `SymPy` proof of weight-12 Pollack relation $[\epsilon_4,\epsilon_{10}] - 3[\epsilon_6,\epsilon_8] = 0$ (all 93 noncommutative words in $\mathrm{Der}^0(\mathfrak{f}_2)$) + Victor Miller integer echelonization of $M_w(\mathrm{SL}_2(\mathbb{Z}))$ ($w \le 24$) |
| `CertBrownMGF.lean` | Standalone Lean `v4.37.0` algebraic certificates (6 theorems, 0 `sorryAx`; zero axioms for `victor_miller_M12_echelonization`) |

## Quick Verification

```bash
python verify_brown_step4_quotient.py
python verify_brown_step1_embedding.py
python verify_brown_depth3_cusp_cancel.py
lean CertBrownMGF.lean
```
