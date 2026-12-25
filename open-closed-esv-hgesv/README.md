# Global One-Loop and All-Genus Open-to-Closed Single-Valued Projections (`esv` & `hg-esv`) via FOLD

Companion repository to **Paper 2** of the FOLD single-valued modular graph form program, proving:

- **Lemma 2.1 (Staggered Cutoff Commutation):** $\mathrm{sv}_{\mathrm{BD}}$ commutes with FOLD's regularized boundary extraction $\mathrm{Coeff}_{\Lambda^0}$ under staggered cutoffs $\Lambda_1 \gg \Lambda_2 \gg \cdots \gg \Lambda_n$ (explaining the spurious $-2\zeta(3)$ equal-cutoff corner-overlap artifact on $J_{00;00}^{\mathrm{open}}$).
- **Theorem A (Global One-Loop `esv` on $\mathcal{H}_1$):** Dual $(\partial_\tau, \partial_{\bar\tau})$ flatness of the KZB connection together with the cusp boundary lock kills all modular cusp-form ambiguity and reconstructs every closed-string modular graph form---including all $O(e^{-2\pi\tau_2})$ instantons---as $\widehat{\mathbf{Y}}(\tau,\bar\tau; s) = \overline{\mathbf{U}(\tau; s)}\,\mathrm{sv}_{\mathrm{BD}}(\mathbf{B}^{(0)}(s))\,\mathbf{U}(\tau; s)^T$.
- **Theorem B (All-Genus $h \ge 2$ Tropical Boundary `hg-esv` & $S_3$-Kirchhoff Collapse):** Introduces the unique $S_3$-symmetric Kirchhoff $1$-chain $\gamma_J^{(v),\,\mathrm{sym}} = \frac{1}{3}[(v_{e_1}-v_{e_2})a_0 + (v_{e_2}-v_{e_3})a_1 + (v_{e_3}-v_{e_1})a_2]$ on $\mathbb{RP}^1\setminus\{0,1,\infty\}$, proving $\mathrm{sv}_{\mathrm{BD}}(J^{\mathrm{sym}}_{IL;KJ}) = \pi^{-2} J^{\mathrm{closed}}_{IL;KJ}$ identically across all $16$ entries and unifying $\varphi(\Omega)$, all three $O(T^{-1})$ strata of $B_2(\Omega)$ (tube, junction--junction, and junction--macro $H_{v,\mathrm{ext}}^2$), and weight-$3$ $B_3(\Omega)$.
- **Theorem C (Genus-$h \ge 2$ Chiral-Splitting Algebraic Wick Factorization & Global Dual-Flatness Reduction on $\mathcal{T}_h$):** Proves the exact on-shell algebraic Gaussian Wick factorization $\mathcal{W}_Y = \exp(+\frac{1}{2\pi}\sum_{i<j} s_{ij}\,\partial_{\vec\lambda_{ij}}^T Y^{-1}\partial_{\vec\lambda_{ij}})|_{\vec\lambda = 0}$ across all of $\mathcal{H}_h$ (audited to $5.85\times 10^{-34}$ at $h=1$ and $<10^{-28}$ for non-diagonal $Y\in\mathrm{Sym}_2^+(\mathbb{R})$), proves that any flat holomorphic moduli connection acting dually on $\widehat{\mathbf{Y}}$ is uniquely locked to $\mathrm{sv}_{\mathrm{BD}}(\mathbf{B}^{(0)}_\Delta)$ with zero Siegel cusp-form ambiguity by Theorem B, and isolates in **Proposition 5.2** the exact $B$-cycle loop-momentum shift $\ell_K \mapsto \ell_K + k_i$ that obstructs naive fixed-$\vec\lambda$ rank-$1$ local systems on $\mathrm{Conf}_n(\Sigma_h)$.

## Files

| File | Description |
| :--- | :--- |
| `Paper_OpenClosed_ESV_HGESV_FOLD.tex` | Complete AMS-LaTeX monograph (514 lines, Hexagon/Overleaf `pdflatex`-ready) |
| `verify_1loop_esv.py` | 30-digit `mpmath` audit of $I_2^{\mathrm{open}} \to E_2$, $I_3^{\mathrm{open}} \to D_3$, 5-term $C_{1,1,1}^{\mathrm{open,zm}} \to E_3$, generic $\tau = 0.3 + 1.4i$ all-instanton KZB transport ($< 2\times 10^{-31}$), and Theorem C Gaussian Wick operator ($5.85\times 10^{-34}$) |
| `verify_sunset_open_closed.py` | 30-digit `mpmath` + exact `SymPy` audit of all 16 entries of $J^{\mathrm{sym}}_{IL;KJ}$ ($< 10^{-25}$), 1-point Parseval matrix $M^{\mathrm{open}}$, $\varphi$, complete 3-stratum $B_2$, and weight-$3$ $B_3$ |
| `CertOpenClosedESV.lean` | Standalone Lean `v4.37.0` kernel certificates (0 `sorryAx`; zero axioms for `kirchhoff_chain_boundary` and `all_16_junction_components_sv_match`) |

## Quick Verification

```bash
python verify_1loop_esv.py
python verify_sunset_open_closed.py
lean CertOpenClosedESV.lean
```
