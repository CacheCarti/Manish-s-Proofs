# Global One-Loop and All-Genus Open-to-Closed Single-Valued Projections (`esv` & `hg-esv`) via FOLD

Companion repository to **Paper 2** of the FOLD single-valued modular graph form program, proving:

- **Lemma 2.1 (Staggered Blow-Up Cutoff Commutation along Generic Rays):** Along any generic ray $s_{ij} = \epsilon \hat{s}_{ij}$, $\mathrm{sv}_{\mathrm{BD}}$ commutes with staggered normal-crossing blow-up cutoff extraction $\mathrm{Coeff}_{\Lambda_1^0\cdots\Lambda_n^0}$ when closed-string antiholomorphic forms are paired with their exact Brown--Dupont Betti dual cycles $\mathrm{comp}_B(\omega_{\mathrm{anti}})$ (explicitly verified on $\mathcal{M}_{0,4}$ with $\gamma_{0,\infty} = (-\infty, 0)$, plus the spurious $-2\zeta(3)$ equal-cutoff corner artifact).
- **Theorem A (Global One-Loop `esv` Uniqueness & Instanton Reconstruction on $\mathcal{H}_1$):** Working in the finite-dimensional truncated Gerken--Kleinschmidt--Schlotterer (GKS) generating space with explicit diagonal $\mathrm{SL}(2)$ scaling matrices $\mathbf{S}_L(\tau-\bar\tau), \mathbf{S}_R(\bar\tau-\tau)$, proves via double $(q, \bar{q})$-expansion of $\mathbf{S}_L(\tau-\bar\tau)\mathbf{U}(\tau)\mathbf{F}(\bar\tau) = \mathbf{G}(\tau)\overline{\mathbf{U}(\tau)}^T\mathbf{S}_R(\bar\tau-\tau)$ that zero modular cusp forms can separate the closed-string generating series from its cusp-locked $\mathrm{esv}$ image (reproducing $\zeta(3)/y$, $\zeta(5)/y^2$, and all $O(e^{-2\pi\tau_2})$ instantons globally on $\mathcal{H}_1$).
- **Theorem B (All-Genus $h \ge 2$ Tropical Boundary `hg-esv` & $S_3$-Kirchhoff Collapse):** Introduces the unique $S_3$-symmetric Kirchhoff $1$-chain $\gamma_J^{(v),\,\mathrm{sym}} = \frac{1}{3}[(v_{e_1}-v_{e_2})a_0 + (v_{e_2}-v_{e_3})a_1 + (v_{e_3}-v_{e_1})a_2]$ on $\mathbb{RP}^1\setminus\{0,1,\infty\}$, proving $\mathrm{sv}_{\mathrm{BD}}(J^{\mathrm{sym}}_{IL;KJ}) = \pi^{-2} J^{\mathrm{closed}}_{IL;KJ}$ identically across all $16$ entries and establishing all-graph boundary $\mathrm{hg\text{-}esv}$ on $\partial\overline{\mathcal{M}}_h$ (audited on Sunset $\varphi$, all three $O(T^{-1})$ strata of $B_2$, and tube $B_3$).
- **Section 5 (Higher-Genus Interior Obstructions & Open Problem, $h \ge 2$):** Records the exact pointwise algebraic Wick identity $\mathcal{W}_Y$, Proposition 5.1 ($B$-cycle loop-momentum shift $\ell_K \mapsto \ell_K + k_i$), and Proposition 5.2 (exact $6\mathrm{D}$ $\mathrm{Sp}(4)$ Whittaker radial equation $\Delta_{\mathrm{Sp}(4)}[e^{2\pi i m\sigma} P(t)] = e^{2\pi i m\sigma}[t^2 P'' - (4\pi m t^2 + t)P']$, admitting exact finite-polynomial eigenfunction $P(t) = 1 + \frac{3}{4\pi m t}$ at $\lambda_t = 3$).

## Files

| File | Description |
| :--- | :--- |
| `Paper_OpenClosed_ESV_HGESV_FOLD.tex` | Complete AMS-LaTeX monograph (457 lines, Hexagon/Overleaf `pdflatex`-ready) |
| `verify_1loop_esv.py` | 30-digit `mpmath` audit of $I_2^{\mathrm{open}} \to E_2$, $I_3^{\mathrm{open}} \to D_3$, 5-term $C_{1,1,1}^{\mathrm{open,zm}} \to E_3$, generic $\tau = 0.3 + 1.4i$ all-instanton sums ($< 2\times 10^{-31}$), and pointwise Gaussian Wick identity ($h=1$ & non-diagonal $Y \in \mathrm{Sym}_2^+$) |
| `verify_sunset_open_closed.py` | 30-digit `mpmath` + exact `SymPy` audit of all 16 entries of $J^{\mathrm{sym}}_{IL;KJ}$ ($< 10^{-25}$), 1-point Parseval matrix $M^{\mathrm{open}}$, $\varphi$, 3-stratum $B_2$, tube $B_3$, and exact $6\mathrm{D}$ $\Delta_{\mathrm{Sp}(4)}$ Whittaker ODE |
| `verify_paper2_repairs.py` | 30-digit `mpmath` + `SymPy` audit of $\gamma_{0,\infty}$ Betti dual on $\mathcal{M}_{0,4}$, Theorem A $\mathbf{S}_L(\tau-\bar\tau)$ representation of $E_2$, and Möbius-shift zero-$\mathrm{Coeff}_{\Lambda^0}$ check |
| `CertOpenClosedESV.lean` | Standalone Lean `v4.37.0` algebraic certificates (0 `sorryAx`; zero axioms for `kirchhoff_chain_boundary` and `all_16_junction_components_sv_match`; standard 3 axioms for rational identities) |

## Quick Verification

```bash
python verify_1loop_esv.py
python verify_sunset_open_closed.py
python verify_paper2_repairs.py
lean CertOpenClosedESV.lean
```
