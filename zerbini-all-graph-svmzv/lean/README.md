# ZerbiniFOLD — Companion Lean 4 Formalization

Lean 4 / Mathlib formalization accompanying:

> **Manish Kumbham**, *Proof of Zerbini's All-Graph Single-Valued Multiple Zeta Value Conjecture for Genus-One Modular Graph Forms in the Strict Power-Counting Class* (December 2026).

- **Toolchain:** `leanprover/lean4:v4.37.0` (`Lake 5.0.0`, `mathlib4 @ v4.37.0`)
- **Size:** 29 `.lean` files, 5,169 lines of code
- **Build & Integrity:** `lake build ZerbiniFOLD` compiles with **0 `sorry`**, **0 `admit`**, **0 global `axiom`s**, and **0 `unsafe`** declarations. Every theorem depends strictly on Lean's standard axioms `[propext, Classical.choice, Quot.sound]`.

## Build & Axiom Check

```bash
lake exe cache get
lake build ZerbiniFOLD
```

To inspect the axiom dependencies of the main connected theorems:

```lean
import ZerbiniFOLD
#print axioms ZerbiniFOLD.Main.theorem6_3_all_graph_zerbini_connected
#print axioms ZerbiniFOLD.Main.corollary7_2_motivic_lift_connected
```

## Formalization Scope & External Interface Boundaries

All novel combinatorial, algebraic, Borel-measure-partition, and asymptotic arguments of Finite Orbit-Lattice Decomposition (FOLD) are machine-checked from Mathlib without `sorry`s, while external results from the literature and multivariable torus calculus are isolated inside explicit, literature-cited `structure` hypotheses passed directly to the theorems that use them:

### Machine-Checked in Lean 4 (0 `sorry`, 0 Global Axioms)
1. **Strict Power-Counting & Graph Theory (`Basic/Graph.lean`, `Basic/PowerCounting.lean`):** Directed loopless multigraphs, edge-induction Betti identity $h(\gamma) + |V(\gamma)| = |E(\gamma)| + c(\gamma)$, **Definition 1.1**, greedy spanning-tree convergence exponent $W_{\le j} \ge 2 h_j + 1$, Hepp weight-1 bound $|E_1(S)| \le 2(|S|-1) - 1$, and concrete certified witnesses ($C[(3,0),(0,2),(0,1)]$ passes; $K_4(P_4^{\mathrm{hol}}, P_4^{\mathrm{anti}})$ fails).
2. **Imaginary-Axis Reality (`Basic/Reality.lean`):** **Lemma 2.2** proved on the infinite momentum `tsum` over $\mathbb{Z}^2 \setminus \{0\}$ via $p_e \mapsto -\bar{p}_e$, plus reality projection $\mathbb{R} \cap \mathbb{Q}(i)[R] = R$.
3. **Bell-Number Cantor-Window Partition & Lebesgue Decomposition (`Partition/CantorWindow.lean`, `BellBijection.lean`, `SmallNChecks.lean`, `MeasurePartition.lean`):** **Lemma 6.1** proved for all $N \ge 2$ — circular metric triangle inequality, short signed displacement, asymptotic scale separation `rpow_scale_separated`, disjoint join balls, canonical `Finpartition`, $r_{\max} < R_{\min}$, inter-cluster separation, Borel measurability of `classifyConfig` and all $\mathcal{B}_N$ strata, and the Lebesgue decomposition $\int_{\mathrm{torusBox}} f = \sum_P \int_{\mathrm{stratumSet}\,P} f$.
4. **Universal Cusp Propagators (`Propagators/BernoulliSmooth.lean`, `UniversalCusp.lean`):** **Theorem 2.3** kink-free Bernoulli parity $B_a^{\mathrm{smooth}}(-u) = (-1)^a B_a^{\mathrm{smooth}}(u)$, both-sides kink-pole merge, inversion parity of $G_{a,0}^{\mathrm{cusp}}, G_{0,b}^{\mathrm{cusp}}, G_{1,1}^{\mathrm{cusp}}$, eq. `(2.7)` invariance of $\ln|w| - 2\ln|1-w|$, and **Example 2.4** closed forms.
5. **Hepp-Sector $L^1$ Convergence (`Hepp/CollisionL1.lean`):** **Lemma 3.1** Lebesgue bound $\int_0^1 \rho^a (1 + |\ln\rho|)^M\,d\rho \le 2(2M+3)^M$ and polynomial scale bound.
6. **Moving-Puncture Stokes Algebra (`Stokes/UnitriangularPrim.lean`, `KZJets.lean`):** **Lemma 4.1** well-founded unitriangular $x_j'$-primitive recursion ($\partial_{\bar{w}_1} P_{w,j} = \mathrm{pole}(j) L(w)$), higher-pole IBP, exact Stokes prefactor $(-\frac{i}{4\pi})(2\pi i) = \frac{1}{2}$, $\psi$-involution at $\infty$, and $k$-step iterated weight closure.
7. **Hereditary Dyadic-Shell Engine (`Hereditary/Vandermonde.lean`, `TightPathForest.lean`, `PolyMatching.lean`, `HereditaryTail.lean`):** **Theorem 5.1** 1D & multi-index tensor-product Vandermonde extraction, dummy-scale gaps $\ge 9R_s$, $9\times$ scale separation, geometric birth-radius bound $2\sum b_j \le \delta_s/4$, absence of pin-to-pin walls on $[R_s, 3R_s]$, dyadic geometric decay, polynomial uniqueness, and $k$-step error induction.
8. **Connected Main Theorem, Corollaries, & Benchmarks (`Main/SeamLift.lean`, `StratumApprox.lean`, `LambdaCancel.lean`, `MainTheorem.lean`, `ConnectedMain.lean`, `Corollaries/*`):** Seam-safe clusterwise lift $\widehat{u}_v - u_v \in \mathbb{Z}$, $x$-shear cancellation, intra/inter-cluster replacement bounds, telescoping product difference, $\pi$-cancellation, $\mathcal{B}_N$-sum svMZV weight closure, multivariate $\boldsymbol{\Lambda}$-cancellation on $(\frac{1}{2}, 2)^M$, reality lock (`theorem6_3_all_graph_zerbini_connected`, `corollary7_2_motivic_lift_connected`), **Corollary 7.1** weight conservation & exact FTC integral $-\frac{1}{945}$ for $C[(3,0),(0,2),(0,1)]$, and **Section 8.1** $\mathrm{Tri}(2,2,1)$ double-shuffle certificates.

### Explicit External Interfaces
- `Interfaces/BrownVZ.lean` — Brown (2004, 2014), Vanhove–Zerbini (2018) §2.5/§2.7/§6.2/§6.3, Schnetz (2014) §2.8.
- `Interfaces/FourierPoisson.lean` — Classical 1D/2D torus Fourier inversion & Poisson summation for $G_{a,b}$.
- `Interfaces/HeppMeasure.lean` — Multivariable polar/MST change-of-variables Jacobian on $(T^2)^m$.
- `Interfaces/Motivic.lean` — Brown (2014) Prop. 3.4 motivic period map $\operatorname{per}$, coaction $\Delta$, and $D_2 = 0$.
- `Main/ConnectedMain.lean` (`StratumClusterBridge`) — Per-stratum multivariable Fubini, affine anchor-polytope integration, and cluster Stokes evaluation on a single fixed stratum $P$ (without assuming global $\boldsymbol{\Lambda}$-cancellation, reality, Bell-number summation, or $\pi$-cancellation).
