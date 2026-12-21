import ZerbiniFOLD.Basic.Graph
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# External Interface 2: Multivariable Polar / MST Hepp-Sector Jacobian Bridge

Isolates the single multivariable-calculus change-of-variables inequality in Lemma 3.1
(dischargeable in Tier 2 from Mathlib's `MeasureTheory`):
from a unit cylinder tile $\mathcal{U}$ and an MST Hepp sector with nested merge tree $\mathcal{N}$,
the $L^1$ sector integral factors into a product of 1D radial integrals
$\int_0^1 \rho_S^{2(|S|-1) - 1 - |E_1(S)|} (1 + |\ln \rho_S|)^{M_S}\,d\rho_S$.

All combinatorial properties of $\mathcal{N}$, the weight-$1$ inequality $|E_1(S)| \le 2(|S|-1)-1$,
the 1D convergence $\int_0^1 \rho^a (1 + |\ln \rho|)^M\,d\rho < \infty$, and the polynomial scale
bound $(1 + \max R_j)^D$ are **proved 100% from Mathlib** in `ZerbiniFOLD/Hepp/`.
-/

namespace ZerbiniFOLD

namespace Interfaces

open scoped BigOperators

/-- A nested merge tree node $S \subseteq V$ ($|S| \ge 2$) in a Hepp sector of a cluster $K$. -/
structure HeppNode (N : ℕ) where
  verts : Finset (Fin N)
  card_ge_two : 2 ≤ verts.card
  logPower : ℕ

/-- Multivariable Jacobian bridge from a unit-cylinder tile Hepp sector to 1D radial integrals. -/
structure HeppMeasureInterface where
  /-- $L^1$ norm of a cluster integrand $F_K$ on a staggered box $B_K(\mathbf{R})$ at scale $T$. -/
  clusterL1Norm : (Γ : MGFGraph) → (K : Finset (Fin Γ.N)) → (Qdeg : ℕ) → (Rmax T : ℝ) → ℝ
  /-- Nonnegativity of the $L^1$ norm. -/
  clusterL1Norm_nonneg : ∀ Γ K Qdeg Rmax T, 0 ≤ clusterL1Norm Γ K Qdeg Rmax T
  /-- Unit-cylinder tiling + MST polar change-of-variables upper bound (Lemma 3.1):
      the box $L^1$ norm is bounded by a polynomial-in-$R_{\max}$ tiling factor times a finite
      sum over Hepp sectors, each bounded by a product of 1D radial integrals over its merge tree. -/
  hepp_sector_bound :
    ∀ (Γ : MGFGraph) (K : Finset (Fin Γ.N)) (Qdeg : ℕ),
      ∃ (M_T D_poly : ℕ) (numSectors : ℕ)
        (trees : Fin numSectors → List (HeppNode Γ.N))
        (C_base : ℝ),
        0 < C_base ∧
        ∀ (Rmax T : ℝ), 1 ≤ Rmax → 1 ≤ T →
          clusterL1Norm Γ K Qdeg Rmax T ≤
            C_base * (T ^ M_T + T ^ (-(M_T : ℤ))) * (1 + Rmax) ^ D_poly *
              ∑ s : Fin numSectors,
                ((trees s).map fun node =>
                  ∫ ρ in Set.Ioo (0 : ℝ) 1,
                    ρ ^ ((2 * (node.verts.card - 1) - 1 : ℤ) -
                          ((MGFGraph.Subgraph.weightOneEdges Γ node.verts).card : ℤ)) *
                    (1 + |Real.log ρ|) ^ node.logPower).prod

end Interfaces

end ZerbiniFOLD
