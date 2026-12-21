import ZerbiniFOLD.Basic.Graph
import ZerbiniFOLD.Partition.CantorWindow
import Mathlib.Analysis.Complex.Basic

/-!
# External Interface 1: Classical Torus Fourier Analysis & Poisson Summation

Isolates the standard classical 1D/2D Fourier and Poisson summation facts from Section 1.1 and
Theorem 2.3 (dischargeable in Tier 2 from Mathlib's `MeasureTheory` + `ComplexAnalysis`).
Passed as an explicit `structure` hypothesis — **zero global Lean axioms**.
-/

namespace ZerbiniFOLD

namespace Interfaces

/-- Classical Fourier / Poisson summation interface for genus-one torus propagators $G_{a,b}$. -/
structure FourierPoissonInterface where
  /-- Exact $L^1(T^2)$ torus propagator $G_{a,b}(u, v; x, y)$ (eq. 1.4). -/
  G : ℕ → ℕ → ℝ → ℝ → ℝ → ℝ → ℂ
  /-- Universal single-valued cusp propagator $G_{a,b}^{\mathrm{cusp}}(w; T)$ (Thm. 2.3). -/
  G_cusp : ℕ → ℕ → ℂ → ℝ → ℂ
  /-- Zero-mode Bernoulli polynomial $G_{a,b}^{(0)}(u)$ ($m = 0$ mode). -/
  G_zero : ℕ → ℕ → ℝ → ℂ
  /-- Exact torus $1$-periodicity in $u$ and $v$ (including zero mode $G_{a,b}^{(0)}(u) \propto B_W(\{u\})$). -/
  G_periodic_u : ∀ a b u v x y, G a b (u + 1) v x y = G a b u v x y
  G_periodic_v : ∀ a b u v x y, G a b u (v + 1) x y = G a b u v x y
  G_zero_periodic_u : ∀ a b u, G_zero a b (u + 1) = G_zero a b u
  /-- Inversion parity of the universal cusp propagator:
      $G_{a,b}^{\mathrm{cusp}}(w^{-1}; T) = (-1)^{a+b} G_{a,b}^{\mathrm{cusp}}(w; T)$. -/
  G_cusp_inv : ∀ a b w T, w ≠ 0 → w ≠ 1 →
    G_cusp a b w⁻¹ T = ((-1 : ℂ) ^ (a + b)) * G_cusp a b w T
  /-- Intra-cluster universal cusp approximation (eq. 2.9):
      uniformly in $x \in \mathbb{R}$ and $|t| < \Lambda < T$,
      $|G_{a,b}(u, v; x, y) - G_{a,b}^{\mathrm{cusp}}(w^{(x)}; T)| \le C e^{-(2T - \Lambda)}$. -/
  cusp_approx : ∀ a b, 1 ≤ a + b →
    ∃ C > 0, ∀ (T Λ t v x : ℝ), 1 ≤ T → 0 < Λ → Λ < T → |t| < Λ →
      let y := T / Real.pi
      let u := t / (2 * T)
      let wx : ℂ := Complex.exp (-(t : ℂ) + (2 * Real.pi * (v + x * u) : ℝ) * Complex.I)
      wx ≠ 1 →
      ‖G a b u v x y - G_cusp a b wx T‖ ≤ C * Real.exp (-(2 * T - Λ))
  /-- Inter-cluster $m \neq 0$ exponential decay (Lemma 6.1(3) + eq. 1.4):
      when $d_T(t, 0) \ge R \ge 1$, $G_{a,b}$ equals its $x$-independent zero-mode
      $G_{a,b}^{(0)}(u)$ up to $O(T^{a+b} e^{-R})$. -/
  inter_cluster_decay : ∀ a b, 1 ≤ a + b →
    ∃ C > 0, ∀ (T R t v x : ℝ), 1 ≤ T → 1 ≤ R → |t| ≤ T →
      R ≤ Partition.circDist T t 0 →
      let y := T / Real.pi
      let u := t / (2 * T)
      ‖G a b u v x y - G_zero a b u‖ ≤ C * T ^ (a + b) * Real.exp (-R)
  /-- Large-$|w|^{\pm 1} \ge e^R$ asymptotic polynomial decomposition (Thm. 2.3):
      on $|\ln|w|| \ge R \ge 1$, $G_{a,b}^{\mathrm{cusp}}(w; T)$ equals an angle-independent
      polynomial in $(\ln|w|, T^{\pm 1})$ plus $O((1 + |\ln|w||)^{a+b-1} e^{-R})$. -/
  cusp_large_w : ∀ a b, 1 ≤ a + b →
    ∃ C > 0, ∃ (P_pos P_neg : ℝ → ℝ → ℂ), ∀ (T R : ℝ) (w : ℂ),
      1 ≤ T → 1 ≤ R → w ≠ 0 → R ≤ |Real.log ‖w‖| →
      ‖G_cusp a b w T - (if 0 ≤ Real.log ‖w‖ then P_pos (Real.log ‖w‖) T else P_neg (Real.log ‖w‖) T)‖
        ≤ C * (1 + |Real.log ‖w‖|) ^ (a + b - 1) * Real.exp (-R)
  /-- Worldsheet integral representation (eq. 1.6) equating the momentum-space MGF
      to the $(T^2)^{N-1}$ worldsheet integral for graphs in `StrictPowerCounting`. -/
  worldsheet_value : (Γ : MGFGraph) → ℝ → ℝ → ℂ
  worldsheet_eq_mgf_on_imag : ∀ (Γ : MGFGraph) (A : ℕ),
    Γ.IsBalanced A → Γ.StrictPowerCounting →
    ∀ y > 0, worldsheet_value Γ 0 y =
      ((y / Real.pi : ℝ) : ℂ) ^ A * (∑' p : Fin Γ.numEdges → { mn : ℤ × ℤ // mn ≠ (0, 0) },
        open scoped Classical in
        if (∀ v : Fin Γ.N,
            (∑ e : Fin Γ.numEdges, Γ.incidence v e * (p e).1.1 = 0) ∧
            (∑ e : Fin Γ.numEdges, Γ.incidence v e * (p e).1.2 = 0)) then
          ∏ e : Fin Γ.numEdges,
            (((p e).1.2 : ℂ) + ((p e).1.1 : ℂ) * (y : ℂ) * Complex.I) ^ (-(Γ.a e : ℤ)) *
            (starRingEnd ℂ (((p e).1.2 : ℂ) + ((p e).1.1 : ℂ) * (y : ℂ) * Complex.I)) ^ (-(Γ.b e : ℤ))
        else 0)

end Interfaces

end ZerbiniFOLD
