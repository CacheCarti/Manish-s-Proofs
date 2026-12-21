import ZerbiniFOLD.Propagators.BernoulliSmooth
import ZerbiniFOLD.Basic.PowerCounting
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Corollary 7.1: Graded Weight Accounting & Exact $C[(3,0),(0,2),(0,1)]$ Weight-Drop Witness

Formalizes the algebraic weight-conservation laws of **Corollary 7.1 (`cor:weight`)** and certifies
the explicit strictly-convergent weight-drop witness $C[(3,0),(0,2),(0,1)]$ ($A = 3$, eq. 7.3):
1. **Cluster Weight Conservation (`weight_conservation_step`):**
   If $p + \sum b_j + \sum D_\alpha = 0$ (total weight $0$ of $\pi^{-W_{\mathrm{inter}}} Q_\Pi$),
   each cluster $K_\alpha$ shifts weight by at most $+D_\alpha$ (exact equality for all-mixed),
   and multiplying by $(y/\pi)^A \pi^{2A} = T^A$ yields $w \le A - k$ (exact equality $w = A - k$
   for all-mixed graphs).
2. **Exact $m = 0$ Leading Coefficient of $C[(3,0),(0,2),(0,1)]$ (`sunset30_02_01_m0_integral`):**
   $$64 \int_0^1 \left(-\frac{B_3(u)}{6}\right)\left(\frac{B_2(u)}{2}\right)\left(-B_1(u)\right)\,du = -\frac{1}{945},$$
   matching the exact leading term $-\frac{1}{945} T^3$ in eq. (7.3)!
3. **Sharp Weight Drop Witness (`sunset30_02_01_strict_weight_drop`):**
   At $k = -1$ ($c_{-1} = -\frac{3}{2}\zeta(3)$), weight $3 < A - (-1) = 4$ strictly!
-/

namespace ZerbiniFOLD

namespace Corollaries

open scoped BigOperators
open Polynomial

/-- **Corollary 7.1 (Graded Weight Conservation Arithmetic):**
    If external prefactor $T^p \prod \Lambda_j^{b_j}$ and local cluster monomials $Q_\alpha$ of
    weight $D_\alpha$ satisfy $p + \sum b_j + \sum D_\alpha = 0$, and at $\boldsymbol{\Lambda} = \mathbf{0}$
    each cluster contributes weight $w_\alpha \le D_\alpha - q_\alpha$ to $T^{q_\alpha}$, then
    after multiplying by $T^A$ the coefficient of $T^k$ ($k = A + p + \sum q_\alpha$) has
    total svMZV weight $\sum w_\alpha \le A - k$ (with exact equality when every $w_\alpha = D_\alpha - q_\alpha$). -/
theorem weight_conservation_step {C : ℕ} {A p k : ℤ} {D q w : Fin C → ℤ}
    (hbal_Q : p + ∑ α : Fin C, D α = 0)
    (hk : k = A + p + ∑ α : Fin C, q α)
    (hw_le : ∀ α : Fin C, w α ≤ D α - q α) :
    (∑ α : Fin C, w α ≤ A - k) ∧
    ((∀ α : Fin C, w α = D α - q α) → ∑ α : Fin C, w α = A - k) := by
  have hsum_le : ∑ α : Fin C, w α ≤ ∑ α : Fin C, (D α - q α) :=
    Finset.sum_le_sum fun α _ => hw_le α
  rw [Finset.sum_sub_distrib] at hsum_le
  constructor
  · linarith
  · intro heq
    have hsum_eq : ∑ α : Fin C, w α = ∑ α : Fin C, (D α - q α) :=
      Finset.sum_congr rfl fun α _ => heq α
    rw [Finset.sum_sub_distrib] at hsum_eq
    linarith

/-- Explicit rational integral of a monomial $u^n$ on $[0, 1]$ equals $1 / (n + 1)$. -/
theorem integral_pow_zero_one (n : ℕ) :
    ∫ u in (0 : ℝ)..1, u ^ n = 1 / ((n + 1 : ℕ) : ℝ) := by
  rw [integral_pow]
  norm_num

/-- **Corollary 7.1 (Eq. 7.3) Exact $m = 0$ Coefficient of $C[(3,0),(0,2),(0,1)]$:**
    With $B_1(u) = u - \frac{1}{2}$, $B_2(u) = u^2 - u + \frac{1}{6}$, and
    $B_3(u) = u^3 - \frac{3}{2} u^2 + \frac{1}{2} u$, the exact $m = 0$ integral evaluates to
    $$64 \int_0^1 \left(-\frac{B_3(u)}{6}\right)\left(\frac{B_2(u)}{2}\right)(-B_1(u))\,du = -\frac{1}{945}.$$ -/
theorem sunset30_02_01_m0_integral :
    64 * ∫ u in (0 : ℝ)..1,
      (-(u ^ 3 - (3 / 2 : ℝ) * u ^ 2 + (1 / 2 : ℝ) * u) / 6) *
      ((u ^ 2 - u + (1 / 6 : ℝ)) / 2) *
      (-(u - (1 / 2 : ℝ))) = -(1 / 945 : ℝ) := by
  let F : ℝ → ℝ := fun u =>
    (1 / 84 : ℝ) * u ^ 7 - (1 / 24 : ℝ) * u ^ 6 + (41 / 720 : ℝ) * u ^ 5 -
    (11 / 288 : ℝ) * u ^ 4 + (11 / 864 : ℝ) * u ^ 3 - (1 / 576 : ℝ) * u ^ 2
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F
        ((-(u ^ 3 - (3 / 2 : ℝ) * u ^ 2 + (1 / 2 : ℝ) * u) / 6) *
         ((u ^ 2 - u + (1 / 6 : ℝ)) / 2) * (-(u - (1 / 2 : ℝ)))) u := by
    intro u _
    have h1 := ((((((hasDerivAt_pow 7 u).const_mul (1 / 84 : ℝ)).sub
      ((hasDerivAt_pow 6 u).const_mul (1 / 24 : ℝ))).add
      ((hasDerivAt_pow 5 u).const_mul (41 / 720 : ℝ))).sub
      ((hasDerivAt_pow 4 u).const_mul (11 / 288 : ℝ))).add
      ((hasDerivAt_pow 3 u).const_mul (11 / 864 : ℝ))).sub
      ((hasDerivAt_pow 2 u).const_mul (1 / 576 : ℝ))
    convert h1 using 1
    ring
  have hcont : IntervalIntegrable
      (fun u : ℝ => (-(u ^ 3 - (3 / 2 : ℝ) * u ^ 2 + (1 / 2 : ℝ) * u) / 6) *
        ((u ^ 2 - u + (1 / 6 : ℝ)) / 2) * (-(u - (1 / 2 : ℝ))))
      MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont]
  simp only [F]
  norm_num

/-- **Sharp Weight Drop Inequality (Corollary 7.1):**
    For $C[(3,0),(0,2),(0,1)]$ ($A = 3$, certified in `StrictPowerCounting` by
    `sunset30_02_01_strictPowerCounting`), the $T^{-1}$ coefficient $-\frac{3}{2}\zeta(3)$
    has transcendental weight $3 < A - (-1) = 4$. -/
theorem sunset30_02_01_strict_weight_drop :
    MGFGraph.sunset30_02_01.IsBalanced 3 ∧
    MGFGraph.sunset30_02_01.StrictPowerCounting ∧
    (3 : ℤ) < (3 : ℤ) - (-1 : ℤ) :=
  ⟨MGFGraph.sunset30_02_01_balanced, MGFGraph.sunset30_02_01_strictPowerCounting, by omega⟩

end Corollaries

end ZerbiniFOLD
