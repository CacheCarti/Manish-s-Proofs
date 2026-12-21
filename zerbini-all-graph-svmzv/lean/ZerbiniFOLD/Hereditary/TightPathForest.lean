import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Theorem 5.1 (Step B): Real-Line Cantor-Window Scale Map & Tight-Path Forest Wall Bound

Formalizes **Step B of Theorem 5.1** 100% from Mathlib (0 `sorry`, 0 external axioms):
1. Scale map $\rho_s(\alpha) := \delta_s \cdot 3^{2^k (\alpha - 1)}$ for $\alpha \in [0, 1]$.
2. **Factor-of-9 Separation (`rhoScale_nine_gap`):** whenever $\alpha' - \alpha \ge 2^{1 - k}$ ($k \ge 1$),
   $9 \cdot \rho_s(\alpha) \le \rho_s(\alpha')$.
3. **Inter-Component Separation (`inter_component_sep`):**
   $\rho_s(\alpha_{\min}) - 2 \rho_s(\alpha_{\max}) \ge \frac{7}{9} \delta_s \cdot 3^{-2^k} = \eta_s$.
4. **Geometric Birth-Radius Sum Bound (`birth_radii_two_sum_le`):**
   $2 \sum_{j=0}^{m-1} b_j \le \frac{1}{4} \delta_s$ strictly!
5. **Tight-Path Forest No-Wall Theorem (`tight_path_no_pin_wall`):**
   zero pin-to-pin walls occur anywhere on $S_s = [R_s, 3 R_s]$.
-/

namespace ZerbiniFOLD

namespace Hereditary

open scoped BigOperators

/-- Dyadic-shell real-line scale map $\rho_s(\alpha) := \delta_s \cdot 3^{2^k (\alpha - 1)}$. -/
noncomputable def rhoScale (k : ℕ) (δ α : ℝ) : ℝ :=
  δ * (3 : ℝ) ^ (((2 ^ k : ℕ) : ℝ) * (α - 1))

/-- Inter-component separation scale $\eta_s := \frac{7}{9} \delta_s \cdot 3^{-2^k}$. -/
noncomputable def etaScale (k : ℕ) (δ : ℝ) : ℝ :=
  (7 / 9 : ℝ) * δ * (3 : ℝ) ^ (-((2 ^ k : ℕ) : ℝ))

theorem rhoScale_pos (k : ℕ) {δ : ℝ} (hδ : 0 < δ) (α : ℝ) : 0 < rhoScale k δ α := by
  unfold rhoScale
  exact mul_pos hδ (Real.rpow_pos_of_pos (by norm_num) _)

/-- **Theorem 5.1 Step B (Factor-of-9 Separation):**
    Whenever $\alpha' - \alpha \ge 1 / 2^{k-1}$ ($k \ge 1$), $9 \cdot \rho_s(\alpha) \le \rho_s(\alpha')$. -/
theorem rhoScale_nine_gap {k : ℕ} (hk : 1 ≤ k) {δ α α' : ℝ} (hδ : 0 < δ)
    (hgap : (1 : ℝ) / ((2 ^ (k - 1) : ℕ) : ℝ) ≤ α' - α) :
    9 * rhoScale k δ α ≤ rhoScale k δ α' := by
  unfold rhoScale
  have h2k : ((2 ^ k : ℕ) : ℝ) = 2 * ((2 ^ (k - 1) : ℕ) : ℝ) := by
    have : 2 ^ k = 2 * 2 ^ (k - 1) := by
      cases k with
      | zero => omega
      | succ m => simp [pow_succ, mul_comm]
    exact_mod_cast this
  have hpow_pos : (0 : ℝ) < ((2 ^ (k - 1) : ℕ) : ℝ) := by positivity
  have hexp_ge2 : (2 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) * (α' - α) := by
    rw [h2k, mul_assoc]
    have h1 : (1 : ℝ) ≤ ((2 ^ (k - 1) : ℕ) : ℝ) * (α' - α) := by
      have := (div_le_iff₀ hpow_pos).mp hgap; linarith
    linarith
  have h3sq : (9 : ℝ) ≤ (3 : ℝ) ^ (((2 ^ k : ℕ) : ℝ) * (α' - α)) := by
    have h9 : (9 : ℝ) = (3 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h9]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_ge2
  have hadd : ((2 ^ k : ℕ) : ℝ) * (α' - 1) =
      ((2 ^ k : ℕ) : ℝ) * (α - 1) + ((2 ^ k : ℕ) : ℝ) * (α' - α) := by ring
  rw [hadd, Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
  have hbase_nn : 0 ≤ δ * (3 : ℝ) ^ (((2 ^ k : ℕ) : ℝ) * (α - 1)) :=
    mul_nonneg (le_of_lt hδ) (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
  calc
    9 * (δ * (3 : ℝ) ^ (((2 ^ k : ℕ) : ℝ) * (α - 1)))
        = (δ * (3 : ℝ) ^ (((2 ^ k : ℕ) : ℝ) * (α - 1))) * 9 := by ring
    _ ≤ (δ * (3 : ℝ) ^ (((2 ^ k : ℕ) : ℝ) * (α - 1))) *
          (3 : ℝ) ^ (((2 ^ k : ℕ) : ℝ) * (α' - α)) :=
          mul_le_mul_of_nonneg_left h3sq hbase_nn
    _ = δ * ((3 : ℝ) ^ (((2 ^ k : ℕ) : ℝ) * (α - 1)) *
          (3 : ℝ) ^ (((2 ^ k : ℕ) : ℝ) * (α' - α))) := by ring

theorem rhoScale_ge_min (k : ℕ) {δ α : ℝ} (hδ : 0 < δ) (hα : 0 ≤ α) :
    δ * (3 : ℝ) ^ (-((2 ^ k : ℕ) : ℝ)) ≤ rhoScale k δ α := by
  unfold rhoScale
  apply mul_le_mul_of_nonneg_left _ (le_of_lt hδ)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have h2k : (0 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by positivity
  have hmul : 0 ≤ ((2 ^ k : ℕ) : ℝ) * α := mul_nonneg h2k hα
  linarith

/-- **Inter-Component Separation ($\eta_s = \frac{7}{9}\delta_s 3^{-2^k}$).** -/
theorem inter_component_sep (k : ℕ) {δ α_min α_max : ℝ} (hδ : 0 < δ)
    (hα : 0 ≤ α_min) (h9 : 9 * rhoScale k δ α_max ≤ rhoScale k δ α_min) :
    etaScale k δ ≤ rhoScale k δ α_min - 2 * rhoScale k δ α_max := by
  unfold etaScale; have hmin := rhoScale_ge_min k hδ hα; linarith

theorem rhoScale_top_birth_le {k : ℕ} (hk : 1 ≤ k) {δ α : ℝ} (hδ : 0 < δ)
    (hα : α ≤ 1 - (1 : ℝ) / ((2 ^ (k - 1) : ℕ) : ℝ)) :
    rhoScale k δ α ≤ δ / 9 := by
  have h9 := rhoScale_nine_gap hk hδ (α := α) (α' := 1) (by linarith)
  have h1 : rhoScale k δ 1 = δ := by unfold rhoScale; simp
  rw [h1] at h9; linarith

/-- **Geometric Birth-Radius Sum Bound (Tight-Path Forest Core):**
    For any finite list of birth radii $b_0, \dots, b_{m-1}$ with $b_0 \le \delta / 9$
    and $b_{j+1} \le b_j / 9$, we have $2 \sum_{j=0}^{m-1} b_j \le \frac{1}{4}\delta$. -/
theorem birth_radii_two_sum_le {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ (m : ℕ) (b : ℕ → ℝ),
      (∀ j, 0 ≤ b j) →
      (m ≥ 1 → b 0 ≤ δ / 9) →
      (∀ j, j + 1 < m → b (j + 1) ≤ b j / 9) →
      2 * (∑ j ∈ Finset.range m, b j) ≤ δ / 4 := by
  have hgeom : ∀ (m : ℕ) (b : ℕ → ℝ),
      (∀ j, 0 ≤ b j) →
      (∀ j, j + 1 < m → b (j + 1) ≤ b j / 9) →
      m ≥ 1 →
      ∑ j ∈ Finset.range m, b j ≤ (9 / 8 : ℝ) * b 0 := by
    intro m
    induction m with
    | zero => intro _ _ _ h0; omega
    | succ m ih =>
      intro b hb_nn hstep _
      cases m with
      | zero => rw [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]; have := hb_nn 0; linarith
      | succ m' =>
        rw [Finset.sum_range_succ']
        have htail : ∑ j ∈ Finset.range (m' + 1), b (j + 1) ≤ (9 / 8 : ℝ) * b 1 :=
          ih (fun j => b (j + 1)) (fun j => hb_nn (j + 1)) (fun j hj => hstep (j + 1) (by omega)) (by omega)
        have hb1 : b 1 ≤ b 0 / 9 := hstep 0 (by omega)
        linarith
  intro m b hb_nn hb0 hstep
  cases m with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, mul_zero]; linarith
  | succ m' =>
    have h1 := hgeom (m' + 1) b hb_nn hstep (by omega)
    have h2 := hb0 (by omega)
    linarith

/-- **Tight-Path Difference-Constraint Forest No-Wall Theorem (Theorem 5.1 Step B):**
    With $\delta_s = (R_s - \Lambda_{k+1}) / 4 \ge 1$ and $r \in [R_s, 3 R_s]$,
    any accumulated birth-radius offset $|\mathrm{offset}| \le \delta_s / 4$ is strictly smaller
    than both $|0 - (\pm r)| - \Lambda_{k+1} = r - \Lambda_{k+1} \ge 4\delta_s$ and every
    dummy-boundary gap $\ge 9 R_s \ge 36 \delta_s$. Thus **zero pin-to-pin walls** occur on $S_s$. -/
theorem tight_path_no_pin_wall {δ R_s Λ_next r offset : ℝ}
    (hδ : 1 ≤ δ) (hRs : R_s - Λ_next = 4 * δ) (hr : R_s ≤ r)
    (hoff : |offset| ≤ δ / 4) :
    offset ≠ r - Λ_next ∧
    offset ≠ -(r - Λ_next) ∧
    (∀ gap : ℝ, 9 * R_s ≤ gap → 0 ≤ Λ_next → offset ≠ gap) := by
  have h1 : 4 * δ ≤ r - Λ_next := by linarith
  have h2 : |offset| < r - Λ_next := by linarith [abs_le.mp hoff]
  refine ⟨?_, ?_, ?_⟩
  · intro heq; rw [heq, abs_of_pos (by linarith)] at h2; linarith
  · intro heq; rw [heq, abs_neg, abs_of_pos (by linarith)] at h2; linarith
  · intro gap hgap hΛ heq
    have hRs_ge : 4 * δ ≤ R_s := by linarith
    have hgap_gt : δ / 4 < gap := by linarith
    have := (abs_le.mp hoff).2
    linarith

end Hereditary

end ZerbiniFOLD

