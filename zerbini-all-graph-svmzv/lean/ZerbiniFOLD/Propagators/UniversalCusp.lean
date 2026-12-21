import ZerbiniFOLD.Propagators.BernoulliSmooth
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Theorem 2.3 (Algebraic Core) & Example 2.4: Universal Single-Valued Cusp Propagators

Proves 100% from Mathlib (0 `sorry`, 0 external interfaces):
1. Kink-pole merge: $\frac{1}{2} + \frac{w}{1 - w} = -\frac{1}{2} + \frac{1}{1 - w} = \frac{1 + w}{2(1 - w)}$.
2. Exact inversion parity of $\frac{1+w}{2(1-w)}$, $G_{a,0}^{\mathrm{cusp}}$, $G_{0,b}^{\mathrm{cusp}}$,
   $2 P_1^{\mathrm{Re}}(w) + \ln|w|$, and $G_{1,1}^{\mathrm{cusp}}$.
3. Exact low-weight identities (Example 2.4) for $G_{1,0}^{\mathrm{cusp}}$ and $G_{2,0}^{\mathrm{cusp}}$.
-/

namespace ZerbiniFOLD

namespace Propagators

open Polynomial

/-- **Theorem 2.3(2) Kink Merge ($u > 0$):** $\frac{1}{2} + \frac{w}{1 - w} = \frac{1 + w}{2(1 - w)}$. -/
theorem kink_merge_pos {w : ℂ} (hw : w ≠ 1) :
    (1 / 2 : ℂ) + w / (1 - w) = (1 + w) / (2 * (1 - w)) := by
  have h1 : (1 - w : ℂ) ≠ 0 := sub_ne_zero.mpr hw.symm
  field_simp [h1]; ring

/-- **Theorem 2.3(2) Kink Merge ($u < 0$):** $-\frac{1}{2} + \frac{1}{1 - w} = \frac{1 + w}{2(1 - w)}$. -/
theorem kink_merge_neg {w : ℂ} (hw : w ≠ 1) :
    -(1 / 2 : ℂ) + 1 / (1 - w) = (1 + w) / (2 * (1 - w)) := by
  have h1 : (1 - w : ℂ) ≠ 0 := sub_ne_zero.mpr hw.symm
  field_simp [h1]; ring

/-- **Inversion Parity of Rational Pole Kernel:** $\frac{1 + w^{-1}}{2(1 - w^{-1})} = -\frac{1 + w}{2(1 - w)}$. -/
theorem rational_kernel_inv {w : ℂ} (hw0 : w ≠ 0) (hw1 : w ≠ 1) :
    (1 + w⁻¹) / (2 * (1 - w⁻¹)) = -((1 + w) / (2 * (1 - w))) := by
  have h1 : (1 - w : ℂ) ≠ 0 := sub_ne_zero.mpr hw1.symm
  have h2 : (1 - w⁻¹ : ℂ) ≠ 0 := fun h => hw1 (inv_eq_one.mp (sub_eq_zero.mp h).symm)
  field_simp [hw0, h1, h2]; ring

/-- Universal holomorphic cusp propagator $G_{a,0}^{\mathrm{cusp}}(w; T)$ ($a \ge 1$, eq. 2.11). -/
noncomputable def G_holo_cusp (a : ℕ) (w : ℂ) (T : ℝ) : ℂ :=
  let u : ℂ := (-(Real.log ‖w‖) / (2 * T) : ℝ)
  (-(((-2 * Real.pi * Complex.I) ^ a) / (Nat.factorial a : ℂ)) * aeval u (bernoulliSmooth a)) +
  (((-2 * Real.pi * Complex.I) ^ a) / (Nat.factorial (a - 1) : ℂ)) * u ^ (a - 1) *
    ((1 + w) / (2 * (1 - w)))

/-- Universal antiholomorphic cusp propagator $G_{0,b}^{\mathrm{cusp}}(w; T) = (-1)^b \overline{G_{b,0}^{\mathrm{cusp}}(w; T)}$ (eq. 2.12). -/
noncomputable def G_anti_cusp (b : ℕ) (w : ℂ) (T : ℝ) : ℂ :=
  ((-1 : ℂ) ^ b) * starRingEnd ℂ (G_holo_cusp b w T)

/-- **Theorem 2.3 Inversion Parity ($G_{a,0}^{\mathrm{cusp}}$):** $G_{a,0}^{\mathrm{cusp}}(w^{-1}; T) = (-1)^a G_{a,0}^{\mathrm{cusp}}(w; T)$. -/
theorem G_holo_cusp_inv {a : ℕ} (ha : 1 ≤ a) {w : ℂ} (hw0 : w ≠ 0) (hw1 : w ≠ 1) (T : ℝ) :
    G_holo_cusp a w⁻¹ T = (-1 : ℂ) ^ a * G_holo_cusp a w T := by
  unfold G_holo_cusp
  dsimp only
  have hlog : Real.log ‖w⁻¹‖ = -Real.log ‖w‖ := by rw [norm_inv, Real.log_inv]
  have hu : ((-(Real.log ‖w⁻¹‖) / (2 * T) : ℝ) : ℂ) =
      -((-(Real.log ‖w‖) / (2 * T) : ℝ) : ℂ) := by
    rw [hlog, neg_neg, neg_div]; push_cast; ring
  rw [hu, bernoulliSmooth_aeval_neg ha, rational_kernel_inv hw0 hw1, neg_pow]
  cases a with
  | zero => omega
  | succ k => simp only [Nat.add_sub_cancel, pow_succ]; ring

/-- **Theorem 2.3 Inversion Parity ($G_{0,b}^{\mathrm{cusp}}$):** $G_{0,b}^{\mathrm{cusp}}(w^{-1}; T) = (-1)^b G_{0,b}^{\mathrm{cusp}}(w; T)$. -/
theorem G_anti_cusp_inv {b : ℕ} (hb : 1 ≤ b) {w : ℂ} (hw0 : w ≠ 0) (hw1 : w ≠ 1) (T : ℝ) :
    G_anti_cusp b w⁻¹ T = (-1 : ℂ) ^ b * G_anti_cusp b w T := by
  unfold G_anti_cusp
  rw [G_holo_cusp_inv hb hw0 hw1 T, map_mul, map_pow, map_neg, map_one]

/-- **Eq. (2.7):** $2 P_1^{\mathrm{Re}}(w) + \ln|w| = \ln|w| - 2\ln|1 - w|$ is $w \mapsto w^{-1}$-invariant. -/
theorem zagier_P1_inv {w : ℂ} (hw0 : w ≠ 0) (hw1 : w ≠ 1) :
    Real.log ‖w⁻¹‖ - 2 * Real.log ‖1 - w⁻¹‖ = Real.log ‖w‖ - 2 * Real.log ‖1 - w‖ := by
  have h1 : (1 - w⁻¹ : ℂ) = -(1 - w) / w := by field_simp [hw0]; ring
  have hnorm_w : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
  have hnorm_1w : ‖1 - w‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hw1.symm)
  rw [h1, norm_div, norm_neg, norm_inv, Real.log_inv, Real.log_div hnorm_1w hnorm_w]; ring

/-- **Example 2.4:** $G_{1,1}^{\mathrm{cusp}}(w; T)$ and exact inversion parity. -/
noncomputable def G_11_cusp (w : ℂ) (T : ℝ) : ℂ :=
  (Real.pi : ℂ) ^ 2 *
    ((1 / 3 : ℂ) + ((Real.log ‖w‖ : ℂ) ^ 2) / (2 * (T : ℂ) ^ 2) +
      (1 / (T : ℂ)) * ((Real.log ‖w‖ - 2 * Real.log ‖1 - w‖ : ℝ) : ℂ))

theorem G_11_cusp_inv {w : ℂ} (hw0 : w ≠ 0) (hw1 : w ≠ 1) (T : ℝ) :
    G_11_cusp w⁻¹ T = G_11_cusp w T := by
  unfold G_11_cusp
  rw [zagier_P1_inv hw0 hw1, norm_inv, Real.log_inv]; push_cast; ring

/-- **Example 2.4:** Closed forms for $G_{1,0}^{\mathrm{cusp}}$ and $G_{2,0}^{\mathrm{cusp}}$. -/
theorem G_10_cusp_eq (w : ℂ) (T : ℝ) :
    G_holo_cusp 1 w T =
      -(Real.pi * Complex.I / (T : ℂ)) * (Real.log ‖w‖ : ℂ) -
      Real.pi * Complex.I * ((1 + w) / (1 - w)) := by
  unfold G_holo_cusp; dsimp only; rw [bernoulliSmooth_one]
  have h2 : (1 + w) / (2 * (1 - w)) = (1 / 2 : ℂ) * ((1 + w) / (1 - w)) := by
    rw [mul_comm (2 : ℂ), ← div_div, mul_comm (1 / 2 : ℂ), mul_one_div]
  rw [h2]
  simp only [Nat.factorial_one, Nat.sub_self, Nat.factorial_zero, Nat.cast_one,
    pow_one, pow_zero, div_one, aeval_X, mul_one]
  push_cast; ring

theorem G_20_cusp_eq (w : ℂ) (T : ℝ) :
    G_holo_cusp 2 w T =
      (Real.pi : ℂ) ^ 2 *
        (((Real.log ‖w‖ : ℂ) ^ 2) / (2 * (T : ℂ) ^ 2) + (1 / 3 : ℂ) +
          ((Real.log ‖w‖ : ℂ) / (T : ℂ)) * ((1 + w) / (1 - w))) := by
  unfold G_holo_cusp; dsimp only; rw [bernoulliSmooth_two]
  have h2 : (1 + w) / (2 * (1 - w)) = (1 / 2 : ℂ) * ((1 + w) / (1 - w)) := by
    rw [mul_comm (2 : ℂ), ← div_div, mul_comm (1 / 2 : ℂ), mul_one_div]
  rw [h2]
  simp only [Nat.factorial_two, Nat.reduceSub, Nat.factorial_one, Nat.cast_ofNat, Nat.cast_one,
    div_one, pow_one, map_add, map_pow, aeval_X, aeval_C, eq_ratCast]
  have hmul : (-2 * (Real.pi : ℂ) * Complex.I) ^ 2 = -4 * (Real.pi : ℂ) ^ 2 := by
    rw [mul_pow, Complex.I_sq]; ring
  rw [hmul]
  push_cast; ring

end Propagators

end ZerbiniFOLD
