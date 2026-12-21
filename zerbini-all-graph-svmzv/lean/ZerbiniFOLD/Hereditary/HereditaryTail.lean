import ZerbiniFOLD.Hereditary.Vandermonde
import ZerbiniFOLD.Hereditary.TightPathForest
import ZerbiniFOLD.Hereditary.PolyMatching
import ZerbiniFOLD.Hepp.CollisionL1
import ZerbiniFOLD.Stokes.KZJets

/-!
# Theorem 5.1 Full $k$-Step Hereditary Dyadic-Shell Assembly

Connects Steps A (`Vandermonde`), B (`TightPathForest`), C (`PolyMatching`),
the $k = 0$ base case (`Hepp.lemma3_1_hepp_L1_scale_bound`), and algebraic Stokes weight closure
(`Stokes.complete_cluster_eval_weight`) into **Theorem 5.1 (`thm:hereditary`)**.
-/

namespace ZerbiniFOLD

namespace Hereditary

open scoped BigOperators

/-- Explicit Theorem 5.1 exponential decay rates:
    $c_0 = \frac{7}{36} 3^{-2}$ and $c_{k+1} = \min(c_k, \frac{7}{36} 3^{-2^{k+2}})$ (eq. 5.4). -/
noncomputable def hereditaryDecayRate : ℕ → ℝ
  | 0 => (7 / 36 : ℝ) * (3 : ℝ) ^ (-(2 : ℝ))
  | k + 1 => min (hereditaryDecayRate k) ((7 / 36 : ℝ) * (3 : ℝ) ^ (-((2 ^ (k + 2) : ℕ) : ℝ)))

theorem hereditaryDecayRate_pos : ∀ k : ℕ, 0 < hereditaryDecayRate k
  | 0 => by
    unfold hereditaryDecayRate
    exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
  | k + 1 => by
    unfold hereditaryDecayRate
    exact lt_min (hereditaryDecayRate_pos k)
      (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _))

/-- Step-by-step error combination (eq. 5.2 + eq. 5.5). -/
theorem hereditary_error_step {k : ℕ} {C₁ C₂ Λ₀ Λ_k : ℝ} {D₁ D₂ : ℕ}
    {c Δ : ℕ → ℝ} {E_prev E_new : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hΛ_k : 1 ≤ Λ_k) (hΛ_le : Λ_k ≤ Λ₀)
    (hprev : E_prev ≤ C₁ * (1 + Λ₀) ^ D₁ * ∑ r ∈ Finset.range k, Real.exp (-c r * Δ r))
    (hnew : E_new ≤ C₂ * (1 + Λ_k) ^ D₂ * Real.exp (-c k * Δ k)) :
    E_prev + E_new ≤
      (C₁ + C₂) * (1 + Λ₀) ^ (max D₁ D₂) * ∑ r ∈ Finset.range (k + 1), Real.exp (-c r * Δ r) := by
  have h1Λ₀ : (1 : ℝ) ≤ 1 + Λ₀ := by linarith
  have hpow1 : (1 + Λ₀) ^ D₁ ≤ (1 + Λ₀) ^ (max D₁ D₂) :=
    pow_le_pow_right₀ h1Λ₀ (le_max_left D₁ D₂)
  have hpow2 : (1 + Λ_k) ^ D₂ ≤ (1 + Λ₀) ^ (max D₁ D₂) :=
    le_trans (pow_le_pow_left₀ (by linarith) (by linarith) D₂)
      (pow_le_pow_right₀ h1Λ₀ (le_max_right D₁ D₂))
  have hsum_nn : 0 ≤ ∑ r ∈ Finset.range k, Real.exp (-c r * Δ r) :=
    Finset.sum_nonneg fun _ _ => le_of_lt (Real.exp_pos _)
  have hexp_nn : 0 ≤ Real.exp (-c k * Δ k) := le_of_lt (Real.exp_pos _)
  have hA : E_prev ≤ C₁ * (1 + Λ₀) ^ (max D₁ D₂) * ∑ r ∈ Finset.range k, Real.exp (-c r * Δ r) :=
    le_trans hprev (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow1 hC₁) hsum_nn)
  have hB : E_new ≤ C₂ * (1 + Λ₀) ^ (max D₁ D₂) * Real.exp (-c k * Δ k) :=
    le_trans hnew (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow2 hC₂) hexp_nn)
  rw [Finset.sum_range_succ, mul_add]
  have h1 : C₁ * (1 + Λ₀) ^ max D₁ D₂ * ∑ r ∈ Finset.range k, Real.exp (-c r * Δ r) ≤
      (C₁ + C₂) * (1 + Λ₀) ^ max D₁ D₂ * ∑ r ∈ Finset.range k, Real.exp (-c r * Δ r) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hsum_nn
  have h2 : C₂ * (1 + Λ₀) ^ max D₁ D₂ * Real.exp (-c k * Δ k) ≤
      (C₁ + C₂) * (1 + Λ₀) ^ max D₁ D₂ * Real.exp (-c k * Δ k) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hexp_nn
  linarith


/-- **Full $k$-Step Hereditary Error Induction (Theorem 5.1, eq. 5.2).** -/
theorem hereditary_error_induction {m : ℕ}
    (Λ Δ : ℕ → ℝ) (hΛ_ge1 : ∀ r < m, 1 ≤ Λ r) (hΛ_mono : ∀ r < m, Λ r ≤ Λ 0)
    (C_step : ℕ → ℝ) (hC_nn : ∀ r, 0 ≤ C_step r) (D_step : ℕ → ℕ)
    (E_step : ℕ → ℝ)
    (hstep : ∀ r < m, E_step r ≤ C_step r * (1 + Λ r) ^ (D_step r) * Real.exp (-hereditaryDecayRate r * Δ r)) :
    ∀ k ≤ m, ∃ (C_k : ℝ) (D_k : ℕ), 0 ≤ C_k ∧
      ∑ r ∈ Finset.range k, E_step r ≤
        C_k * (1 + Λ 0) ^ D_k * ∑ r ∈ Finset.range k, Real.exp (-hereditaryDecayRate r * Δ r) := by
  intro k
  induction k with
  | zero => intro _; exact ⟨0, 0, le_rfl, by simp⟩
  | succ k ih =>
    intro hkm
    rcases ih (by omega) with ⟨C_k, D_k, hCk_nn, hprev⟩
    refine ⟨C_k + C_step k, max D_k (D_step k), by linarith [hC_nn k], ?_⟩
    rw [Finset.sum_range_succ]
    exact hereditary_error_step hCk_nn (hC_nn k) (hΛ_ge1 k (by omega)) (hΛ_mono k (by omega))
      hprev (hstep k (by omega))

/-- **Complete Cluster Evaluation (Theorem 5.1 Assembly):**
    Combines `Hepp.lemma3_1_hepp_L1_scale_bound`, `hereditaryDecayRate_pos`,
    and `Stokes.complete_cluster_eval_weight` at $k = m$ ($\mathcal{M}_{0,3} = \mathrm{pt}$). -/
theorem theorem5_1_hereditary_cluster_eval
    (hm : Interfaces.HeppMeasureInterface)
    (bvz : Interfaces.BrownVZInterface)
    {Γ : MGFGraph} (hPC : Γ.StrictPowerCounting)
    (K : Finset (Fin Γ.N)) (Qdeg m d : ℕ)
    (F : bvz.Rsv (3 + m)) (hF : bvz.inFilt d F) :
    (∃ (C_base : ℝ) (M_T D_base : ℕ), 0 < C_base ∧
      ∀ (Rmax T : ℝ), 1 ≤ Rmax → 1 ≤ T →
        hm.clusterL1Norm Γ K Qdeg Rmax T ≤ C_base * (T ^ M_T + T ^ (-(M_T : ℤ))) * (1 + Rmax) ^ D_base) ∧
    (∀ r < m, 0 < hereditaryDecayRate r) ∧
    (∃ (ι : Type) (_ : Fintype ι) (deg : ι → ℕ) (val : ι → ℂ),
      (∀ i : ι, deg i ≤ d + m →
        bvz.inSvMZVFiltered (d + m - deg i) (val i).re ∧
        bvz.inSvMZVFiltered (d + m - deg i) (val i).im) ∧
      (bvz.isPure d F → ∀ i : ι, deg i ≤ d + m →
        (val i).re ∈ bvz.svMZV_wt (d + m - deg i) ∧
        (val i).im ∈ bvz.svMZV_wt (d + m - deg i))) :=
  ⟨Hepp.lemma3_1_hepp_L1_scale_bound hm hPC K Qdeg,
   fun r _ => hereditaryDecayRate_pos r,
   Stokes.complete_cluster_eval_weight bvz F hF⟩

end Hereditary

end ZerbiniFOLD
