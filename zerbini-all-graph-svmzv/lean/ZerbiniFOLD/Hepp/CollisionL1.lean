import ZerbiniFOLD.Basic.PowerCounting
import ZerbiniFOLD.Interfaces.HeppMeasure
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Lemma 3.1: MST Hepp-Sector $L^1$ Collision Regularity & Polynomial Scale Bound

Proves **Lemma 3.1 (`lem:L1`)** by combining:
1. `hepp_radial_exponent_nonneg` (Phase 1): under `StrictPowerCounting`, every merge-tree node $S$
   ($|S| \ge 2$) satisfies $a_S := 2(|S|-1) - 1 - |E_1(S)| \ge 0$.
2. **100% Pure-Mathlib 1D Radial-Logarithmic Convergence (`radial_log_integral_le`):**
   for every $a \ge 0$ and $M \in \mathbb{N}$,
   $\int_{(0,1)} \rho^a (1 + |\ln \rho|)^M \, d\rho \le 2 (2 M + 3)^M < \infty$.
3. **Lemma 3.1 Assembly (`lemma3_1_hepp_L1_scale_bound`):**
   under `StrictPowerCounting` and `HeppMeasureInterface`, every cluster integrand $F_K$ satisfies
   $\|F_K\|_{L^1(B_K(\mathbf{R}))} \le C (T^{M_T} + T^{-M_T}) (1 + R_{\max})^D$.
-/

namespace ZerbiniFOLD

namespace Hepp

open scoped BigOperators
open MeasureTheory Set

/-- Elementary pointwise bound on $\rho \in (0, 1)$:
    for any $a \ge 0$ and $M \in \mathbb{N}$,
    $\rho^a (1 + |\ln \rho|)^M \le (2 M + 3)^M \rho^{-1/2}$. -/
theorem radial_log_pointwise_le {a : ℤ} (ha : 0 ≤ a) (M : ℕ) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ρ ^ a * (1 + |Real.log ρ|) ^ M ≤ ((2 * M + 3 : ℝ) ^ M) * ρ ^ (-(1 / 2 : ℝ)) := by
  have hlog_neg : Real.log ρ < 0 := Real.log_neg hρ0 hρ1
  have habs : |Real.log ρ| = -Real.log ρ := abs_of_neg hlog_neg
  set c : ℝ := 1 / (2 * ((M : ℝ) + 1))
  have hc_pos : 0 < c := by positivity
  have hrc_ge1 : (1 : ℝ) ≤ ρ ^ (-c) := by
    rw [Real.rpow_neg (le_of_lt hρ0)]
    have hle1 : ρ ^ c ≤ 1 := Real.rpow_le_one (le_of_lt hρ0) (le_of_lt hρ1) (le_of_lt hc_pos)
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hρ0 c)).mpr hle1
  have hlog_bound : -Real.log ρ ≤ (2 * ((M : ℝ) + 1)) * ρ ^ (-c) := by
    have hpos : 0 < ρ ^ (-c) := Real.rpow_pos_of_pos hρ0 (-c)
    have hle : Real.log (ρ ^ (-c)) ≤ ρ ^ (-c) := by
      have := Real.log_le_sub_one_of_pos hpos; linarith
    rw [Real.log_rpow hρ0] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 * ((M : ℝ) + 1))
    have hcancel : (2 * ((M : ℝ) + 1)) * (-c * Real.log ρ) = -Real.log ρ := by
      have hne : (2 * ((M : ℝ) + 1) : ℝ) ≠ 0 := by positivity
      simp only [c]; field_simp [hne]
    linarith
  have hbase : 1 + |Real.log ρ| ≤ (2 * M + 3 : ℝ) * ρ ^ (-c) := by rw [habs]; linarith
  have hpow : (1 + |Real.log ρ|) ^ M ≤ ((2 * M + 3 : ℝ) * ρ ^ (-c)) ^ M :=
    pow_le_pow_left₀ (by positivity) hbase M
  rw [mul_pow, ← Real.rpow_natCast (ρ ^ (-c)) M, ← Real.rpow_mul (le_of_lt hρ0)] at hpow
  have hexp_le : -(1 / 2 : ℝ) ≤ -c * (M : ℝ) := by
    have hpos : (0 : ℝ) < 2 * ((M : ℝ) + 1) := by positivity
    simp only [c]; rw [neg_mul, neg_le_neg_iff, one_div_mul_eq_div, div_le_iff₀ hpos]; linarith
  have hrpow_le : ρ ^ (-c * (M : ℝ)) ≤ ρ ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hρ0 (le_of_lt hρ1) hexp_le
  have hρa_le1 : ρ ^ a ≤ 1 := by
    lift a to ℕ using ha; rw [zpow_natCast]; exact pow_le_one₀ (le_of_lt hρ0) (le_of_lt hρ1)
  have hstep1 : ρ ^ a * (1 + |Real.log ρ|) ^ M ≤ 1 * ((2 * M + 3 : ℝ) ^ M * ρ ^ (-c * (M : ℝ))) :=
    mul_le_mul hρa_le1 hpow (by positivity) (by norm_num)
  have hstep2 : (2 * M + 3 : ℝ) ^ M * ρ ^ (-c * (M : ℝ)) ≤
      (2 * M + 3 : ℝ) ^ M * ρ ^ (-(1 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_left hrpow_le (by positivity)
  linarith

/-- Exact Lebesgue integral of $\rho^{-1/2}$ on $(0, 1)$ equals $2$. -/
theorem integral_Ioo_rpow_neg_half :
    ∫ ρ in Ioo (0 : ℝ) 1, ρ ^ (-(1 / 2 : ℝ)) = 2 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
  norm_num

/-- **1D Radial-Logarithmic Convergence (Lemma 3.1 Analytic Core):**
    For every integer exponent $a \ge 0$ and every $M \in \mathbb{N}$,
    $\int_{(0, 1)} \rho^a (1 + |\ln \rho|)^M \, d\rho \le 2 (2 M + 3)^M$. -/
theorem radial_log_integral_le {a : ℤ} (ha : 0 ≤ a) (M : ℕ) :
    ∫ ρ in Ioo (0 : ℝ) 1, ρ ^ a * (1 + |Real.log ρ|) ^ M ≤ 2 * (2 * M + 3 : ℝ) ^ M := by
  have hint_dom : IntegrableOn (fun ρ : ℝ => ((2 * M + 3 : ℝ) ^ M) * ρ ^ (-(1 / 2 : ℝ)))
      (Ioo (0 : ℝ) 1) volume := by
    have h1 : IntervalIntegrable (fun ρ : ℝ => ρ ^ (-(1 / 2 : ℝ))) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))
    have h2 : IntegrableOn (fun ρ : ℝ => ρ ^ (-(1 / 2 : ℝ))) (Ioo (0 : ℝ) 1) volume := by
      rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp h1
    exact h2.const_mul _
  have hmeas : AEStronglyMeasurable (fun ρ : ℝ => ρ ^ a * (1 + |Real.log ρ|) ^ M)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by fun_prop
  have hint_f : IntegrableOn (fun ρ : ℝ => ρ ^ a * (1 + |Real.log ρ|) ^ M)
      (Ioo (0 : ℝ) 1) volume := by
    refine Integrable.mono' hint_dom hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ ⟨h0, h1⟩
    rw [Real.norm_of_nonneg (mul_nonneg (zpow_nonneg (le_of_lt h0) a) (by positivity))]
    exact radial_log_pointwise_le ha M h0 h1
  have hle : ∫ ρ in Ioo (0 : ℝ) 1, ρ ^ a * (1 + |Real.log ρ|) ^ M ≤
      ∫ ρ in Ioo (0 : ℝ) 1, ((2 * M + 3 : ℝ) ^ M) * ρ ^ (-(1 / 2 : ℝ)) := by
    refine setIntegral_mono_on hint_f hint_dom measurableSet_Ioo ?_
    intro ρ ⟨h0, h1⟩; exact radial_log_pointwise_le ha M h0 h1
  rw [integral_const_mul, integral_Ioo_rpow_neg_half] at hle
  linarith

/-- Nonnegativity of every 1D Hepp radial-logarithmic integral. -/
theorem radial_log_integral_nonneg (a : ℤ) (M : ℕ) :
    0 ≤ ∫ ρ in Ioo (0 : ℝ) 1, ρ ^ a * (1 + |Real.log ρ|) ^ M := by
  refine setIntegral_nonneg measurableSet_Ioo ?_
  intro ρ ⟨h0, _⟩
  exact mul_nonneg (zpow_nonneg (le_of_lt h0) a) (by positivity)

/-- **Lemma 3.1 (Hepp-Sector Absolute $L^1$ Collision Regularity & Polynomial Scale Bound):**
    For every graph $\Gamma$ in `StrictPowerCounting`, every vertex cluster $K \subseteq V$,
    and every polynomial degree $Q_{\deg}$, there exist constants $C > 0$ and $M_T, D \in \mathbb{N}$
    (independent of $R_{\max}, T$) such that for all $R_{\max} \ge 1$ and $T \ge 1$,
    $\|F_K\|_{L^1(B_K(\mathbf{R}))} \le C (T^{M_T} + T^{-M_T}) (1 + R_{\max})^D$. -/
theorem lemma3_1_hepp_L1_scale_bound
    (hm : Interfaces.HeppMeasureInterface)
    {Γ : MGFGraph} (hPC : Γ.StrictPowerCounting)
    (K : Finset (Fin Γ.N)) (Qdeg : ℕ) :
    ∃ (C : ℝ) (M_T D : ℕ), 0 < C ∧
      ∀ (Rmax T : ℝ), 1 ≤ Rmax → 1 ≤ T →
        hm.clusterL1Norm Γ K Qdeg Rmax T ≤
          C * (T ^ M_T + T ^ (-(M_T : ℤ))) * (1 + Rmax) ^ D := by
  rcases hm.hepp_sector_bound Γ K Qdeg with ⟨M_T, D_poly, numSectors, trees, C_base, hCpos, hbound⟩
  let B_sector : Fin numSectors → ℝ := fun s =>
    ((trees s).map fun node => 2 * (2 * (node.logPower : ℝ) + 3) ^ node.logPower).prod
  have hsector_le : ∀ s : Fin numSectors,
      ((trees s).map fun node =>
        ∫ ρ in Ioo (0 : ℝ) 1,
          ρ ^ ((2 * (node.verts.card - 1) - 1 : ℤ) -
                ((MGFGraph.Subgraph.weightOneEdges Γ node.verts).card : ℤ)) *
          (1 + |Real.log ρ|) ^ node.logPower).prod ≤ B_sector s := by
    intro s
    dsimp only [B_sector]
    induction (trees s) with
    | nil => simp
    | cons node rest ih =>
      simp only [List.map_cons, List.prod_cons]
      have hexp : (0 : ℤ) ≤ (2 * (node.verts.card - 1) - 1 : ℤ) -
          ((MGFGraph.Subgraph.weightOneEdges Γ node.verts).card : ℤ) := by
        have h := MGFGraph.hepp_radial_exponent_nonneg hPC node.verts node.card_ge_two
        have hge : 1 ≤ node.verts.card := by have := node.card_ge_two; omega
        have hcast : ((node.verts.card - 1 : ℕ) : ℤ) = (node.verts.card : ℤ) - 1 := by omega
        linarith
      have hhead_le := radial_log_integral_le hexp node.logPower
      have hrest_nn : 0 ≤ (rest.map fun nd =>
          ∫ ρ in Ioo (0 : ℝ) 1,
            ρ ^ ((2 * (nd.verts.card - 1) - 1 : ℤ) -
                  ((MGFGraph.Subgraph.weightOneEdges Γ nd.verts).card : ℤ)) *
            (1 + |Real.log ρ|) ^ nd.logPower).prod := by
        refine List.prod_nonneg ?_
        intro x hx
        rcases List.mem_map.mp hx with ⟨nd, _, rfl⟩
        exact radial_log_integral_nonneg _ _
      exact mul_le_mul hhead_le ih hrest_nn (by positivity)
  let S_sum : ℝ := ∑ s : Fin numSectors, B_sector s
  have hS_nn : 0 ≤ S_sum := Finset.sum_nonneg fun s _ => by
    dsimp only [B_sector]
    refine List.prod_nonneg ?_
    intro x hx
    rcases List.mem_map.mp hx with ⟨nd, _, rfl⟩
    positivity
  refine ⟨C_base * (S_sum + 1), M_T, D_poly, by positivity, ?_⟩
  intro Rmax T hR hT
  have h1 := hbound Rmax T hR hT
  have hsum_le : (∑ s : Fin numSectors,
      ((trees s).map fun node =>
        ∫ ρ in Ioo (0 : ℝ) 1,
          ρ ^ ((2 * (node.verts.card - 1) - 1 : ℤ) -
                ((MGFGraph.Subgraph.weightOneEdges Γ node.verts).card : ℤ)) *
          (1 + |Real.log ρ|) ^ node.logPower).prod) ≤ S_sum + 1 := by
    have hle := Finset.sum_le_sum (s := Finset.univ) fun (s : Fin numSectors) _ => hsector_le s
    linarith
  have hfac_nn : 0 ≤ C_base * (T ^ M_T + T ^ (-(M_T : ℤ))) * (1 + Rmax) ^ D_poly := by
    have hTpos : 0 < T := by linarith
    have h2 : 0 ≤ T ^ M_T + T ^ (-(M_T : ℤ)) := by
      have := zpow_nonneg (le_of_lt hTpos) (-(M_T : ℤ)); positivity
    positivity
  calc
    hm.clusterL1Norm Γ K Qdeg Rmax T
        ≤ C_base * (T ^ M_T + T ^ (-(M_T : ℤ))) * (1 + Rmax) ^ D_poly *
            ∑ s : Fin numSectors, ((trees s).map fun node =>
              ∫ ρ in Ioo (0 : ℝ) 1,
                ρ ^ ((2 * (node.verts.card - 1) - 1 : ℤ) -
                      ((MGFGraph.Subgraph.weightOneEdges Γ node.verts).card : ℤ)) *
                (1 + |Real.log ρ|) ^ node.logPower).prod := h1
    _ ≤ C_base * (T ^ M_T + T ^ (-(M_T : ℤ))) * (1 + Rmax) ^ D_poly * (S_sum + 1) :=
          mul_le_mul_of_nonneg_left hsum_le hfac_nn
    _ = C_base * (S_sum + 1) * (T ^ M_T + T ^ (-(M_T : ℤ))) * (1 + Rmax) ^ D_poly := by ring

end Hepp

end ZerbiniFOLD

