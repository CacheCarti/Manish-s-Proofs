import ZerbiniFOLD.Partition.MeasurePartition
import ZerbiniFOLD.Interfaces.FourierPoisson
import ZerbiniFOLD.Hepp.CollisionL1
import ZerbiniFOLD.Main.SeamLift
import ZerbiniFOLD.Main.LambdaCancel

/-!
# Stratum Seam-Safe Lift, Pointwise Propagator Replacement, & Telescoping Error Bound

Connects **Lemma 6.1** (`Partition.BellBijection`, `Partition.MeasurePartition`),
**Theorem 2.3** (`FourierPoissonInterface`), **SeamLift** (`Main.SeamLift`), and
**Lemma 3.1** (`Hepp.CollisionL1`) on every Bell stratum $R_P(\boldsymbol{\Lambda})$:
1. `G_periodic_u_int`, `G_zero_periodic_u_int`: integer $u$-periodicity.
2. `norm_prod_sub_prod_le`: exact telescoping product difference bound over `Fin E`.
3. `stratum_R_high_ge`: uniform minimum inter-cluster exponent $\delta_N := \frac{1}{N\cdot 2^N}$.
4. `stratum_intra_edge_approx`, `stratum_inter_edge_approx`: exact seam-safe intra-cluster
   ($O(e^{-T})$) and inter-cluster ($O(T^{W_e} e^{-\frac{1}{4} T^{\delta_N}})$) replacement bounds
   uniformly in $x \in \mathbb{R}$ and $c \in (\frac{1}{2}, 2)^M$!
-/

namespace ZerbiniFOLD

namespace Main

open scoped BigOperators
open Partition MeasureTheory

/-- Integer $u$-periodicity of $G_{a,b}$ derived from unit periodicity `fp.G_periodic_u`. -/
theorem G_periodic_u_int (fp : Interfaces.FourierPoissonInterface)
    (a b : ℕ) (u v x y : ℝ) (k : ℤ) :
    fp.G a b (u + (k : ℝ)) v x y = fp.G a b u v x y := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast at ih ⊢
    rw [← add_assoc, fp.G_periodic_u, ih]
  | pred n ih =>
    have h1 : u + ((-(n : ℤ) - 1 : ℤ) : ℝ) + 1 = u + ((-(n : ℤ) : ℤ) : ℝ) := by push_cast; ring
    rw [← fp.G_periodic_u a b (u + ((-(n : ℤ) - 1 : ℤ) : ℝ)) v x y, h1]
    exact ih

/-- Integer $u$-periodicity of $G_{a,b}^{(0)}$ derived from `fp.G_zero_periodic_u`. -/
theorem G_zero_periodic_u_int (fp : Interfaces.FourierPoissonInterface)
    (a b : ℕ) (u : ℝ) (k : ℤ) :
    fp.G_zero a b (u + (k : ℝ)) = fp.G_zero a b u := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast at ih ⊢
    rw [← add_assoc, fp.G_zero_periodic_u, ih]
  | pred n ih =>
    have h1 : u + ((-(n : ℤ) - 1 : ℤ) : ℝ) + 1 = u + ((-(n : ℤ) : ℤ) : ℝ) := by push_cast; ring
    rw [← fp.G_zero_periodic_u a b (u + ((-(n : ℤ) - 1 : ℤ) : ℝ)), h1]
    exact ih

/-- **Telescoping Product Difference Inequality (100% Pure Mathlib).** -/
theorem norm_prod_sub_prod_le :
    ∀ (E : ℕ) (f g : Fin E → ℂ),
      ‖(∏ e : Fin E, f e) - (∏ e : Fin E, g e)‖ ≤
        ∑ e : Fin E, ‖f e - g e‖ *
          (∏ e' ∈ Finset.univ.filter (fun x : Fin E => x.val < e.val), ‖f e'‖) *
          (∏ e' ∈ Finset.univ.filter (fun x : Fin E => e.val < x.val), ‖g e'‖)
  | 0, _, _ => by simp
  | E + 1, f, g => by
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    have hsplit :
        (∏ i : Fin E, f i.castSucc) * f (Fin.last E) -
        (∏ i : Fin E, g i.castSucc) * g (Fin.last E) =
        ((∏ i : Fin E, f i.castSucc) - (∏ i : Fin E, g i.castSucc)) * g (Fin.last E) +
        (∏ i : Fin E, f i.castSucc) * (f (Fin.last E) - g (Fin.last E)) := by ring
    rw [hsplit]
    have htri := norm_add_le
      (((∏ i : Fin E, f i.castSucc) - (∏ i : Fin E, g i.castSucc)) * g (Fin.last E))
      ((∏ i : Fin E, f i.castSucc) * (f (Fin.last E) - g (Fin.last E)))
    rw [norm_mul, norm_mul, norm_prod] at htri
    have hih := norm_prod_sub_prod_le E (fun i => f i.castSucc) (fun i => g i.castSucc)
    have hterm1 :
        ‖(∏ i : Fin E, f i.castSucc) - (∏ i : Fin E, g i.castSucc)‖ * ‖g (Fin.last E)‖ ≤
        ∑ i : Fin E, ‖f i.castSucc - g i.castSucc‖ *
          (∏ e' ∈ Finset.univ.filter (fun x : Fin (E + 1) => x.val < i.castSucc.val), ‖f e'‖) *
          (∏ e' ∈ Finset.univ.filter (fun x : Fin (E + 1) => i.castSucc.val < x.val), ‖g e'‖) := by
      have hmul := mul_le_mul_of_nonneg_right hih (norm_nonneg (g (Fin.last E)))
      rw [Finset.sum_mul] at hmul
      refine le_trans hmul (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
      have hlt_eq :
          (∏ e' ∈ Finset.univ.filter (fun x : Fin E => x.val < i.val), ‖f e'.castSucc‖) =
          ∏ e' ∈ Finset.univ.filter (fun x : Fin (E + 1) => x.val < i.castSucc.val), ‖f e'‖ := by
        refine Finset.prod_nbij Fin.castSucc ?_ ?_ ?_ ?_
        · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx
        · intro a _ b _ h; exact Fin.castSucc_injective E h
        · intro y hy
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy
          exact ⟨⟨y.val, lt_trans hy i.isLt⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩), Fin.ext rfl⟩
        · intro _ _; rfl
      have hgt_eq :
          (∏ e' ∈ Finset.univ.filter (fun x : Fin E => i.val < x.val), ‖g e'.castSucc‖) * ‖g (Fin.last E)‖ =
          ∏ e' ∈ Finset.univ.filter (fun x : Fin (E + 1) => i.castSucc.val < x.val), ‖g e'‖ := by
        have hlast_mem : Fin.last E ∈ Finset.univ.filter (fun x : Fin (E + 1) => i.castSucc.val < x.val) := by
          simp [Fin.last, i.isLt]
        rw [← Finset.prod_erase_mul _ _ hlast_mem]; congr 1
        refine Finset.prod_nbij Fin.castSucc ?_ ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          exact Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last x, by simp [hx]⟩
        · intro a _ b _ h; exact Fin.castSucc_injective E h
        · intro y hy
          simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hy
          have h1 := y.isLt; have h2 : y.val ≠ E := fun h => hy.1 (Fin.ext h)
          exact ⟨⟨y.val, by omega⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.2⟩), Fin.ext rfl⟩
        · intro _ _; rfl
      rw [← hlt_eq, ← hgt_eq]; ring
    have hterm2 :
        (∏ i : Fin E, ‖f i.castSucc‖) * ‖f (Fin.last E) - g (Fin.last E)‖ =
        ‖f (Fin.last E) - g (Fin.last E)‖ *
          (∏ e' ∈ Finset.univ.filter (fun x : Fin (E + 1) => x.val < (Fin.last E).val), ‖f e'‖) *
          (∏ e' ∈ Finset.univ.filter (fun x : Fin (E + 1) => (Fin.last E).val < x.val), ‖g e'‖) := by
      have hempty : Finset.univ.filter (fun x : Fin (E + 1) => (Fin.last E).val < x.val) = ∅ := by
        ext x; simp [Fin.last]; omega
      have hlt_all :
          (∏ i : Fin E, ‖f i.castSucc‖) =
          ∏ e' ∈ Finset.univ.filter (fun x : Fin (E + 1) => x.val < (Fin.last E).val), ‖f e'‖ := by
        refine Finset.prod_nbij Fin.castSucc ?_ ?_ ?_ ?_
        · intro x _; simp [Fin.last, x.isLt]
        · intro a _ b _ h; exact Fin.castSucc_injective E h
        · intro y hy
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last] at hy
          exact ⟨⟨y.val, hy⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro _ _; rfl
      rw [hempty, Finset.prod_empty, mul_one, ← hlt_all, mul_comm]
    linarith

/-- Uniform minimum inter-cluster exponent $\delta_N := \frac{1}{N \cdot 2^N} > 0$. -/
noncomputable def deltaN (N : ℕ) : ℝ :=
  (1 : ℝ) / ((N * 2 ^ N : ℕ) : ℝ)

theorem deltaN_pos {N : ℕ} (hN : 2 ≤ N) : 0 < deltaN N := by
  unfold deltaN
  have h1 : 0 < N * 2 ^ N := Nat.mul_pos (by omega) (pow_pos (by norm_num) N)
  positivity

theorem stratum_window_bounds {N : ℕ} {hN : 2 ≤ N} {T : ℝ} {Λ : ℚ → ℝ}
    (hS : ScaleSeparated N T Λ) (t : Fin N → ℝ) :
    let st := classifyConfig N hN T Λ t
    (1 : ℚ) / ((N * 2 ^ N : ℕ) : ℚ) ≤ st.R_high ∧
    2 * Λ st.r_low < T / 2 := by
  intro st
  have hvc := classifyConfig_valid (hN := hN) hS t
  have hv := hvc.1; have hall := hvc.2
  have hdepth : st.depth ≤ N := by
    have h := hv.depth_bound
    change st.depth + (N - st.assigned.card) ≤ N at h
    rw [hall, Finset.card_univ, Fintype.card_fin] at h; omega
  have hgap : (1 : ℚ) / ((N * 2 ^ N : ℕ) : ℚ) ≤ st.R_high - st.r_low := by
    rw [hv.window_width]
    have hpow : 2 ^ st.depth ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hdepth
    have hden_le : ((N * 2 ^ st.depth : ℕ) : ℚ) ≤ ((N * 2 ^ N : ℕ) : ℚ) := by
      exact_mod_cast Nat.mul_le_mul_left N hpow
    have hden_pos : (0 : ℚ) < ((N * 2 ^ st.depth : ℕ) : ℚ) := by
      exact_mod_cast Nat.mul_pos (by omega) (pow_pos (by norm_num) st.depth)
    exact one_div_le_one_div_of_le hden_pos hden_le
  constructor
  · linarith [hv.window_lo]
  · have h1 : (1 : ℚ) / ((N * 2 ^ N : ℕ) : ℚ) ≤ 1 - st.r_low := by linarith [hv.window_hi]
    have h4 := hS.gap st.r_low 1 hv.window_lo (lt_of_lt_of_le hv.window_lt hv.window_hi) le_rfl h1
    linarith [hS.top_le]

/-- **Intra-Cluster Seam-Safe Pointwise Replacement Bound.** -/
theorem stratum_intra_edge_approx
    (fp : Interfaces.FourierPoissonInterface)
    {N : ℕ} {hN : 2 ≤ N} {T : ℝ} {Λ : ℚ → ℝ} (hS : ScaleSeparated N T Λ)
    {a_e b_e : ℕ} (hW : 1 ≤ a_e + b_e) :
    ∃ C > 0, ∀ (t v : Fin N → ℝ) (x : ℝ), (∀ k, |t k| ≤ T) →
      let st := classifyConfig N hN T Λ t
      ∀ (i j : Fin N), st.clusterOf i = st.clusterOf j →
        let a := st.clusterOf i
        let s_i := shortDisp T (t i) (t a)
        let s_j := shortDisp T (t j) (t a)
        let u_hat_i := (t a + s_i) / (2 * T)
        let u_hat_j := (t a + s_j) / (2 * T)
        let u_hat_a := t a / (2 * T)
        let w_i := relWCoord s_i ((v i + x * u_hat_i) - (v a + x * u_hat_a))
        let w_j := relWCoord s_j ((v j + x * u_hat_j) - (v a + x * u_hat_a))
        w_i / w_j ≠ 1 →
        ‖fp.G a_e b_e ((t i - t j) / (2 * T)) (v i - v j) x (T / Real.pi) -
          fp.G_cusp a_e b_e (w_i / w_j) T‖ ≤ C * Real.exp (-T) := by
  rcases fp.cusp_approx a_e b_e hW with ⟨C, hCpos, happrox⟩
  refine ⟨C, hCpos, fun t v x htB => ?_⟩
  intro st i j hsame a s_i s_j u_hat_i u_hat_j u_hat_a w_i w_j hne1
  have hT1 : 1 < T := hS.hT
  have hT0 : T ≠ 0 := ne_of_gt (by linarith)
  have hwin := stratum_window_bounds (hN := hN) hS t
  have hmem_disp : ∀ k : Fin N, st.clusterOf k = a →
      |shortDisp T (t k) (t a)| < Λ st.r_low ∧
      ∃ m : ℤ, t k - (t a + shortDisp T (t k) (t a)) = (m : ℝ) * (2 * T) := by
    intro k hk
    by_cases hka : k ∈ st.anchors
    · have hvc := (classifyConfig_valid (hN := hN) hS t).1
      have hkeq : k = a := by rw [← hk, hvc.anchor_self k hka]
      rw [hkeq]
      have hsd0 : shortDisp T (t a) (t a) = 0 := by
        unfold shortDisp; simp [sub_self, le_of_lt (by linarith : (0 : ℝ) < T)]
      exact ⟨by rw [hsd0, abs_zero]; exact hS.pos st.r_low, 0, by rw [hsd0]; ring⟩
    · have hvc := (classifyConfig_valid (hN := hN) hS t).1
      have hlt_rlow := hvc.inner_le_rlow_scale k ((classifyConfig_valid (hN := hN) hS t).2 ▸ Finset.mem_univ k) hka
      rw [hk] at hlt_rlow
      have hsd := shortDisp_spec (htB k) (htB a) (by linarith [hwin.2, hS.pos st.r_low])
      exact ⟨by rw [hsd.1]; exact hlt_rlow, hsd.2.2⟩
  obtain ⟨hsi_lt, m_i, hm_i⟩ := hmem_disp i rfl
  obtain ⟨hsj_lt, m_j, hm_j⟩ := hmem_disp j hsame.symm
  have hui : u_hat_i - t i / (2 * T) = ((-m_i : ℤ) : ℝ) := clusterLift_u_diff_int hT0 hm_i
  have huj : u_hat_j - t j / (2 * T) = ((-m_j : ℤ) : ℝ) := clusterLift_u_diff_int hT0 hm_j
  have hshift : (t i - t j) / (2 * T) = (u_hat_i - u_hat_j) + ((m_i - m_j : ℤ) : ℝ) := by
    have h1 : (t i - t j) / (2 * T) = t i / (2 * T) - t j / (2 * T) := sub_div _ _ _
    rw [h1]; push_cast at hui huj ⊢; linarith
  rw [hshift, G_periodic_u_int]
  have hdiff_lt : |s_i - s_j| < 2 * Λ st.r_low := by
    calc |s_i - s_j| ≤ |s_i| + |s_j| := abs_sub s_i s_j
      _ < Λ st.r_low + Λ st.r_low := add_lt_add hsi_lt hsj_lt
      _ = 2 * Λ st.r_low := by ring
  have hΛ_pos : 0 < 2 * Λ st.r_low := by linarith [hS.pos st.r_low]
  have hΛ_lt_T : 2 * Λ st.r_low < T := by linarith [hwin.2]
  have hu_eq : u_hat_i - u_hat_j = (s_i - s_j) / (2 * T) := by
    simp only [u_hat_i, u_hat_j]; rw [← sub_div]; ring_nf
  have hwx_eq : Complex.exp (-((s_i - s_j : ℝ) : ℂ) +
      (2 * Real.pi * ((v i - v j) + x * ((s_i - s_j) / (2 * T))) : ℝ) * Complex.I) = w_i / w_j := by
    have hseam := seam_safe_ratio_eq (T := T) (x := x) (t_a := t a) (v_a := v a)
      (s_i := s_i) (s_j := s_j) (v_i := v i) (v_j := v j) hT0
    unfold wCoord at hseam
    dsimp only at hseam
    have ht_diff : 2 * T * (u_hat_i - u_hat_j) = s_i - s_j := by
      rw [hu_eq]; have h2T : 2 * T ≠ 0 := mul_ne_zero two_ne_zero hT0; field_simp [h2T]
    have ht_diff_c : (2 : ℂ) * (T : ℂ) * ((u_hat_i - u_hat_j : ℝ) : ℂ) = ((s_i - s_j : ℝ) : ℂ) := by
      exact_mod_cast ht_diff
    change Complex.exp (-(2 * (T : ℂ) * ((u_hat_i - u_hat_j : ℝ) : ℂ)) +
      (2 * Real.pi * ((v i - v j) + x * (u_hat_i - u_hat_j)) : ℝ) * Complex.I) = w_i / w_j at hseam
    rw [ht_diff_c, hu_eq] at hseam
    exact hseam
  have hap := happrox T (2 * Λ st.r_low) (s_i - s_j) (v i - v j) x
    (le_of_lt hT1) hΛ_pos hΛ_lt_T hdiff_lt (by simpa only [hwx_eq] using hne1)
  rw [hu_eq]
  have hexp_le : Real.exp (-(2 * T - 2 * Λ st.r_low)) ≤ Real.exp (-T) :=
    Real.exp_le_exp.mpr (by linarith [hwin.2])
  have hap' : ‖fp.G a_e b_e ((s_i - s_j) / (2 * T)) (v i - v j) x (T / Real.pi) -
      fp.G_cusp a_e b_e (w_i / w_j) T‖ ≤ C * Real.exp (-(2 * T - 2 * Λ st.r_low)) := by
    simpa only [hwx_eq] using hap
  exact le_trans hap' (mul_le_mul_of_nonneg_left hexp_le (le_of_lt hCpos))

/-- **Inter-Cluster Pointwise Replacement Bound:**
    Invokes Lemma 6.1 + `shortDisp_spec` + `G_periodic_u_int` + `G_zero_periodic_u_int` +
    `fp.inter_cluster_decay` to bound every inter-cluster edge uniformly in $x \in \mathbb{R}$
    and $c \in (\frac{1}{2}, 2)^M$ by $C T^{a_e + b_e} e^{-\frac{1}{4} T^{\delta_N}}$. -/
theorem stratum_inter_edge_approx
    (fp : Interfaces.FourierPoissonInterface)
    {N : ℕ} (hN : 2 ≤ N)
    {a_e b_e : ℕ} (hW : 1 ≤ a_e + b_e) :
    ∃ C > 0, ∀ (c : ℚ → ℝ), (∀ q, (1 / 2 : ℝ) < c q) → (∀ q, c q < 2) →
      ∀ (T : ℝ), (16 : ℝ) ^ (N * 2 ^ N) < T →
        let Λ : ℚ → ℝ := fun q => if q = 1 then T else c q * T ^ (q : ℝ)
        ∀ (t v : Fin N → ℝ) (x : ℝ), (∀ k, |t k| ≤ T) →
          let st := classifyConfig N hN T Λ t
          ∀ (i j : Fin N), st.clusterOf i ≠ st.clusterOf j →
            ‖fp.G a_e b_e ((t i - t j) / (2 * T)) (v i - v j) x (T / Real.pi) -
              fp.G_zero a_e b_e ((t i - t j) / (2 * T))‖ ≤
              C * T ^ (a_e + b_e) * Real.exp (-(1 / 4 : ℝ) * T ^ (deltaN N)) := by
  rcases fp.inter_cluster_decay a_e b_e hW with ⟨C, hCpos, hdec⟩
  refine ⟨C, hCpos, fun c hc_lo hc_hi T hT_large => ?_⟩
  intro Λ t v x htB st i j hdiff
  have hS := rpow_scale_separated hN c hc_lo hc_hi hT_large
  have hT1 : 1 < T := hS.hT
  have hT_pos : 0 < T := by linarith
  have hT_ne : T ≠ 0 := ne_of_gt hT_pos
  have hL6 := lemma6_1_cantor_window_partition (hN := hN) hS t htB
  have hsep : (1 / 2 : ℝ) * Λ st.R_high < circDist T (t i) (t j) := hL6.2.2.2.2 i j hdiff
  have hwin := stratum_window_bounds (hN := hN) hS t
  have hT_delta_gt16 : (16 : ℝ) < T ^ (deltaN N) := by
    have hM_pos : 0 < N * 2 ^ N := Nat.mul_pos (by omega) (pow_pos (by norm_num) N)
    have h16 : (16 : ℝ) = ((16 : ℝ) ^ (N * 2 ^ N)) ^ (deltaN N) := by
      unfold deltaN
      rw [← Real.rpow_natCast (16 : ℝ), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 16)]
      have hne : ((N * 2 ^ N : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hM_pos)
      rw [mul_one_div_cancel hne, Real.rpow_one]
    rw [h16]
    exact Real.rpow_lt_rpow (by positivity) hT_large (deltaN_pos hN)
  have hR_ge : (1 / 4 : ℝ) * T ^ (deltaN N) ≤ (1 / 2 : ℝ) * Λ st.R_high := by
    have hdelta_le : deltaN N ≤ (st.R_high : ℝ) := by
      unfold deltaN
      simpa [Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using (Rat.cast_le (K := ℝ)).mpr hwin.1
    have hTpow : T ^ (deltaN N) ≤ T ^ (st.R_high : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (le_of_lt hT1) hdelta_le
    dsimp only [Λ]
    split_ifs with hR1
    · rw [hR1, Rat.cast_one, Real.rpow_one] at hTpow; linarith
    · have hc := hc_lo st.R_high
      have hTp : 0 < T ^ (st.R_high : ℝ) := Real.rpow_pos_of_pos hT_pos _
      have hmul : (1 / 2 : ℝ) * T ^ (st.R_high : ℝ) ≤ c st.R_high * T ^ (st.R_high : ℝ) :=
        mul_le_mul_of_nonneg_right (le_of_lt hc) (le_of_lt hTp)
      linarith
  have hR_ge1 : (1 : ℝ) ≤ (1 / 4 : ℝ) * T ^ (deltaN N) := by linarith
  let s_ij : ℝ := shortDisp T (t i) (t j)
  have hs_spec : |s_ij| = circDist T (t i) (t j) ∧ |s_ij| ≤ T ∧
      ∃ m : ℤ, (t i - t j) - s_ij = (m : ℝ) * (2 * T) := by
    by_cases hlt : circDist T (t i) (t j) < T
    · have hs := shortDisp_spec (htB i) (htB j) hlt
      refine ⟨hs.1, le_of_lt hs.2.1, ?_⟩
      rcases hs.2.2 with ⟨m, hm⟩
      exact ⟨m, by linarith⟩
    · have heqT : circDist T (t i) (t j) = T := le_antisymm (circDist_le_T T (t i) (t j)) (not_lt.mp hlt)
      have habsT : |t i - t j| = T := by
        unfold circDist at heqT
        rcases min_cases |t i - t j| (2 * T - |t i - t j|) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
      have hs_eq : s_ij = t i - t j := by unfold s_ij shortDisp; rw [if_pos (le_of_eq habsT)]
      exact ⟨by rw [hs_eq, habsT, heqT], by rw [hs_eq, habsT], 0, by rw [hs_eq]; ring⟩
  rcases hs_spec with ⟨hs_abs, hs_leT, m, hm⟩
  have hushift : (t i - t j) / (2 * T) = s_ij / (2 * T) + (m : ℝ) := by
    have h2T : 2 * T ≠ 0 := mul_ne_zero two_ne_zero hT_ne
    have : t i - t j = s_ij + (m : ℝ) * (2 * T) := by linarith
    rw [this, add_div, mul_div_cancel_right₀ _ h2T]
  rw [hushift, G_periodic_u_int, G_zero_periodic_u_int]
  have hdist0 : (1 / 4 : ℝ) * T ^ (deltaN N) ≤ circDist T s_ij 0 := by
    rw [circDist_zero hs_leT, hs_abs]; linarith
  have hd := hdec T ((1 / 4 : ℝ) * T ^ (deltaN N)) s_ij (v i - v j) x
    (le_of_lt hT1) hR_ge1 hs_leT hdist0
  simpa only [neg_mul] using hd

end Main

end ZerbiniFOLD


