import ZerbiniFOLD.Hereditary.Vandermonde
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Basic

/-!
# Theorem 6.3 (Step 4): Asymptotic Laurent Uniqueness, $\boldsymbol{\Lambda}$-Cancellation, & Reality Lock

Formalizes **Step 4 of Theorem 6.3** 100% from Mathlib (0 `sorry`, 0 external axioms):
1. `pow_mul_exp_neg_rpow_lt`: $T^n e^{-c T^\delta} \to 0$ as $T \to \infty$ for any $c, \delta > 0$.
2. `laurent_eq_zero_of_exp_decay`: if $\|L(T)\| \le C e^{-c_1 T^\delta}$ for all $T \ge T_0$,
   then every Laurent coefficient of $L(T)$ vanishes identically.
3. `lambda_poly_cancellation`: multivariate $\boldsymbol{\Lambda}$-cancellation on $(c_1, \dots, c_M) \in (\frac{1}{2}, 2)^M$
   via `Hereditary.vandermonde_extract_multi`.
4. `laurent_im_eq_zero_of_real_target`: if $F(T) \in \mathbb{R}$ and $\|F(T) - L(T)\| \le C e^{-c_1 T^\delta}$,
   then every Laurent coefficient of $L(T)$ is strictly real ($\operatorname{Im} c_i = 0$).
-/

namespace ZerbiniFOLD

namespace Main

open scoped BigOperators

/-- A finite complex Laurent polynomial $\sum_{i = 0}^{2K} c_i T^{i - K}$. -/
noncomputable def evalLaurent {K : ℕ} (c : Fin (2 * K + 1) → ℂ) (T : ℝ) : ℂ :=
  ∑ i : Fin (2 * K + 1), c i * (T : ℂ) ^ ((i.val : ℤ) - (K : ℤ))

/-- Elementary bound $x^m / m! \le e^x$ implies $T^n e^{-c T^\delta} < \varepsilon$ for large $T$. -/
theorem pow_mul_exp_neg_rpow_lt {c δ ε : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hε : 0 < ε) (n : ℕ) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ T ≥ T₀, T ^ n * Real.exp (-c * T ^ δ) < ε := by
  obtain ⟨m, hm⟩ := exists_nat_gt (((n : ℝ) + 1) / δ)
  have hmd : (n : ℝ) + 1 ≤ (m : ℝ) * δ := by
    have := (div_lt_iff₀ hδ).mp hm; linarith
  set B : ℝ := (Nat.factorial m : ℝ) / c ^ m
  have hB_pos : 0 < B := by positivity
  refine ⟨max 1 (B / ε + 1), le_max_left _ _, fun T hT => ?_⟩
  have hT1 : 1 ≤ T := le_trans (le_max_left _ _) hT
  have hT_big : B / ε + 1 ≤ T := le_trans (le_max_right _ _) hT
  have hT_pos : 0 < T := by linarith
  set x : ℝ := c * T ^ δ
  have hx_pos : 0 < x := mul_pos hc (Real.rpow_pos_of_pos hT_pos δ)
  have hsum : x ^ m / (Nat.factorial m : ℝ) ≤ Real.exp x :=
    Real.pow_div_factorial_le_exp x (le_of_lt hx_pos) m
  have hexp_le : Real.exp (-x) ≤ (Nat.factorial m : ℝ) / x ^ m := by
    rw [Real.exp_neg, le_div_iff₀ (pow_pos hx_pos m)]
    have h1 : x ^ m ≤ Real.exp x * (Nat.factorial m : ℝ) := by
      have hfac_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := by positivity
      have := (div_le_iff₀ hfac_pos).mp hsum; linarith
    have h2 : (Real.exp x)⁻¹ * x ^ m ≤ (Real.exp x)⁻¹ * (Real.exp x * (Nat.factorial m : ℝ)) :=
      mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt (Real.exp_pos x)))
    rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt (Real.exp_pos x)), one_mul] at h2
    exact h2
  have hxm : x ^ m = c ^ m * T ^ ((m : ℝ) * δ) := by
    simp only [x, mul_pow, ← Real.rpow_natCast (T ^ δ) m, ← Real.rpow_mul (le_of_lt hT_pos)]
    ring_nf
  have hTpow : T ^ ((n : ℝ) + 1) ≤ T ^ ((m : ℝ) * δ) :=
    Real.rpow_le_rpow_of_exponent_le hT1 hmd
  have hTn1 : T ^ ((n : ℝ) + 1) = T ^ n * T := by
    rw [Real.rpow_add hT_pos, Real.rpow_natCast, Real.rpow_one]
  have hxm_ge : c ^ m * (T ^ n * T) ≤ x ^ m := by
    rw [hxm, ← hTn1]; exact mul_le_mul_of_nonneg_left hTpow (by positivity)
  have hstep1 : T ^ n * Real.exp (-x) ≤ T ^ n * ((Nat.factorial m : ℝ) / (c ^ m * (T ^ n * T))) := by
    have hdiv : (Nat.factorial m : ℝ) / x ^ m ≤ (Nat.factorial m : ℝ) / (c ^ m * (T ^ n * T)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hxm_ge
    exact mul_le_mul_of_nonneg_left (le_trans hexp_le hdiv) (by positivity)
  have hsimp : T ^ n * ((Nat.factorial m : ℝ) / (c ^ m * (T ^ n * T))) = B / T := by
    have hTn_ne : T ^ n ≠ 0 := pow_ne_zero n (ne_of_gt hT_pos)
    have hcm_ne : c ^ m ≠ 0 := pow_ne_zero m (ne_of_gt hc)
    simp only [B]; field_simp [hTn_ne, hcm_ne, ne_of_gt hT_pos]
  have hBT : B / T < ε := by
    rw [div_lt_iff₀ hT_pos]
    have h1 : B / ε < T := by linarith
    have h2 := (div_lt_iff₀ hε).mp h1; linarith
  have hneg : -c * T ^ δ = -x := by simp only [x]; ring
  rw [hneg]
  linarith

/-- Every complex polynomial $\sum_{i=0}^{N} c_i T^i$ whose norm tends to $0$ as $T \to \infty$
    vanishes identically. -/
theorem complex_poly_eq_zero_of_tendsto_zero {N : ℕ} {c : Fin (N + 1) → ℂ}
    (hpoly_decay : ∀ ε > 0, ∃ T₁ : ℝ, 1 ≤ T₁ ∧ ∀ T ≥ T₁,
      ‖∑ i : Fin (N + 1), c i * (T : ℂ) ^ i.val‖ < ε) :
    ∀ i : Fin (N + 1), c i = 0 := by
  have hdesc : ∀ d : ℕ, (∀ j : Fin (N + 1), d < j.val → c j = 0) →
      ∀ j : Fin (N + 1), j.val = d → c j = 0 := by
    intro d hhi j hj; by_contra hcj
    have hnorm_pos : 0 < ‖c j‖ := norm_pos_iff.mpr hcj
    let M : ℝ := ∑ i : Fin (N + 1), if i.val < d then ‖c i‖ else 0
    have hM_nn : 0 ≤ M := Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
    obtain ⟨T₁, hT₁1, hT₁⟩ := hpoly_decay (‖c j‖ / 2) (by linarith)
    set T : ℝ := max T₁ (2 * M / ‖c j‖ + 1)
    have hT_ge1 : 1 ≤ T := le_trans hT₁1 (le_max_left _ _)
    have hT_pos : 0 < T := by linarith
    have hlt := hT₁ T (le_max_left _ _)
    have hsplit : ∑ i : Fin (N + 1), c i * (T : ℂ) ^ i.val =
        c j * (T : ℂ) ^ d + ∑ i : Fin (N + 1), if i.val < d then c i * (T : ℂ) ^ i.val else 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hj]; congr 1
      rw [← Finset.sum_subset (Finset.erase_subset j Finset.univ)]
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i ≠ j := Finset.ne_of_mem_erase hi
        have hval_ne : i.val ≠ d := fun h => hne (Fin.ext (h.trans hj.symm))
        by_cases hlt_d : i.val < d
        · simp [hlt_d]
        · simp [hlt_d, hhi i (by omega)]
      · intro i _ hi
        have hij : i = j := by by_contra h; exact hi (Finset.mem_erase.mpr ⟨h, Finset.mem_univ i⟩)
        subst hij; simp [hj]
    have hlow : ‖∑ i : Fin (N + 1), if i.val < d then c i * (T : ℂ) ^ i.val else 0‖ ≤ M * T ^ (d - 1) := by
      calc ‖∑ i : Fin (N + 1), if i.val < d then c i * (T : ℂ) ^ i.val else 0‖
            ≤ ∑ i : Fin (N + 1), ‖if i.val < d then c i * (T : ℂ) ^ i.val else 0‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin (N + 1), (if i.val < d then ‖c i‖ else 0) * T ^ (d - 1) := by
              refine Finset.sum_le_sum fun i _ => ?_; split_ifs with hlt_d
              · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hT_pos)]
                exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT_ge1 (by omega)) (norm_nonneg _)
              · simp
        _ = M * T ^ (d - 1) := by rw [← Finset.sum_mul]
    rw [hsplit] at hlt
    have htri : ‖c j * (T : ℂ) ^ d‖ -
        ‖∑ i : Fin (N + 1), if i.val < d then c i * (T : ℂ) ^ i.val else 0‖ ≤
        ‖c j * (T : ℂ) ^ d + ∑ i : Fin (N + 1), if i.val < d then c i * (T : ℂ) ^ i.val else 0‖ := by
      have h' := norm_add_le (c j * (T : ℂ) ^ d + ∑ i : Fin (N + 1), if i.val < d then c i * (T : ℂ) ^ i.val else 0)
        (-(∑ i : Fin (N + 1), if i.val < d then c i * (T : ℂ) ^ i.val else 0))
      rw [add_neg_cancel_right, norm_neg] at h'; linarith
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hT_pos)] at htri
    cases d with
    | zero =>
      have hsum0 : (∑ i : Fin (N + 1), if i.val < 0 then c i * (T : ℂ) ^ i.val else 0) = 0 := by simp
      rw [hsum0, norm_zero, sub_zero, pow_zero, mul_one] at htri
      rw [hsum0, add_zero, pow_zero, mul_one] at hlt
      linarith
    | succ d' =>
      simp only [Nat.add_sub_cancel] at hlow
      have hM_le : M ≤ (‖c j‖ / 2) * T := by
        have h1 : 2 * M / ‖c j‖ ≤ T := by linarith [le_max_right T₁ (2 * M / ‖c j‖ + 1)]
        have h2 := (div_le_iff₀ hnorm_pos).mp h1; linarith
      have hMT : M * T ^ d' ≤ (‖c j‖ / 2) * T ^ (d' + 1) := by
        rw [pow_succ]; have := mul_le_mul_of_nonneg_right hM_le (by positivity : 0 ≤ T ^ d'); linarith
      have hhalf : ‖c j‖ / 2 ≤ (‖c j‖ / 2) * T ^ (d' + 1) :=
        le_mul_of_one_le_right (by linarith) (one_le_pow₀ hT_ge1)
      linarith
  have hstrong : ∀ m : ℕ, ∀ j : Fin (N + 1), N - m ≤ j.val → c j = 0 := by
    intro m; induction m with
    | zero => intro j hj; exact hdesc N (fun k hk => by have := k.isLt; omega) j (by have := j.isLt; omega)
    | succ m ih =>
      intro j hj; by_cases hgt : N - m ≤ j.val
      · exact ih j hgt
      · exact hdesc (N - (m + 1)) (fun k hk => ih k (by omega)) j (by omega)
  intro i; exact hstrong N i (by omega)

/-- **Asymptotic Laurent Polynomial Uniqueness (Theorem 6.3 Step 4):**
    If $\|L(T)\| \le C e^{-c_1 T^\delta}$ for all $T \ge T_0$ ($c_1, \delta > 0$),
    then every Laurent coefficient $c_i$ vanishes identically. -/
theorem laurent_eq_zero_of_exp_decay {K : ℕ} {c : Fin (2 * K + 1) → ℂ}
    {C c₁ δ T₀ : ℝ} (hc₁ : 0 < c₁) (hδ : 0 < δ)
    (hbound : ∀ T ≥ T₀, ‖evalLaurent c T‖ ≤ C * Real.exp (-c₁ * T ^ δ)) :
    ∀ i : Fin (2 * K + 1), c i = 0 := by
  refine complex_poly_eq_zero_of_tendsto_zero ?_
  intro ε hε
  set C' : ℝ := max C 1
  have hC'_pos : 0 < C' := by positivity
  obtain ⟨T₂, hT₂1, hT₂⟩ := pow_mul_exp_neg_rpow_lt hc₁ hδ (div_pos hε hC'_pos) K
  refine ⟨max T₀ T₂, le_trans hT₂1 (le_max_right _ _), fun T hT => ?_⟩
  have hT0 : T₀ ≤ T := le_trans (le_max_left _ _) hT
  have hT2 : T₂ ≤ T := le_trans (le_max_right _ _) hT
  have hT_pos : 0 < T := by linarith [le_trans hT₂1 hT2]
  have hT_ne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hT_pos)
  have hmul : ∑ i : Fin (2 * K + 1), c i * (T : ℂ) ^ i.val = (T : ℂ) ^ K * evalLaurent c T := by
    unfold evalLaurent; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hpow : (T : ℂ) ^ K * (T : ℂ) ^ ((i.val : ℤ) - (K : ℤ)) = (T : ℂ) ^ i.val := by
      rw [← zpow_natCast (T : ℂ) K, ← zpow_add₀ hT_ne]
      have : (K : ℤ) + ((i.val : ℤ) - (K : ℤ)) = (i.val : ℤ) := by ring
      rw [this, zpow_natCast]
    calc c i * (T : ℂ) ^ i.val = c i * ((T : ℂ) ^ K * (T : ℂ) ^ ((i.val : ℤ) - (K : ℤ))) := by rw [hpow]
      _ = (T : ℂ) ^ K * (c i * (T : ℂ) ^ ((i.val : ℤ) - (K : ℤ))) := by ring
  rw [hmul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hT_pos)]
  have h1 : ‖evalLaurent c T‖ ≤ C' * Real.exp (-c₁ * T ^ δ) :=
    le_trans (hbound T hT0) (mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt (Real.exp_pos _)))
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ T ^ K)
  have h3 : C' * (T ^ K * Real.exp (-c₁ * T ^ δ)) < C' * (ε / C') :=
    mul_lt_mul_of_pos_left (hT₂ T hT2) hC'_pos
  rw [mul_div_cancel₀ ε (ne_of_gt hC'_pos)] at h3; linarith

/-- **Reality Lock for Cusp Laurent Polynomials (Theorem 6.3 Finale):**
    If $F(T) \in \mathbb{R}$ ($\operatorname{Im} F(T) = 0$) and
    $\|F(T) - L(T)\| \le C e^{-c_1 T^\delta}$ for all $T \ge T_0$, then every Laurent
    coefficient of $L(T)$ has zero imaginary part: $(c_i).\mathrm{im} = 0$. -/
theorem laurent_im_eq_zero_of_real_target {K : ℕ} {c : Fin (2 * K + 1) → ℂ}
    {F : ℝ → ℂ} {C c₁ δ T₀ : ℝ} (hc₁ : 0 < c₁) (hδ : 0 < δ)
    (hreal : ∀ T ≥ T₀, (F T).im = 0)
    (happrox : ∀ T ≥ T₀, ‖F T - evalLaurent c T‖ ≤ C * Real.exp (-c₁ * T ^ δ)) :
    ∀ i : Fin (2 * K + 1), (c i).im = 0 := by
  let cIm : Fin (2 * K + 1) → ℂ := fun i => ((c i).im : ℂ)
  have hzero : ∀ i, cIm i = 0 := by
    refine laurent_eq_zero_of_exp_decay (C := C) (T₀ := max T₀ 1) hc₁ hδ ?_
    intro T hT
    have hT0 : T₀ ≤ T := le_trans (le_max_left _ _) hT
    have hT_pos : 0 < T := by linarith [le_max_right T₀ 1]
    have him_eq : evalLaurent cIm T = ((evalLaurent c T).im : ℂ) := by
      unfold evalLaurent cIm
      rw [Complex.im_sum]
      have hsum : ((∑ i : Fin (2 * K + 1), (c i * (T : ℂ) ^ ((i.val : ℤ) - (K : ℤ))).im : ℝ) : ℂ) =
          ∑ i : Fin (2 * K + 1), (((c i * (T : ℂ) ^ ((i.val : ℤ) - (K : ℤ))).im : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hsum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hreal_pow : ((T : ℂ) ^ ((i.val : ℤ) - (K : ℤ))) = ((T ^ ((i.val : ℤ) - (K : ℤ)) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hreal_pow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
      push_cast; rfl
    rw [him_eq, Complex.norm_real, Real.norm_eq_abs]
    have him_sub : |(evalLaurent c T).im| = |(F T - evalLaurent c T).im| := by
      rw [Complex.sub_im, hreal T hT0, zero_sub, abs_neg]
    rw [him_sub]
    exact le_trans (Complex.abs_im_le_norm _) (happrox T hT0)
  intro i
  exact Complex.ofReal_eq_zero.mp (hzero i)

/-- Nodes $x_a = 1 + \frac{a}{2(D + 1)} \in (\frac{1}{2}, 2)$ for multivariate $\boldsymbol{\Lambda}$-cancellation. -/
noncomputable def boxNodes (D : ℕ) (a : Fin (D + 1)) : ℝ :=
  1 + (a.val : ℝ) / (2 * ((D + 1 : ℕ) : ℝ))

theorem boxNodes_mem_Ioo (D : ℕ) (a : Fin (D + 1)) :
    (1 / 2 : ℝ) < boxNodes D a ∧ boxNodes D a < 2 := by
  unfold boxNodes
  have hden : (0 : ℝ) < 2 * ((D + 1 : ℕ) : ℝ) := by positivity
  have ha_lt : (a.val : ℝ) < ((D + 1 : ℕ) : ℝ) := by exact_mod_cast a.isLt
  constructor
  · have : (0 : ℝ) ≤ (a.val : ℝ) / (2 * ((D + 1 : ℕ) : ℝ)) := by positivity
    linarith
  · have : (a.val : ℝ) / (2 * ((D + 1 : ℕ) : ℝ)) < 1 := by
      rw [div_lt_one hden]; linarith
    linarith

/-- The $(D + 1) \times (D + 1)$ Vandermonde matrix at `boxNodes D` is nonsingular. -/
theorem boxNodes_vandermonde_det_ne_zero (D : ℕ) :
    (Matrix.vandermonde (boxNodes D)).det ≠ 0 := by
  rw [Matrix.det_vandermonde, Finset.prod_ne_zero_iff]
  intro i _; rw [Finset.prod_ne_zero_iff]
  intro j hj
  simp only [Finset.mem_Ioi] at hj
  unfold boxNodes
  have hden : (0 : ℝ) < 2 * ((D + 1 : ℕ) : ℝ) := by positivity
  have hlt : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hj
  intro hsub
  have heq : (j.val : ℝ) / (2 * ((D + 1 : ℕ) : ℝ)) = (i.val : ℝ) / (2 * ((D + 1 : ℕ) : ℝ)) := by
    linarith
  have h2 := (div_left_inj' (ne_of_gt hden)).mp heq
  linarith

/-- Universal inverse Vandermonde weights on `boxNodes D`. -/
noncomputable def boxWeights (D : ℕ) : Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ :=
  (Matrix.vandermonde (boxNodes D))⁻¹

theorem boxWeights_mul (D : ℕ) (j i : Fin (D + 1)) :
    ∑ a : Fin (D + 1), boxWeights D j a * (boxNodes D a) ^ i.val = if j = i then 1 else 0 := by
  have hunit : IsUnit (Matrix.vandermonde (boxNodes D)).det :=
    isUnit_iff_ne_zero.mpr (boxNodes_vandermonde_det_ne_zero D)
  have hinv : boxWeights D * Matrix.vandermonde (boxNodes D) = 1 :=
    Matrix.nonsing_inv_mul _ hunit
  simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.vandermonde_apply] using congrArg (fun M => M j i) hinv

/-- Multi-index tensor-product coefficient extraction on the $(\frac{1}{2}, 2)^M$ grid `boxNodes D`. -/
theorem boxNodes_extract_multi {M D : ℕ}
    (d : (Fin M → Fin (D + 1)) → ℂ) (b : Fin M → Fin (D + 1)) :
    d b = ∑ a : Fin M → Fin (D + 1),
      ((∏ r : Fin M, boxWeights D (b r) (a r) : ℝ) : ℂ) *
      ∑ j : Fin M → Fin (D + 1), d j * ∏ r : Fin M, ((boxNodes D (a r) : ℝ) : ℂ) ^ (j r).val := by
  let ofR : ℝ →+* ℂ :=
    { toFun := Complex.ofReal, map_one' := Complex.ofReal_one, map_mul' := Complex.ofReal_mul,
      map_zero' := Complex.ofReal_zero, map_add' := Complex.ofReal_add }
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  have hterm : ∀ j : Fin M → Fin (D + 1),
      (∑ a : Fin M → Fin (D + 1), ((∏ r : Fin M, boxWeights D (b r) (a r) : ℝ) : ℂ) *
        (d j * ∏ r : Fin M, ((boxNodes D (a r) : ℝ) : ℂ) ^ (j r).val)) =
      if b = j then d b else 0 := by
    intro j
    have hfactor : (∑ a : Fin M → Fin (D + 1), ((∏ r : Fin M, boxWeights D (b r) (a r) : ℝ) : ℂ) *
        (d j * ∏ r : Fin M, ((boxNodes D (a r) : ℝ) : ℂ) ^ (j r).val)) =
        d j * ∏ r : Fin M, ((∑ ar : Fin (D + 1), boxWeights D (b r) ar * (boxNodes D ar) ^ (j r).val : ℝ) : ℂ) := by
      have hps : (∏ r : Fin M, ((∑ ar : Fin (D + 1), boxWeights D (b r) ar * (boxNodes D ar) ^ (j r).val : ℝ) : ℂ)) =
          ∑ a : Fin M → Fin (D + 1), ∏ r : Fin M, ((boxWeights D (b r) (a r) * (boxNodes D (a r)) ^ (j r).val : ℝ) : ℂ) := by
        have hp : ∀ r : Fin M,
            ((∑ ar : Fin (D + 1), boxWeights D (b r) ar * (boxNodes D ar) ^ (j r).val : ℝ) : ℂ) =
            ∑ ar : Fin (D + 1), ((boxWeights D (b r) ar * (boxNodes D ar) ^ (j r).val : ℝ) : ℂ) :=
          fun r => map_sum ofR _ _
        simp_rw [hp]; exact Fintype.prod_sum _
      rw [hps, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hofP : ((∏ r : Fin M, boxWeights D (b r) (a r) : ℝ) : ℂ) =
          ∏ r : Fin M, ((boxWeights D (b r) (a r) : ℝ) : ℂ) := map_prod ofR _ _
      rw [hofP, ← mul_assoc, mul_comm _ (d j), mul_assoc, ← Finset.prod_mul_distrib]
      congr 1; refine Finset.prod_congr rfl fun r _ => ?_; push_cast; rfl
    rw [hfactor]
    by_cases hbj : b = j
    · subst hbj; simp only [↓reduceIte, boxWeights_mul, Complex.ofReal_one, Finset.prod_const_one, mul_one]
    · rw [if_neg hbj]
      have hex : ∃ r : Fin M, b r ≠ j r := by
        by_contra hall; push Not at hall; exact hbj (funext hall)
      rcases hex with ⟨r₀, hr₀⟩
      have h0 : ∏ r : Fin M, ((∑ ar : Fin (D + 1), boxWeights D (b r) ar * (boxNodes D ar) ^ (j r).val : ℝ) : ℂ) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ r₀) (by rw [boxWeights_mul D (b r₀) (j r₀), if_neg hr₀]; simp)
      rw [h0, mul_zero]
  simp_rw [hterm]; simp

/-- **Multivariate $\boldsymbol{\Lambda}$-Cancellation Theorem (Theorem 6.3 Step 4):**
    Suppose $P(T, \boldsymbol{\Lambda}) = \sum_{\mathbf{b}} Q_{\mathbf{b}}(T) \prod_{r=1}^M \Lambda_r^{b_r}$
    approximates a $\mathbf{c}$-independent target $F(T)$ uniformly over $\mathbf{c} \in (\frac{1}{2}, 2)^M$
    at $\Lambda_r = c_r T^{\alpha_r}$ ($\alpha_r \ge 0$) with error $\le C e^{-c_1 T^\delta}$
    ($c_1, \delta > 0$). Then:
    1. Every non-constant $\boldsymbol{\Lambda}$-monomial ($\mathbf{b} \neq \mathbf{0}$) vanishes identically!
    2. The $\boldsymbol{\Lambda} = \mathbf{0}$ Laurent polynomial $Q_{\mathbf{0}}(T)$ satisfies
       $\|F(T) - Q_{\mathbf{0}}(T)\| \le C e^{-c_1 T^\delta}$ for all $T \ge \max(T_0, 1)$. -/
theorem lambda_poly_cancellation {M D K : ℕ}
    (α : Fin M → ℝ) (hα : ∀ r, 0 ≤ α r)
    (Q : (Fin M → Fin (D + 1)) → Fin (2 * K + 1) → ℂ)
    (F : ℝ → ℂ) {C c₁ δ T₀ : ℝ} (hc₁ : 0 < c₁) (hδ : 0 < δ)
    (happrox : ∀ (c : Fin M → ℝ), (∀ r, (1 / 2 : ℝ) < c r ∧ c r < 2) →
      ∀ T ≥ T₀,
        ‖F T - ∑ b : Fin M → Fin (D + 1),
          evalLaurent (Q b) T * ∏ r : Fin M, ((c r * T ^ (α r) : ℝ) : ℂ) ^ (b r).val‖
          ≤ C * Real.exp (-c₁ * T ^ δ)) :
    (∀ b : Fin M → Fin (D + 1), b ≠ 0 → ∀ i : Fin (2 * K + 1), Q b i = 0) ∧
    (∀ T ≥ max T₀ 1, ‖F T - evalLaurent (Q 0) T‖ ≤ C * Real.exp (-c₁ * T ^ δ)) := by
  have hkill : ∀ b : Fin M → Fin (D + 1), b ≠ 0 → ∀ i : Fin (2 * K + 1), Q b i = 0 := by
    intro b hb
    let C_W : ℝ := ∑ a : Fin M → Fin (D + 1), |∏ r : Fin M, boxWeights D (b r) (a r)|
    refine laurent_eq_zero_of_exp_decay (C := C_W * C) (T₀ := max T₀ 1) hc₁ hδ ?_
    intro T hT
    have hT0 : T₀ ≤ T := le_trans (le_max_left _ _) hT
    have hT1 : 1 ≤ T := le_trans (le_max_right _ _) hT
    have hT_pos : 0 < T := by linarith
    let coeffT : (Fin M → Fin (D + 1)) → ℂ := fun j =>
      (if j = 0 then evalLaurent (Q 0) T - F T else evalLaurent (Q j) T) *
        ∏ r : Fin M, ((T ^ (α r) : ℝ) : ℂ) ^ (j r).val
    have heval_grid : ∀ a : Fin M → Fin (D + 1),
        ∑ j : Fin M → Fin (D + 1), coeffT j * ∏ r : Fin M, ((boxNodes D (a r) : ℝ) : ℂ) ^ (j r).val =
        (∑ j : Fin M → Fin (D + 1), evalLaurent (Q j) T *
          ∏ r : Fin M, ((boxNodes D (a r) * T ^ (α r) : ℝ) : ℂ) ^ (j r).val) - F T := by
      intro a
      have hsplit0 : ∀ j : Fin M → Fin (D + 1),
          coeffT j * ∏ r : Fin M, ((boxNodes D (a r) : ℝ) : ℂ) ^ (j r).val =
          evalLaurent (Q j) T * ∏ r : Fin M, ((boxNodes D (a r) * T ^ (α r) : ℝ) : ℂ) ^ (j r).val -
          (if j = 0 then F T else 0) := by
        intro j
        have hprod : (∏ r : Fin M, ((T ^ (α r) : ℝ) : ℂ) ^ (j r).val) *
            (∏ r : Fin M, ((boxNodes D (a r) : ℝ) : ℂ) ^ (j r).val) =
            ∏ r : Fin M, ((boxNodes D (a r) * T ^ (α r) : ℝ) : ℂ) ^ (j r).val := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun r _ => ?_
          push_cast; rw [mul_pow]; ring
        by_cases hj : j = 0
        · subst hj; simp only [coeffT, ↓reduceIte, Pi.zero_apply, Fin.val_zero, pow_zero,
            Finset.prod_const_one, mul_one]
        · simp only [coeffT, hj, ↓reduceIte, sub_zero, mul_assoc, hprod]
      simp_rw [hsplit0]
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
    have hcoeff_norm : ‖coeffT b‖ ≤ C_W * C * Real.exp (-c₁ * T ^ δ) := by
      rw [boxNodes_extract_multi coeffT b]
      simp_rw [heval_grid]
      calc ‖∑ a : Fin M → Fin (D + 1), ((∏ r : Fin M, boxWeights D (b r) (a r) : ℝ) : ℂ) *
              ((∑ j : Fin M → Fin (D + 1), evalLaurent (Q j) T *
                ∏ r : Fin M, ((boxNodes D (a r) * T ^ (α r) : ℝ) : ℂ) ^ (j r).val) - F T)‖
          ≤ ∑ a : Fin M → Fin (D + 1), |∏ r : Fin M, boxWeights D (b r) (a r)| * (C * Real.exp (-c₁ * T ^ δ)) := by
            refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun a _ => ?_)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_sub_rev]
            exact mul_le_mul_of_nonneg_left
              (happrox (fun r => boxNodes D (a r)) (fun r => boxNodes_mem_Ioo D (a r)) T hT0) (abs_nonneg _)
        _ = C_W * C * Real.exp (-c₁ * T ^ δ) := by rw [← Finset.sum_mul, mul_assoc]
    have hprod_ge1 : (1 : ℝ) ≤ ‖∏ r : Fin M, ((T ^ (α r) : ℝ) : ℂ) ^ (b r).val‖ := by
      rw [norm_prod]
      have hge1 : ∀ r : Fin M, (1 : ℝ) ≤ ‖((T ^ (α r) : ℝ) : ℂ) ^ (b r).val‖ := fun r => by
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (Real.rpow_pos_of_pos hT_pos _))]
        exact one_le_pow₀ (Real.one_le_rpow hT1 (hα r))
      have hrec : ∀ s : Finset (Fin M), (1 : ℝ) ≤ ∏ r ∈ s, ‖((T ^ (α r) : ℝ) : ℂ) ^ (b r).val‖ := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | @insert x s hx ih =>
          rw [Finset.prod_insert hx]
          have := hge1 x
          nlinarith
      exact hrec Finset.univ
    have hcb : ‖coeffT b‖ = ‖evalLaurent (Q b) T‖ * ‖∏ r : Fin M, ((T ^ (α r) : ℝ) : ℂ) ^ (b r).val‖ := by
      simp only [coeffT, hb, ↓reduceIte, norm_mul]
    exact le_trans (by rw [hcb]; exact le_mul_of_one_le_right (norm_nonneg _) hprod_ge1) hcoeff_norm
  refine ⟨hkill, fun T hT => ?_⟩
  have hT0 : T₀ ≤ T := le_trans (le_max_left _ _) hT
  have h1 := happrox (fun _ => 1) (fun _ => by norm_num) T hT0
  have hsum_eq : (∑ b : Fin M → Fin (D + 1),
      evalLaurent (Q b) T * ∏ r : Fin M, ((1 * T ^ (α r) : ℝ) : ℂ) ^ (b r).val) =
      evalLaurent (Q 0) T := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro b _ hb
      have hQ0 : evalLaurent (Q b) T = 0 := Finset.sum_eq_zero fun i _ => by rw [hkill b hb i, zero_mul]
      rw [hQ0, zero_mul]
    · intro h; exact (h (Finset.mem_univ 0)).elim
  rwa [hsum_eq] at h1

end Main

end ZerbiniFOLD


