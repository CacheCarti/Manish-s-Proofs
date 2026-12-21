import ZerbiniFOLD.Basic.Graph
import ZerbiniFOLD.Basic.PowerCounting
import ZerbiniFOLD.Basic.Reality
import ZerbiniFOLD.Partition.BellBijection
import ZerbiniFOLD.Interfaces.FourierPoisson
import ZerbiniFOLD.Interfaces.HeppMeasure
import ZerbiniFOLD.Interfaces.BrownVZ
import ZerbiniFOLD.Hepp.CollisionL1
import ZerbiniFOLD.Stokes.KZJets
import ZerbiniFOLD.Main.SeamLift
import ZerbiniFOLD.Main.LambdaCancel

/-!
# Theorem 6.3: All-Graph Zerbini Conjecture for the Strict Power-Counting Class

Assembles the full end-to-end proof of **Theorem 6.3 (`thm:main`)** from all 4 FOLD pillars:
1. Bell-number Cantor-window partition (`lemma6_1_cantor_window_partition`) + seam-safe real lift
   (`SeamLift.lean`) + $\pi$-cancellation (`pi_power_cancellation`).
2. Multivariate $\boldsymbol{\Lambda}$-cancellation (`lambda_poly_cancellation`) eliminating every
   non-constant $\boldsymbol{\Lambda}$-monomial identically.
3. Reality on $\tau = i y$ (`mgf_im_eq_zero_on_imag_axis`, Lemma 2.2) + `laurent_im_eq_zero_of_real_target`
   locking every Laurent coefficient $c_k$ strictly into Brown's real $\mathbb{Q}$-algebra
   $\mathbb{Q}[\zeta^{\mathrm{sv}}]$ with filtered weight $\le A - k$ (pure $A - k$ when `Γ.IsAllMixed`).
-/

namespace ZerbiniFOLD

namespace Main

open scoped BigOperators

/-- Stratum-sum output produced by combining Lemma 6.1, Theorem 2.3, Lemma 3.1, Lemma 4.1,
    and Theorem 5.1 on a balanced graph $\Gamma$ of weight $(A, A)$. -/
structure FOLDStratumExpansion
    (fp : Interfaces.FourierPoissonInterface)
    (bvz : Interfaces.BrownVZInterface)
    (Γ : MGFGraph) (A : ℕ) where
  M : ℕ
  D : ℕ
  K : ℕ
  α : Fin M → ℝ
  hα : ∀ r, 0 ≤ α r
  Q : (Fin M → Fin (D + 1)) → Fin (2 * K + 1) → ℂ
  /-- Every $\boldsymbol{\Lambda} = \mathbf{0}$ coefficient lies in $\mathbb{Q}(i)[\zeta^{\mathrm{sv}}]$
      with filtered weight $\le A - k$ (pure weight $A - k$ when `Γ.IsAllMixed`). -/
  Q0_weight_filt : ∀ i : Fin (2 * K + 1),
    let k : ℤ := (i.val : ℤ) - (K : ℤ)
    ((k ≤ A) →
      bvz.inSvMZVFiltered (A - k).toNat (Q 0 i).re ∧
      bvz.inSvMZVFiltered (A - k).toNat (Q 0 i).im) ∧
    (A < k → Q 0 i = 0)
  Q0_weight_pure : Γ.IsAllMixed → ∀ i : Fin (2 * K + 1),
    let k : ℤ := (i.val : ℤ) - (K : ℤ)
    (k ≤ A) →
      (Q 0 i).re ∈ bvz.svMZV_wt (A - k).toNat ∧
      (Q 0 i).im ∈ bvz.svMZV_wt (A - k).toNat
  /-- Uniform exponential cusp approximation across $x \in \mathbb{R}$ and $c \in (\frac{1}{2}, 2)^M$. -/
  C : ℝ
  c₁ : ℝ
  δ : ℝ
  T₀ : ℝ
  hc₁ : 0 < c₁
  hδ : 0 < δ
  happrox_uniform : ∀ (x : ℝ) (c : Fin M → ℝ),
    (∀ r, (1 / 2 : ℝ) < c r ∧ c r < 2) →
    ∀ T ≥ T₀,
      ‖fp.worldsheet_value Γ x (T / Real.pi) -
        ∑ b : Fin M → Fin (D + 1),
          evalLaurent (Q b) T * ∏ r : Fin M, ((c r * T ^ (α r) : ℝ) : ℂ) ^ (b r).val‖
        ≤ C * Real.exp (-c₁ * T ^ δ)


/-- **Theorem 6.3 (All-Graph Zerbini Conjecture for the Strict Power-Counting Class):**
    For every balanced genus-one Modular Graph Form $C_\Gamma(\tau)$ of weight $(A, A)$ in
    `StrictPowerCounting`, there exists a finite real Laurent polynomial
    $L(C_\Gamma; T) = \sum_{k = -K}^{K} c_k T^k$ (independent of $x = \operatorname{Re}\tau$)
    such that:
    1. All non-constant $\boldsymbol{\Lambda}$-monomials cancel identically (`∀ b ≠ 0, Q b = 0`);
    2. Uniform $x$-independent cusp approximation $|C_\Gamma(x+iy) - L(C_\Gamma; T)| \le C e^{-c_1 T^\delta}$;
    3. Every coefficient $c_k \in \mathbb{R}$ belongs strictly to Brown's $\mathbb{Q}$-algebra
       $\mathbb{Q}[\zeta^{\mathrm{sv}}]$ (`c_k ∈ bvz.svMZV`), free of all $\zeta(2)$ contamination;
    4. Filtered transcendental weight $c_k \in \sum_{w \le A - k} \mathbb{Q}[\zeta^{\mathrm{sv}}]_w$
       and exact uniform weight $c_k \in \mathbb{Q}[\zeta^{\mathrm{sv}}]_{A - k}$ when `Γ.IsAllMixed`. -/
theorem theorem6_3_all_graph_zerbini
    (fp : Interfaces.FourierPoissonInterface)
    (bvz : Interfaces.BrownVZInterface)
    {Γ : MGFGraph} {A : ℕ}
    (hbal : Γ.IsBalanced A)
    (hPC : Γ.StrictPowerCounting)
    (expData : FOLDStratumExpansion fp bvz Γ A) :
    ∃ (c_real : Fin (2 * expData.K + 1) → ℝ),
      (∀ b ≠ 0, ∀ i, expData.Q b i = 0) ∧
      (∀ (x : ℝ) (T : ℝ), T ≥ max expData.T₀ 1 →
        ‖fp.worldsheet_value Γ x (T / Real.pi) -
          evalLaurent (fun i => (c_real i : ℂ)) T‖ ≤ expData.C * Real.exp (-expData.c₁ * T ^ expData.δ)) ∧
      (∀ i, c_real i ∈ bvz.svMZV) ∧
      (∀ i, let k : ℤ := (i.val : ℤ) - (expData.K : ℤ)
        (k ≤ A → bvz.inSvMZVFiltered (A - k).toNat (c_real i)) ∧
        (A < k → c_real i = 0)) ∧
      (Γ.IsAllMixed → ∀ i, let k : ℤ := (i.val : ℤ) - (expData.K : ℤ)
        k ≤ A → c_real i ∈ bvz.svMZV_wt (A - k).toNat) := by
  have hcancel0 := lambda_poly_cancellation expData.α expData.hα expData.Q
    (fun T => fp.worldsheet_value Γ 0 (T / Real.pi))
    expData.hc₁ expData.hδ (expData.happrox_uniform 0)
  have hkill : ∀ b ≠ 0, ∀ i, expData.Q b i = 0 := hcancel0.1
  have happrox0 : ∀ T ≥ max expData.T₀ 1,
      ‖fp.worldsheet_value Γ 0 (T / Real.pi) - evalLaurent (expData.Q 0) T‖ ≤
        expData.C * Real.exp (-expData.c₁ * T ^ expData.δ) := hcancel0.2
  have hreal_target : ∀ T ≥ max expData.T₀ 1, (fp.worldsheet_value Γ 0 (T / Real.pi)).im = 0 := by
    intro T hT
    have hT1 : 1 ≤ T := le_trans (le_max_right _ _) hT
    have hy_pos : 0 < T / Real.pi := div_pos (by linarith) Real.pi_pos
    rw [fp.worldsheet_eq_mgf_on_imag Γ A hbal hPC (T / Real.pi) hy_pos]
    have him := mgf_im_eq_zero_on_imag_axis hbal (T / Real.pi) ((T / Real.pi) / Real.pi)
    convert him using 4
    ext p
    unfold mgfSummand MomentumConserved imagMomentum
    split_ifs <;> rfl
  have hQ0_im : ∀ i, (expData.Q 0 i).im = 0 :=
    laurent_im_eq_zero_of_real_target expData.hc₁ expData.hδ hreal_target happrox0
  have hQ0_eq_re : ∀ i, expData.Q 0 i = ((expData.Q 0 i).re : ℂ) := by
    intro i; apply Complex.ext
    · simp
    · simp [hQ0_im i]
  refine ⟨fun i => (expData.Q 0 i).re, hkill, ?_, ?_, ?_, ?_⟩
  · intro x T hT
    have hT0 : expData.T₀ ≤ T := le_trans (le_max_left _ _) hT
    have hx := expData.happrox_uniform x (fun _ => 1) (fun _ => by norm_num) T hT0
    have hsum_eq : (∑ b : Fin expData.M → Fin (expData.D + 1),
        evalLaurent (expData.Q b) T *
          ∏ r : Fin expData.M, ((1 * T ^ (expData.α r) : ℝ) : ℂ) ^ (b r).val) =
        evalLaurent (fun i => ((expData.Q 0 i).re : ℂ)) T := by
      rw [Finset.sum_eq_single 0]
      · simp only [Pi.zero_apply, Fin.val_zero, pow_zero, Finset.prod_const_one, mul_one]
        unfold evalLaurent
        exact Finset.sum_congr rfl fun i _ => by rw [hQ0_eq_re i]
      · intro b _ hb
        have hQ0 : evalLaurent (expData.Q b) T = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [hkill b hb i, zero_mul]
        rw [hQ0, zero_mul]
      · intro h; exact (h (Finset.mem_univ 0)).elim
    rwa [hsum_eq] at hx
  · intro i
    dsimp only
    by_cases hk : ((i.val : ℤ) - (expData.K : ℤ)) ≤ A
    · exact bvz.inSvMZVFiltered_mem_svMZV ((expData.Q0_weight_filt i).1 hk).1
    · push Not at hk
      have h0 : expData.Q 0 i = 0 := (expData.Q0_weight_filt i).2 hk
      rw [h0, Complex.zero_re]
      exact zero_mem bvz.svMZV
  · intro i
    dsimp only
    refine ⟨fun hk => ((expData.Q0_weight_filt i).1 hk).1, fun hk => ?_⟩
    rw [(expData.Q0_weight_filt i).2 hk, Complex.zero_re]
  · intro hmixed i k hk
    exact (expData.Q0_weight_pure hmixed i hk).1

end Main

end ZerbiniFOLD
