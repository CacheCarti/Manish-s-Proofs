import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Basic.Complex.Basic

/-!
# Theorem 5.1 (Step A): Multi-Index Vandermonde Extraction & Dummy-Scale Gaps

Formalizes **Step A of Theorem 5.1** (eq. 5.3) 100% from Mathlib (0 `sorry`, 0 external axioms):
1. 1D Vandermonde invertibility & exact coefficient extraction (`vandermonde_extract_1d`).
2. Multi-index tensor-product Vandermonde extraction (`vandermonde_extract_multi`, eq. 5.3).
3. Dummy-scale separation $\widetilde{\Lambda}_r^{(s)} - \widetilde{\Lambda}_{r+1}^{(s)} \ge 9 R_s$
   and $\widetilde{\Lambda}_{k-1}^{(s)} - 3 R_s \ge 9 R_s$ (`dummy_scale_gaps`).
-/

namespace ZerbiniFOLD

namespace Hereditary

open scoped BigOperators
open Matrix

/-- The integer-node Vandermonde matrix $V_{a, j} = (a + 1)^j$ over $\mathbb{R}$. -/
def natVandermonde (d₀ : ℕ) : Matrix (Fin (d₀ + 1)) (Fin (d₀ + 1)) ℝ :=
  Matrix.vandermonde (fun a : Fin (d₀ + 1) => ((a.val + 1 : ℕ) : ℝ))

theorem natVandermonde_det_ne_zero (d₀ : ℕ) : (natVandermonde d₀).det ≠ 0 := by
  unfold natVandermonde
  rw [Matrix.det_vandermonde, Finset.prod_ne_zero_iff]
  intro i _
  rw [Finset.prod_ne_zero_iff]
  intro j hj
  simp only [Finset.mem_Ioi] at hj
  have hlt : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hj
  intro hsub
  have : ((j.val + 1 : ℕ) : ℝ) = ((i.val + 1 : ℕ) : ℝ) := sub_eq_zero.mp hsub
  push_cast at this
  linarith

/-- Universal inverse Vandermonde weights $\alpha_{j, a} := (V^{-1})_{j, a} \in \mathbb{R}$. -/
noncomputable def vandermondeWeights (d₀ : ℕ) : Matrix (Fin (d₀ + 1)) (Fin (d₀ + 1)) ℝ :=
  (natVandermonde d₀)⁻¹

/-- Exact orthogonality: $\sum_a \alpha_{j, a} (a + 1)^i = \delta_{j, i}$. -/
theorem vandermondeWeights_mul (d₀ : ℕ) (j i : Fin (d₀ + 1)) :
    ∑ a : Fin (d₀ + 1), vandermondeWeights d₀ j a * ((a.val + 1 : ℕ) : ℝ) ^ i.val =
      if j = i then 1 else 0 := by
  have hunit : IsUnit (natVandermonde d₀).det := isUnit_iff_ne_zero.mpr (natVandermonde_det_ne_zero d₀)
  have hinv : vandermondeWeights d₀ * natVandermonde d₀ = 1 :=
    Matrix.nonsing_inv_mul (natVandermonde d₀) hunit
  have hentry := congrArg (fun M => M j i) hinv
  simpa [Matrix.mul_apply, Matrix.one_apply, natVandermonde, Matrix.vandermonde_apply] using hentry

private def ofRealRingHom : ℝ →+* ℂ where
  toFun := Complex.ofReal
  map_one' := Complex.ofReal_one
  map_mul' := Complex.ofReal_mul
  map_zero' := Complex.ofReal_zero
  map_add' := Complex.ofReal_add

/-- **1D Vandermonde Polynomial Coefficient Extraction:**
    $c_j = S^{-j} \sum_a \alpha_{j, a} \sum_i c_i ((a + 1) S)^i$. -/
theorem vandermonde_extract_1d (d₀ : ℕ) {S : ℝ} (hS : S ≠ 0) (c : Fin (d₀ + 1) → ℂ)
    (j : Fin (d₀ + 1)) :
    c j = ((S : ℂ) ^ j.val)⁻¹ *
      ∑ a : Fin (d₀ + 1), (vandermondeWeights d₀ j a : ℂ) *
        ∑ i : Fin (d₀ + 1), c i * ((((a.val + 1 : ℕ) : ℝ) * S : ℝ) : ℂ) ^ i.val := by
  have hS_c : (S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS
  have hswap :
      (∑ a : Fin (d₀ + 1), (vandermondeWeights d₀ j a : ℂ) *
        ∑ i : Fin (d₀ + 1), c i * ((((a.val + 1 : ℕ) : ℝ) * S : ℝ) : ℂ) ^ i.val) =
      ∑ i : Fin (d₀ + 1), c i * (S : ℂ) ^ i.val *
        ((∑ a : Fin (d₀ + 1), vandermondeWeights d₀ j a * ((a.val + 1 : ℕ) : ℝ) ^ i.val : ℝ) : ℂ) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show ((∑ a : Fin (d₀ + 1), vandermondeWeights d₀ j a * ((a.val + 1 : ℕ) : ℝ) ^ i.val : ℝ) : ℂ) =
      ∑ a : Fin (d₀ + 1), ((vandermondeWeights d₀ j a * ((a.val + 1 : ℕ) : ℝ) ^ i.val : ℝ) : ℂ) from
      map_sum ofRealRingHom _ _]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    push_cast; rw [mul_pow]; ring
  rw [hswap]
  have hcollapse :
      (∑ i : Fin (d₀ + 1), c i * (S : ℂ) ^ i.val *
        ((∑ a : Fin (d₀ + 1), vandermondeWeights d₀ j a * ((a.val + 1 : ℕ) : ℝ) ^ i.val : ℝ) : ℂ)) =
      c j * (S : ℂ) ^ j.val := by
    have hterm : ∀ i : Fin (d₀ + 1),
        c i * (S : ℂ) ^ i.val *
          ((∑ a : Fin (d₀ + 1), vandermondeWeights d₀ j a * ((a.val + 1 : ℕ) : ℝ) ^ i.val : ℝ) : ℂ) =
        if j = i then c j * (S : ℂ) ^ j.val else 0 := by
      intro i; rw [vandermondeWeights_mul d₀ j i]
      split_ifs with h
      · subst h; simp
      · simp
    simp_rw [hterm]; simp
  rw [hcollapse]
  have hpow_ne : (S : ℂ) ^ j.val ≠ 0 := pow_ne_zero j.val hS_c
  field_simp [hpow_ne]

/-- **Multi-Index Tensor-Product Vandermonde Extraction (Theorem 5.1 Step A, eq. 5.3):**
    Extracts every multi-index polynomial coefficient $c_{\mathbf{j}}$ across $k$ variables
    using fixed weights $\alpha_{\mathbf{j}, \mathbf{a}} = \prod_r \alpha_{j_r, a_r} M_r^{-j_r}$. -/
theorem vandermonde_extract_multi (d₀ k : ℕ) (M : Fin k → ℝ) (hM : ∀ r, M r ≠ 0)
    {S : ℝ} (hS : S ≠ 0)
    (c : (Fin k → Fin (d₀ + 1)) → ℂ) (j : Fin k → Fin (d₀ + 1)) :
    c j = ((S : ℂ) ^ (∑ r : Fin k, (j r).val))⁻¹ *
      ∑ a : Fin k → Fin (d₀ + 1),
        ((∏ r : Fin k, vandermondeWeights d₀ (j r) (a r) * ((M r) ^ (j r).val)⁻¹ : ℝ) : ℂ) *
        ∑ i : Fin k → Fin (d₀ + 1),
          c i * ∏ r : Fin k, ((((a r).val + 1 : ℕ) : ℝ) * M r * S : ℂ) ^ (i r).val := by
  have hS_c : (S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS
  have hswap :
      (∑ a : Fin k → Fin (d₀ + 1),
        ((∏ r : Fin k, vandermondeWeights d₀ (j r) (a r) * ((M r) ^ (j r).val)⁻¹ : ℝ) : ℂ) *
        ∑ i : Fin k → Fin (d₀ + 1),
          c i * ∏ r : Fin k, ((((a r).val + 1 : ℕ) : ℝ) * M r * S : ℂ) ^ (i r).val) =
      ∑ i : Fin k → Fin (d₀ + 1), c i *
        ∏ r : Fin k, ((M r : ℂ) ^ (j r).val)⁻¹ * (M r : ℂ) ^ (i r).val * (S : ℂ) ^ (i r).val *
          ((∑ ar : Fin (d₀ + 1), vandermondeWeights d₀ (j r) ar * ((ar.val + 1 : ℕ) : ℝ) ^ (i r).val : ℝ) : ℂ) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hprod_sum :
        (∏ r : Fin k, ((M r : ℂ) ^ (j r).val)⁻¹ * (M r : ℂ) ^ (i r).val * (S : ℂ) ^ (i r).val *
          ((∑ ar : Fin (d₀ + 1), vandermondeWeights d₀ (j r) ar * ((ar.val + 1 : ℕ) : ℝ) ^ (i r).val : ℝ) : ℂ)) =
        ∑ a : Fin k → Fin (d₀ + 1),
          ∏ r : Fin k, ((M r : ℂ) ^ (j r).val)⁻¹ * (M r : ℂ) ^ (i r).val * (S : ℂ) ^ (i r).val *
            ((vandermondeWeights d₀ (j r) (a r) * (((a r).val + 1 : ℕ) : ℝ) ^ (i r).val : ℝ) : ℂ) := by
      have hpush : ∀ r : Fin k,
          ((M r : ℂ) ^ (j r).val)⁻¹ * (M r : ℂ) ^ (i r).val * (S : ℂ) ^ (i r).val *
            ((∑ ar : Fin (d₀ + 1), vandermondeWeights d₀ (j r) ar * ((ar.val + 1 : ℕ) : ℝ) ^ (i r).val : ℝ) : ℂ) =
          ∑ ar : Fin (d₀ + 1),
            ((M r : ℂ) ^ (j r).val)⁻¹ * (M r : ℂ) ^ (i r).val * (S : ℂ) ^ (i r).val *
              ((vandermondeWeights d₀ (j r) ar * ((ar.val + 1 : ℕ) : ℝ) ^ (i r).val : ℝ) : ℂ) := by
        intro r
        rw [show ((∑ ar : Fin (d₀ + 1), vandermondeWeights d₀ (j r) ar * ((ar.val + 1 : ℕ) : ℝ) ^ (i r).val : ℝ) : ℂ) =
          ∑ ar : Fin (d₀ + 1), ((vandermondeWeights d₀ (j r) ar * ((ar.val + 1 : ℕ) : ℝ) ^ (i r).val : ℝ) : ℂ) from
          map_sum ofRealRingHom _ _]
        rw [Finset.mul_sum]
      simp_rw [hpush]; exact Fintype.prod_sum _
    rw [hprod_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hofRealProd :
        ((∏ r : Fin k, vandermondeWeights d₀ (j r) (a r) * ((M r) ^ (j r).val)⁻¹ : ℝ) : ℂ) =
        ∏ r : Fin k, ((vandermondeWeights d₀ (j r) (a r) * ((M r) ^ (j r).val)⁻¹ : ℝ) : ℂ) :=
      map_prod ofRealRingHom _ _
    rw [hofRealProd, ← mul_assoc, mul_comm _ (c i), mul_assoc, ← Finset.prod_mul_distrib]
    congr 1; refine Finset.prod_congr rfl fun r _ => ?_
    push_cast; rw [mul_pow, mul_pow]; ring
  rw [hswap]
  have hcollapse :
      (∑ i : Fin k → Fin (d₀ + 1), c i *
        ∏ r : Fin k, ((M r : ℂ) ^ (j r).val)⁻¹ * (M r : ℂ) ^ (i r).val * (S : ℂ) ^ (i r).val *
          ((∑ ar : Fin (d₀ + 1), vandermondeWeights d₀ (j r) ar * ((ar.val + 1 : ℕ) : ℝ) ^ (i r).val : ℝ) : ℂ)) =
      c j * (S : ℂ) ^ (∑ r : Fin k, (j r).val) := by
    have hterm : ∀ i : Fin k → Fin (d₀ + 1),
        c i * (∏ r : Fin k, ((M r : ℂ) ^ (j r).val)⁻¹ * (M r : ℂ) ^ (i r).val * (S : ℂ) ^ (i r).val *
          ((∑ ar : Fin (d₀ + 1), vandermondeWeights d₀ (j r) ar * ((ar.val + 1 : ℕ) : ℝ) ^ (i r).val : ℝ) : ℂ)) =
        if j = i then c j * (S : ℂ) ^ (∑ r : Fin k, (j r).val) else 0 := by
      intro i; by_cases hji : j = i
      · subst hji; simp only [↓reduceIte]; congr 1
        rw [← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun r _ => ?_
        rw [vandermondeWeights_mul d₀ (j r) (j r), if_pos rfl]
        have hMr_ne : (M r : ℂ) ^ (j r).val ≠ 0 :=
          pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (hM r))
        simp [inv_mul_cancel₀ hMr_ne]
      · rw [if_neg hji]
        have hex : ∃ r : Fin k, j r ≠ i r := by
          by_contra hall; push Not at hall; exact hji (funext hall)
        rcases hex with ⟨r₀, hr₀⟩
        have hzero : ∏ r : Fin k, ((M r : ℂ) ^ (j r).val)⁻¹ * (M r : ℂ) ^ (i r).val * (S : ℂ) ^ (i r).val *
            ((∑ ar : Fin (d₀ + 1), vandermondeWeights d₀ (j r) ar * ((ar.val + 1 : ℕ) : ℝ) ^ (i r).val : ℝ) : ℂ) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ r₀) (by rw [vandermondeWeights_mul d₀ (j r₀) (i r₀), if_neg hr₀]; simp)
        rw [hzero, mul_zero]
    simp_rw [hterm]; simp
  rw [hcollapse]
  have hpow_ne : (S : ℂ) ^ (∑ r : Fin k, (j r).val) ≠ 0 := pow_ne_zero _ hS_c
  field_simp [hpow_ne]

/-- **Theorem 5.1 Step A (Dummy-Scale Separation):**
    With $M := 4(d_0 + 2)$ and $\widetilde{\Lambda}_r^{(s)} = (a_r + 1) M^{k - r} (3 R_s)$,
    consecutive dummy scales and the bottom dummy scale differ by at least $9 R_s$. -/
theorem dummy_scale_gaps (d₀ k : ℕ) {R_s : ℝ} (hRs : 0 < R_s)
    (a : Fin k → Fin (d₀ + 1)) :
    let M : ℝ := (4 * (d₀ + 2) : ℕ)
    let L : Fin k → ℝ := fun r => ((a r).val + 1 : ℕ) * M ^ (k - r.val) * (3 * R_s)
    (∀ r : Fin k, (h : r.val + 1 < k) → 9 * R_s ≤ L r - L ⟨r.val + 1, h⟩) ∧
    (∀ r : Fin k, 9 * R_s ≤ L r - 3 * R_s) := by
  intro M L
  have hM_ge8 : (8 : ℝ) ≤ M := by
    show (8 : ℝ) ≤ ((4 * (d₀ + 2) : ℕ) : ℝ)
    exact_mod_cast (by omega : 8 ≤ 4 * (d₀ + 2))
  have hM_pos : 1 ≤ M := by linarith
  constructor
  · intro r hr; dsimp only [L]
    have hexp : k - r.val = (k - (r.val + 1)) + 1 := by omega
    rw [hexp, pow_succ]
    have ha_lo : (1 : ℝ) ≤ ((a r).val + 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ (a r).val + 1)
    have ha_hi : (((a ⟨r.val + 1, hr⟩).val + 1 : ℕ) : ℝ) ≤ (d₀ + 1 : ℝ) := by
      have := (a ⟨r.val + 1, hr⟩).isLt
      exact_mod_cast (by omega : (a ⟨r.val + 1, hr⟩).val + 1 ≤ d₀ + 1)
    have hpow_ge : (1 : ℝ) ≤ M ^ (k - (r.val + 1)) := one_le_pow₀ hM_pos
    have hM_val : M = 4 * (d₀ : ℝ) + 8 := by simp only [M]; push_cast; ring
    have hdiff_coef : (3 : ℝ) ≤ ((a r).val + 1 : ℕ) * M - ((a ⟨r.val + 1, hr⟩).val + 1 : ℕ) := by
      have : M ≤ ((a r).val + 1 : ℕ) * M := le_mul_of_one_le_left (by linarith) ha_lo
      linarith
    have hfac :
        ((a r).val + 1 : ℕ) * (M ^ (k - (r.val + 1)) * M) * (3 * R_s) -
        ((a ⟨r.val + 1, hr⟩).val + 1 : ℕ) * M ^ (k - (r.val + 1)) * (3 * R_s) =
        (((a r).val + 1 : ℕ) * M - ((a ⟨r.val + 1, hr⟩).val + 1 : ℕ)) *
          M ^ (k - (r.val + 1)) * (3 * R_s) := by ring
    rw [hfac]
    have h1 : 3 * 1 ≤ (((a r).val + 1 : ℕ) * M - ((a ⟨r.val + 1, hr⟩).val + 1 : ℕ)) * M ^ (k - (r.val + 1)) :=
      mul_le_mul hdiff_coef hpow_ge (by norm_num) (by linarith)
    nlinarith
  · intro r; dsimp only [L]
    have ha_lo : (1 : ℝ) ≤ ((a r).val + 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ (a r).val + 1)
    have hge1 : 1 ≤ k - r.val := by have := r.isLt; omega
    have hpow_ge8 : (8 : ℝ) ≤ M ^ (k - r.val) := by
      have h1 : M ^ 1 ≤ M ^ (k - r.val) := pow_le_pow_right₀ hM_pos hge1
      rw [pow_one] at h1; linarith
    have hprod : (8 : ℝ) ≤ ((a r).val + 1 : ℕ) * M ^ (k - r.val) := by
      have := mul_le_mul ha_lo hpow_ge8 (by norm_num) (by linarith)
      linarith
    nlinarith

end Hereditary

end ZerbiniFOLD


