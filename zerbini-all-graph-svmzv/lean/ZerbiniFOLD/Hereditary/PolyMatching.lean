import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Theorem 5.1 (Step C): Dyadic-Shell Overlap Matching, Telescoping Decay, & Polynomial Uniqueness

Formalizes **Step C of Theorem 5.1** 100% from Mathlib (0 `sorry`, 0 external axioms):
1. `dyadic_gap_identity`: $R_q - \Lambda_{\mathrm{next}} = (R_s - \Lambda_{\mathrm{next}}) + (2^{q-s}-1) R_s$.
2. `dyadic_term_geometric_bound`: exact geometric decay factor $(2^D e^{-c\Lambda})^s$ on dyadic shells.
3. `poly_eq_zero_of_tendsto_zero`: every polynomial $P \in \mathbb{R}[X]$ with $|P(r)| \to 0$ as
   $r \to \infty$ vanishes identically (giving uniqueness of the asymptotic polynomial on $[\Lambda_k, \infty)$).
-/

namespace ZerbiniFOLD

namespace Hereditary

open Polynomial

/-- **Theorem 5.1 Step C (Exact Dyadic Gap Identity):**
    With $R_s = 2^s \Lambda$, for all $q \ge s$,
    $R_q - \Lambda_{\mathrm{next}} = (R_s - \Lambda_{\mathrm{next}}) + (2^{q - s} - 1) R_s$. -/
theorem dyadic_gap_identity (Λ Λ_next : ℝ) {s q : ℕ} (hsq : s ≤ q) :
    (2 : ℝ) ^ q * Λ - Λ_next =
      ((2 : ℝ) ^ s * Λ - Λ_next) + ((2 : ℝ) ^ (q - s) - 1) * ((2 : ℝ) ^ s * Λ) := by
  have hpow : (2 : ℝ) ^ q = (2 : ℝ) ^ (q - s) * (2 : ℝ) ^ s := by
    rw [← pow_add, Nat.sub_add_cancel hsq]
  rw [hpow]; ring

/-- Elementary inequality $s \le 2^s - 1$ for all $s \in \mathbb{N}$ over $\mathbb{R}$. -/
theorem nat_le_two_pow_sub_one (s : ℕ) : (s : ℝ) ≤ (2 : ℝ) ^ s - 1 := by
  induction s with
  | zero => norm_num
  | succ k ih =>
    push_cast [pow_succ]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    linarith

/-- **Dyadic Geometric Decay Factor (Theorem 5.1 Step C):**
    $(1 + 2^s \Lambda)^D e^{-c(2^s \Lambda - \Lambda_{\mathrm{next}})}
      \le (1 + \Lambda)^D e^{-c(\Lambda - \Lambda_{\mathrm{next}})} \cdot \bigl(2^D e^{-c \Lambda}\bigr)^s$. -/
theorem dyadic_term_geometric_bound {c Λ Λ_next : ℝ} (hc : 0 < c) (hΛ : 1 ≤ Λ)
    (D s : ℕ) :
    (1 + (2 : ℝ) ^ s * Λ) ^ D * Real.exp (-c * ((2 : ℝ) ^ s * Λ - Λ_next)) ≤
      (1 + Λ) ^ D * Real.exp (-c * (Λ - Λ_next)) * ((2 : ℝ) ^ D * Real.exp (-c * Λ)) ^ s := by
  have hpoly : 1 + (2 : ℝ) ^ s * Λ ≤ (2 : ℝ) ^ s * (1 + Λ) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ s := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    nlinarith
  have hpoly_pow : (1 + (2 : ℝ) ^ s * Λ) ^ D ≤ ((2 : ℝ) ^ D) ^ s * (1 + Λ) ^ D := by
    have h1 := pow_le_pow_left₀ (by positivity) hpoly D
    rw [mul_pow, ← pow_mul, mul_comm s D, pow_mul] at h1; exact h1
  have hgap : (2 : ℝ) ^ s * Λ - Λ_next = (Λ - Λ_next) + ((2 : ℝ) ^ s - 1) * Λ := by ring
  have hs_le : (s : ℝ) * Λ ≤ ((2 : ℝ) ^ s - 1) * Λ :=
    mul_le_mul_of_nonneg_right (nat_le_two_pow_sub_one s) (by linarith)
  have hexp : Real.exp (-c * ((2 : ℝ) ^ s * Λ - Λ_next)) ≤
      Real.exp (-c * (Λ - Λ_next)) * (Real.exp (-c * Λ)) ^ s := by
    rw [hgap, ← Real.exp_natCast_mul, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  rw [mul_pow]
  have h1 := mul_le_mul hpoly_pow hexp (by positivity) (by positivity)
  linarith [show ((2 : ℝ) ^ D) ^ s * (1 + Λ) ^ D *
      (Real.exp (-c * (Λ - Λ_next)) * Real.exp (-c * Λ) ^ s) =
      (1 + Λ) ^ D * Real.exp (-c * (Λ - Λ_next)) *
        (((2 : ℝ) ^ D) ^ s * Real.exp (-c * Λ) ^ s) by ring]

/-- **Uniqueness of Asymptotic Polynomial (Theorem 5.1 Step C):**
    If a polynomial $P \in \mathbb{R}[X]$ satisfies $|P(r)| \to 0$ as $r \to \infty$,
    then $P = 0$ identically. -/
theorem poly_eq_zero_of_tendsto_zero {P : ℝ[X]}
    (hlim : ∀ ε > 0, ∃ R₀ : ℝ, ∀ r ≥ R₀, |P.eval r| < ε) :
    P = 0 := by
  by_contra hne
  set n := P.natDegree
  set a := P.leadingCoeff
  have ha : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  let M : ℝ := ∑ i ∈ Finset.range n, |P.coeff i|
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rcases hlim (|a| / 2) (by linarith) with ⟨R₀, hR₀⟩
  set r : ℝ := max (max R₀ 1) (2 * M / |a| + 1)
  have hr_R0 : R₀ ≤ r := le_trans (le_max_left _ _) (le_max_left _ _)
  have hr_1 : 1 ≤ r := le_trans (le_max_right _ _) (le_max_left _ _)
  have hr_big : 2 * M / |a| + 1 ≤ r := le_max_right _ _
  have hlt := hR₀ r hr_R0
  have heval : P.eval r = a * r ^ n + ∑ i ∈ Finset.range n, P.coeff i * r ^ i := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm]
    rfl
  have hlow : |∑ i ∈ Finset.range n, P.coeff i * r ^ i| ≤ M * r ^ (n - 1) := by
    calc
      |∑ i ∈ Finset.range n, P.coeff i * r ^ i|
          ≤ ∑ i ∈ Finset.range n, |P.coeff i * r ^ i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range n, |P.coeff i| * r ^ (n - 1) := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [abs_mul, abs_pow, abs_of_pos (by linarith : 0 < r)]
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            exact pow_le_pow_right₀ hr_1 (by have := Finset.mem_range.mp hi; omega)
      _ = M * r ^ (n - 1) := by rw [← Finset.sum_mul]
  have hge : |a| / 2 ≤ |P.eval r| := by
    cases hn : n with
    | zero =>
      rw [hn, Finset.range_zero, Finset.sum_empty, add_zero, pow_zero, mul_one] at heval
      rw [heval]; linarith
    | succ m =>
      rw [hn] at heval hlow
      have hr_pos : 0 < r := by linarith
      have hM_le : M ≤ (|a| / 2) * r := by
        have h1 : 2 * M / |a| ≤ r := by linarith
        have h2 := (div_le_iff₀ ha_pos).mp h1
        linarith
      have hpow_ge1 : 1 ≤ r ^ (m + 1) := one_le_pow₀ hr_1
      have hMrm : M * r ^ m ≤ (|a| / 2) * r ^ (m + 1) := by
        rw [pow_succ]
        have := mul_le_mul_of_nonneg_right hM_le (by positivity : 0 ≤ r ^ m)
        linarith
      have htri : |a * r ^ (m + 1)| - |∑ i ∈ Finset.range (m + 1), P.coeff i * r ^ i| ≤ |P.eval r| := by
        rw [heval]
        have := abs_sub_abs_le_abs_add (a * r ^ (m + 1)) (∑ i ∈ Finset.range (m + 1), P.coeff i * r ^ i)
        linarith
      rw [abs_mul, abs_pow, abs_of_pos hr_pos] at htri
      have hlow' : |∑ i ∈ Finset.range (m + 1), P.coeff i * r ^ i| ≤ M * r ^ m := by
        simpa [Nat.add_sub_cancel] using hlow
      have hhalf : |a| / 2 ≤ (|a| / 2) * r ^ (m + 1) := le_mul_of_one_le_right (by linarith) hpow_ge1
      linarith
  linarith

end Hereditary

end ZerbiniFOLD

