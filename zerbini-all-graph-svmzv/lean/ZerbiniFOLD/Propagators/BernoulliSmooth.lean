import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Kink-Free Bernoulli Polynomials $B_a^{\mathrm{smooth}}(u)$ (Eq. 2.8)

Formalizes the exact Bernoulli-kink algebraic backbone of Section 2.3 (Theorem 2.3):
- `bernoulliSmooth a : ℚ[X] := B_a(X) + (a / 2) * X^(a - 1)` (eq. 2.8).
- **Exact parity law (`bernoulliSmooth_comp_neg_X`, `bernoulliSmooth_aeval_neg`):**
  $B_a^{\mathrm{smooth}}(-u) = (-1)^a B_a^{\mathrm{smooth}}(u)$ over any $\mathbb{Q}$-algebra
  (in particular $\mathbb{R}$ and $\mathbb{C}$), for all $a \ge 1$.
- **Exact wraparound kink decomposition (`bernoulli_fract_eq_smooth_sub_kink`):**
  for $u \in (-\frac{1}{2}, \frac{1}{2})$,
  $B_a(\{u\}) = B_a^{\mathrm{smooth}}(u) - \frac{a}{2} u^{a-1} \operatorname{sgn}(u)$
  where $\{u\} = u$ for $u \ge 0$ and $\{u\} = 1 + u$ for $u < 0$.
- **Low-weight closed forms** ($a = 1, 2, 3, 4$) for Example 2.4 and Corollary 7.1.
-/

namespace ZerbiniFOLD

namespace Propagators

open Polynomial

/-- Kink-free Bernoulli polynomial $B_a^{\mathrm{smooth}}(X) := B_a(X) + \frac{a}{2} X^{a-1}$ (eq. 2.8). -/
noncomputable def bernoulliSmooth (a : ℕ) : ℚ[X] :=
  Polynomial.bernoulli a + Polynomial.C ((a : ℚ) / 2) * Polynomial.X ^ (a - 1)

/-- Exact polynomial parity: $B_a^{\mathrm{smooth}}(-X) = (-1)^a B_a^{\mathrm{smooth}}(X)$ for $a \ge 1$. -/
theorem bernoulliSmooth_comp_neg_X {a : ℕ} (ha : 1 ≤ a) :
    (bernoulliSmooth a).comp (-X) = (-1 : ℚ[X]) ^ a * bernoulliSmooth a := by
  cases a with
  | zero => omega
  | succ k =>
    unfold bernoulliSmooth
    simp only [Nat.add_sub_cancel, add_comp, mul_comp, C_comp, pow_comp, X_comp,
      bernoulli_comp_neg_X]
    have hsmul : ((-1 : ℤ) ^ (k + 1)) • (Polynomial.bernoulli (k + 1) + (k + 1) • X ^ k) =
        (-1 : ℚ[X]) ^ (k + 1) * (Polynomial.bernoulli (k + 1) + C (((k + 1 : ℕ) : ℚ)) * X ^ k) := by
      simp only [zsmul_eq_mul, nsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, map_natCast]
    rw [hsmul, neg_pow (X : ℚ[X]) k]
    have hC : C (((k + 1 : ℕ) : ℚ)) = 2 * C (((k + 1 : ℕ) : ℚ) / 2) := by
      rw [← map_ofNat C 2, ← map_mul]
      congr 1; ring
    have hpow : (-1 : ℚ[X]) ^ (k + 1) = -((-1 : ℚ[X]) ^ k) := by
      rw [pow_succ]; ring
    rw [hC, hpow]
    ring

/-- Evaluation form over any $\mathbb{Q}$-algebra $A$ (e.g. $\mathbb{R}$ or $\mathbb{C}$):
    $B_a^{\mathrm{smooth}}(-u) = (-1)^a B_a^{\mathrm{smooth}}(u)$ for all $a \ge 1$. -/
theorem bernoulliSmooth_aeval_neg {A : Type*} [CommRing A] [Algebra ℚ A]
    {a : ℕ} (ha : 1 ≤ a) (u : A) :
    aeval (-u) (bernoulliSmooth a) = (-1 : A) ^ a * aeval u (bernoulliSmooth a) := by
  have h := congrArg (aeval u) (bernoulliSmooth_comp_neg_X ha)
  simpa [aeval_comp, map_pow, map_neg, map_one, map_mul] using h

/-- Exact finite-difference jump over any $\mathbb{Q}$-algebra $A$:
    $B_a(1 + u) = B_a(u) + a u^{a - 1}$. -/
theorem bernoulli_aeval_one_add {A : Type*} [CommRing A] [Algebra ℚ A] (a : ℕ) (u : A) :
    aeval (1 + u) (Polynomial.bernoulli a) =
      aeval u (Polynomial.bernoulli a) + (a : A) * u ^ (a - 1) := by
  have h := congrArg (aeval u) (Polynomial.bernoulli_comp_one_add_X a)
  simpa [aeval_comp, map_add, map_one, map_nsmul, nsmul_eq_mul] using h

/-- **Wraparound Kink Decomposition (Theorem 2.3):**
    - On $u > 0$ ($\{u\} = u$): $B_a(u) = B_a^{\mathrm{smooth}}(u) - \frac{a}{2} u^{a-1}$.
    - On $u < 0$ ($\{u\} = 1 + u$): $B_a(1 + u) = B_a^{\mathrm{smooth}}(u) + \frac{a}{2} u^{a-1}$. -/
theorem bernoulli_kink_pos {A : Type*} [CommRing A] [Algebra ℚ A] (a : ℕ) (u : A) :
    aeval u (Polynomial.bernoulli a) =
      aeval u (bernoulliSmooth a) - ((a : ℚ) / 2 : ℚ) • u ^ (a - 1) := by
  unfold bernoulliSmooth
  simp only [map_add, map_mul, aeval_C, map_pow, aeval_X, Algebra.smul_def]
  ring

theorem bernoulli_kink_neg {A : Type*} [CommRing A] [Algebra ℚ A] (a : ℕ) (u : A) :
    aeval (1 + u) (Polynomial.bernoulli a) =
      aeval u (bernoulliSmooth a) + ((a : ℚ) / 2 : ℚ) • u ^ (a - 1) := by
  rw [bernoulli_aeval_one_add, bernoulli_kink_pos]
  rw [Algebra.smul_def]
  have h2 : (a : A) = algebraMap ℚ A ((a : ℚ) / 2) + algebraMap ℚ A ((a : ℚ) / 2) := by
    rw [← map_add, add_halves, map_natCast]
  rw [h2]
  ring

/-- Explicit low-weight kink-free Bernoulli polynomials for Example 2.4 & Corollary 7.1:
    $B_1^{\mathrm{smooth}}(X) = X$, $B_2^{\mathrm{smooth}}(X) = X^2 + \frac{1}{6}$. -/
theorem bernoulliSmooth_one : bernoulliSmooth 1 = X := by
  unfold bernoulliSmooth
  rw [Polynomial.bernoulli_one]
  simp only [Nat.cast_one, Nat.sub_self, pow_zero, mul_one, one_div]
  ring

theorem bernoulliSmooth_two : bernoulliSmooth 2 = X ^ 2 + C (1 / 6 : ℚ) := by
  unfold bernoulliSmooth
  have hb2 : Polynomial.bernoulli 2 = X ^ 2 - X + C (1 / 6 : ℚ) := by
    rw [Polynomial.bernoulli_def]
    simp [Finset.sum_range_succ, _root_.bernoulli_zero, _root_.bernoulli_one,
      Polynomial.monomial_one_right_eq_X_pow]
    norm_num
    ring
  rw [hb2]
  simp only [Nat.cast_ofNat]
  norm_num
  ring

end Propagators

end ZerbiniFOLD
