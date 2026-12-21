import ZerbiniFOLD.Partition.BellBijection
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Theorem 6.3 (Step 1): Clusterwise Real Lift, Seam-Safe $x$-Shear Cancellation, & $\pi$-Cancellation

Formalizes **Step 1 & Step 4 of Theorem 6.3** 100% from Mathlib (0 `sorry`, 0 external axioms):
1. **Clusterwise Real Lift (`clusterLift_u_diff_int`):**
   Given anchor $t_a$ and member $t_v$ with short signed displacement $s_v$ satisfying
   $t_v - (t_a + s_v) = 2 k_v T$ ($k_v \in \mathbb{Z}$, supplied by Lemma 6.1), the lifted
   coordinate $\widehat{u}_v := (t_a + s_v)/(2T)$ satisfies $\widehat{u}_v - t_v/(2T) = -k_v \in \mathbb{Z}$
   identically — even when the cluster straddles the $t = \pm T$ branch cut.
2. **Seam-Safe $x$-Shear Cancellation (`seam_safe_ratio_eq`):**
   Setting $\widehat{v}_v := v_v + x \widehat{u}_v$, $\tilde{v}_v := \widehat{v}_v - \widehat{v}_a$,
   and $\tilde{w}_v := \exp(-s_v + 2\pi i \tilde{v}_v)$, every intra-cluster edge $(i, j)$ satisfies
   $$w^{(x)}(\widehat{u}_i - \widehat{u}_j, v_i - v_j) = \frac{\tilde{w}_i}{\tilde{w}_j}$$
   identically for ALL $x \in \mathbb{R}$ and $T > 0$, eliminating $x$ identically across the seam!
3. **Exact $\pi$-Power Cancellation (`pi_power_cancellation`):**
   For $y = T / \pi$, $(y / \pi)^A \cdot \pi^{2A} = T^A$.
-/

namespace ZerbiniFOLD

namespace Main

/-- Complex cusp coordinate $w^{(x)}(u, v; T) := \exp(-2 T u + 2\pi i (v + x u))$. -/
noncomputable def wCoord (T x u v : ℝ) : ℂ :=
  Complex.exp ((-(2 * T * u) : ℂ) + (2 * Real.pi * (v + x * u) : ℝ) * Complex.I)

/-- Relative cluster coordinate $\tilde{w}(s, \tilde{v}) := \exp(-s + 2\pi i \tilde{v})$. -/
noncomputable def relWCoord (s vtilde : ℝ) : ℂ :=
  Complex.exp (-(s : ℂ) + (2 * Real.pi * vtilde : ℝ) * Complex.I)

/-- **Theorem 6.3 Step 1 (Integer Torus Shift Across the Seam):**
    If $t_v - (t_a + s_v) = 2 k T$ ($k \in \mathbb{Z}$, $T \neq 0$), then
    $\widehat{u}_v := (t_a + s_v) / (2T)$ differs from $u_v := t_v / (2T)$ by the exact integer $-k$. -/
theorem clusterLift_u_diff_int {T t_a t_v s_v : ℝ} {k : ℤ} (hT : T ≠ 0)
    (hdisp : t_v - (t_a + s_v) = (k : ℝ) * (2 * T)) :
    (t_a + s_v) / (2 * T) - t_v / (2 * T) = (-k : ℤ) := by
  have h2T : 2 * T ≠ 0 := mul_ne_zero two_ne_zero hT
  rw [← sub_div]
  have hnum : t_a + s_v - t_v = -((k : ℝ) * (2 * T)) := by linarith
  rw [hnum, Int.cast_neg]
  field_simp [h2T]

/-- **Theorem 6.3 Step 1 (Exact Seam-Safe $x$-Shear Cancellation):**
    For any $i, j$ in the same cluster anchored at $(t_a, v_a)$ with real lifts
    $\widehat{t}_i = t_a + s_i$, $\widehat{t}_j = t_a + s_j$, $\widehat{u}_v = \widehat{t}_v / (2T)$,
    lifted shears $\widehat{v}_v = v_v + x \widehat{u}_v$, and relative angles
    $\tilde{v}_v = \widehat{v}_v - \widehat{v}_a$, the exact cusp coordinate of the intra-cluster
    difference equals the $x$-independent ratio $\tilde{w}_i / \tilde{w}_j$ identically! -/
theorem seam_safe_ratio_eq {T x t_a v_a s_i s_j v_i v_j : ℝ} (hT : T ≠ 0) :
    let u_hat_i := (t_a + s_i) / (2 * T)
    let u_hat_j := (t_a + s_j) / (2 * T)
    let u_hat_a := t_a / (2 * T)
    let v_hat_i := v_i + x * u_hat_i
    let v_hat_j := v_j + x * u_hat_j
    let v_hat_a := v_a + x * u_hat_a
    wCoord T x (u_hat_i - u_hat_j) (v_i - v_j) =
      relWCoord s_i (v_hat_i - v_hat_a) / relWCoord s_j (v_hat_j - v_hat_a) := by
  intro u_hat_i u_hat_j u_hat_a v_hat_i v_hat_j v_hat_a
  unfold wCoord relWCoord
  rw [← Complex.exp_sub]
  congr 1
  have h2T : 2 * T ≠ 0 := mul_ne_zero two_ne_zero hT
  have ht_diff : 2 * T * (u_hat_i - u_hat_j) = s_i - s_j := by
    simp only [u_hat_i, u_hat_j]
    field_simp [h2T]
    ring
  have ht_diff_c : (2 : ℂ) * (T : ℂ) * ((u_hat_i - u_hat_j : ℝ) : ℂ) = (s_i : ℂ) - (s_j : ℂ) := by
    exact_mod_cast ht_diff
  have hv_diff : (v_i - v_j) + x * (u_hat_i - u_hat_j) = (v_hat_i - v_hat_a) - (v_hat_j - v_hat_a) := by
    simp only [v_hat_i, v_hat_j, v_hat_a]; ring
  rw [ht_diff_c, hv_diff]
  push_cast
  ring

/-- **Theorem 6.3 Step 4 (Exact $\pi$-Power Cancellation):**
    For any balanced MGF of weight $(A, A)$ at $y = T / \pi$,
    $(y / \pi)^A \cdot \pi^{2A} = T^A$ identically! -/
theorem pi_power_cancellation (T : ℝ) (A : ℕ) :
    ((T / Real.pi) / Real.pi : ℂ) ^ A * ((Real.pi : ℂ) ^ (2 * A)) = (T : ℂ) ^ A := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [pow_mul, ← mul_pow]
  congr 1
  field_simp [hpi]

end Main

end ZerbiniFOLD
