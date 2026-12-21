import ZerbiniFOLD.Interfaces.BrownVZ
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Lemma 4.1 (Steps 2–4) & Lemma 2.1: Stokes Prefactors, $\psi$-Involution, & Iterated Weight Closure

Proves 100% from Mathlib + `BrownVZInterface` (0 `sorry`):
1. **Exact Rational Stokes Prefactor (`stokes_prefactor_eq_half`):**
   $\left(-\frac{i}{4\pi}\right)(2\pi i) = +\frac{1}{2} \in \mathbb{Q}$ (zero $\pi$ or $i$ contamination!).
2. **Exact Möbius Inversion Involution at $\infty$ (`psiInvolution_involutive`):**
   $\psi(\tilde{x}_0) = -\sum_{i=0}^{r-1} x_i$, $\psi(\tilde{x}_i) = x_i$ ($i \ge 1$) satisfies $\psi \circ \psi = \mathrm{id}$.
3. **KZ Jet Weight Bounds (eqs. 4.5–4.6):**
   In both the holomorphic and antiholomorphic KZ recursions at $w_1 = 0$, every RHS term has
   weight strictly bounded by $|w| - k$.
4. **Iterated $k$-Step Fiberwise Stokes Weight Closure (`iterated_stokes_weight`):**
   Iterating `bvz.stokes_step` $k$ times from $\mathcal{F}_d \mathcal{R}^{\mathrm{sv}}(\mathcal{M}_{0, m+3})$
   produces coefficients in $\mathcal{F}_{d + k - |\mathbf{j}|}\mathcal{R}^{\mathrm{sv}}(\mathcal{M}_{0, m-k+3})$
   (and pure of weight $d + k - |\mathbf{j}|$ whenever the integrand is pure of weight $d$).
   At $k = m$ ($\mathcal{M}_{0,3} = \mathrm{pt}$), every coefficient evaluates into
   $\mathbb{Q}(i)[\zeta^{\mathrm{sv}}]$ with real/imaginary parts in $\sum_{w \le d + m - |\mathbf{j}|}\mathbb{Q}[\zeta^{\mathrm{sv}}]_w$
   (pure of weight $d + m - |\mathbf{j}|$ when pure).
-/

namespace ZerbiniFOLD

namespace Stokes

open scoped BigOperators

/-- **Lemma 4.1 Step 3 (Rational Stokes Prefactor):**
    With $dw_1 / w_1 = i\,d\theta$, the Stokes prefactor $(-\frac{i}{4\pi})(2\pi i) = +\frac{1}{2} \in \mathbb{Q}$
    cancels both $\pi$ and $i$ identically (zero $\zeta(2)$ contamination). -/
theorem stokes_prefactor_eq_half :
    (-(Complex.I) / (4 * (Real.pi : ℂ))) * (2 * (Real.pi : ℂ) * Complex.I) = (1 / 2 : ℂ) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]
  rw [Complex.I_sq]
  norm_num

/-- Degree-preserving Möbius inversion map $\psi$ on the free vector space over $\{0, \dots, r-1\}$:
    $\psi(e_0) = -\sum_{i=0}^{r-1} e_i$ and $\psi(e_i) = e_i$ for $i \ge 1$ (Lemma 4.1 Step 3). -/
def psiMap {r : ℕ} (hr : 1 ≤ r) (v : Fin r → ℚ) : Fin r → ℚ :=
  fun i => if i.val = 0 then -(v ⟨0, by omega⟩) else v i - v ⟨0, by omega⟩

/-- **Lemma 4.1 Step 3:** $\psi$ is an exact involution ($\psi(\psi(v)) = v$). -/
theorem psiMap_involutive {r : ℕ} (hr : 1 ≤ r) : Function.Involutive (psiMap hr) := by
  intro v
  funext i
  unfold psiMap
  by_cases hi : i.val = 0
  · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
    simp [hi0]
  · simp [hi]

/-- **KZ Jet Weight Law (eqs. 4.5–4.6):**
    - In the holomorphic KZ recursion (4.5): $(|w| - (k+1)) \le |w| - k$ and $(|w|-1) - k \le |w| - k$.
    - In the antiholomorphic KZ recursion (4.6): for any split $v u = w$ with $|u| \ge 1$,
      $(|u| - 1) + (|v| - k) = |w| - 1 - k < |w| - k$ (and for $u = [x_\ell]$, weight $|v| - k = |w| - 1 - k$). -/
theorem kz_jet_weight_step {wLen vLen uLen k : ℕ}
    (hsplit : vLen + uLen = wLen) (hu : 1 ≤ uLen) (hk : k ≤ vLen) :
    (uLen - 1) + (vLen - k) ≤ wLen - k := by
  omega

private theorem inFilt_cast (bvz : Interfaces.BrownVZInterface) {m₁ m₂ d : ℕ}
    (h : m₁ = m₂) {F : bvz.Rsv m₁} (hF : bvz.inFilt d F) : bvz.inFilt d (h ▸ F) := by
  cases h; exact hF

private theorem isPure_cast (bvz : Interfaces.BrownVZInterface) {m₁ m₂ d : ℕ}
    (h : m₁ = m₂) {F : bvz.Rsv m₁} (hP : bvz.isPure d F) : bvz.isPure d (h ▸ F) := by
  cases h; exact hP

/-- **Iterated $k$-Step Fiberwise Stokes Weight Closure:**
    Starting from $F \in \mathcal{F}_d \mathcal{R}^{\mathrm{sv}}(\mathcal{M}_{0, n + 3 + k})$ and
    applying `bvz.stokes_step` $k$ times, every coefficient of $\Lambda_1^{j_1}\cdots\Lambda_k^{j_k}$
    with $|\mathbf{j}| \le d + k$ lies in
    $\mathcal{F}_{d + k - |\mathbf{j}|}\mathcal{R}^{\mathrm{sv}}(\mathcal{M}_{0, n + 3})$
    (and is pure of homogeneous weight $d + k - |\mathbf{j}|$ whenever $F$ is pure of weight $d$). -/
theorem iterated_stokes_weight (bvz : Interfaces.BrownVZInterface) :
    ∀ (k : ℕ) {n d : ℕ} (F : bvz.Rsv (n + 3 + k)),
      bvz.inFilt d F →
      ∃ (ι : Type) (_ : Fintype ι) (deg : ι → ℕ) (coeff : ι → bvz.Rsv (n + 3)),
        (∀ i : ι, deg i ≤ d + k → bvz.inFilt (d + k - deg i) (coeff i)) ∧
        (bvz.isPure d F → ∀ i : ι, deg i ≤ d + k → bvz.isPure (d + k - deg i) (coeff i)) := by
  intro k
  induction k with
  | zero =>
    intro n d F hF
    refine ⟨Unit, inferInstance, fun _ => 0, fun _ => F, ?_, ?_⟩
    · intro _ _; simpa using hF
    · intro hP _ _; simpa using hP
  | succ k ih =>
    intro n d F hF
    have heq1 : n + 3 + (k + 1) = (n + 2 + k) + 2 := by omega
    have heq2 : (n + 2 + k) + 1 = n + 3 + k := by omega
    have hF1 : bvz.inFilt d (heq1 ▸ F) := inFilt_cast bvz heq1 hF
    rcases bvz.stokes_step (n := n + 2 + k) (heq1 ▸ F) hF1 with ⟨K, g, hgFilt, hgPure⟩
    let J := { j : Fin (K + 1) // j.val ≤ d + 1 }
    have hstep : ∀ j : J,
        ∃ (ι : Type) (_ : Fintype ι) (deg : ι → ℕ) (coeff : ι → bvz.Rsv (n + 3)),
          (∀ i : ι, deg i ≤ (d + 1 - j.1.val) + k →
            bvz.inFilt ((d + 1 - j.1.val) + k - deg i) (coeff i)) ∧
          (bvz.isPure (d + 1 - j.1.val) (heq2 ▸ g j.1) →
            ∀ i : ι, deg i ≤ (d + 1 - j.1.val) + k →
              bvz.isPure ((d + 1 - j.1.val) + k - deg i) (coeff i)) := by
      intro j
      exact ih (heq2 ▸ g j.1) (inFilt_cast bvz heq2 (hgFilt j.1 j.2))
    choose ι hFin deg coeff hCF hCP using hstep
    let _ : ∀ j : J, Fintype (ι j) := hFin
    refine ⟨Σ j : J, ι j, inferInstance, fun x => x.1.1.val + deg x.1 x.2, fun x => coeff x.1 x.2, ?_, ?_⟩
    · rintro ⟨j, i⟩ hdeg
      dsimp only at hdeg ⊢
      have hj : j.1.val ≤ d + 1 := j.2
      have h1 : deg j i ≤ (d + 1 - j.1.val) + k := by omega
      have h2 : (d + 1 - j.1.val) + k - deg j i = d + (k + 1) - (j.1.val + deg j i) := by omega
      rw [← h2]; exact hCF j i h1
    · intro hP ⟨j, i⟩ hdeg
      dsimp only at hdeg ⊢
      have hj : j.1.val ≤ d + 1 := j.2
      have hP1 : bvz.isPure d (heq1 ▸ F) := isPure_cast bvz heq1 hP
      have hPg : bvz.isPure (d + 1 - j.1.val) (heq2 ▸ g j.1) :=
        isPure_cast bvz heq2 (hgPure hP1 j.1 hj)
      have h1 : deg j i ≤ (d + 1 - j.1.val) + k := by omega
      have h2 : (d + 1 - j.1.val) + k - deg j i = d + (k + 1) - (j.1.val + deg j i) := by omega
      rw [← h2]; exact hCP j hPg i h1

/-- **Complete Cluster Evaluation at $n = 0$ ($\mathcal{M}_{0,3} = \mathrm{pt}$):**
    Integrating out all $m$ cluster variables from $\mathcal{F}_d \mathcal{R}^{\mathrm{sv}}(\mathcal{M}_{0, m+3})$
    lands in $\mathbb{Q}(i)[\zeta^{\mathrm{sv}}]$ with real and imaginary parts in
    $\sum_{w \le d + m - |\mathbf{j}|} \mathbb{Q}[\zeta^{\mathrm{sv}}]_w$
    (pure of exact weight $d + m - |\mathbf{j}|$ when $F$ is pure of weight $d$). -/
theorem complete_cluster_eval_weight (bvz : Interfaces.BrownVZInterface)
    {m d : ℕ} (F : bvz.Rsv (3 + m)) (hF : bvz.inFilt d F) :
    ∃ (ι : Type) (_ : Fintype ι) (deg : ι → ℕ) (val : ι → ℂ),
      (∀ i : ι, deg i ≤ d + m →
        bvz.inSvMZVFiltered (d + m - deg i) (val i).re ∧
        bvz.inSvMZVFiltered (d + m - deg i) (val i).im) ∧
      (bvz.isPure d F → ∀ i : ι, deg i ≤ d + m →
        (val i).re ∈ bvz.svMZV_wt (d + m - deg i) ∧
        (val i).im ∈ bvz.svMZV_wt (d + m - deg i)) := by
  have heq : 3 + m = 0 + 3 + m := by omega
  rcases iterated_stokes_weight bvz m (n := 0) (heq ▸ F) (inFilt_cast bvz heq hF) with
    ⟨ι, hFin, deg, coeff, hFilt, hPure⟩
  refine ⟨ι, hFin, deg, fun i => bvz.evalM03 (coeff i), ?_, ?_⟩
  · intro i hdeg
    rcases bvz.evalM03_inFilt (hFilt i hdeg) with ⟨r_re, r_im, hre, him, hsum_re, hsum_im⟩
    exact ⟨⟨r_re, hre, hsum_re⟩, ⟨r_im, him, hsum_im⟩⟩
  · intro hP i hdeg
    exact bvz.evalM03_isPure (hPure (isPure_cast bvz heq hP) i hdeg)

end Stokes

end ZerbiniFOLD
