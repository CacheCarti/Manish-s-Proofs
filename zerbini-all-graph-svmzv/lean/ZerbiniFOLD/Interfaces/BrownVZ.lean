import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# External Interface 3: Brown (2004, 2014), Vanhove–Zerbini (2018), & Schnetz (2014)

Cleanly isolates the single-valued hyperlogarithm fibration results cited from:
- F. Brown (2004, 2014): single-valued multiple polylogarithms & svMZVs;
- P. Vanhove & F. Zerbini (arXiv:1812.03018, §2.5, §2.7, §6.2, §6.3);
- O. Schnetz (arXiv:1302.6445, §2.8).

Passed as an explicit `structure` hypothesis — **zero global Lean axioms**.
All algebraic consequences in Lemma 2.1 and Lemma 4.1 Steps 1 & 3 (unitriangular $x_j'$-primitives,
higher-pole IBP, KZ jet recursions, $\psi$-involution, rational $\pm\frac{1}{2}$ Stokes prefactors)
are **proved from Mathlib + this interface** in `ZerbiniFOLD/Stokes/`.
-/

namespace ZerbiniFOLD

namespace Interfaces

open scoped BigOperators

/-- Formal word over an $r$-letter puncture alphabet $\{0, 1, \dots, r-1\}$. -/
abbrev PunctureWord (r : ℕ) := List (Fin r)

/-- Single-valued MZV subalgebra $\mathbb{Q}[\zeta^{\mathrm{sv}}] \subset \mathbb{R}$
    and Brown / Vanhove–Zerbini fibration interface on $\mathcal{M}_{0,m}$. -/
structure BrownVZInterface where
  /-- Weight-$w$ $\mathbb{Q}$-linear span $\mathbb{Q}[\zeta^{\mathrm{sv}}]_w \subset \mathbb{R}$. -/
  svMZV_wt : ℕ → Set ℝ
  /-- Full $\mathbb{Q}$-algebra $\mathbb{Q}[\zeta^{\mathrm{sv}}] \subset \mathbb{R}$. -/
  svMZV : Subalgebra ℚ ℝ
  svMZV_wt_subset : ∀ w, svMZV_wt w ⊆ (svMZV : Set ℝ)
  rat_mem_wt_zero : ∀ q : ℚ, (q : ℝ) ∈ svMZV_wt 0
  svMZV_wt_add : ∀ w {a b}, a ∈ svMZV_wt w → b ∈ svMZV_wt w → a + b ∈ svMZV_wt w
  svMZV_wt_qsmul : ∀ w (q : ℚ) {a}, a ∈ svMZV_wt w → (q : ℝ) * a ∈ svMZV_wt w
  svMZV_wt_mul : ∀ w₁ w₂ {a b}, a ∈ svMZV_wt w₁ → b ∈ svMZV_wt w₂ → a * b ∈ svMZV_wt (w₁ + w₂)
  svMZV_graded_cover : ∀ x : ℝ, x ∈ svMZV →
    ∃ (W : ℕ) (f : Fin (W + 1) → ℝ), (∀ i, f i ∈ svMZV_wt i.val) ∧ x = ∑ i, f i
  /-- Modified letter weight law (Vanhove–Zerbini §2.7): $(x_j' \mid u)$ has homogeneous weight $|u|-1$. -/
  modLetterWeight : ∀ (r : ℕ) (j : Fin r) (u : PunctureWord r), 2 ≤ u.length → ℕ
  modLetterWeight_eq : ∀ r j u (hu : 2 ≤ u.length), modLetterWeight r j u hu = u.length - 1
  /-- Abstract carrier for $\mathcal{R}^{\mathrm{sv}}(\mathcal{M}_{0, m})$ ($m \ge 3$)
      with weight filtration $\mathcal{F}_d$ and pure $\mathcal{H}^{\mathrm{sv}}_{\mathbb{C}}$ predicate. -/
  Rsv : ℕ → Type
  inFilt : ∀ {m : ℕ}, ℕ → Rsv m → Prop
  isPure : ∀ {m : ℕ}, ℕ → Rsv m → Prop
  isPure_implies_inFilt : ∀ {m d} {f : Rsv m}, isPure d f → inFilt d f
  inFilt_mono : ∀ {m d₁ d₂} {f : Rsv m}, d₁ ≤ d₂ → inFilt d₁ f → inFilt d₂ f
  /-- Evaluation at $m = 3$ ($\mathcal{M}_{0,3} = \mathrm{pt}$) into $\mathbb{Q}(i)[\zeta^{\mathrm{sv}}]$. -/
  evalM03 : Rsv 3 → ℂ
  evalM03_inFilt : ∀ {d : ℕ} {f : Rsv 3}, inFilt d f →
    (∃ (r_re r_im : Fin (d + 1) → ℝ),
      (∀ i, r_re i ∈ svMZV_wt i.val) ∧ (∀ i, r_im i ∈ svMZV_wt i.val) ∧
      (evalM03 f).re = ∑ i, r_re i ∧ (evalM03 f).im = ∑ i, r_im i)
  evalM03_isPure : ∀ {d : ℕ} {f : Rsv 3}, isPure d f →
    (evalM03 f).re ∈ svMZV_wt d ∧ (evalM03 f).im ∈ svMZV_wt d
  /-- Punctured-annulus Stokes step (Schnetz §2.8, Vanhove–Zerbini §6.3, eq. 4.4):
      integrating one variable out of $\mathcal{F}_d \mathcal{R}^{\mathrm{sv}}(\mathcal{M}_{0, n+2})$
      produces coefficients $g_j \in \mathcal{F}_{d+1-j}\mathcal{R}^{\mathrm{sv}}(\mathcal{M}_{0, n+1})$
      (pure of weight $d+1-j$ when $F$ is pure of weight $d$). -/
  stokes_step :
    ∀ {n d : ℕ} (F : Rsv (n + 2)),
      inFilt d F →
      ∃ (K : ℕ) (g : Fin (K + 1) → Rsv (n + 1)),
        (∀ j : Fin (K + 1), j.val ≤ d + 1 → inFilt (d + 1 - j.val) (g j)) ∧
        (isPure d F → ∀ j : Fin (K + 1), j.val ≤ d + 1 → isPure (d + 1 - j.val) (g j))

/-- Complexified algebra $\mathbb{Q}(i)[\zeta^{\mathrm{sv}}] \subset \mathbb{C}$. -/
def BrownVZInterface.inSvMZVC (bvz : BrownVZInterface) (z : ℂ) : Prop :=
  z.re ∈ bvz.svMZV ∧ z.im ∈ bvz.svMZV

/-- Weight-filtered subspace $\sum_{w \le W} \mathbb{Q}[\zeta^{\mathrm{sv}}]_w \subset \mathbb{R}$. -/
def BrownVZInterface.inSvMZVFiltered (bvz : BrownVZInterface) (W : ℕ) (x : ℝ) : Prop :=
  ∃ f : Fin (W + 1) → ℝ, (∀ i, f i ∈ bvz.svMZV_wt i.val) ∧ x = ∑ i, f i

/-- Every element of `inSvMZVFiltered W` lies in `bvz.svMZV`. -/
theorem BrownVZInterface.inSvMZVFiltered_mem_svMZV (bvz : BrownVZInterface) {W : ℕ} {x : ℝ}
    (hx : bvz.inSvMZVFiltered W x) : x ∈ bvz.svMZV := by
  rcases hx with ⟨f, hf, rfl⟩
  exact sum_mem fun i _ => bvz.svMZV_wt_subset i.val (hf i)

end Interfaces

end ZerbiniFOLD
