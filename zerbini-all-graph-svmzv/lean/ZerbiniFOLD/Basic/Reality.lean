import ZerbiniFOLD.Basic.Graph
import Mathlib.Topology.Instances.Complex
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Group

/-!
# Lemma 2.2: Reality on the Imaginary Axis & Reality Projection

Formalizes:
1. **Lemma 2.2 (`lem:reality`):** For any balanced MGF ($\sum a_e = \sum b_e = A$) on the imaginary
   axis $\tau = iy$ ($y > 0$), the lattice involution $p_e = n_e + i m_e y \mapsto -n_e + i m_e y = -\bar{p}_e$
   preserves momentum conservation $\sum_{e\sim v} \varepsilon_{v,e} p_e = 0$ and conjugates each
   summand, proving that the lattice sum $C_\Gamma(iy)$ is strictly real ($\operatorname{Im} C_\Gamma(iy) = 0$).
2. **Reality Projection (Theorem 6.3 finale):** For any subset $R \subseteq \mathbb{R}$
   (applied to $R = \mathbb{Q}[\zeta^{\mathrm{sv}}]$), every element $z = a + b i \in \mathbb{C}$ with
   $a \in R$ and $\operatorname{Im} z = 0$ satisfies $b = 0$ and $z = (a : \mathbb{C})$.
-/

namespace ZerbiniFOLD

open scoped BigOperators

/-- A nonzero lattice momentum $(m, n) \in \mathbb{Z}^2 \setminus \{(0, 0)\}$. -/
abbrev NonzeroLatticePt := { mn : ℤ × ℤ // mn ≠ (0, 0) }

/-- Complex momentum $p(m, n; y) = n + i m y$ on the imaginary axis $\tau = i y$. -/
noncomputable def imagMomentum (y : ℝ) (mn : NonzeroLatticePt) : ℂ :=
  (mn.1.2 : ℂ) + (mn.1.1 : ℂ) * (y : ℂ) * Complex.I

/-- The lattice involution $(m, n) \mapsto (m, -n)$, corresponding to $p \mapsto -\bar{p}$. -/
def latticeInvolution (mn : NonzeroLatticePt) : NonzeroLatticePt :=
  ⟨(mn.1.1, -mn.1.2), by
    intro h
    apply mn.2
    have hm : mn.1.1 = 0 := congrArg Prod.fst h
    have hn : -mn.1.2 = 0 := congrArg Prod.snd h
    exact Prod.ext hm (neg_eq_zero.mp hn)⟩

theorem latticeInvolution_involutive : Function.Involutive latticeInvolution := by
  intro ⟨⟨m, n⟩, h⟩
  apply Subtype.ext
  simp [latticeInvolution]

/-- Equivalence induced by `latticeInvolution` on edge momentum configurations. -/
def configInvolution (E : ℕ) : (Fin E → NonzeroLatticePt) ≃ (Fin E → NonzeroLatticePt) where
  toFun p e := latticeInvolution (p e)
  invFun p e := latticeInvolution (p e)
  left_inv p := funext fun e => latticeInvolution_involutive (p e)
  right_inv p := funext fun e => latticeInvolution_involutive (p e)

/-- On $\tau = i y$, `latticeInvolution` acts as $p \mapsto -\bar{p}$. -/
theorem imagMomentum_involution (y : ℝ) (mn : NonzeroLatticePt) :
    imagMomentum y (latticeInvolution mn) = -starRingEnd ℂ (imagMomentum y mn) := by
  apply Complex.ext <;> simp [imagMomentum, latticeInvolution]

/-- Momentum conservation predicate at every vertex $v \in V$ on $\tau = i y$. -/
def MomentumConserved (Γ : MGFGraph) (p : Fin Γ.numEdges → NonzeroLatticePt) : Prop :=
  ∀ v : Fin Γ.N,
    (∑ e : Fin Γ.numEdges, Γ.incidence v e * (p e).1.1 = 0) ∧
    (∑ e : Fin Γ.numEdges, Γ.incidence v e * (p e).1.2 = 0)

/-- The lattice involution preserves momentum conservation at every vertex. -/
theorem momentumConserved_involution (Γ : MGFGraph) (p : Fin Γ.numEdges → NonzeroLatticePt) :
    MomentumConserved Γ (configInvolution Γ.numEdges p) ↔ MomentumConserved Γ p := by
  constructor <;> intro h v <;> rcases h v with ⟨hm, hn⟩
  · refine ⟨hm, ?_⟩
    have hn' : -(∑ e : Fin Γ.numEdges, Γ.incidence v e * (p e).1.2) = 0 := by
      simpa [configInvolution, latticeInvolution, Finset.sum_neg_distrib] using hn
    exact neg_eq_zero.mp hn'
  · refine ⟨hm, ?_⟩
    have : ∑ e : Fin Γ.numEdges, Γ.incidence v e * -(p e).1.2 =
        -(∑ e : Fin Γ.numEdges, Γ.incidence v e * (p e).1.2) := by
      simp [Finset.sum_neg_distrib]
    change ∑ e : Fin Γ.numEdges, Γ.incidence v e * -(p e).1.2 = 0
    rw [this, hn, neg_zero]

/-- Single momentum-configuration summand $\prod_{e\in E} p_e^{-a_e} \bar{p}_e^{-b_e}$
    gated by momentum conservation. -/
noncomputable def mgfSummand (Γ : MGFGraph) (y : ℝ) (p : Fin Γ.numEdges → NonzeroLatticePt) : ℂ :=
  open scoped Classical in
  if MomentumConserved Γ p then
    ∏ e : Fin Γ.numEdges,
      (imagMomentum y (p e)) ^ (-(Γ.a e : ℤ)) *
      (starRingEnd ℂ (imagMomentum y (p e))) ^ (-(Γ.b e : ℤ))
  else 0

/-- Core algebraic identity of Lemma 2.2: under balancing $\sum a_e = \sum b_e = A$,
    the involution conjugates every momentum-configuration summand. -/
theorem mgfSummand_involution {Γ : MGFGraph} {A : ℕ} (hbal : Γ.IsBalanced A)
    (y : ℝ) (p : Fin Γ.numEdges → NonzeroLatticePt) :
    mgfSummand Γ y (configInvolution Γ.numEdges p) = starRingEnd ℂ (mgfSummand Γ y p) := by
  classical
  unfold mgfSummand
  rw [momentumConserved_involution]
  split_ifs with hcons
  · rw [map_prod]
    have hfactor : ∀ e : Fin Γ.numEdges,
        (imagMomentum y (latticeInvolution (p e))) ^ (-(Γ.a e : ℤ)) *
        (starRingEnd ℂ (imagMomentum y (latticeInvolution (p e)))) ^ (-(Γ.b e : ℤ)) =
        ((-1 : ℂ) ^ (Γ.a e + Γ.b e)) *
        starRingEnd ℂ ((imagMomentum y (p e)) ^ (-(Γ.a e : ℤ)) *
          (starRingEnd ℂ (imagMomentum y (p e))) ^ (-(Γ.b e : ℤ))) := by
      intro e
      rw [imagMomentum_involution, map_neg, RingHomCompTriple.comp_apply, RingHom.id_apply]
      have hneg_zpow : ∀ (z : ℂ) (n : ℕ), (-z) ^ (-(n : ℤ)) = (-1 : ℂ) ^ n * z ^ (-(n : ℤ)) := by
        intro z n
        rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, neg_eq_neg_one_mul,
          mul_pow, mul_inv, ← inv_pow, inv_neg, inv_one]
      rw [hneg_zpow (starRingEnd ℂ (imagMomentum y (p e))) (Γ.a e),
          hneg_zpow (imagMomentum y (p e)) (Γ.b e)]
      rw [map_mul, map_zpow₀, map_zpow₀, Complex.conj_conj, pow_add]
      ring
    have hprod : ∏ e : Fin Γ.numEdges,
        (imagMomentum y ((configInvolution Γ.numEdges p) e)) ^ (-(Γ.a e : ℤ)) *
        (starRingEnd ℂ (imagMomentum y ((configInvolution Γ.numEdges p) e))) ^ (-(Γ.b e : ℤ)) =
        ∏ e : Fin Γ.numEdges, ((-1 : ℂ) ^ (Γ.a e + Γ.b e)) *
          starRingEnd ℂ ((imagMomentum y (p e)) ^ (-(Γ.a e : ℤ)) *
            (starRingEnd ℂ (imagMomentum y (p e))) ^ (-(Γ.b e : ℤ))) := by
      refine Finset.prod_congr rfl fun e _ => hfactor e
    rw [hprod, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have hsum : ∑ e : Fin Γ.numEdges, (Γ.a e + Γ.b e) = 2 * A := Γ.sum_edgeWeight_eq_two_mul hbal
    rw [hsum, pow_mul]
    norm_num
  · simp

/-- **Lemma 2.2 (Reality on $\tau = i y$, full infinite sum):**
    For any balanced MGF ($\sum a_e = \sum b_e = A$), any $y > 0$, and any real prefactor $c \in \mathbb{R}$
    (in particular $c = y / \pi$), the momentum lattice sum
    $c^A \sum_p \mathrm{mgfSummand}(\Gamma, y, p)$ is strictly real. -/
theorem mgf_real_on_imag_axis {Γ : MGFGraph} {A : ℕ} (hbal : Γ.IsBalanced A) (y c : ℝ) :
    (c : ℂ) ^ A * (∑' p, mgfSummand Γ y p) =
      starRingEnd ℂ ((c : ℂ) ^ A * (∑' p, mgfSummand Γ y p)) := by
  have htsum : ∑' p, mgfSummand Γ y p = starRingEnd ℂ (∑' p, mgfSummand Γ y p) := by
    calc
      ∑' p, mgfSummand Γ y p
          = ∑' p, mgfSummand Γ y (configInvolution Γ.numEdges p) :=
            (Equiv.tsum_eq (configInvolution Γ.numEdges) (mgfSummand Γ y)).symm
      _ = ∑' p, starRingEnd ℂ (mgfSummand Γ y p) := by
            congr 1; funext p; exact mgfSummand_involution hbal y p
      _ = starRingEnd ℂ (∑' p, mgfSummand Γ y p) :=
            (Complex.conj_tsum (mgfSummand Γ y)).symm
  rw [map_mul, map_pow, Complex.conj_ofReal, ← htsum]

/-- Equivalently, the imaginary part of $C_\Gamma(iy)$ vanishes identically. -/
theorem mgf_im_eq_zero_on_imag_axis {Γ : MGFGraph} {A : ℕ} (hbal : Γ.IsBalanced A) (y c : ℝ) :
    ((c : ℂ) ^ A * (∑' p, mgfSummand Γ y p)).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  exact (mgf_real_on_imag_axis hbal y c).symm

/-- **Reality Projection (Theorem 6.3 Finale):**
    For any real subset $R \subseteq \mathbb{R}$ (such as $\mathbb{Q}[\zeta^{\mathrm{sv}}]$),
    if $z = a + b i \in \mathbb{C}$ has $a \in R$ and $\operatorname{Im} z = 0$, then $b = 0$
    and $z = (a : \mathbb{C})$ lies in $R$. -/
theorem reality_projection {R : Set ℝ} {a b : ℝ} (ha : a ∈ R)
    (hreal : ((a : ℂ) + (b : ℂ) * Complex.I).im = 0) :
    b = 0 ∧ ∃ r ∈ R, (a : ℂ) + (b : ℂ) * Complex.I = (r : ℂ) := by
  have hb : b = 0 := by
    simpa [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im] using hreal
  refine ⟨hb, a, ha, ?_⟩
  simp [hb]

end ZerbiniFOLD
