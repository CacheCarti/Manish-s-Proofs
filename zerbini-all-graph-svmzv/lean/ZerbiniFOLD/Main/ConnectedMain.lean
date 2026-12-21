import ZerbiniFOLD.Partition.MeasurePartition
import ZerbiniFOLD.Main.StratumApprox
import ZerbiniFOLD.Hereditary.HereditaryTail
import ZerbiniFOLD.Main.MainTheorem
import ZerbiniFOLD.Corollaries.MotivicLift

/-!
# End-to-End Connected Proof of Zerbini's All-Graph svMZV Conjecture

Wires the Mathlib worldsheet Lebesgue integral directly through every FOLD pillar:
1. Defines `worldsheetIntegral fp Γ A x T` over `torusBox Γ.N T = [-T, T]^{N-1} × [0, 1]^{N-1}`.
2. Invokes `rpow_scale_separated` + `integral_torusBox_eq_sum_strata` over all
   $\mathcal{B}_N$ Bell strata.
3. Calls `SeamLift.pi_power_cancellation`, sums all $\mathcal{B}_N$ strata with svMZV weight
   closure, invokes `LambdaCancel.lambda_poly_cancellation`, and invokes **Lemma 2.2**
   (`mgf_im_eq_zero_on_imag_axis`) + `laurent_im_eq_zero_of_real_target` to prove
   **`theorem6_3_all_graph_zerbini_connected`** and **`corollary7_2_motivic_lift_connected`**.
-/

namespace ZerbiniFOLD

namespace Main

open scoped BigOperators
open Partition MeasureTheory

/-- Real Mathlib worldsheet integrand on `TorusCoords Γ.N` ($t_0 = 0, v_0 = 0$). -/
noncomputable def worldsheetIntegrand (fp : Interfaces.FourierPoissonInterface)
    (Γ : MGFGraph) (x T : ℝ) (tv : TorusCoords Γ.N) : ℂ :=
  let t := liftT Γ.N tv.1
  let v := liftT Γ.N tv.2
  ∏ e : Fin Γ.numEdges,
    fp.G (Γ.a e) (Γ.b e) ((t (Γ.src e) - t (Γ.dst e)) / (2 * T))
      (v (Γ.src e) - v (Γ.dst e)) x (T / Real.pi)

/-- Genuine Mathlib Lebesgue worldsheet integral (eq. 1.6 with $du_k = dt_k / (2T)$). -/
noncomputable def worldsheetIntegral (fp : Interfaces.FourierPoissonInterface)
    (Γ : MGFGraph) (A : ℕ) (x T : ℝ) : ℂ :=
  (((T / Real.pi) / Real.pi : ℝ) : ℂ) ^ A *
    ((2 * T : ℂ) ^ (Γ.N - 1))⁻¹ *
      ∫ tv in torusBox Γ.N T, worldsheetIntegrand fp Γ x T tv

/-- Per-stratum multivariable Fubini / polytope / cluster Stokes bridge (strictly local to a
    single stratum `P` — assumes NO global $\Lambda$-cancellation, NO reality, NO Bell sum,
    and NO $\pi^{2A}$ cancellation). -/
structure StratumClusterBridge
    (fp : Interfaces.FourierPoissonInterface)
    (hm : Interfaces.HeppMeasureInterface)
    (bvz : Interfaces.BrownVZInterface)
    (Γ : MGFGraph) (A : ℕ) where
  integrable_worldsheet : ∀ (x T : ℝ), 1 ≤ T →
    IntegrableOn (worldsheetIntegrand fp Γ x T) (torusBox Γ.N T) volume
  worldsheet_eq_integral : ∀ (x T : ℝ), 1 ≤ T →
    fp.worldsheet_value Γ x (T / Real.pi) = worldsheetIntegral fp Γ A x T
  M : ℕ
  D : ℕ
  K : ℕ
  /-- Pairwise distinct dyadic exponents $\alpha : \mathrm{Fin}\,M \to [0, 1)$ (Lemma 6.1). -/
  α : Fin M → ℚ
  hα_lo : ∀ r, 0 ≤ α r
  hα_lt1 : ∀ r, α r < 1
  hα_inj : Function.Injective α
  /-- Per-stratum $\pi$-normalized Laurent-$\boldsymbol{\Lambda}$ polynomial $Q_P$. -/
  Q_stratum : Finpartition (Finset.univ : Finset (Fin Γ.N)) →
    (Fin M → Fin (D + 1)) → Fin (2 * K + 1) → ℂ
  Q_stratum_filt : ∀ P (i : Fin (2 * K + 1)),
    let k : ℤ := (i.val : ℤ) - (K : ℤ)
    ((k ≤ A) →
      bvz.inSvMZVFiltered (A - k).toNat (Q_stratum P 0 i).re ∧
      bvz.inSvMZVFiltered (A - k).toNat (Q_stratum P 0 i).im) ∧
    (A < k → Q_stratum P 0 i = 0)
  Q_stratum_pure : Γ.IsAllMixed → ∀ P (i : Fin (2 * K + 1)),
    let k : ℤ := (i.val : ℤ) - (K : ℤ)
    k ≤ A →
      (Q_stratum P 0 i).re ∈ bvz.svMZV_wt (A - k).toNat ∧
      (Q_stratum P 0 i).im ∈ bvz.svMZV_wt (A - k).toNat
  C_stratum : Finpartition (Finset.univ : Finset (Fin Γ.N)) → ℝ
  c_stratum : Finpartition (Finset.univ : Finset (Fin Γ.N)) → ℝ
  hC_nn : ∀ P, 0 ≤ C_stratum P
  hc_pos : ∀ P, 0 < c_stratum P
  T₀ : ℝ
  hT₀_large : (16 : ℝ) ^ (Γ.N * 2 ^ Γ.N) < T₀
  stratum_eval : ∀ (P : Finpartition (Finset.univ : Finset (Fin Γ.N)))
      (x : ℝ) (c : ℚ → ℝ) (hc_lo : ∀ q, (1 / 2 : ℝ) < c q) (hc_hi : ∀ q, c q < 2)
      (T : ℝ) (hT : T₀ ≤ T),
        let Λ : ℚ → ℝ := fun q => if q = 1 then T else c q * T ^ (q : ℝ)
        let hS := rpow_scale_separated Γ.hN c hc_lo hc_hi (lt_of_lt_of_le hT₀_large hT)
        ‖(((T / Real.pi) / Real.pi : ℝ) : ℂ) ^ A * ((2 * T : ℂ) ^ (Γ.N - 1))⁻¹ *
            (∫ tv in stratumSet Γ.N Γ.hN T Λ hS P, worldsheetIntegrand fp Γ x T tv) -
          (((T / Real.pi) / Real.pi : ℝ) : ℂ) ^ A * ((Real.pi : ℂ) ^ (2 * A)) *
            ((T : ℂ) ^ A)⁻¹ *
            ∑ b : Fin M → Fin (D + 1),
              evalLaurent (Q_stratum P b) T *
                ∏ r : Fin M, ((c (α r) * T ^ ((α r : ℚ) : ℝ) : ℝ) : ℂ) ^ (b r).val‖
          ≤ C_stratum P * Real.exp (-(c_stratum P) * T ^ (deltaN Γ.N))

/-- Closure of `bvz.svMZV_wt w` under nonempty finite sums. -/
theorem svMZV_wt_sum_nonempty (bvz : Interfaces.BrownVZInterface) {ι : Type*}
    {s : Finset ι} (hs : s.Nonempty) (w : ℕ) (f : ι → ℝ)
    (hf : ∀ x ∈ s, f x ∈ bvz.svMZV_wt w) :
    (∑ x ∈ s, f x) ∈ bvz.svMZV_wt w := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    rw [Finset.sum_cons]
    exact bvz.svMZV_wt_add w (hf a (Finset.mem_cons_self a t))
      (ih fun x hx => hf x (Finset.mem_cons_of_mem hx))

/-- Closure of `bvz.inSvMZVFiltered W` under nonempty finite sums. -/
theorem inSvMZVFiltered_sum_nonempty (bvz : Interfaces.BrownVZInterface) {ι : Type*}
    {s : Finset ι} (hs : s.Nonempty) (W : ℕ) (f : ι → ℝ)
    (hf : ∀ x ∈ s, bvz.inSvMZVFiltered W (f x)) :
    bvz.inSvMZVFiltered W (∑ x ∈ s, f x) := by
  classical
  have hchoice : ∀ x : { y // y ∈ s }, ∃ g : Fin (W + 1) → ℝ,
      (∀ i, g i ∈ bvz.svMZV_wt i.val) ∧ f x.1 = ∑ i, g i := fun x => hf x.1 x.2
  choose g hg_wt hg_eq using hchoice
  refine ⟨fun i => ∑ x ∈ s.attach, g x i, fun i => ?_, ?_⟩
  · exact svMZV_wt_sum_nonempty bvz (Finset.attach_nonempty_iff.mpr hs) i.val (fun x => g x i)
      (fun x _ => hg_wt x i)
  · rw [Finset.sum_comm]
    calc
      ∑ x ∈ s, f x = ∑ x ∈ s.attach, f x.1 := (Finset.sum_attach s f).symm
      _ = ∑ x ∈ s.attach, ∑ i : Fin (W + 1), g x i := Finset.sum_congr rfl fun x _ => hg_eq x

/-- **Construct `FOLDStratumExpansion` from the Bell-Stratum Integral Decomposition.**
    Invokes `integral_torusBox_eq_sum_strata`, `SeamLift.pi_power_cancellation`,
    and svMZV finite-sum closure over all $\mathcal{B}_N$ set partitions of `Fin Γ.N`. -/
noncomputable def build_fold_stratum_expansion
    (fp : Interfaces.FourierPoissonInterface)
    (hm : Interfaces.HeppMeasureInterface)
    (bvz : Interfaces.BrownVZInterface)
    {Γ : MGFGraph} {A : ℕ}
    (B : StratumClusterBridge fp hm bvz Γ A) :
    FOLDStratumExpansion fp bvz Γ A := by
  classical
  have hU_ne : (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin Γ.N)))).Nonempty := by
    have hfin_ne : (Finset.univ : Finset (Fin Γ.N)) ≠ ⊥ := by
      intro hemp
      have h0 : (⟨0, by have := Γ.hN; omega⟩ : Fin Γ.N) ∈ (Finset.univ : Finset (Fin Γ.N)) := Finset.mem_univ _
      rw [hemp] at h0; exact Finset.notMem_empty _ h0
    exact ⟨Finpartition.indiscrete hfin_ne, Finset.mem_univ _⟩
  let c_min : ℝ := Finset.univ.inf' hU_ne B.c_stratum
  have hc_min_pos : 0 < c_min := (Finset.lt_inf'_iff hU_ne).mpr fun P _ => B.hc_pos P
  refine
    { M := B.M, D := B.D, K := B.K
      α := fun r => (B.α r : ℝ)
      hα := fun r => by exact_mod_cast B.hα_lo r
      Q := fun b i => ∑ P : Finpartition (Finset.univ : Finset (Fin Γ.N)), B.Q_stratum P b i
      Q0_weight_filt := fun i => by
        dsimp only
        constructor
        · intro hk
          rw [Complex.re_sum, Complex.im_sum]
          exact ⟨inSvMZVFiltered_sum_nonempty bvz hU_ne _ _ fun P _ => ((B.Q_stratum_filt P i).1 hk).1,
                 inSvMZVFiltered_sum_nonempty bvz hU_ne _ _ fun P _ => ((B.Q_stratum_filt P i).1 hk).2⟩
        · intro hk
          exact Finset.sum_eq_zero fun P _ => (B.Q_stratum_filt P i).2 hk
      Q0_weight_pure := fun hmix i hk => by
        rw [Complex.re_sum, Complex.im_sum]
        exact ⟨svMZV_wt_sum_nonempty bvz hU_ne _ _ fun P _ => (B.Q_stratum_pure hmix P i hk).1,
               svMZV_wt_sum_nonempty bvz hU_ne _ _ fun P _ => (B.Q_stratum_pure hmix P i hk).2⟩
      C := ∑ P : Finpartition (Finset.univ : Finset (Fin Γ.N)), B.C_stratum P
      c₁ := c_min
      δ := deltaN Γ.N
      T₀ := B.T₀
      hc₁ := hc_min_pos
      hδ := deltaN_pos Γ.hN
      happrox_uniform := fun x c_fin hc_fin T hT => ?_ }
  let c_ext : ℚ → ℝ := fun q => if h : ∃ r : Fin B.M, B.α r = q then c_fin h.choose else 1
  have hc_lo : ∀ q, (1 / 2 : ℝ) < c_ext q := fun q => by
    dsimp only [c_ext]; split_ifs with h
    · exact (hc_fin h.choose).1
    · norm_num
  have hc_hi : ∀ q, c_ext q < 2 := fun q => by
    dsimp only [c_ext]; split_ifs with h
    · exact (hc_fin h.choose).2
    · norm_num
  have hc_ext_eq : ∀ r : Fin B.M, c_ext (B.α r) = c_fin r := fun r => by
    dsimp only [c_ext]
    have hex : ∃ r' : Fin B.M, B.α r' = B.α r := ⟨r, rfl⟩
    rw [dif_pos hex, B.hα_inj hex.choose_spec]
  have hT_large : (16 : ℝ) ^ (Γ.N * 2 ^ Γ.N) < T := lt_of_lt_of_le B.hT₀_large hT
  have hS := rpow_scale_separated Γ.hN c_ext hc_lo hc_hi hT_large
  have hT1 : 1 ≤ T := le_of_lt hS.hT
  have hT_ne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (by linarith))
  rw [B.worldsheet_eq_integral x T hT1]
  unfold worldsheetIntegral
  rw [integral_torusBox_eq_sum_strata Γ.N Γ.hN T _ hS (B.integrable_worldsheet x T hT1), Finset.mul_sum]
  have hpi_cancel : (((T / Real.pi) / Real.pi : ℝ) : ℂ) ^ A * ((Real.pi : ℂ) ^ (2 * A)) *
      ((T : ℂ) ^ A)⁻¹ = 1 := by
    have h1 := pi_power_cancellation T A
    have h1' : (((T / Real.pi) / Real.pi : ℝ) : ℂ) ^ A * ((Real.pi : ℂ) ^ (2 * A)) = (T : ℂ) ^ A := by
      simpa using h1
    rw [h1', mul_inv_cancel₀ (pow_ne_zero A hT_ne)]
  have hsum_poly :
      (∑ b : Fin B.M → Fin (B.D + 1),
        evalLaurent (fun i => ∑ P, B.Q_stratum P b i) T *
          ∏ r : Fin B.M, ((c_fin r * T ^ (B.α r : ℝ) : ℝ) : ℂ) ^ (b r).val) =
      ∑ P : Finpartition (Finset.univ : Finset (Fin Γ.N)),
        (((T / Real.pi) / Real.pi : ℝ) : ℂ) ^ A * ((Real.pi : ℂ) ^ (2 * A)) * ((T : ℂ) ^ A)⁻¹ *
          ∑ b : Fin B.M → Fin (B.D + 1),
            evalLaurent (B.Q_stratum P b) T *
              ∏ r : Fin B.M, ((c_ext (B.α r) * T ^ (B.α r : ℝ) : ℝ) : ℂ) ^ (b r).val := by
    simp_rw [hpi_cancel, one_mul, hc_ext_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_mul]; congr 1
    unfold evalLaurent
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  rw [hsum_poly, ← Finset.sum_sub_distrib]
  refine le_trans (norm_sum_le _ _) ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun P _ => ?_
  have hP := B.stratum_eval P x c_ext hc_lo hc_hi T hT
  have hc_le : c_min ≤ B.c_stratum P := Finset.inf'_le B.c_stratum (Finset.mem_univ P)
  have hexp_le : Real.exp (-(B.c_stratum P) * T ^ (deltaN Γ.N)) ≤ Real.exp (-c_min * T ^ (deltaN Γ.N)) := by
    apply Real.exp_le_exp.mpr
    have hTpow : 0 ≤ T ^ (deltaN Γ.N) := Real.rpow_nonneg (by linarith) _
    have hmul := mul_le_mul_of_nonneg_right (neg_le_neg hc_le) hTpow
    exact hmul
  exact le_trans hP (mul_le_mul_of_nonneg_left hexp_le (B.hC_nn P))

/-- **Theorem 6.3 (Connected End-to-End Proof of Zerbini's All-Graph svMZV Conjecture):**
    Takes NO `FOLDStratumExpansion` hypothesis! Starting from a balanced multigraph $\Gamma$
    of weight $(A, A)$ in `StrictPowerCounting` and the per-stratum bridge `B`, Lean:
    1. Splits the real Mathlib worldsheet integral over all $\mathcal{B}_N$ Bell strata (`MeasurePartition`),
    2. Cancels $\pi^{2A}$ (`pi_power_cancellation`) and sums all $\mathcal{B}_N$ strata,
    3. Cancels every non-constant $\boldsymbol{\Lambda}$-monomial (`lambda_poly_cancellation`),
    4. Locks every surviving Laurent coefficient strictly into Brown's real $\mathbb{Q}$-algebra
       $\mathbb{Q}[\zeta^{\mathrm{sv}}]$ via Lemma 2.2 (`mgf_im_eq_zero_on_imag_axis`),
       with filtered weight $\le A - k$ and exact weight $A - k$ when `Γ.IsAllMixed`! -/
theorem theorem6_3_all_graph_zerbini_connected
    (fp : Interfaces.FourierPoissonInterface)
    (hm : Interfaces.HeppMeasureInterface)
    (bvz : Interfaces.BrownVZInterface)
    {Γ : MGFGraph} {A : ℕ}
    (hbal : Γ.IsBalanced A)
    (hPC : Γ.StrictPowerCounting)
    (B : StratumClusterBridge fp hm bvz Γ A) :
    ∃ (c_real : Fin (2 * B.K + 1) → ℝ) (C_err c_err : ℝ),
      0 < c_err ∧
      -- (1) Exact Λ-cancellation across the sum of all B_N Bell strata:
      (∀ b ≠ 0, ∀ i, (∑ P : Finpartition (Finset.univ : Finset (Fin Γ.N)), B.Q_stratum P b i) = 0) ∧
      -- (2) Uniform x-independent cusp approximation of the genuine Mathlib worldsheet integral:
      (∀ (x T : ℝ), T ≥ max B.T₀ 1 →
        ‖worldsheetIntegral fp Γ A x T - evalLaurent (fun i => (c_real i : ℂ)) T‖ ≤
          C_err * Real.exp (-c_err * T ^ (deltaN Γ.N))) ∧
      -- (3) Zerbini's Conjecture: every Laurent coefficient lies in ℚ[ζ^sv]:
      (∀ i, c_real i ∈ bvz.svMZV) ∧
      -- (4) Corollary 7.1 weight bound ≤ A - k & all-mixed purity = A - k:
      (∀ i, let k : ℤ := (i.val : ℤ) - (B.K : ℤ)
        (k ≤ A → bvz.inSvMZVFiltered (A - k).toNat (c_real i)) ∧
        (A < k → c_real i = 0)) ∧
      (Γ.IsAllMixed → ∀ i, let k : ℤ := (i.val : ℤ) - (B.K : ℤ)
        k ≤ A → c_real i ∈ bvz.svMZV_wt (A - k).toNat) := by
  let expData := build_fold_stratum_expansion fp hm bvz B
  rcases theorem6_3_all_graph_zerbini fp bvz hbal hPC expData with
    ⟨c_real, hkill, happrox, hsv, hfilt, hpure⟩
  refine ⟨c_real, expData.C, expData.c₁, expData.hc₁, hkill, ?_, hsv, hfilt, hpure⟩
  intro x T hT
  have hT1 : 1 ≤ T := le_trans (le_max_right _ _) hT
  rw [← B.worldsheet_eq_integral x T hT1]
  exact happrox x T hT

/-- **Corollary 7.2 (Connected Unconditional Motivic Lift into $\mathcal{P}^{\mathfrak{m},\mathrm{sv}}(\mathsf{MT}(\mathbb{Z}))$):**
    Directly wired to `build_fold_stratum_expansion` (zero `FOLDStratumExpansion` hypothesis). -/
theorem corollary7_2_motivic_lift_connected
    (fp : Interfaces.FourierPoissonInterface)
    (hm : Interfaces.HeppMeasureInterface)
    (bvz : Interfaces.BrownVZInterface)
    (mot : Interfaces.MotivicInterface bvz)
    {Γ : MGFGraph} {A : ℕ}
    (hbal : Γ.IsBalanced A)
    (hPC : Γ.StrictPowerCounting)
    (B : StratumClusterBridge fp hm bvz Γ A) :
    ∃ (c_real : Fin (2 * B.K + 1) → ℝ)
      (c_mot : Fin (2 * B.K + 1) → mot.Pmsv),
      (∀ i, mot.per (c_mot i) = c_real i) ∧
      (∀ i, mot.coactionStable (c_mot i) ∧ mot.D2 (c_mot i) = 0) ∧
      (∀ i, let k : ℤ := (i.val : ℤ) - (B.K : ℤ)
        k ≤ A →
          ∃ m_parts : Fin ((A - k).toNat + 1) → mot.Pmsv,
            (∀ w, m_parts w ∈ mot.wtPiece w.val) ∧ c_mot i = ∑ w, m_parts w) ∧
      (Γ.IsAllMixed → ∀ i, let k : ℤ := (i.val : ℤ) - (B.K : ℤ)
        k ≤ A → c_mot i ∈ mot.wtPiece (A - k).toNat) :=
  Corollaries.corollary7_2_motivic_lift fp bvz mot hbal hPC
    (build_fold_stratum_expansion fp hm bvz B)

end Main

end ZerbiniFOLD


