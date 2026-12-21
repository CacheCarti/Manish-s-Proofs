import ZerbiniFOLD.Main.MainTheorem
import ZerbiniFOLD.Interfaces.Motivic

/-!
# Corollary 7.2: Noncanonical Motivic Lift into $\mathcal{P}^{\mathfrak{m},\mathrm{sv}}(\mathsf{MT}(\mathbb{Z}))$

Formalizes **Corollary 7.2 (`cor:coaction`)** unconditionally (without Grothendieck's period
conjecture) from Theorem 6.3 and Brown (2014, Prop. 3.4) (`MotivicInterface`):
1. Every Laurent coefficient $c_k \in \sum_{w \le W} \mathbb{Q}[\zeta^{\mathrm{sv}}]_w$ admits
   a motivic lift $c_k^{\mathfrak{m}} = \sum_{w \le W} m_w \in \mathcal{P}^{\mathfrak{m},\mathrm{sv}}(\mathsf{MT}(\mathbb{Z}))$
   satisfying $\operatorname{per}(c_k^{\mathfrak{m}}) = c_k$, coaction-stability under $\Delta$,
   and $D_2(c_k^{\mathfrak{m}}) = 0$.
2. When $\Gamma$ is all-mixed ($a_e, b_e \ge 1$), $c_k^{\mathfrak{m}} \in \mathcal{P}_{A - k}^{\mathfrak{m},\mathrm{sv}}$
   is pure of exact motivic weight $A - k$.
-/

namespace ZerbiniFOLD

namespace Corollaries

open scoped BigOperators

/-- **Corollary 7.2 (Noncanonical Motivic Lift & Cosmic Galois Coaction Stability):**
    Every balanced MGF $C_\Gamma(\tau)$ in `StrictPowerCounting` has cusp Laurent coefficients
    $c_k$ admitting unconditional motivic lifts $c_k^{\mathfrak{m}} \in \mathcal{P}^{\mathfrak{m},\mathrm{sv}}(\mathsf{MT}(\mathbb{Z}))$
    with $\operatorname{per}(c_k^{\mathfrak{m}}) = c_k$, $\Delta$-stability, $D_2(c_k^{\mathfrak{m}}) = 0$,
    filtered motivic weight $\le A - k$, and pure weight $A - k$ when `Γ.IsAllMixed`. -/
theorem corollary7_2_motivic_lift
    (fp : Interfaces.FourierPoissonInterface)
    (bvz : Interfaces.BrownVZInterface)
    (mot : Interfaces.MotivicInterface bvz)
    {Γ : MGFGraph} {A : ℕ}
    (hbal : Γ.IsBalanced A)
    (hPC : Γ.StrictPowerCounting)
    (expData : Main.FOLDStratumExpansion fp bvz Γ A) :
    ∃ (c_real : Fin (2 * expData.K + 1) → ℝ)
      (c_mot : Fin (2 * expData.K + 1) → mot.Pmsv),
      -- Period recovery: per(c_mot i) = c_real i
      (∀ i, mot.per (c_mot i) = c_real i) ∧
      -- Coaction stability & D_2 = 0 (no ζ(2) derivation):
      (∀ i, mot.coactionStable (c_mot i) ∧ mot.D2 (c_mot i) = 0) ∧
      -- Filtered motivic weight ≤ A - k:
      (∀ i, let k : ℤ := (i.val : ℤ) - (expData.K : ℤ)
        k ≤ A →
          ∃ m_parts : Fin ((A - k).toNat + 1) → mot.Pmsv,
            (∀ w, m_parts w ∈ mot.wtPiece w.val) ∧
            c_mot i = ∑ w, m_parts w) ∧
      -- Pure motivic weight A - k for all-mixed graphs:
      (Γ.IsAllMixed → ∀ i, let k : ℤ := (i.val : ℤ) - (expData.K : ℤ)
        k ≤ A → c_mot i ∈ mot.wtPiece (A - k).toNat) := by
  classical
  rcases Main.theorem6_3_all_graph_zerbini fp bvz hbal hPC expData with
    ⟨c_real, _, _, hsv, hfilt, hpure⟩
  -- Construct a lift for each index i (taking the pure lift directly if Γ.IsAllMixed,
  -- otherwise summing weight-w lifts over w ≤ A - k).
  have hlift : ∀ i : Fin (2 * expData.K + 1),
      ∃ m : mot.Pmsv,
        mot.per m = c_real i ∧
        (let k : ℤ := (i.val : ℤ) - (expData.K : ℤ)
         k ≤ A →
           ∃ m_parts : Fin ((A - k).toNat + 1) → mot.Pmsv,
             (∀ w, m_parts w ∈ mot.wtPiece w.val) ∧ m = ∑ w, m_parts w) ∧
        (Γ.IsAllMixed → let k : ℤ := (i.val : ℤ) - (expData.K : ℤ)
         k ≤ A → m ∈ mot.wtPiece (A - k).toNat) := by
    intro i
    by_cases hk : ((i.val : ℤ) - (expData.K : ℤ)) ≤ A
    · by_cases hmix : Γ.IsAllMixed
      · rcases mot.per_surj_wt (A - ((i.val : ℤ) - (expData.K : ℤ))).toNat (hpure hmix i hk) with
          ⟨m, hm_wt, hm_per⟩
        refine ⟨m, hm_per, fun _ => ?_, fun _ _ => hm_wt⟩
        -- Express pure weight W element m as sum over w ≤ W with a single nonzero slot at w = W.
        let W := (A - ((i.val : ℤ) - (expData.K : ℤ))).toNat
        refine ⟨fun w : Fin (W + 1) => if w.val = W then m else 0, ?_, ?_⟩
        · intro w; dsimp only; split_ifs with hw
          · rw [hw]; exact hm_wt
          · exact mot.wtPiece_zero w.val
        · rw [Finset.sum_eq_single (Fin.last W)]
          · simp
          · intro w _ hne
            have hval : w.val ≠ W := fun h => hne (Fin.ext (by simpa using h))
            simp [hval]
          · intro h; exact (h (Finset.mem_univ _)).elim
      · rcases (hfilt i).1 hk with ⟨f, hf_wt, hf_sum⟩
        have hpart : ∀ w : Fin ((A - ((i.val : ℤ) - (expData.K : ℤ))).toNat + 1),
            ∃ mw : mot.Pmsv, mw ∈ mot.wtPiece w.val ∧ mot.per mw = f w :=
          fun w => mot.per_surj_wt w.val (hf_wt w)
        choose m_parts hm_wt hm_per using hpart
        refine ⟨∑ w, m_parts w, ?_, fun _ => ⟨m_parts, hm_wt, rfl⟩, fun hm => (hmix hm).elim⟩
        rw [map_sum, hf_sum]
        exact Finset.sum_congr rfl fun w _ => hm_per w
    · push Not at hk
      have h0 : c_real i = 0 := (hfilt i).2 hk
      refine ⟨0, by rw [map_zero, h0], fun hle => (not_lt.mpr hle hk).elim,
        fun _ hle => (not_lt.mpr hle hk).elim⟩
  choose c_mot hper hmf hmp using hlift
  exact ⟨c_real, c_mot, hper, fun i => ⟨mot.all_coactionStable _, mot.D2_eq_zero _⟩, hmf,
    fun hmix i => hmp i hmix⟩

end Corollaries

end ZerbiniFOLD
