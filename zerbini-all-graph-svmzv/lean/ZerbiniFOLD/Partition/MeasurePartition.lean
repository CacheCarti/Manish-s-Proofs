import ZerbiniFOLD.Partition.BellBijection
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Basic.Countable.Defs

/-!
# Measurability & Exact Mathlib Lebesgue Integral Decomposition over the $\mathcal{B}_N$ Bell Strata

Connects **Lemma 6.1** (`lemma6_1_cantor_window_partition`) directly to Mathlib
`MeasureTheory` integration on $(T^2)^{N-1}$:
1. Torus coordinate space `TorusCoords N := (Fin (N - 1) → ℝ) × (Fin (N - 1) → ℝ)` with
   anchor-zero lifts `liftT` and measurable box `torusBox N T`.
2. `Countable (CantorState N)` + `MeasurableFibers` proving every Bell stratum
   `stratumSet N hN T Λ hS P` is a Borel `MeasurableSet` for every $N \ge 2$.
3. **Exact Lebesgue Integral Decomposition (`integral_torusBox_eq_sum_strata`):**
   $\int_{x \in \mathrm{torusBox}\,N\,T} f(x) = \sum_{P : \mathrm{Finpartition}(\mathrm{univ})} \int_{x \in \mathrm{stratumSet}\,P} f(x)$.
-/

namespace ZerbiniFOLD

namespace Partition

open scoped BigOperators
open MeasureTheory Set

/-- Torus coordinates $(t_1, \dots, t_{N-1}; v_1, \dots, v_{N-1})$ with vertex $0$ anchored at $(0, 0)$. -/
abbrev TorusCoords (N : ℕ) := (Fin (N - 1) → ℝ) × (Fin (N - 1) → ℝ)

/-- Lift $t' : \mathrm{Fin}(N - 1) \to \mathbb{R}$ to $t : \mathrm{Fin}\,N \to \mathbb{R}$ with $t_0 = 0$. -/
def liftT (N : ℕ) (t' : Fin (N - 1) → ℝ) : Fin N → ℝ :=
  fun v => if h : v.val = 0 then 0 else t' ⟨v.val - 1, by omega⟩

theorem liftT_zero (N : ℕ) (hN : 2 ≤ N) (t' : Fin (N - 1) → ℝ) :
    liftT N t' ⟨0, by omega⟩ = 0 := by simp [liftT]

theorem liftT_abs_le {N : ℕ} {T : ℝ} (hT : 0 ≤ T) {t' : Fin (N - 1) → ℝ}
    (ht' : ∀ i, |t' i| ≤ T) (v : Fin N) : |liftT N t' v| ≤ T := by
  unfold liftT; split_ifs with h
  · simpa using hT
  · exact ht' ⟨v.val - 1, by omega⟩

/-- The $(T^2)^{N-1}$ integration box $[-T, T]^{N-1} \times [0, 1]^{N-1}$. -/
def torusBox (N : ℕ) (T : ℝ) : Set (TorusCoords N) :=
  (Set.pi Set.univ fun _ : Fin (N - 1) => Set.Icc (-T) T) ×ˢ
  (Set.pi Set.univ fun _ : Fin (N - 1) => Set.Icc (0 : ℝ) 1)

theorem measurableSet_torusBox (N : ℕ) (T : ℝ) : MeasurableSet (torusBox N T) :=
  (MeasurableSet.univ_pi fun _ => measurableSet_Icc).prod
    (MeasurableSet.univ_pi fun _ => measurableSet_Icc)

theorem measurable_liftT_eval (N : ℕ) (v : Fin N) :
    Measurable (fun t' : Fin (N - 1) → ℝ => liftT N t' v) := by
  unfold liftT; split_ifs with h
  · exact measurable_const
  · exact measurable_pi_apply (⟨v.val - 1, by omega⟩ : Fin (N - 1))

theorem measurable_circDist_liftT (N : ℕ) (T : ℝ) (u a : Fin N) :
    Measurable (fun t' : Fin (N - 1) → ℝ => circDist T (liftT N t' u) (liftT N t' a)) := by
  unfold circDist
  have hsub : Measurable (fun t' : Fin (N - 1) → ℝ => |liftT N t' u - liftT N t' a|) :=
    continuous_abs.measurable.comp ((measurable_liftT_eval N u).sub (measurable_liftT_eval N a))
  exact hsub.min (measurable_const.sub hsub)

instance instCountableCantorState (N : ℕ) : Countable (CantorState N) := by
  let enc : CantorState N →
      List (Fin N) × (Fin N → Fin N) × (Fin N → ℚ) × Finset (Fin N) × ℚ × ℚ × ℕ :=
    fun st => (st.anchors, st.clusterOf, st.innerScale, st.assigned, st.r_low, st.R_high, st.depth)
  have hinj : Function.Injective enc := by
    intro a b h; cases a; cases b
    simp only [enc, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl
  exact Function.Injective.countable hinj

/-- Every fiber `f ⁻¹' {y}` is a Borel `MeasurableSet`. -/
def MeasurableFibers {X Y : Type*} [MeasurableSpace X] (f : X → Y) : Prop :=
  ∀ y : Y, MeasurableSet (f ⁻¹' {y})

private theorem measurableFibers_const {X Y : Type*} [MeasurableSpace X] (y₀ : Y) :
    MeasurableFibers (fun _ : X => y₀) := fun y => by
  by_cases h : y₀ = y
  · subst h; simp [MeasurableSet.univ]
  · have : (fun _ : X => y₀) ⁻¹' {y} = ∅ := by ext x; simp [h]
    rw [this]; exact MeasurableSet.empty

private theorem measurableFibers_comp {X Y Z : Type*} [MeasurableSpace X] [Countable Y]
    {g : X → Y} (hg : MeasurableFibers g) (φ : Y → Z) :
    MeasurableFibers (fun x => φ (g x)) := fun z => by
  classical
  have heq : (fun x => φ (g x)) ⁻¹' {z} = ⋃ y : Y, if φ y = z then g ⁻¹' {y} else ∅ := by
    ext x; simp
  rw [heq]
  exact MeasurableSet.iUnion fun y => by split_ifs <;> [exact hg y; exact MeasurableSet.empty]

private theorem measurableFibers_bind {X S Y : Type*} [MeasurableSpace X] [Countable S]
    {g : X → S} (hg : MeasurableFibers g)
    {h : S → X → Y} (hh : ∀ s, MeasurableFibers (h s)) :
    MeasurableFibers (fun x => h (g x) x) := fun y => by
  have heq : (fun x => h (g x) x) ⁻¹' {y} = ⋃ s : S, (g ⁻¹' {s}) ∩ (h s ⁻¹' {y}) := by
    ext x; simp
  rw [heq]
  exact MeasurableSet.iUnion fun s => (hg s).inter (hh s y)

private theorem measurableFibers_list_find? {X α : Type*} [MeasurableSpace X]
    (l : List α) (p : α → X → Prop) [∀ a, DecidablePred (p a)]
    (hp : ∀ a ∈ l, MeasurableSet { x | p a x }) :
    MeasurableFibers (fun x => l.find? (fun a => decide (p a x))) := by
  induction l with
  | nil => exact measurableFibers_const none
  | cons a rest ih =>
    have ha : MeasurableSet { x | p a x } := hp a List.mem_cons_self
    have hrest := ih (fun b hb => hp b (List.mem_cons_of_mem a hb))
    intro opt
    have heq : (fun x => (a :: rest).find? (fun b => decide (p b x))) ⁻¹' {opt} =
        ({ x | p a x } ∩ { x | some a = opt }) ∪
        ({ x | p a x }ᶜ ∩ (fun x => rest.find? (fun b => decide (p b x))) ⁻¹' {opt}) := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_setOf_eq, mem_compl_iff]
      by_cases h : p a x <;> simp [List.find?, h]
    rw [heq]
    exact (ha.inter (MeasurableSet.const _)).union (ha.compl.inter (hrest opt))

theorem measurableFibers_stepState_fixed (N : ℕ) (T : ℝ) (Λ : ℚ → ℝ)
    (st : CantorState N) (u : Fin N) :
    MeasurableFibers (fun t' : Fin (N - 1) → ℝ => stepState T Λ (liftT N t') st u) := by
  classical
  have hfind : MeasurableFibers
      (fun t' : Fin (N - 1) → ℝ =>
        st.anchors.find? (fun a => decide (circDist T (liftT N t' u) (liftT N t' a) < Λ ((st.r_low + st.R_high) / 2)))) := by
    refine measurableFibers_list_find? st.anchors _ fun a _ => ?_
    exact measurableSet_lt (measurable_circDist_liftT N T u a) measurable_const
  let post : Option (Fin N) → CantorState N := fun opt =>
    match opt with
    | some a =>
      { anchors := st.anchors, clusterOf := Function.update st.clusterOf u a
        innerScale := Function.update st.innerScale u ((st.r_low + st.R_high) / 2)
        assigned := insert u st.assigned, r_low := (st.r_low + st.R_high) / 2
        R_high := st.R_high, depth := st.depth + 1 }
    | none =>
      { anchors := u :: st.anchors, clusterOf := Function.update st.clusterOf u u
        innerScale := st.innerScale, assigned := insert u st.assigned
        r_low := st.r_low, R_high := (st.r_low + st.R_high) / 2, depth := st.depth + 1 }
  have hcomp := measurableFibers_comp hfind post
  convert hcomp using 1
  funext t'
  unfold stepState
  dsimp only [post]
  congr 1

theorem measurableFibers_foldl_stepState (N : ℕ) (T : ℝ) (Λ : ℚ → ℝ) :
    ∀ (us : List (Fin N)) (init : (Fin (N - 1) → ℝ) → CantorState N),
      MeasurableFibers init →
      MeasurableFibers (fun t' : Fin (N - 1) → ℝ => us.foldl (stepState T Λ (liftT N t')) (init t'))
  | [], init, hinit => hinit
  | u :: rest, init, hinit => by
    simp only [List.foldl_cons]
    refine measurableFibers_foldl_stepState N T Λ rest
      (fun t' => stepState T Λ (liftT N t') (init t') u) ?_
    exact measurableFibers_bind hinit (fun st => measurableFibers_stepState_fixed N T Λ st u)

theorem measurableFibers_classifyConfig (N : ℕ) (hN : 2 ≤ N) (T : ℝ) (Λ : ℚ → ℝ) :
    MeasurableFibers (fun t' : Fin (N - 1) → ℝ => classifyConfig N hN T Λ (liftT N t')) := by
  classical
  unfold classifyConfig
  let escFn : (Fin (N - 1) → ℝ) → Finset (Fin N) := fun t' =>
    Finset.univ.filter (fun j : Fin N =>
      1 ≤ j.val ∧ Λ (baseExp N j.val) ≤ circDist T (liftT N t' j) (liftT N t' ⟨0, by omega⟩))
  have hesc : MeasurableFibers escFn := by
    intro S
    have hfib : escFn ⁻¹' {S} = ⋂ j : Fin N,
        if j ∈ S then
          { t' | 1 ≤ j.val ∧ Λ (baseExp N j.val) ≤ circDist T (liftT N t' j) (liftT N t' ⟨0, by omega⟩) }
        else
          { t' | ¬ (1 ≤ j.val ∧ Λ (baseExp N j.val) ≤ circDist T (liftT N t' j) (liftT N t' ⟨0, by omega⟩)) } := by
      ext t'
      simp only [mem_preimage, mem_singleton_iff, mem_iInter, escFn, Finset.ext_iff,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h j; by_cases hj : j ∈ S
        · simp only [hj, ↓reduceIte, mem_setOf_eq]; exact (h j).mpr hj
        · simp only [hj, ↓reduceIte, mem_setOf_eq]; intro h1; exact hj ((h j).mp h1)
      · intro h j; have hj := h j; by_cases hmem : j ∈ S
        · simp only [hmem, ↓reduceIte, mem_setOf_eq] at hj; exact ⟨fun _ => hmem, fun _ => hj⟩
        · simp only [hmem, ↓reduceIte, mem_setOf_eq] at hj; exact ⟨fun h1 => (hj h1).elim, fun h2 => (hmem h2).elim⟩
    rw [hfib]
    refine MeasurableSet.iInter fun j => ?_
    have hpred : MeasurableSet
        { t' : Fin (N - 1) → ℝ | 1 ≤ j.val ∧ Λ (baseExp N j.val) ≤ circDist T (liftT N t' j) (liftT N t' ⟨0, by omega⟩) } :=
      (MeasurableSet.const _).inter (measurableSet_le measurable_const (measurable_circDist_liftT N T j ⟨0, by omega⟩))
    split_ifs
    · exact hpred
    · exact hpred.compl
  let body : Finset (Fin N) → (Fin (N - 1) → ℝ) → CantorState N := fun S t' =>
    if hne : S.Nonempty then
      (unassignedDesc N (S.max' hne)).foldl (stepState T Λ (liftT N t'))
        (outerInitState N hN (S.max' hne))
    else
      boxState N hN
  have hbody : ∀ S, MeasurableFibers (body S) := fun S => by
    dsimp only [body]
    by_cases hne : S.Nonempty
    · simp only [hne, ↓reduceDIte]
      exact measurableFibers_foldl_stepState N T Λ (unassignedDesc N (S.max' hne))
        (fun _ => outerInitState N hN (S.max' hne)) (measurableFibers_const _)
    · simp only [hne, ↓reduceDIte]
      exact measurableFibers_const _
  have hbind := measurableFibers_bind hesc hbody
  convert hbind using 1

/-- The Bell-number stratum $R_P(\boldsymbol{\Lambda}) \subseteq [-T, T]^{N-1} \times [0, 1]^{N-1}$. -/
def stratumSet (N : ℕ) (hN : 2 ≤ N) (T : ℝ) (Λ : ℚ → ℝ) (hS : ScaleSeparated N T Λ)
    (P : Finpartition (Finset.univ : Finset (Fin N))) : Set (TorusCoords N) :=
  { tv ∈ torusBox N T |
    leafPartition (classifyConfig N hN T Λ (liftT N tv.1))
      (classifyConfig_valid hS (liftT N tv.1)).1
      (classifyConfig_valid hS (liftT N tv.1)).2 = P }

theorem measurableSet_stratumSet (N : ℕ) (hN : 2 ≤ N) (T : ℝ) (Λ : ℚ → ℝ)
    (hS : ScaleSeparated N T Λ) (P : Finpartition (Finset.univ : Finset (Fin N))) :
    MeasurableSet (stratumSet N hN T Λ hS P) := by
  classical
  let partOf : CantorState N → Finset (Finset (Fin N)) := fun st =>
    st.anchors.toFinset.image (fun a => Finset.univ.filter (fun v => st.clusterOf v = a))
  have hfib_t : MeasurableSet
      ((fun t' : Fin (N - 1) → ℝ => partOf (classifyConfig N hN T Λ (liftT N t'))) ⁻¹' {P.parts}) :=
    measurableFibers_comp (measurableFibers_classifyConfig N hN T Λ) partOf P.parts
  have heq : stratumSet N hN T Λ hS P =
      torusBox N T ∩ (Prod.fst ⁻¹'
        ((fun t' : Fin (N - 1) → ℝ => partOf (classifyConfig N hN T Λ (liftT N t'))) ⁻¹' {P.parts})) := by
    ext tv
    simp only [stratumSet, mem_setOf_eq, mem_inter_iff, mem_preimage, mem_singleton_iff, partOf,
      Finpartition.ext_iff, leafPartition]
  rw [heq]
  exact (measurableSet_torusBox N T).inter (measurable_fst hfib_t)

theorem stratumSet_pairwiseDisjoint (N : ℕ) (hN : 2 ≤ N) (T : ℝ) (Λ : ℚ → ℝ)
    (hS : ScaleSeparated N T Λ) :
    (Set.univ : Set (Finpartition (Finset.univ : Finset (Fin N)))).PairwiseDisjoint
      (stratumSet N hN T Λ hS) := by
  intro P₁ _ P₂ _ hne; change Disjoint _ _; rw [Set.disjoint_left]; intro tv h1 h2; exact hne (h1.2.symm.trans h2.2)

theorem biUnion_stratumSet (N : ℕ) (hN : 2 ≤ N) (T : ℝ) (Λ : ℚ → ℝ)
    (hS : ScaleSeparated N T Λ) :
    (⋃ P ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin N)))),
      stratumSet N hN T Λ hS P) = torusBox N T := by
  ext tv
  simp only [mem_iUnion, Finset.mem_univ, exists_true_left, stratumSet, mem_setOf_eq]
  constructor
  · rintro ⟨_, hbox, _⟩; exact hbox
  · intro hbox
    exact ⟨leafPartition (classifyConfig N hN T Λ (liftT N tv.1))
        (classifyConfig_valid hS _).1 (classifyConfig_valid hS _).2, hbox, rfl⟩

/-- **Exact Mathlib Lebesgue Integral Decomposition over Bell Strata:**
    For every Bochner-integrable function $f : \mathrm{TorusCoords}\,N \to \mathbb{C}$ on `torusBox N T`,
    $\int_{x \in \mathrm{torusBox}\,N\,T} f(x) = \sum_{P} \int_{x \in \mathrm{stratumSet}\,P} f(x)$. -/
theorem integral_torusBox_eq_sum_strata (N : ℕ) (hN : 2 ≤ N) (T : ℝ) (Λ : ℚ → ℝ)
    (hS : ScaleSeparated N T Λ) {f : TorusCoords N → ℂ}
    (hf : IntegrableOn f (torusBox N T) volume) :
    ∫ x in torusBox N T, f x =
      ∑ P : Finpartition (Finset.univ : Finset (Fin N)),
        ∫ x in stratumSet N hN T Λ hS P, f x := by
  classical
  rw [← biUnion_stratumSet N hN T Λ hS]
  refine MeasureTheory.integral_biUnion_finset Finset.univ
    (fun P _ => measurableSet_stratumSet N hN T Λ hS P)
    (fun P₁ _ P₂ _ hne => stratumSet_pairwiseDisjoint N hN T Λ hS trivial trivial hne)
    (fun P _ => hf.mono_set (fun _ hx => hx.1))

end Partition

end ZerbiniFOLD


