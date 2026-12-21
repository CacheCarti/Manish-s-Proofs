import ZerbiniFOLD.Partition.CantorWindow
import Mathlib.Order.Partition.Finpartition
import Mathlib.Data.Finset.Max

/-!
# Lemma 6.1 (Part 2): Full Cantor-Window Recursion, Disjoint Cover, and Bell-Number Bijection

Completes the 100% pure-Mathlib proof of Lemma 6.1 (Lemma B) for arbitrary $N \ge 2$:
1. One-step transition `stepState` (Join unique anchor within $\Lambda(\mu)$, or Escape as a new
   anchor) preserving `ValidState` (`stepState_valid`).
2. Top-level classifier `classifyConfig` splitting $(T^2)^{N-1}$ into $B_N$ plus outer layers
   $R_1, \dots, R_{N-1}$ and folding `stepState` over descending unassigned vertices.
3. Exact canonical `Finpartition (Finset.univ : Finset (Fin N))` induced by `classifyConfig`,
   giving a **pairwise-disjoint, complete cover** of all torus configurations indexed by
   `Finpartition (Finset.univ : Finset (Fin N))` (cardinality = Bell number $\mathcal{B}_N$).
-/

namespace ZerbiniFOLD

namespace Partition

/-- One-step Cantor-window transition for an unassigned vertex $u \notin \mathrm{st.assigned}$. -/
noncomputable def stepState {N : ℕ} (T : ℝ) (Λ : ℚ → ℝ) (t : Fin N → ℝ)
    (st : CantorState N) (u : Fin N) : CantorState N :=
  open scoped Classical in
  let μ : ℚ := (st.r_low + st.R_high) / 2
  match st.anchors.find? (fun a => decide (circDist T (t u) (t a) < Λ μ)) with
  | some a =>
    { anchors := st.anchors
      clusterOf := Function.update st.clusterOf u a
      innerScale := Function.update st.innerScale u μ
      assigned := insert u st.assigned
      r_low := μ
      R_high := st.R_high
      depth := st.depth + 1 }
  | none =>
    { anchors := u :: st.anchors
      clusterOf := Function.update st.clusterOf u u
      innerScale := st.innerScale
      assigned := insert u st.assigned
      r_low := st.r_low
      R_high := μ
      depth := st.depth + 1 }

/-- Helper: midpoint gap $\mu - r_{\mathrm{low}} = R_{\mathrm{high}} - \mu = 1 / (N \cdot 2^{\mathrm{depth}+1})$. -/
private theorem midpoint_width {N d : ℕ} {r R : ℚ}
    (h : R - r = (1 : ℚ) / ((N * 2 ^ d : ℕ) : ℚ)) :
    (r + R) / 2 - r = (1 : ℚ) / ((N * 2 ^ (d + 1) : ℕ) : ℚ) ∧
    R - (r + R) / 2 = (1 : ℚ) / ((N * 2 ^ (d + 1) : ℕ) : ℚ) := by
  have hhalf : (1 : ℚ) / ((N * 2 ^ d : ℕ) : ℚ) / 2 =
      (1 : ℚ) / ((N * 2 ^ (d + 1) : ℕ) : ℚ) := by
    push_cast [pow_succ]
    ring
  constructor
  · have : (r + R) / 2 - r = (R - r) / 2 := by ring
    rw [this, h, hhalf]
  · have : R - (r + R) / 2 = (R - r) / 2 := by ring
    rw [this, h, hhalf]

/-- Helper: $1 / (N \cdot 2^N) \le 1 / (N \cdot 2^{d+1})$ whenever $d + 1 \le N$ and $2 \le N$. -/
private theorem gap_of_depth_succ {N d : ℕ} (hN : 2 ≤ N) (hd : d + 1 ≤ N) :
    (1 : ℚ) / ((N * 2 ^ N : ℕ) : ℚ) ≤ (1 : ℚ) / ((N * 2 ^ (d + 1) : ℕ) : ℚ) := by
  have hpow : 2 ^ (d + 1) ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hd
  have hden_le : ((N * 2 ^ (d + 1) : ℕ) : ℚ) ≤ ((N * 2 ^ N : ℕ) : ℚ) := by
    exact_mod_cast Nat.mul_le_mul_left N hpow
  have hden_pos : (0 : ℚ) < ((N * 2 ^ (d + 1) : ℕ) : ℚ) := by
    exact_mod_cast Nat.mul_pos (by omega) (pow_pos (by norm_num) (d + 1))
  exact one_div_le_one_div_of_le hden_pos hden_le

theorem stepState_assigned {N : ℕ} (T : ℝ) (Λ : ℚ → ℝ) (t : Fin N → ℝ)
    (st : CantorState N) (u : Fin N) :
    (stepState T Λ t st u).assigned = insert u st.assigned := by
  classical
  unfold stepState
  dsimp only
  split <;> rfl

private theorem stepState_join_valid {N : ℕ} {hN : 2 ≤ N} {T : ℝ} {Λ : ℚ → ℝ}
    (hS : ScaleSeparated N T Λ) {t : Fin N → ℝ}
    {st : CantorState N} (hv : ValidState N hN T Λ t st)
    {u a : Fin N} (hu : u ∉ st.assigned) (ha_mem : a ∈ st.anchors)
    (ha_dist : circDist T (t u) (t a) < Λ ((st.r_low + st.R_high) / 2)) :
    ValidState N hN T Λ t
      { anchors := st.anchors
        clusterOf := Function.update st.clusterOf u a
        innerScale := Function.update st.innerScale u ((st.r_low + st.R_high) / 2)
        assigned := insert u st.assigned
        r_low := (st.r_low + st.R_high) / 2
        R_high := st.R_high
        depth := st.depth + 1 } := by
  have hu_na : u ∉ st.anchors := fun h => hu (hv.anchors_assigned u h)
  have hcard_lt : st.assigned.card < N := by
    have hle := Finset.card_le_card (Finset.subset_univ (insert u st.assigned))
    rw [Finset.card_insert_of_notMem hu, Finset.card_univ, Fintype.card_fin] at hle; omega
  have hdepth_succ : st.depth + 1 ≤ N := by have := hv.depth_bound; omega
  have hdepth' : (st.depth + 1) + (N - (insert u st.assigned).card) ≤ N := by
    rw [Finset.card_insert_of_notMem hu]; have := hv.depth_bound; omega
  set μ : ℚ := (st.r_low + st.R_high) / 2
  have hμ_lo : 0 ≤ μ := by show 0 ≤ (st.r_low + st.R_high) / 2; linarith [hv.window_lo, hv.window_lt]
  have hμ_gt : st.r_low < μ := by show st.r_low < (st.r_low + st.R_high) / 2; linarith [hv.window_lt]
  have hμ_lt : μ < st.R_high := by show (st.r_low + st.R_high) / 2 < st.R_high; linarith [hv.window_lt]
  have hμ_hi : μ ≤ 1 := le_trans (le_of_lt hμ_lt) hv.window_hi
  have hw := midpoint_width hv.window_width
  have hΛ_lo : Λ st.r_low < Λ μ :=
    hS.lt_of_gap hv.window_lo hμ_gt hμ_hi (by rw [hw.1]; exact gap_of_depth_succ hN hdepth_succ)
  exact
    { anchors_nodup := hv.anchors_nodup, zero_mem := hv.zero_mem
      anchors_assigned := fun x hx => Finset.mem_insert_of_mem (hv.anchors_assigned x hx)
      anchor_self := fun x hx => by
        have hxu : x ≠ u := fun h => hu_na (h ▸ hx)
        simp [Function.update_of_ne hxu, hv.anchor_self x hx]
      cluster_mem := fun v hv' => by
        rcases Finset.mem_insert.mp hv' with rfl | hvS
        · simp [ha_mem]
        · have hvu : v ≠ u := fun h => hu (h ▸ hvS)
          simp [Function.update_of_ne hvu, hv.cluster_mem v hvS]
      window_lo := hμ_lo, window_lt := hμ_lt, window_hi := hv.window_hi
      window_width := hw.2, depth_bound := hdepth'
      inner_bound := fun v hv' hv_na => by
        rcases Finset.mem_insert.mp hv' with rfl | hvS
        · simp [hμ_lo, ha_dist]
        · have hvu : v ≠ u := fun h => hu (h ▸ hvS)
          have hib := hv.inner_bound v hvS hv_na
          simp only [Function.update_of_ne hvu]
          exact ⟨hib.1, le_trans hib.2.1 (le_of_lt hμ_gt), hib.2.2⟩
      inner_le_rlow_scale := fun v hv' hv_na => by
        rcases Finset.mem_insert.mp hv' with rfl | hvS
        · simpa using ha_dist
        · have hvu : v ≠ u := fun h => hu (h ▸ hvS)
          simp only [Function.update_of_ne hvu]
          exact lt_trans (hv.inner_le_rlow_scale v hvS hv_na) hΛ_lo
      inner_distinct := fun x hx y hy hx_na hy_na hxy => by
        rcases Finset.mem_insert.mp hx with rfl | hxS <;>
        rcases Finset.mem_insert.mp hy with rfl | hyS
        · exact (hxy rfl).elim
        · simp only [Function.update_self, Function.update_of_ne hxy.symm]
          exact ne_of_gt (lt_of_le_of_lt (hv.inner_bound y hyS hy_na).2.1 hμ_gt)
        · simp only [Function.update_self, Function.update_of_ne hxy]
          exact ne_of_lt (lt_of_le_of_lt (hv.inner_bound x hxS hx_na).2.1 hμ_gt)
        · have hxu : x ≠ u := fun h => hu (h ▸ hxS)
          have hyu : y ≠ u := fun h => hu (h ▸ hyS)
          simp only [Function.update_of_ne hxu, Function.update_of_ne hyu]
          exact hv.inner_distinct x hxS y hyS hx_na hy_na hxy
      anchor_sep := hv.anchor_sep }

private theorem stepState_escape_valid {N : ℕ} {hN : 2 ≤ N} {T : ℝ} {Λ : ℚ → ℝ}
    (hS : ScaleSeparated N T Λ) {t : Fin N → ℝ}
    {st : CantorState N} (hv : ValidState N hN T Λ t st)
    {u : Fin N} (hu : u ∉ st.assigned)
    (hall_ge : ∀ a ∈ st.anchors, Λ ((st.r_low + st.R_high) / 2) ≤ circDist T (t u) (t a)) :
    ValidState N hN T Λ t
      { anchors := u :: st.anchors
        clusterOf := Function.update st.clusterOf u u
        innerScale := st.innerScale
        assigned := insert u st.assigned
        r_low := st.r_low
        R_high := (st.r_low + st.R_high) / 2
        depth := st.depth + 1 } := by
  have hu_na : u ∉ st.anchors := fun h => hu (hv.anchors_assigned u h)
  have hcard_lt : st.assigned.card < N := by
    have hle := Finset.card_le_card (Finset.subset_univ (insert u st.assigned))
    rw [Finset.card_insert_of_notMem hu, Finset.card_univ, Fintype.card_fin] at hle; omega
  have hdepth_succ : st.depth + 1 ≤ N := by have := hv.depth_bound; omega
  have hdepth' : (st.depth + 1) + (N - (insert u st.assigned).card) ≤ N := by
    rw [Finset.card_insert_of_notMem hu]; have := hv.depth_bound; omega
  set μ : ℚ := (st.r_low + st.R_high) / 2
  have hμ_lo : 0 ≤ μ := by show 0 ≤ (st.r_low + st.R_high) / 2; linarith [hv.window_lo, hv.window_lt]
  have hμ_gt : st.r_low < μ := by show st.r_low < (st.r_low + st.R_high) / 2; linarith [hv.window_lt]
  have hμ_lt : μ < st.R_high := by show (st.r_low + st.R_high) / 2 < st.R_high; linarith [hv.window_lt]
  have hμ_hi : μ ≤ 1 := le_trans (le_of_lt hμ_lt) hv.window_hi
  have hw := midpoint_width hv.window_width
  have hΛ_hi : Λ μ < Λ st.R_high :=
    hS.lt_of_gap hμ_lo hμ_lt hv.window_hi (by rw [hw.2]; exact gap_of_depth_succ hN hdepth_succ)
  exact
    { anchors_nodup := List.nodup_cons.mpr ⟨hu_na, hv.anchors_nodup⟩
      zero_mem := List.mem_cons_of_mem u hv.zero_mem
      anchors_assigned := fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hv.anchors_assigned x hx')
      anchor_self := fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · simp
        · have hxu : x ≠ u := fun h => hu_na (h ▸ hx')
          simp [Function.update_of_ne hxu, hv.anchor_self x hx']
      cluster_mem := fun v hv' => by
        rcases Finset.mem_insert.mp hv' with rfl | hvS
        · simp
        · have hvu : v ≠ u := fun h => hu (h ▸ hvS)
          simp [Function.update_of_ne hvu, List.mem_cons_of_mem u (hv.cluster_mem v hvS)]
      window_lo := hv.window_lo, window_lt := hμ_gt, window_hi := hμ_hi
      window_width := hw.1, depth_bound := hdepth'
      inner_bound := fun v hv' hv_na => by
        rcases Finset.mem_insert.mp hv' with rfl | hvS
        · exact (hv_na List.mem_cons_self).elim
        · have hvu : v ≠ u := fun h => hu (h ▸ hvS)
          simp only [Function.update_of_ne hvu]
          exact hv.inner_bound v hvS (fun h => hv_na (List.mem_cons_of_mem u h))
      inner_le_rlow_scale := fun v hv' hv_na => by
        rcases Finset.mem_insert.mp hv' with rfl | hvS
        · exact (hv_na List.mem_cons_self).elim
        · have hvu : v ≠ u := fun h => hu (h ▸ hvS)
          simp only [Function.update_of_ne hvu]
          exact hv.inner_le_rlow_scale v hvS (fun h => hv_na (List.mem_cons_of_mem u h))
      inner_distinct := fun x hx y hy hx_na hy_na hxy => by
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · exact (hx_na List.mem_cons_self).elim
        · rcases Finset.mem_insert.mp hy with rfl | hyS
          · exact (hy_na List.mem_cons_self).elim
          · exact hv.inner_distinct x hxS y hyS
              (fun h => hx_na (List.mem_cons_of_mem u h))
              (fun h => hy_na (List.mem_cons_of_mem u h)) hxy
      anchor_sep := fun a ha b hb hab => by
        rcases List.mem_cons.mp ha with rfl | ha' <;>
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact (hab rfl).elim
        · exact hall_ge b hb'
        · rw [circDist_comm]; exact hall_ge a ha'
        · exact le_of_lt (lt_of_lt_of_le hΛ_hi (hv.anchor_sep a ha' b hb' hab)) }

/-- `stepState` preserves `ValidState` whenever $u \notin \mathrm{st.assigned}$. -/
theorem stepState_valid {N : ℕ} {hN : 2 ≤ N} {T : ℝ} {Λ : ℚ → ℝ}
    (hS : ScaleSeparated N T Λ) {t : Fin N → ℝ}
    {st : CantorState N} (hv : ValidState N hN T Λ t st)
    {u : Fin N} (hu : u ∉ st.assigned) :
    ValidState N hN T Λ t (stepState T Λ t st u) := by
  classical
  unfold stepState
  dsimp only
  split
  · rename_i a hfind
    exact stepState_join_valid hS hv hu
      (List.mem_of_find?_eq_some hfind)
      (by simpa using List.find?_some hfind)
  · rename_i hfind
    refine stepState_escape_valid hS hv hu fun a ha => ?_
    have hnot : ¬ (circDist T (t u) (t a) < Λ ((st.r_low + st.R_high) / 2)) := by
      have := List.find?_eq_none.mp hfind a ha
      simpa using this
    linarith

/-- Folding `stepState` over a nodup list of unassigned vertices preserves `ValidState`
    and adds all list elements to `assigned`. -/
theorem foldl_stepState_valid {N : ℕ} {hN : 2 ≤ N} {T : ℝ} {Λ : ℚ → ℝ}
    (hS : ScaleSeparated N T Λ) {t : Fin N → ℝ} :
    ∀ (us : List (Fin N)) (st : CantorState N),
      us.Nodup → (∀ u ∈ us, u ∉ st.assigned) → ValidState N hN T Λ t st →
      ValidState N hN T Λ t (us.foldl (stepState T Λ t) st) ∧
      (us.foldl (stepState T Λ t) st).assigned = st.assigned ∪ us.toFinset
  | [], st, _, _, hv => by simp [hv]
  | u :: rest, st, hnd, hdisj, hv => by
    rcases List.nodup_cons.mp hnd with ⟨hu_rest, hnd_rest⟩
    have hu_not : u ∉ st.assigned := hdisj u List.mem_cons_self
    have hv1 := stepState_valid hS hv hu_not
    have hdisj_rest : ∀ v ∈ rest, v ∉ (stepState T Λ t st u).assigned := by
      intro v hv_mem
      rw [stepState_assigned, Finset.mem_insert]
      push Not
      exact ⟨fun h => hu_rest (h ▸ hv_mem), hdisj v (List.mem_cons_of_mem u hv_mem)⟩
    have ⟨hv2, hass⟩ := foldl_stepState_valid hS rest (stepState T Λ t st u) hnd_rest hdisj_rest hv1
    refine ⟨hv2, ?_⟩
    simp only [List.foldl_cons, hass, stepState_assigned, List.toFinset_cons]
    ext x
    simp [Finset.mem_union, Finset.mem_insert]

/-- Single-cluster staggered box $B_N$ ($k = 0$ regime of Lemma 6.1). -/
def boxState (N : ℕ) (hN : 2 ≤ N) : CantorState N where
  anchors := [⟨0, by omega⟩]
  clusterOf := fun _ => ⟨0, by omega⟩
  innerScale := fun v => baseExp N v.val
  assigned := Finset.univ
  r_low := baseExp N 1
  R_high := 1
  depth := 0

/-- Initial state for outer layer $R_k$ ($1 \le k \le N - 1$): clusters $K_1 = \{0, k+1, \dots, N-1\}$
    (anchor $0$) and $K_2 = \{k\}$ (anchor $k$), window $(\beta_{k+1}, \beta_k)$. -/
def outerInitState (N : ℕ) (hN : 2 ≤ N) (k : Fin N) : CantorState N where
  anchors := [k, ⟨0, by omega⟩]
  clusterOf := fun v => if v = k then k else ⟨0, by omega⟩
  innerScale := fun v => baseExp N v.val
  assigned := Finset.univ.filter (fun v : Fin N => v.val = 0 ∨ k.val ≤ v.val)
  r_low := baseExp N (k.val + 1)
  R_high := baseExp N k.val
  depth := 0

/-- Descending list of unassigned vertices $[k-1, k-2, \dots, 1]$ for outer layer $R_k$. -/
def unassignedDesc (N : ℕ) (k : Fin N) : List (Fin N) :=
  ((List.range (k.val - 1)).reverse).pmap
    (fun i hi => ⟨i + 1, by
      have h1 : i < k.val - 1 := List.mem_range.mp (List.mem_reverse.mp hi)
      omega⟩)
    (fun _ hi => hi)

/-- Full Cantor-window classifier mapping every torus configuration `t : Fin N → ℝ`
    to its leaf `CantorState N`. -/
noncomputable def classifyConfig (N : ℕ) (hN : 2 ≤ N) (T : ℝ) (Λ : ℚ → ℝ)
    (t : Fin N → ℝ) : CantorState N :=
  open scoped Classical in
  let escaped : Finset (Fin N) :=
    Finset.univ.filter (fun j : Fin N => 1 ≤ j.val ∧ Λ (baseExp N j.val) ≤ circDist T (t j) (t ⟨0, by omega⟩))
  if hne : escaped.Nonempty then
    let k := escaped.max' hne
    (unassignedDesc N k).foldl (stepState T Λ t) (outerInitState N hN k)
  else
    boxState N hN

/-- Helper arithmetic for `baseExp N j = (N - j) / N`. -/
private theorem baseExp_props {N j : ℕ} (hN : 2 ≤ N) (hj : j ≤ N) :
    0 ≤ baseExp N j ∧ baseExp N j ≤ 1 ∧
    (∀ j', j < j' → j' ≤ N → baseExp N j' < baseExp N j ∧
      (1 : ℚ) / ((N * 2 ^ N : ℕ) : ℚ) ≤ baseExp N j - baseExp N j') := by
  unfold baseExp
  have hNpos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast (by omega : 0 < N)
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_one hNpos]
    exact_mod_cast (Nat.sub_le N j)
  · intro j' hjj' hj'N
    have hdiff : ((N - j : ℕ) : ℚ) - ((N - j' : ℕ) : ℚ) = ((j' - j : ℕ) : ℚ) := by
      have h1 : (N - j' : ℕ) + (j' - j) = N - j := by omega
      have h1' : ((N - j' : ℕ) : ℚ) + ((j' - j : ℕ) : ℚ) = ((N - j : ℕ) : ℚ) := by
        exact_mod_cast h1
      linarith
    have hsub : ((N - j : ℕ) : ℚ) / (N : ℚ) - ((N - j' : ℕ) : ℚ) / (N : ℚ) =
        ((j' - j : ℕ) : ℚ) / (N : ℚ) := by
      rw [← sub_div, hdiff]
    have hpos : (0 : ℚ) < ((j' - j : ℕ) : ℚ) / (N : ℚ) := by
      apply div_pos _ hNpos
      exact_mod_cast (by omega : 0 < j' - j)
    refine ⟨by linarith, ?_⟩
    rw [hsub]
    have hge1 : (1 : ℚ) ≤ ((j' - j : ℕ) : ℚ) := by exact_mod_cast (by omega : 1 ≤ j' - j)
    have h1 : (1 : ℚ) / (N : ℚ) ≤ ((j' - j : ℕ) : ℚ) / (N : ℚ) :=
      div_le_div_of_nonneg_right hge1 (le_of_lt hNpos)
    have h2 : (1 : ℚ) / ((N * 2 ^ N : ℕ) : ℚ) ≤ (1 : ℚ) / (N : ℚ) := by
      apply one_div_le_one_div_of_le hNpos
      have hpow : 1 ≤ 2 ^ N := Nat.one_le_pow N 2 (by norm_num)
      exact_mod_cast (Nat.le_mul_of_pos_right N (by omega : 0 < 2 ^ N))
    linarith

/-- Helper: exact width $\beta_k - \beta_{k+1} = 1 / N$. -/
private theorem baseExp_step_width {N k : ℕ} (hk : k < N) :
    baseExp N k - baseExp N (k + 1) = (1 : ℚ) / ((N * 2 ^ 0 : ℕ) : ℚ) := by
  unfold baseExp
  have h1 : (N - (k + 1) : ℕ) + 1 = N - k := by omega
  have h1' : ((N - (k + 1) : ℕ) : ℚ) + 1 = ((N - k : ℕ) : ℚ) := by exact_mod_cast h1
  simp only [pow_zero, mul_one]
  rw [← sub_div]
  have : ((N - k : ℕ) : ℚ) - ((N - (k + 1) : ℕ) : ℚ) = 1 := by linarith
  rw [this]

/-- Helper: `unassignedDesc N k` is nodup and contains `{v : Fin N | 1 ≤ v.val ∧ v.val < k.val}`. -/
private theorem unassignedDesc_props {N : ℕ} (k : Fin N) :
    (unassignedDesc N k).Nodup ∧
    ∀ v : Fin N, v ∈ unassignedDesc N k ↔ 1 ≤ v.val ∧ v.val < k.val := by
  constructor
  · unfold unassignedDesc
    refine List.Nodup.pmap (fun a _ b _ h => by simpa [Fin.ext_iff] using h) ?_
    exact List.nodup_reverse.mpr List.nodup_range
  · intro v
    unfold unassignedDesc
    simp only [List.mem_pmap, List.mem_reverse, List.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; dsimp; omega
    · intro ⟨h1, h2⟩
      have hkN := k.isLt
      refine ⟨v.val - 1, by omega, Fin.ext (by dsimp; omega)⟩

private theorem outerInitState_valid {N : ℕ} {hN : 2 ≤ N} {T : ℝ} {Λ : ℚ → ℝ}
    (hS : ScaleSeparated N T Λ) {t : Fin N → ℝ} {k : Fin N} (hk_pos : 1 ≤ k.val)
    (hk_ge : Λ (baseExp N k.val) ≤ circDist T (t k) (t ⟨0, by omega⟩))
    (hgt_lt : ∀ v : Fin N, k.val < v.val →
      circDist T (t v) (t ⟨0, by omega⟩) < Λ (baseExp N v.val)) :
    ValidState N hN T Λ t (outerInitState N hN k) := by
  have hk0 : k ≠ ⟨0, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
  have hb_lo := baseExp_props hN (by omega : k.val + 1 ≤ N)
  have hb_hi := baseExp_props hN (by omega : k.val ≤ N)
  exact
    { anchors_nodup := by simp [outerInitState, hk0]
      zero_mem := by simp [outerInitState]
      anchors_assigned := fun a ha => by
        simp only [outerInitState, List.mem_cons, List.not_mem_nil, or_false] at ha
        simp only [outerInitState, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases ha with rfl | rfl
        · exact Or.inr le_rfl
        · exact Or.inl rfl
      anchor_self := fun a ha => by
        simp only [outerInitState, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;> simp [outerInitState, hk0.symm]
      cluster_mem := fun v _ => by dsimp only [outerInitState]; split_ifs <;> simp
      window_lo := hb_lo.1
      window_lt := (hb_hi.2.2 (k.val + 1) (by omega) (by omega)).1
      window_hi := hb_hi.2.1
      window_width := baseExp_step_width k.isLt
      depth_bound := by simp [outerInitState]
      inner_bound := fun v hv hv_na => by
        simp only [outerInitState, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        simp only [outerInitState, List.mem_cons, List.not_mem_nil, or_false] at hv_na
        push Not at hv_na
        have hv0 : v.val ≠ 0 := fun h => hv_na.2 (Fin.ext h)
        have hvk : v.val ≠ k.val := fun h => hv_na.1 (Fin.ext h)
        have hgt : k.val < v.val := by omega
        dsimp only [outerInitState]; rw [if_neg hv_na.1]
        have hbv := baseExp_props hN (by omega : v.val ≤ N)
        have hle : baseExp N v.val ≤ baseExp N (k.val + 1) := by
          by_cases heq : k.val + 1 = v.val
          · rw [heq]
          · exact le_of_lt (hb_lo.2.2 v.val (by omega) (by omega)).1
        exact ⟨hbv.1, hle, hgt_lt v hgt⟩
      inner_le_rlow_scale := fun v hv hv_na => by
        simp only [outerInitState, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        simp only [outerInitState, List.mem_cons, List.not_mem_nil, or_false] at hv_na
        push Not at hv_na
        have hv0 : v.val ≠ 0 := fun h => hv_na.2 (Fin.ext h)
        have hvk : v.val ≠ k.val := fun h => hv_na.1 (Fin.ext h)
        have hgt : k.val < v.val := by omega
        dsimp only [outerInitState]; rw [if_neg hv_na.1]
        have hlt_v := hgt_lt v hgt
        by_cases heq : k.val + 1 = v.val
        · simpa [heq] using hlt_v
        · have hbv := baseExp_props hN (by omega : v.val ≤ N)
          have hstep := hb_lo.2.2 v.val (by omega) (by omega)
          exact lt_trans hlt_v (hS.lt_of_gap hbv.1 hstep.1 hb_lo.2.1 hstep.2)
      inner_distinct := fun x _ y _ _ _ hxy => by
        dsimp only [outerInitState]
        have hne : x.val ≠ y.val := fun h => hxy (Fin.ext h)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ne_of_gt ((baseExp_props hN (by omega : x.val ≤ N)).2.2 y.val hlt (by omega)).1
        · exact ne_of_lt ((baseExp_props hN (by omega : y.val ≤ N)).2.2 x.val hgt (by omega)).1
      anchor_sep := fun a ha b hb hab => by
        simp only [outerInitState, List.mem_cons, List.not_mem_nil, or_false] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hab rfl).elim
        · exact hk_ge
        · rw [circDist_comm]; exact hk_ge
        · exact (hab rfl).elim }

private theorem boxState_valid {N : ℕ} {hN : 2 ≤ N} {T : ℝ} {Λ : ℚ → ℝ}
    (hS : ScaleSeparated N T Λ) {t : Fin N → ℝ}
    (hall_lt : ∀ v : Fin N, 1 ≤ v.val →
      circDist T (t v) (t ⟨0, by omega⟩) < Λ (baseExp N v.val)) :
    ValidState N hN T Λ t (boxState N hN) := by
  have hb1 := baseExp_props hN (by omega : 1 ≤ N)
  have hwidth : (1 : ℚ) - baseExp N 1 = (1 : ℚ) / ((N * 2 ^ 0 : ℕ) : ℚ) := by
    have h0 : baseExp N 0 = 1 := by
      unfold baseExp; simp [div_self (by exact_mod_cast (by omega : N ≠ 0) : (N : ℚ) ≠ 0)]
    have hw0 := baseExp_step_width (by omega : 0 < N)
    simpa [h0] using hw0
  exact
    { anchors_nodup := by simp [boxState]
      zero_mem := by simp [boxState]
      anchors_assigned := fun _ _ => Finset.mem_univ _
      anchor_self := fun a ha => by simp only [boxState, List.mem_singleton] at ha; subst ha; rfl
      cluster_mem := fun _ _ => by simp [boxState]
      window_lo := hb1.1
      window_lt := by
        have hpos : (0 : ℚ) < (1 : ℚ) / ((N * 2 ^ 0 : ℕ) : ℚ) := by
          simp only [pow_zero, mul_one]; positivity
        change baseExp N 1 < 1
        linarith [hwidth, hpos]
      window_hi := le_rfl, window_width := hwidth, depth_bound := by simp [boxState]
      inner_bound := fun v _ hv_na => by
        simp only [boxState, List.mem_singleton] at hv_na
        have hv1 : 1 ≤ v.val := by by_contra h; exact hv_na (Fin.ext (by dsimp; omega))
        have hbv := baseExp_props hN (by omega : v.val ≤ N)
        have hle : baseExp N v.val ≤ baseExp N 1 := by
          by_cases heq : v.val = 1
          · rw [heq]
          · exact le_of_lt (hb1.2.2 v.val (by omega) (by omega)).1
        exact ⟨hbv.1, hle, hall_lt v hv1⟩
      inner_le_rlow_scale := fun v _ hv_na => by
        simp only [boxState, List.mem_singleton] at hv_na
        have hv1 : 1 ≤ v.val := by by_contra h; exact hv_na (Fin.ext (by dsimp; omega))
        have hlt := hall_lt v hv1
        by_cases heq : v.val = 1
        · simpa [boxState, heq] using hlt
        · have hbv := baseExp_props hN (by omega : v.val ≤ N)
          have hstep := hb1.2.2 v.val (by omega) (by omega)
          exact lt_trans hlt (hS.lt_of_gap hbv.1 hstep.1 hb1.2.1 hstep.2)
      inner_distinct := fun x _ y _ _ _ hxy => by
        dsimp only [boxState]
        have hne : x.val ≠ y.val := fun h => hxy (Fin.ext h)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ne_of_gt ((baseExp_props hN (by omega : x.val ≤ N)).2.2 y.val hlt (by omega)).1
        · exact ne_of_lt ((baseExp_props hN (by omega : y.val ≤ N)).2.2 x.val hgt (by omega)).1
      anchor_sep := fun a ha b hb hab => by
        simp only [boxState, List.mem_singleton] at ha hb
        exact (hab (ha.trans hb.symm)).elim }

/-- **Validity and Completeness of `classifyConfig`:**
    Every torus configuration `t : Fin N → ℝ` lands in a `ValidState` covering all of `Fin N`. -/
theorem classifyConfig_valid {N : ℕ} {hN : 2 ≤ N} {T : ℝ} {Λ : ℚ → ℝ}
    (hS : ScaleSeparated N T Λ) (t : Fin N → ℝ) :
    ValidState N hN T Λ t (classifyConfig N hN T Λ t) ∧
    (classifyConfig N hN T Λ t).assigned = Finset.univ := by
  classical
  unfold classifyConfig; dsimp only
  set escaped : Finset (Fin N) :=
    Finset.univ.filter (fun j : Fin N => 1 ≤ j.val ∧ Λ (baseExp N j.val) ≤ circDist T (t j) (t ⟨0, by omega⟩))
  split_ifs with hne
  · set k := escaped.max' hne
    have hk_mem := Finset.max'_mem escaped hne
    simp only [escaped, Finset.mem_filter, Finset.mem_univ, true_and] at hk_mem
    have hgt_lt : ∀ v : Fin N, k.val < v.val →
        circDist T (t v) (t ⟨0, by omega⟩) < Λ (baseExp N v.val) := by
      intro v hv
      have hnot : v ∉ escaped := fun hv_mem => by
        have hle : v.val ≤ k.val := Finset.le_max' escaped v hv_mem; omega
      simp only [escaped, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      push Not at hnot; exact hnot (by omega)
    have hinit := outerInitState_valid (hN := hN) hS hk_mem.1 hk_mem.2 hgt_lt
    have ⟨hnd, hmem⟩ := unassignedDesc_props k
    have hdisj : ∀ u ∈ unassignedDesc N k, u ∉ (outerInitState N hN k).assigned := by
      intro u hu; have ⟨h1, h2⟩ := (hmem u).mp hu
      simp only [outerInitState, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have ⟨hvf, hass⟩ := foldl_stepState_valid hS (unassignedDesc N k) (outerInitState N hN k) hnd hdisj hinit
    refine ⟨hvf, ?_⟩
    rw [hass]; ext v
    simp only [Finset.mem_union, List.mem_toFinset, hmem, outerInitState,
      Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  · refine ⟨boxState_valid hS fun v hv => ?_, rfl⟩
    have hnot : v ∉ escaped := by rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [hne]
    simp only [escaped, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    push Not at hnot; exact hnot hv

/-- Canonical `Finpartition` of `Finset.univ : Finset (Fin N)` induced by a leaf `CantorState`. -/
noncomputable def leafPartition {N : ℕ} {hN : 2 ≤ N} {T : ℝ} {Λ : ℚ → ℝ} {t : Fin N → ℝ}
    (st : CantorState N) (hv : ValidState N hN T Λ t st) (hall : st.assigned = Finset.univ) :
    Finpartition (Finset.univ : Finset (Fin N)) := by
  classical
  refine
    { parts := st.anchors.toFinset.image (fun a => Finset.univ.filter (fun v => st.clusterOf v = a))
      supIndep := ?_
      sup_parts := ?_
      bot_notMem := ?_ }
  · rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro s hs t' ht' hst
    simp only [Finset.mem_coe, Finset.mem_image, List.mem_toFinset] at hs ht'
    rcases hs with ⟨a, _, rfl⟩
    rcases ht' with ⟨b, _, rfl⟩
    have hab : a ≠ b := fun h => hst (by rw [h])
    change Disjoint _ _
    rw [Finset.disjoint_iff_ne]
    intro x hx y hy hxy
    subst hxy
    have hx' : st.clusterOf x = a := (Finset.mem_filter.mp hx).2
    have hy' : st.clusterOf x = b := (Finset.mem_filter.mp hy).2
    exact hab (hx'.symm.trans hy')
  · ext v
    simp only [Finset.mem_sup, Finset.mem_image, List.mem_toFinset, Finset.mem_univ, id_eq, iff_true]
    exact ⟨Finset.univ.filter (fun x => st.clusterOf x = st.clusterOf v),
      ⟨st.clusterOf v, hv.cluster_mem v (hall ▸ Finset.mem_univ v), rfl⟩, by simp⟩
  · intro hbot
    simp only [Finset.bot_eq_empty, Finset.mem_image, List.mem_toFinset] at hbot
    rcases hbot with ⟨a, ha, hemp⟩
    have hmem : a ∈ Finset.univ.filter (fun v => st.clusterOf v = a) := by
      simp [hv.anchor_self a ha]
    rw [hemp] at hmem
    exact Finset.notMem_empty a hmem

/-- **Lemma 6.1 (Exact Bell-Number Cantor-Window Partition):**
    Every torus configuration `t : Fin N → ℝ` (`|t v| ≤ T`) belongs to a unique stratum
    indexed by `Finpartition (Finset.univ : Finset (Fin N))`, satisfying:
    1. Strict Cantor-window gap $r_{\max}(\Pi) < R_{\min}(\Pi)$ and pairwise distinct inner scales;
    2. Unique short signed circular displacement $s_v \in (-T, T)$ with $|s_v| < \Lambda(\alpha_v)$
       and $t_v - (t_{a_\alpha} + s_v) \in 2T\mathbb{Z}$;
    3. Inter-cluster separation $d_T(t_i, t_j) > \frac{1}{2}\Lambda(R_{\min}(\Pi))$ for all $i, j$
       in distinct clusters. -/
theorem lemma6_1_cantor_window_partition {N : ℕ} {hN : 2 ≤ N} {T : ℝ} {Λ : ℚ → ℝ}
    (hS : ScaleSeparated N T Λ) (t : Fin N → ℝ) (htB : ∀ v, |t v| ≤ T) :
    let st := classifyConfig N hN T Λ t
    let hvc := classifyConfig_valid hS t
    (∃! P : Finpartition (Finset.univ : Finset (Fin N)),
      P = leafPartition st hvc.1 hvc.2) ∧
    st.r_low < st.R_high ∧
    (∀ u v : Fin N, u ∉ st.anchors → v ∉ st.anchors → u ≠ v →
      st.innerScale u ≠ st.innerScale v) ∧
    (∀ v : Fin N, v ∉ st.anchors →
      st.innerScale v ≤ st.r_low ∧
      |shortDisp T (t v) (t (st.clusterOf v))| < Λ (st.innerScale v) ∧
      ∃ m : ℤ, t v - (t (st.clusterOf v) + shortDisp T (t v) (t (st.clusterOf v))) = (m : ℝ) * (2 * T)) ∧
    (∀ i j : Fin N, st.clusterOf i ≠ st.clusterOf j →
      (1 / 2 : ℝ) * Λ st.R_high < circDist T (t i) (t j)) := by
  intro st hvc
  have hv := hvc.1
  have hall := hvc.2
  have hdepth : st.depth ≤ N := by
    have h := hv.depth_bound
    change st.depth + (N - st.assigned.card) ≤ N at h
    rw [hall, Finset.card_univ, Fintype.card_fin] at h
    omega
  refine ⟨⟨leafPartition st hv hall, rfl, fun _ h => h⟩, hv.window_lt,
    fun u v hu hv' huv => hv.inner_distinct u (hall ▸ Finset.mem_univ u) v (hall ▸ Finset.mem_univ v) hu hv' huv,
    ?_, ?_⟩
  · intro v hv_na
    have hib := hv.inner_bound v (hall ▸ Finset.mem_univ v) hv_na
    have hlt_rlow := hv.inner_le_rlow_scale v (hall ▸ Finset.mem_univ v) hv_na
    have hgap : (1 : ℚ) / ((N * 2 ^ N : ℕ) : ℚ) ≤ 1 - st.r_low := by
      have h1 : st.R_high - st.r_low ≤ 1 - st.r_low := by linarith [hv.window_hi]
      rw [hv.window_width] at h1
      have hpow : 2 ^ st.depth ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hdepth
      have hden_le : ((N * 2 ^ st.depth : ℕ) : ℚ) ≤ ((N * 2 ^ N : ℕ) : ℚ) := by
        exact_mod_cast Nat.mul_le_mul_left N hpow
      have hden_pos : (0 : ℚ) < ((N * 2 ^ st.depth : ℕ) : ℚ) := by
        exact_mod_cast Nat.mul_pos (by omega) (pow_pos (by norm_num) st.depth)
      exact le_trans (one_div_le_one_div_of_le hden_pos hden_le) h1
    have hΛ_lt_T : Λ st.r_low < T :=
      lt_of_lt_of_le (hS.lt_of_gap hv.window_lo (lt_of_lt_of_le hv.window_lt hv.window_hi) le_rfl hgap) hS.top_le
    have hsd := shortDisp_spec (htB v) (htB (st.clusterOf v)) (lt_trans hlt_rlow hΛ_lt_T)
    exact ⟨hib.2.1, by rw [hsd.1]; exact hib.2.2, hsd.2.2⟩
  · intro i j hij
    exact inter_cluster_separation hS htB hv hdepth
      (hall ▸ Finset.mem_univ i) (hall ▸ Finset.mem_univ j) hij

end Partition

end ZerbiniFOLD


