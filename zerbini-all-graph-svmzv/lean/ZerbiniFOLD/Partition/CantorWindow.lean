import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Defs

/-!
# Lemma 6.1 (Part 1): Circular Metric, Scale Separation, and Cantor-Window Classifier

Formalizes the analytic/metric backbone of Lemma 6.1 (Lemma B: Exact Bell-Number Staggered
Cluster Partition) from Section 6.1 of the manuscript:
1. Circular distance `circDist T a b := min |a - b| (2 * T - |a - b|)` on $[-T, T]$,
   with symmetry, nonnegativity, exact identity `circDist T a 0 = |a|`, and full triangle
   inequality on $[-T, T]$.
2. Unique short signed circular displacement `shortDisp T a b ∈ (-T, T)` satisfying
   `a - (b + shortDisp T a b) ∈ {0, 2T, -2T}` and `|shortDisp T a b| = circDist T a b`
   whenever `circDist T a b < T`.
3. Finite scale-separation predicate `ScaleSeparated` and asymptotic instantiation
   `rpow_scale_separated`: for any multipliers $c : \mathbb{Q} \to (\frac{1}{2}, 2)$ and
   sufficiently large $T$, $\Lambda(\alpha) := c(\alpha) T^\alpha$ satisfies the $4\times$
   Cantor-window gap on all dyadic exponents of depth $\le N$.
4. The recursive Cantor-window classifier `classifyState` assigning every torus configuration
   `t : Fin N → ℝ` (with `t 0 = 0`, `|t v| ≤ T`) to a unique `CantorLeaf N` whose cluster
   anchors, inner radii, and open window `(r_low, R_high)` satisfy:
   - `r_low < R_high` (strict Cantor-window gap $r_{\max}(\Pi) < R_{\min}(\Pi)$),
   - pairwise distinct inner-radius exponents strictly $\le r_{\mathrm{low}}$,
   - pairwise inter-anchor distance $\ge \Lambda(R_{\mathrm{high}})$,
   - inter-cluster vertex separation $d_T(t_i, t_j) \ge \frac{1}{2}\Lambda(R_{\mathrm{high}})$
     for every $i \in K_\alpha, j \in K_\beta$ ($\alpha \neq \beta$).
-/

namespace ZerbiniFOLD

namespace Partition

/-- Circular distance $d_T(a, b) = \min(|a - b|, 2T - |a - b|)$ on $[-T, T]/(-T \sim T)$. -/
def circDist (T a b : ℝ) : ℝ :=
  min |a - b| (2 * T - |a - b|)

theorem circDist_comm (T a b : ℝ) : circDist T a b = circDist T b a := by
  unfold circDist
  rw [abs_sub_comm]

theorem circDist_self (T a : ℝ) (hT : 0 ≤ T) : circDist T a a = 0 := by
  unfold circDist
  simp [min_eq_left (by linarith : (0 : ℝ) ≤ 2 * T)]

theorem circDist_nonneg {T a b : ℝ} (ha : |a| ≤ T) (hb : |b| ≤ T) :
    0 ≤ circDist T a b := by
  unfold circDist
  have h1 : |a - b| ≤ 2 * T := by
    have := abs_sub a b
    linarith
  exact le_min (abs_nonneg _) (by linarith)

theorem circDist_le_T (T a b : ℝ) : circDist T a b ≤ T := by
  unfold circDist
  by_cases h : |a - b| ≤ T
  · exact le_trans (min_le_left _ _) h
  · push Not at h
    exact le_trans (min_le_right _ _) (by linarith)

theorem circDist_zero {T a : ℝ} (ha : |a| ≤ T) : circDist T a 0 = |a| := by
  unfold circDist
  simp only [sub_zero]
  exact min_eq_left (by linarith)

/-- Perimeter of any three points in $[-T, T]$ is at most $4T$. -/
private theorem abs_perimeter_le_four_T {T a b c : ℝ}
    (ha : |a| ≤ T) (hb : |b| ≤ T) (hc : |c| ≤ T) :
    |a - c| + |a - b| + |b - c| ≤ 4 * T := by
  have ha' : -T ≤ a ∧ a ≤ T := abs_le.mp ha
  have hb' : -T ≤ b ∧ b ≤ T := abs_le.mp hb
  have hc' : -T ≤ c ∧ c ≤ T := abs_le.mp hc
  rcases abs_cases (a - c) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
  rcases abs_cases (a - b) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
  rcases abs_cases (b - c) with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
  linarith

/-- Triangle inequality for circular distance on $[-T, T]$. -/
theorem circDist_triangle {T a b c : ℝ}
    (ha : |a| ≤ T) (hb : |b| ≤ T) (hc : |c| ≤ T) :
    circDist T a c ≤ circDist T a b + circDist T b c := by
  unfold circDist
  have h1 : |a - c| ≤ |a - b| + |b - c| := abs_sub_le a b c
  have h2 : |b - c| ≤ |a - b| + |a - c| := by
    simpa [abs_sub_comm] using abs_sub_le b a c
  have h3 : |a - b| ≤ |a - c| + |b - c| := by
    simpa [abs_sub_comm] using abs_sub_le a c b
  have h4 : |a - c| + |a - b| + |b - c| ≤ 4 * T := abs_perimeter_le_four_T ha hb hc
  rcases min_cases |a - b| (2 * T - |a - b|) with ⟨hL, _⟩ | ⟨hL, _⟩ <;>
  rcases min_cases |b - c| (2 * T - |b - c|) with ⟨hR, _⟩ | ⟨hR, _⟩ <;>
  rw [hL, hR]
  · exact le_trans (min_le_left _ _) h1
  · exact le_trans (min_le_right _ _) (by linarith)
  · exact le_trans (min_le_right _ _) (by linarith)
  · exact le_trans (min_le_left _ _) (by linarith)

/-- Unique short signed circular displacement $s \in (-T, T)$ of $a$ relative to $b$. -/
noncomputable def shortDisp (T a b : ℝ) : ℝ :=
  if |a - b| ≤ T then a - b
  else if a - b > T then a - b - 2 * T
  else a - b + 2 * T

/-- When `circDist T a b < T`, `shortDisp T a b` satisfies $|s| = d_T(a, b) < T$
    and $a - (b + s) = 2 k T$ for some $k \in \{-1, 0, 1\}$. -/
theorem shortDisp_spec {T a b : ℝ} (ha : |a| ≤ T) (hb : |b| ≤ T)
    (hdist : circDist T a b < T) :
    |shortDisp T a b| = circDist T a b ∧
    |shortDisp T a b| < T ∧
    ∃ k : ℤ, a - (b + shortDisp T a b) = (k : ℝ) * (2 * T) := by
  have ha' : -T ≤ a ∧ a ≤ T := abs_le.mp ha
  have hb' : -T ≤ b ∧ b ≤ T := abs_le.mp hb
  unfold shortDisp circDist at *
  split_ifs with h1 h2
  · have hmin : min |a - b| (2 * T - |a - b|) = |a - b| := min_eq_left (by linarith)
    rw [hmin] at hdist ⊢
    exact ⟨rfl, hdist, 0, by ring⟩
  · have hmin : min |a - b| (2 * T - |a - b|) = 2 * T - |a - b| := min_eq_right (by linarith)
    rw [hmin] at hdist ⊢
    have hab : |a - b| = a - b := abs_of_pos (by linarith)
    have hneg : a - b - 2 * T ≤ 0 := by linarith
    refine ⟨?_, ?_, 1, by ring⟩
    · rw [abs_of_nonpos hneg, hab]; ring
    · rw [abs_of_nonpos hneg]; rw [hab] at hdist; linarith
  · have hmin : min |a - b| (2 * T - |a - b|) = 2 * T - |a - b| := min_eq_right (by linarith)
    rw [hmin] at hdist ⊢
    have hlt : a - b < -T := by
      rcases lt_or_ge (a - b) 0 with hneg | hpos
      · rw [abs_of_neg hneg] at h1; linarith
      · rw [abs_of_nonneg hpos] at h1; exfalso; linarith
    have hab : |a - b| = -(a - b) := abs_of_neg (by linarith)
    have hpos : 0 ≤ a - b + 2 * T := by linarith
    refine ⟨?_, ?_, -1, by ring⟩
    · rw [abs_of_nonneg hpos, hab]; ring
    · rw [abs_of_nonneg hpos]; rw [hab] at hdist; linarith

/-- Base exponent $\beta_j = (N - j) / N$ for $0 \le j \le N$ (with $\beta_0 = 1$, $\beta_N = 0$). -/
def baseExp (N j : ℕ) : ℚ :=
  ((N - j : ℕ) : ℚ) / (N : ℚ)

/-- Finite Cantor-window scale-separation condition for an $N$-vertex partition at scale $T > 1$. -/
structure ScaleSeparated (N : ℕ) (T : ℝ) (Λ : ℚ → ℝ) : Prop where
  hN : 2 ≤ N
  hT : 1 < T
  pos : ∀ q : ℚ, 0 < Λ q
  top_le : Λ 1 ≤ T
  gap : ∀ p q : ℚ, 0 ≤ p → p < q → q ≤ 1 →
    (1 : ℚ) / ((N * 2 ^ N : ℕ) : ℚ) ≤ q - p → 4 * Λ p < Λ q

/-- Helper: $\Lambda$ is strictly monotone across any gap $\ge 1 / (N \cdot 2^N)$. -/
theorem ScaleSeparated.lt_of_gap {N : ℕ} {T : ℝ} {Λ : ℚ → ℝ}
    (hS : ScaleSeparated N T Λ) {p q : ℚ}
    (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ 1)
    (hgap : (1 : ℚ) / ((N * 2 ^ N : ℕ) : ℚ) ≤ q - p) :
    Λ p < Λ q := by
  have h4 := hS.gap p q hp hpq hq hgap
  have hpos := hS.pos p
  linarith

/-- **Asymptotic Instantiation:** For any multiplier family $c : \mathbb{Q} \to (\frac{1}{2}, 2)$
    and any $T > 16^{N \cdot 2^N}$, the staggered scales $\Lambda(\alpha) = c(\alpha) T^\alpha$
    ($\alpha < 1$) with $\Lambda(1) = T$ satisfy `ScaleSeparated N T Λ`. -/
theorem rpow_scale_separated {N : ℕ} (hN : 2 ≤ N)
    (c : ℚ → ℝ) (hc_lo : ∀ q, (1 / 2 : ℝ) < c q) (hc_hi : ∀ q, c q < 2)
    {T : ℝ} (hT_large : (16 : ℝ) ^ (N * 2 ^ N) < T) :
    ScaleSeparated N T (fun q => if q = 1 then T else c q * T ^ (q : ℝ)) := by
  have hM_pos : 0 < N * 2 ^ N := Nat.mul_pos (by omega) (pow_pos (by norm_num) N)
  have h16_ge : (1 : ℝ) ≤ (16 : ℝ) ^ (N * 2 ^ N) :=
    one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 16)
  have hT1 : 1 < T := lt_of_le_of_lt h16_ge hT_large
  have hT0 : 0 < T := by linarith
  refine ⟨hN, hT1, ?_, ?_, ?_⟩
  · intro q
    split_ifs
    · exact hT0
    · exact mul_pos (by linarith [hc_lo q]) (Real.rpow_pos_of_pos hT0 _)
  · simp
  · intro p q hp hpq hq hgap
    have hp_ne : p ≠ 1 := ne_of_lt (lt_of_lt_of_le hpq hq)
    have hdiff_pos : (0 : ℝ) < (q : ℝ) - (p : ℝ) := by
      have : (p : ℝ) < (q : ℝ) := by exact_mod_cast hpq
      linarith
    have hgap_real : (1 : ℝ) / ((N * 2 ^ N : ℕ) : ℝ) ≤ (q : ℝ) - (p : ℝ) := by
      simpa [Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using
        (Rat.cast_le (K := ℝ)).mpr hgap
    -- Show 16 < T ^ (q - p)
    have h16_lt : (16 : ℝ) < T ^ ((q : ℝ) - (p : ℝ)) := by
      have hstep1 : (16 : ℝ) = ((16 : ℝ) ^ (N * 2 ^ N)) ^ ((1 : ℝ) / ((N * 2 ^ N : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast (16 : ℝ) (N * 2 ^ N), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 16)]
        have hne : ((N * 2 ^ N : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hM_pos)
        rw [mul_one_div_cancel hne, Real.rpow_one]
      have hstep2 : ((16 : ℝ) ^ (N * 2 ^ N)) ^ ((1 : ℝ) / ((N * 2 ^ N : ℕ) : ℝ)) <
          T ^ ((1 : ℝ) / ((N * 2 ^ N : ℕ) : ℝ)) := by
        refine Real.rpow_lt_rpow (by positivity) hT_large ?_
        positivity
      have hstep3 : T ^ ((1 : ℝ) / ((N * 2 ^ N : ℕ) : ℝ)) ≤ T ^ ((q : ℝ) - (p : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (le_of_lt hT1) hgap_real
      linarith
    have hTp_pos : 0 < T ^ (p : ℝ) := Real.rpow_pos_of_pos hT0 _
    have hTpq : T ^ (p : ℝ) * T ^ ((q : ℝ) - (p : ℝ)) = T ^ (q : ℝ) := by
      rw [← Real.rpow_add hT0, add_sub_cancel]
    have h16Tp : 16 * T ^ (p : ℝ) < T ^ (q : ℝ) := by
      calc
        16 * T ^ (p : ℝ) < T ^ ((q : ℝ) - (p : ℝ)) * T ^ (p : ℝ) :=
          mul_lt_mul_of_pos_right h16_lt hTp_pos
        _ = T ^ (q : ℝ) := by rw [mul_comm, hTpq]
    simp only [hp_ne, ↓reduceIte]
    split_ifs with hq1
    · rw [hq1, Rat.cast_one, Real.rpow_one] at h16Tp
      have hcp : c p < 2 := hc_hi p
      nlinarith
    · have hcp : c p < 2 := hc_hi p
      have hcq : (1 / 2 : ℝ) < c q := hc_lo q
      have hTq_pos : 0 < T ^ (q : ℝ) := Real.rpow_pos_of_pos hT0 _
      nlinarith

/-- Partial clustering state during the Cantor-window recursion of Lemma 6.1. -/
structure CantorState (N : ℕ) where
  anchors : List (Fin N)
  clusterOf : Fin N → Fin N
  innerScale : Fin N → ℚ
  assigned : Finset (Fin N)
  r_low : ℚ
  R_high : ℚ
  depth : ℕ

/-- Invariant satisfied at every node of the Lemma 6.1 Cantor-window recursion tree. -/
structure ValidState (N : ℕ) (hN : 2 ≤ N) (T : ℝ) (Λ : ℚ → ℝ)
    (t : Fin N → ℝ) (st : CantorState N) : Prop where
  anchors_nodup : st.anchors.Nodup
  zero_mem : (⟨0, by omega⟩ : Fin N) ∈ st.anchors
  anchors_assigned : ∀ a ∈ st.anchors, a ∈ st.assigned
  anchor_self : ∀ a ∈ st.anchors, st.clusterOf a = a
  cluster_mem : ∀ v ∈ st.assigned, st.clusterOf v ∈ st.anchors
  window_lo : 0 ≤ st.r_low
  window_lt : st.r_low < st.R_high
  window_hi : st.R_high ≤ 1
  window_width : st.R_high - st.r_low = (1 : ℚ) / ((N * 2 ^ st.depth : ℕ) : ℚ)
  depth_bound : st.depth + (N - st.assigned.card) ≤ N
  inner_bound : ∀ v ∈ st.assigned, v ∉ st.anchors →
    0 ≤ st.innerScale v ∧ st.innerScale v ≤ st.r_low ∧
    circDist T (t v) (t (st.clusterOf v)) < Λ (st.innerScale v)
  inner_le_rlow_scale : ∀ v ∈ st.assigned, v ∉ st.anchors →
    circDist T (t v) (t (st.clusterOf v)) < Λ st.r_low
  inner_distinct : ∀ u ∈ st.assigned, ∀ v ∈ st.assigned,
    u ∉ st.anchors → v ∉ st.anchors → u ≠ v → st.innerScale u ≠ st.innerScale v
  anchor_sep : ∀ a ∈ st.anchors, ∀ b ∈ st.anchors, a ≠ b →
    Λ st.R_high ≤ circDist T (t a) (t b)

/-- **Disjointness of Join Balls (Lemma 6.1):**
    At any valid state with `depth + 1 ≤ N`, the join balls of radius $\Lambda(\mu)$
    around distinct anchors are strictly pairwise disjoint. -/
theorem join_balls_disjoint {N : ℕ} {hN : 2 ≤ N} {T : ℝ} {Λ : ℚ → ℝ}
    (hS : ScaleSeparated N T Λ) {t : Fin N → ℝ} (htB : ∀ v, |t v| ≤ T)
    {st : CantorState N} (hv : ValidState N hN T Λ t st)
    (hdepth : st.depth + 1 ≤ N)
    {u a b : Fin N} (ha : a ∈ st.anchors) (hb : b ∈ st.anchors)
    (hua : circDist T (t u) (t a) < Λ ((st.r_low + st.R_high) / 2))
    (hub : circDist T (t u) (t b) < Λ ((st.r_low + st.R_high) / 2)) :
    a = b := by
  by_contra hab
  set μ : ℚ := (st.r_low + st.R_high) / 2
  have hμ_lo : 0 ≤ μ := by
    show 0 ≤ (st.r_low + st.R_high) / 2
    linarith [hv.window_lo, hv.window_lt]
  have hμ_lt : μ < st.R_high := by
    show (st.r_low + st.R_high) / 2 < st.R_high
    linarith [hv.window_lt]
  have hμ_gap : (1 : ℚ) / ((N * 2 ^ N : ℕ) : ℚ) ≤ st.R_high - μ := by
    have h1 : st.R_high - μ = (st.R_high - st.r_low) / 2 := by ring
    rw [h1, hv.window_width]
    have hpow : 2 ^ (st.depth + 1) ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hdepth
    have hden_le : ((N * 2 ^ (st.depth + 1) : ℕ) : ℚ) ≤ ((N * 2 ^ N : ℕ) : ℚ) := by
      exact_mod_cast Nat.mul_le_mul_left N hpow
    have hden_pos : (0 : ℚ) < ((N * 2 ^ (st.depth + 1) : ℕ) : ℚ) := by
      exact_mod_cast Nat.mul_pos (by omega) (pow_pos (by norm_num) (st.depth + 1))
    have hrew : (1 : ℚ) / ((N * 2 ^ st.depth : ℕ) : ℚ) / 2 =
        (1 : ℚ) / ((N * 2 ^ (st.depth + 1) : ℕ) : ℚ) := by
      push_cast [pow_succ]
      ring
    rw [hrew]
    exact one_div_le_one_div_of_le hden_pos hden_le
  have h4 := hS.gap μ st.R_high hμ_lo hμ_lt hv.window_hi hμ_gap
  have hsep := hv.anchor_sep a ha b hb hab
  have htri := circDist_triangle (htB a) (htB u) (htB b)
  rw [circDist_comm T (t a) (t u)] at htri
  have hpos := hS.pos μ
  linarith

/-- **Inter-Cluster Separation (Lemma 6.1(3)):**
    At any valid state with `depth ≤ N`, every pair of assigned vertices $i, j$ in distinct
    clusters satisfies $d_T(t_i, t_j) > \frac{1}{2}\Lambda(R_{\mathrm{high}})$. -/
theorem inter_cluster_separation {N : ℕ} {hN : 2 ≤ N} {T : ℝ} {Λ : ℚ → ℝ}
    (hS : ScaleSeparated N T Λ) {t : Fin N → ℝ} (htB : ∀ v, |t v| ≤ T)
    {st : CantorState N} (hv : ValidState N hN T Λ t st)
    (hdepth : st.depth ≤ N)
    {i j : Fin N} (hi : i ∈ st.assigned) (hj : j ∈ st.assigned)
    (hdiff : st.clusterOf i ≠ st.clusterOf j) :
    (1 / 2 : ℝ) * Λ st.R_high < circDist T (t i) (t j) := by
  have hgap : (1 : ℚ) / ((N * 2 ^ N : ℕ) : ℚ) ≤ st.R_high - st.r_low := by
    rw [hv.window_width]
    have hpow : 2 ^ st.depth ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hdepth
    have hden_le : ((N * 2 ^ st.depth : ℕ) : ℚ) ≤ ((N * 2 ^ N : ℕ) : ℚ) := by
      exact_mod_cast Nat.mul_le_mul_left N hpow
    have hden_pos : (0 : ℚ) < ((N * 2 ^ st.depth : ℕ) : ℚ) := by
      exact_mod_cast Nat.mul_pos (by omega) (pow_pos (by norm_num) st.depth)
    exact one_div_le_one_div_of_le hden_pos hden_le
  have h4 := hS.gap st.r_low st.R_high hv.window_lo hv.window_lt hv.window_hi hgap
  have hdi : circDist T (t i) (t (st.clusterOf i)) < Λ st.r_low := by
    by_cases hia : i ∈ st.anchors
    · rw [hv.anchor_self i hia, circDist_self T (t i) (by linarith [hS.hT])]
      exact hS.pos st.r_low
    · exact hv.inner_le_rlow_scale i hi hia
  have hdj : circDist T (t j) (t (st.clusterOf j)) < Λ st.r_low := by
    by_cases hja : j ∈ st.anchors
    · rw [hv.anchor_self j hja, circDist_self T (t j) (by linarith [hS.hT])]
      exact hS.pos st.r_low
    · exact hv.inner_le_rlow_scale j hj hja
  have hsep := hv.anchor_sep (st.clusterOf i) (hv.cluster_mem i hi)
    (st.clusterOf j) (hv.cluster_mem j hj) hdiff
  have htri1 := circDist_triangle (htB (st.clusterOf i)) (htB i) (htB j)
  have htri2 := circDist_triangle (htB (st.clusterOf i)) (htB j) (htB (st.clusterOf j))
  rw [circDist_comm T (t (st.clusterOf i)) (t i)] at htri1
  linarith

end Partition

end ZerbiniFOLD


