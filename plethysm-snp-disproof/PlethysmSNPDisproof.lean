/-
PlethysmSNPDisproof.lean
Zero-trust, zero-sorry Lean 4.37.0 formalization of the finite combinatorial core
of the disproof of the Schur Plethysm Saturated Newton Polytope (SNP) question
(Panova–Zhao, Combinatorial Theory 5(3), 2025, arXiv:2311.10276; within the SNP
program of Monical–Tokcan–Yong, Selecta Math. 2019):
  e_23[h_4](x_1, x_2, x_3, x_4, x_5) = s_{(1^23)}[s_{(4)}](x_1, ..., x_5)
has an exposed 3D octahedron face {<c, α> = 87} with six dominant vertices
  ν_1..ν_6 (each realized uniquely up to permutation, hence exact coefficient 1)
and missing strictly dominant integral center
  ν_hole = (42, 23, 12, 9, 6).
Author: Manish Kumbham (New York University)
-/

namespace PlethysmSNPDisproof

structure Vec5 where
  x0 : Nat
  x1 : Nat
  x2 : Nat
  x3 : Nat
  x4 : Nat
  deriving DecidableEq, Repr

def Vec5.add (u v : Vec5) : Vec5 :=
  ⟨u.x0 + v.x0, u.x1 + v.x1, u.x2 + v.x2, u.x3 + v.x3, u.x4 + v.x4⟩

def Vec5.zero : Vec5 := ⟨0, 0, 0, 0, 0⟩
def Vec5.deg (v : Vec5) : Nat := v.x0 + v.x1 + v.x2 + v.x3 + v.x4

def Vec5.isDominant (v : Vec5) : Bool :=
  v.x0 ≥ v.x1 && v.x1 ≥ v.x2 && v.x2 ≥ v.x3 && v.x3 ≥ v.x4

/-- Linear functional c = (4, 0, -2, -3, -5). -/
def score (v : Vec5) : Int :=
  4 * (v.x0 : Int) - 2 * (v.x2 : Int) - 3 * (v.x3 : Int) - 5 * (v.x4 : Int)

theorem score_add (u v : Vec5) : score (u.add v) = score u + score v := by
  cases u; cases v; unfold score Vec5.add; simp only []; omega

def sumVec : List Vec5 → Vec5
  | [] => Vec5.zero
  | v :: vs => v.add (sumVec vs)

theorem score_sumVec (L : List Vec5) :
    score (sumVec L) = (L.map score).foldr (· + ·) 0 := by
  induction L with
  | nil => rfl
  | cons v vs ih => simp only [sumVec, List.map_cons, List.foldr_cons, score_add, ih]

/-- All 70 monomials of h_4(x_1, x_2, x_3, x_4, x_5). -/
def Delta4 : List Vec5 :=
  (List.range 5).flatMap fun a =>
    (List.range (5 - a)).flatMap fun b =>
      (List.range (5 - a - b)).flatMap fun c =>
        (List.range (5 - a - b - c)).map fun d =>
          ⟨a, b, c, d, 4 - a - b - c - d⟩

theorem Delta4_length : Delta4.length = 70 := by decide

/-- Linear-time O(N) injective key order on Vec5 for instant kernel Nodup certification. -/
def Vec5.key (v : Vec5) : Nat :=
  (((v.x0 * 8 + v.x1) * 8 + v.x2) * 8 + v.x3) * 8 + v.x4

def Vec5.lt (u v : Vec5) : Bool := decide (u.key < v.key)

private theorem Vec5.lt_irrefl (v : Vec5) : v.lt v = false := by
  unfold Vec5.lt; simp

private theorem Vec5.lt_trans {a b c : Vec5} (h1 : a.lt b = true) (h2 : b.lt c = true) :
    a.lt c = true := by
  unfold Vec5.lt at h1 h2 ⊢
  simp only [decide_eq_true_eq] at h1 h2 ⊢
  omega

def isSorted : List Vec5 → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => a.lt b && isSorted (b :: t)

private theorem not_mem_of_lt_head {a : Vec5} {L : List Vec5}
    (hs : isSorted (a :: L) = true) : a ∉ L := by
  induction L generalizing a with
  | nil => simp
  | cons b t ih =>
    simp only [isSorted, Bool.and_eq_true] at hs
    intro hm
    simp only [List.mem_cons] at hm
    rcases hm with rfl | ht
    · rw [Vec5.lt_irrefl] at hs; exact Bool.false_ne_true hs.1
    · have hs' : isSorted (a :: t) = true := by
        cases t with
        | nil => rfl
        | cons c rest =>
          simp only [isSorted, Bool.and_eq_true] at hs ⊢
          exact ⟨Vec5.lt_trans hs.1 hs.2.1, hs.2.2⟩
      exact ih hs' ht

private theorem nodup_of_isSorted {L : List Vec5} (h : isSorted L = true) : L.Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.nodup_cons]
    refine ⟨not_mem_of_lt_head h, ih ?_⟩
    cases t with
    | nil => rfl
    | cons b rest => simp only [isSorted, Bool.and_eq_true] at h; exact h.2

theorem Delta4_sorted : isSorted Delta4 = true := by decide
theorem Delta4_nodup : Delta4.Nodup := nodup_of_isSorted Delta4_sorted
theorem Delta4_all_deg4 : Delta4.all (fun v => v.deg == 4) = true := by decide

theorem mem_Delta4_of_deg4 (v : Vec5) (h : v.deg = 4) : v ∈ Delta4 := by
  cases v with
  | mk a b c d e =>
    have hdeg : a + b + c + d + e = 4 := h
    have ha : a < 5 := by omega
    have hb : b < 5 - a := by omega
    have hc : c < 5 - a - b := by omega
    have hd : d < 5 - a - b - c := by omega
    have he : e = 4 - a - b - c - d := by omega
    subst he
    simp only [Delta4, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨a, ha, b, hb, c, hc, d, hd, rfl⟩

/-- Partition of Delta4 at level L = -2. -/
def W_above : List Vec5 := Delta4.filter (fun v => decide (score v > -2))
def W_eq    : List Vec5 := Delta4.filter (fun v => decide (score v = -2))
def W_below : List Vec5 := Delta4.filter (fun v => decide (score v < -2))

theorem W_above_len : W_above.length = 21 := by decide
theorem W_eq_len    : W_eq.length = 4 := by decide
theorem W_below_len : W_below.length = 45 := by decide

def v0 : Vec5 := sumVec W_above
theorem v0_val : v0 = ⟨40, 21, 10, 8, 5⟩ := by decide
theorem score_v0 : score v0 = 91 := by decide

def w1 : Vec5 := ⟨0, 3, 1, 0, 0⟩
def w2 : Vec5 := ⟨1, 0, 3, 0, 0⟩
def w3 : Vec5 := ⟨1, 1, 0, 2, 0⟩
def w4 : Vec5 := ⟨2, 0, 0, 0, 2⟩

theorem W_eq_explicit : W_eq = [w1, w2, w3, w4] := by decide

def S1 : List Vec5 := w1 :: w2 :: W_above
def S2 : List Vec5 := w3 :: w4 :: W_above
def S3 : List Vec5 := w1 :: w3 :: W_above
def S4 : List Vec5 := w2 :: w4 :: W_above
def S5 : List Vec5 := w1 :: w4 :: W_above
def S6 : List Vec5 := w2 :: w3 :: W_above

def nu1    : Vec5 := ⟨41, 24, 14, 8, 5⟩
def nu2    : Vec5 := ⟨43, 22, 10, 10, 7⟩
def nu3    : Vec5 := ⟨41, 25, 11, 10, 5⟩
def nu4    : Vec5 := ⟨43, 21, 13, 8, 7⟩
def nu5    : Vec5 := ⟨42, 24, 11, 8, 7⟩
def nu6    : Vec5 := ⟨42, 22, 13, 10, 5⟩
def nuHole : Vec5 := ⟨42, 23, 12, 9, 6⟩

private theorem not_mem_W_above_of_score {w : Vec5} (h : score w = -2) : w ∉ W_above := by
  intro hm
  have := (List.mem_filter.mp hm).2
  simp only [decide_eq_true_eq] at this
  omega

private theorem mk_valid_subset (a b : Vec5) (hne : a ≠ b)
    (haS : score a = -2) (hbS : score b = -2)
    (ha4 : a.deg = 4) (hb4 : b.deg = 4) :
    (a :: b :: W_above).length = 23 ∧ (a :: b :: W_above).Nodup ∧
      (∀ v ∈ a :: b :: W_above, v.deg = 4) := by
  have haW : a ∉ W_above := not_mem_W_above_of_score haS
  have hbW : b ∉ W_above := not_mem_W_above_of_score hbS
  refine ⟨by simp [W_above_len], ?_, ?_⟩
  · have hWa : W_above.Nodup := Delta4_nodup.filter _
    rw [List.nodup_cons, List.nodup_cons]
    refine ⟨?_, hbW, hWa⟩
    simp only [List.mem_cons, not_or]
    exact ⟨hne, haW⟩
  · intro v hv
    simp only [List.mem_cons] at hv
    rcases hv with rfl | rfl | hvW
    · exact ha4
    · exact hb4
    · have hvD : v ∈ Delta4 := (List.mem_filter.mp hvW).1
      have := List.all_eq_true.mp Delta4_all_deg4 v hvD
      simpa using this

theorem S1_valid : S1.length = 23 ∧ S1.Nodup ∧ (∀ v ∈ S1, v.deg = 4) :=
  mk_valid_subset w1 w2 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem S2_valid : S2.length = 23 ∧ S2.Nodup ∧ (∀ v ∈ S2, v.deg = 4) :=
  mk_valid_subset w3 w4 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem S3_valid : S3.length = 23 ∧ S3.Nodup ∧ (∀ v ∈ S3, v.deg = 4) :=
  mk_valid_subset w1 w3 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem S4_valid : S4.length = 23 ∧ S4.Nodup ∧ (∀ v ∈ S4, v.deg = 4) :=
  mk_valid_subset w2 w4 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem S5_valid : S5.length = 23 ∧ S5.Nodup ∧ (∀ v ∈ S5, v.deg = 4) :=
  mk_valid_subset w1 w4 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem S6_valid : S6.length = 23 ∧ S6.Nodup ∧ (∀ v ∈ S6, v.deg = 4) :=
  mk_valid_subset w2 w3 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem all_six_sums :
    sumVec S1 = nu1 ∧ sumVec S2 = nu2 ∧ sumVec S3 = nu3 ∧
    sumVec S4 = nu4 ∧ sumVec S5 = nu5 ∧ sumVec S6 = nu6 := by
  simp only [S1, S2, S3, S4, S5, S6, sumVec]
  change w1.add (w2.add v0) = nu1 ∧ w3.add (w4.add v0) = nu2 ∧ w1.add (w3.add v0) = nu3 ∧
         w2.add (w4.add v0) = nu4 ∧ w1.add (w4.add v0) = nu5 ∧ w2.add (w3.add v0) = nu6
  rw [v0_val]
  decide

theorem all_dominant :
    nu1.isDominant = true ∧ nu2.isDominant = true ∧ nu3.isDominant = true ∧
    nu4.isDominant = true ∧ nu5.isDominant = true ∧ nu6.isDominant = true ∧
    nuHole.isDominant = true := by decide

theorem nuHole_all_three_midpoints :
    nu1.add nu2 = nuHole.add nuHole ∧
    nu3.add nu4 = nuHole.add nuHole ∧
    nu5.add nu6 = nuHole.add nuHole := by decide

theorem nuHole_is_exact_midpoint : nu1.add nu2 = nuHole.add nuHole := by decide
theorem score_nuHole : score nuHole = 87 := by decide

private theorem foldr_add_le_of_forall {L : List Vec5} {bound : Int}
    (h : ∀ v ∈ L, score v ≤ bound) :
    (L.map score).foldr (· + ·) 0 ≤ (L.length : Int) * bound := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.foldr_cons, List.length_cons]
    have hx : score x ≤ bound := h x (by simp)
    have hxs := ih (fun v hv => h v (by simp [hv]))
    have hcast : ((xs.length + 1 : Nat) : Int) = (xs.length : Int) + 1 := by omega
    have hmul : ((xs.length + 1 : Nat) : Int) * bound = (xs.length : Int) * bound + bound := by
      rw [hcast, Int.add_mul, Int.one_mul]
    omega

private theorem foldr_add_ge_of_forall {L : List Vec5} {bound : Int}
    (h : ∀ v ∈ L, bound ≤ score v) :
    (L.length : Int) * bound ≤ (L.map score).foldr (· + ·) 0 := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.foldr_cons, List.length_cons]
    have hx : bound ≤ score x := h x (by simp)
    have hxs := ih (fun v hv => h v (by simp [hv]))
    have hcast : ((xs.length + 1 : Nat) : Int) = (xs.length : Int) + 1 := by omega
    have hmul : ((xs.length + 1 : Nat) : Int) * bound = (xs.length : Int) * bound + bound := by
      rw [hcast, Int.add_mul, Int.one_mul]
    omega

private theorem filter_split_sum (S : List Vec5) (p : Vec5 → Bool) :
    (S.map score).foldr (· + ·) 0 =
      ((S.filter p).map score).foldr (· + ·) 0 +
      ((S.filter (fun v => !p v)).map score).foldr (· + ·) 0 := by
  induction S with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x <;> simp [hp, ih] <;> omega

private theorem filter_split_len (S : List Vec5) (p : Vec5 → Bool) :
    S.length = (S.filter p).length + (S.filter (fun v => !p v)).length := by
  induction S with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x <;> simp [hp, ih] <;> omega

private theorem filter_split_vec (S : List Vec5) (p : Vec5 → Bool) :
    sumVec S = (sumVec (S.filter p)).add (sumVec (S.filter (fun v => !p v))) := by
  induction S with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x
    · simp only [sumVec, List.filter_cons, hp, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      rw [ih]; unfold Vec5.add; simp only []; congr 1 <;> omega
    · simp only [sumVec, List.filter_cons, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [ih]; unfold Vec5.add; simp only []; congr 1 <;> omega

private theorem sumVec_perm {A B : List Vec5} (h : A.Perm B) : sumVec A = sumVec B := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [sumVec, ih]
  | swap x y L => simp only [sumVec, Vec5.add]; congr 1 <;> omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem nodup_subset_len_le {A B : List Vec5}
    (hA : A.Nodup) (hsub : ∀ x ∈ A, x ∈ B) : A.length ≤ B.length := by
  induction A generalizing B with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hA
    have hxB : x ∈ B := hsub x (by simp)
    have hxs : ∀ y ∈ xs, y ∈ B.erase x := by
      intro y hy
      have hne : y ≠ x := fun h => hA.1 (h ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr (hsub y (by simp [hy]))
    have hlen := ih hA.2 hxs
    have her : (B.erase x).length + 1 = B.length := by
      rw [List.length_erase_of_mem hxB]
      have hpos : 0 < B.length := List.length_pos_of_mem hxB
      omega
    simp only [List.length_cons]
    omega

private theorem nodup_subset_perm_of_len_eq {A B : List Vec5}
    (hA : A.Nodup) (hsub : ∀ x ∈ A, x ∈ B) (hlen : A.length = B.length) : A.Perm B := by
  induction A generalizing B with
  | nil =>
    cases B with
    | nil => exact List.Perm.nil
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    rw [List.nodup_cons] at hA
    have hxB : x ∈ B := hsub x (by simp)
    have hxs : ∀ y ∈ xs, y ∈ B.erase x := by
      intro y hy
      have hne : y ≠ x := fun h => hA.1 (h ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr (hsub y (by simp [hy]))
    have her : (B.erase x).length + 1 = B.length := by
      rw [List.length_erase_of_mem hxB]
      have hpos : 0 < B.length := List.length_pos_of_mem hxB
      omega
    have hlen' : xs.length = (B.erase x).length := by simp at hlen; omega
    have hp := ih hA.2 hxs hlen'
    exact (List.Perm.cons x hp).trans (List.perm_cons_erase hxB).symm

private theorem score_sub_W_above {A : List Vec5}
    (hA : A.Nodup) (hsub : ∀ v ∈ A, v ∈ W_above) :
    (A.map score).foldr (· + ·) 0 ≤ 91 + (21 - (A.length : Int)) := by
  let C := W_above.filter (fun v => !decide (v ∈ A))
  have hW_split_sum := filter_split_sum W_above (fun v => decide (v ∈ A))
  have hW_split_len := filter_split_len W_above (fun v => decide (v ∈ A))
  have hA_perm : A.Perm (W_above.filter (fun v => decide (v ∈ A))) := by
    apply nodup_subset_perm_of_len_eq hA
    · intro x hx; exact List.mem_filter.mpr ⟨hsub x hx, decide_eq_true hx⟩
    · have hle1 := nodup_subset_len_le hA (fun x hx => List.mem_filter.mpr ⟨hsub x hx, decide_eq_true hx⟩)
      have hF_nd : (W_above.filter (fun v => decide (v ∈ A))).Nodup :=
        (Delta4_nodup.filter (fun v => decide (score v > -2))).filter (fun v => decide (v ∈ A))
      have hle2 : (W_above.filter (fun v => decide (v ∈ A))).length ≤ A.length :=
        nodup_subset_len_le hF_nd (fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2)
      omega
  have hsum_eq : (A.map score).foldr (· + ·) 0 =
      ((W_above.filter (fun v => decide (v ∈ A))).map score).foldr (· + ·) 0 := by
    rw [← score_sumVec, ← score_sumVec, sumVec_perm hA_perm]
  have hlen_eq : A.length = (W_above.filter (fun v => decide (v ∈ A))).length := hA_perm.length_eq
  have hC_ge : (C.length : Int) * (-1) ≤ (C.map score).foldr (· + ·) 0 := by
    apply foldr_add_ge_of_forall
    intro v hv
    simp only [C, W_above, List.mem_filter, decide_eq_true_eq] at hv
    omega
  have hW_sum : (W_above.map score).foldr (· + ·) 0 = 91 := by decide
  have hW_len : W_above.length = 21 := W_above_len
  change (W_above.map score).foldr (· + ·) 0 =
    ((W_above.filter (fun v => decide (v ∈ A))).map score).foldr (· + ·) 0 +
    (C.map score).foldr (· + ·) 0 at hW_split_sum
  change W_above.length = (W_above.filter (fun v => decide (v ∈ A))).length + C.length at hW_split_len
  omega

theorem no_pair_hits_nuHole :
    ∀ a ∈ W_eq, ∀ b ∈ W_eq, a ≠ b → (v0.add (a.add b)) ≠ nuHole := by decide

/-- GLOBAL EXPOSED-FACE BOUND:
    Every 23-element subset S of degree-4 monomials in 5 variables satisfies score(sumVec S) ≤ 87.
    Combined with Lemma 3.1 of the paper, this bridges directly to Schur-support SNP failure. -/
theorem score_le_87 (S : List Vec5)
    (hnd : S.Nodup) (hlen : S.length = 23) (hdeg : ∀ v ∈ S, v.deg = 4) :
    score (sumVec S) ≤ 87 := by
  have hS_in_D : ∀ v ∈ S, v ∈ Delta4 := fun v hv => mem_Delta4_of_deg4 v (hdeg v hv)
  let p : Vec5 → Bool := fun v => decide (score v > -2)
  let Sa := S.filter p
  let Sr := S.filter (fun v => !p v)
  have hSa_nd : Sa.Nodup := hnd.filter p
  have hSa_sub : ∀ v ∈ Sa, v ∈ W_above := by
    intro v hv
    simp only [Sa, W_above, p, List.mem_filter] at hv ⊢
    exact ⟨hS_in_D v hv.1, hv.2⟩
  have hSr_le : ∀ v ∈ Sr, score v ≤ -2 := by
    intro v hv
    simp only [Sr, p, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hv
    omega
  have hSa_len_le : Sa.length ≤ 21 := by
    have := nodup_subset_len_le hSa_nd hSa_sub
    rw [W_above_len] at this; exact this
  have hlen_split : 23 = Sa.length + Sr.length := by
    rw [← hlen]; exact filter_split_len S p
  rw [score_sumVec, filter_split_sum S p]
  change (Sa.map score).foldr (· + ·) 0 + (Sr.map score).foldr (· + ·) 0 ≤ 87
  have hSa_sc := score_sub_W_above hSa_nd hSa_sub
  have hSr_sc := foldr_add_le_of_forall hSr_le
  omega

private theorem perm_filter_split (S : List Vec5) (p : Vec5 → Bool) :
    S.Perm (S.filter (fun v => !p v) ++ S.filter p) := by
  induction S with
  | nil => exact List.Perm.nil
  | cons x xs ih =>
    cases hp : p x
    · simp only [List.filter_cons, hp, Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.cons_append]
      exact List.Perm.cons x ih
    · simp only [List.filter_cons, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact (List.Perm.cons x ih).trans List.perm_middle.symm

/-- EXACT EXPOSED-FACE CHARACTERIZATION & COEFFICIENT-1 UNIQUENESS:
    Every 23-element subset S of Delta4 attaining the global maximum score 87 is a permutation
    of one of the six explicit sets S1, ..., S6 (whose weight sums nu1, ..., nu6 are pairwise
    distinct, certifying exact monomial coefficient 1 for all six vertices!). -/
theorem exposed_face_characterization (S : List Vec5)
    (hnd : S.Nodup) (hlen : S.length = 23) (hdeg : ∀ v ∈ S, v.deg = 4)
    (hscore : score (sumVec S) = 87) :
    S.Perm S1 ∨ S.Perm S2 ∨ S.Perm S3 ∨ S.Perm S4 ∨ S.Perm S5 ∨ S.Perm S6 := by
  have hS_in_D : ∀ v ∈ S, v ∈ Delta4 := fun v hv => mem_Delta4_of_deg4 v (hdeg v hv)
  let p : Vec5 → Bool := fun v => decide (score v > -2)
  let Sa := S.filter p
  let Sr := S.filter (fun v => !p v)
  have hSa_nd : Sa.Nodup := hnd.filter p
  have hSr_nd : Sr.Nodup := hnd.filter _
  have hSa_sub : ∀ v ∈ Sa, v ∈ W_above := by
    intro v hv
    simp only [Sa, W_above, p, List.mem_filter] at hv ⊢
    exact ⟨hS_in_D v hv.1, hv.2⟩
  have hSr_le : ∀ v ∈ Sr, score v ≤ -2 := by
    intro v hv
    simp only [Sr, p, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hv
    omega
  have hSa_len_le : Sa.length ≤ 21 := by
    have := nodup_subset_len_le hSa_nd hSa_sub
    rw [W_above_len] at this; exact this
  have hlen_split : 23 = Sa.length + Sr.length := by
    rw [← hlen]; exact filter_split_len S p
  rw [score_sumVec, filter_split_sum S p] at hscore
  change (Sa.map score).foldr (· + ·) 0 + (Sr.map score).foldr (· + ·) 0 = 87 at hscore
  have hSa_sc := score_sub_W_above hSa_nd hSa_sub
  have hSr_sc := foldr_add_le_of_forall hSr_le
  have hSa_len : Sa.length = 21 := by omega
  have hSr_len : Sr.length = 2 := by omega
  have hSr_sum_eq : (Sr.map score).foldr (· + ·) 0 = -4 := by omega
  have hSa_perm : Sa.Perm W_above :=
    nodup_subset_perm_of_len_eq hSa_nd hSa_sub (by rw [hSa_len, W_above_len])
  have hS_perm_split : S.Perm (Sr ++ W_above) :=
    (perm_filter_split S p).trans (List.Perm.append_left Sr hSa_perm)
  cases hSr_eq : Sr with
  | nil => simp [hSr_eq] at hSr_len
  | cons a rest =>
    cases hrest : rest with
    | nil => simp [hSr_eq, hrest] at hSr_len
    | cons b tail =>
      cases htail : tail with
      | cons _ _ => simp [hSr_eq, hrest, htail] at hSr_len
      | nil =>
        rw [hSr_eq, hrest, htail] at hSr_nd hSr_le hSr_sum_eq hS_perm_split
        have ha_le : score a ≤ -2 := hSr_le a (by simp)
        have hb_le : score b ≤ -2 := hSr_le b (by simp)
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil] at hSr_sum_eq
        have ha_eq : score a = -2 := by omega
        have hb_eq : score b = -2 := by omega
        have hab_ne : a ≠ b := by
          rw [List.nodup_cons] at hSr_nd
          intro heq; exact hSr_nd.1 (by simp [heq])
        have ha_in_S : a ∈ S := (List.mem_filter.mp (by rw [hSr_eq, hrest, htail]; simp : a ∈ Sr)).1
        have hb_in_S : b ∈ S := (List.mem_filter.mp (by rw [hSr_eq, hrest, htail]; simp : b ∈ Sr)).1
        have ha_W : a ∈ W_eq := List.mem_filter.mpr ⟨hS_in_D a ha_in_S, decide_eq_true ha_eq⟩
        have hb_W : b ∈ W_eq := List.mem_filter.mpr ⟨hS_in_D b hb_in_S, decide_eq_true hb_eq⟩
        rw [W_eq_explicit] at ha_W hb_W
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha_W hb_W
        simp only [List.cons_append, List.nil_append] at hS_perm_split
        rcases ha_W with rfl | rfl | rfl | rfl <;> rcases hb_W with rfl | rfl | rfl | rfl
        · exact absurd rfl hab_ne
        · exact Or.inl hS_perm_split
        · exact Or.inr (Or.inr (Or.inl hS_perm_split))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hS_perm_split))))
        · exact Or.inl (hS_perm_split.trans (List.Perm.swap _ _ _))
        · exact absurd rfl hab_ne
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hS_perm_split))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hS_perm_split)))
        · exact Or.inr (Or.inr (Or.inl (hS_perm_split.trans (List.Perm.swap _ _ _))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hS_perm_split.trans (List.Perm.swap _ _ _))))))
        · exact absurd rfl hab_ne
        · exact Or.inr (Or.inl hS_perm_split)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hS_perm_split.trans (List.Perm.swap _ _ _))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (hS_perm_split.trans (List.Perm.swap _ _ _)))))
        · exact Or.inr (Or.inl (hS_perm_split.trans (List.Perm.swap _ _ _)))
        · exact absurd rfl hab_ne

theorem six_vertices_distinct : [nu1, nu2, nu3, nu4, nu5, nu6].Nodup := by decide

/-- MAIN FORMAL COROLLARY (Zero-Sorry, Zero-Extra-Axioms):
    No 23-element subset S of degree-4 monomials in 5 variables has weight sum nuHole = (42,23,12,9,6),
    certifying the finite combinatorial core of Theorem 1.1 (refuting the Panova–Zhao Schur
    plethysm SNP question for e_23[h_4](x_1, ..., x_5)). -/
theorem main_no_23subset_hits_nuHole (S : List Vec5)
    (hnd : S.Nodup) (hlen : S.length = 23) (hdeg : ∀ v ∈ S, v.deg = 4) :
    sumVec S ≠ nuHole := by
  intro hsum
  have hsc : score (sumVec S) = 87 := by rw [hsum]; exact score_nuHole
  have hchar := exposed_face_characterization S hnd hlen hdeg hsc
  have hne : nu1 ≠ nuHole ∧ nu2 ≠ nuHole ∧ nu3 ≠ nuHole ∧
             nu4 ≠ nuHole ∧ nu5 ≠ nuHole ∧ nu6 ≠ nuHole := by decide
  have hsums := all_six_sums
  rcases hchar with h | h | h | h | h | h
  · exact hne.1 (by rw [← hsums.1, ← sumVec_perm h, hsum])
  · exact hne.2.1 (by rw [← hsums.2.1, ← sumVec_perm h, hsum])
  · exact hne.2.2.1 (by rw [← hsums.2.2.1, ← sumVec_perm h, hsum])
  · exact hne.2.2.2.1 (by rw [← hsums.2.2.2.1, ← sumVec_perm h, hsum])
  · exact hne.2.2.2.2.1 (by rw [← hsums.2.2.2.2.1, ← sumVec_perm h, hsum])
  · exact hne.2.2.2.2.2 (by rw [← hsums.2.2.2.2.2, ← sumVec_perm h, hsum])

#print axioms score_le_87
#print axioms exposed_face_characterization
#print axioms main_no_23subset_hits_nuHole
#print axioms nuHole_all_three_midpoints

end PlethysmSNPDisproof


