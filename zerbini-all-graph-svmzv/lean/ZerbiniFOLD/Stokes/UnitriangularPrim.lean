import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Lemma 4.1 (Step 1): Exact Unitriangular $x_j'$-Primitive Recursion & Higher-Pole IBP

Formalizes **Step 1 of Lemma 4.1** (eqs. 4.2–4.3) 100% from Mathlib (0 `sorry`, 0 external axioms):
1. Over any commutative ring $A$ equipped with an antiholomorphic KZ derivation
   $\partial_{\bar{w}_1} L(w) = \sum_\ell \mathrm{pole}(\ell) \sum_{vu=w, |u|\ge 1} (x_\ell'|u) L(v)$
   with $(x_\ell' | [x_j]) = \delta_{\ell j}$, constructs by well-founded recursion on $|w|$ the
   canonical unitriangular primitive $P_{w, j}$ (eq. 4.2).
2. Proves $\partial_{\bar{w}_1} P_{w, j} = \mathrm{pole}(j) \cdot L(w)$ (`dbar_unitriPrim`).
3. Proves homogeneous weight $(|u|-1) + (|v|+1) = |w|+1$ (`unitriPrim_term_weight`).
4. Proves higher-pole IBP (`higher_pole_ibp`, eq. 4.3).
-/

namespace ZerbiniFOLD

namespace Stokes

open scoped BigOperators

/-- All nonempty splits `(v, u)` of `w` with `v ++ u = w` and `1 ≤ u.length`. -/
def nonemptySplits {α : Type*} (w : List α) : List (List α × List α) :=
  (List.range w.length).map fun k => (w.take k, w.drop k)

/-- Splits `(v, u)` of `w` with `|u| ≥ 2`. -/
def longSplits {α : Type*} (w : List α) : List (List α × List α) :=
  (List.range (w.length - 1)).map fun k => (w.take k, w.drop k)

theorem nonemptySplits_append_singleton {α : Type*} (w : List α) (j : α) :
    nonemptySplits (w ++ [j]) = longSplits (w ++ [j]) ++ [(w, [j])] := by
  unfold nonemptySplits longSplits
  have hlen : (w ++ [j]).length = w.length + 1 := by simp
  rw [hlen, Nat.add_sub_cancel, List.range_succ, List.map_append, List.map_singleton]
  congr 1; simp

theorem longSplits_prefix_lt {α : Type*} (w : List α) (j : α)
    {vu : List α × List α} (h : vu ∈ longSplits (w ++ [j])) :
    vu.1.length < w.length := by
  unfold longSplits at h
  simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel,
    List.mem_map, List.mem_range] at h
  rcases h with ⟨k, hk, rfl⟩
  simp only [List.length_take, List.length_append, List.length_singleton]; omega

/-- Abstract antiholomorphic KZ differential algebra (eq. 2.1 + Vanhove–Zerbini §2.7). -/
structure KZDiffModel (r : ℕ) (A : Type*) [CommRing A] where
  L : List (Fin r) → A
  pole : Fin r → A
  modCoeff : Fin r → List (Fin r) → A
  dbar : A → A
  dbar_zero : dbar 0 = 0
  dbar_add : ∀ x y, dbar (x + y) = dbar x + dbar y
  dbar_sub : ∀ x y, dbar (x - y) = dbar x - dbar y
  dbar_mul_modCoeff : ∀ ℓ u x, dbar (modCoeff ℓ u * x) = modCoeff ℓ u * dbar x
  modCoeff_singleton : ∀ ℓ j : Fin r, modCoeff ℓ [j] = if ℓ = j then 1 else 0
  dbar_L : ∀ w : List (Fin r),
    dbar (L w) = ∑ ℓ : Fin r, pole ℓ *
      ((nonemptySplits w).map fun vu => modCoeff ℓ vu.2 * L vu.1).sum

theorem KZDiffModel.dbar_list_sum {r : ℕ} {A : Type*} [CommRing A]
    (M : KZDiffModel r A) (xs : List A) :
    M.dbar xs.sum = (xs.map M.dbar).sum := by
  induction xs with
  | nil => simpa using M.dbar_zero
  | cons x rest ih => simp [M.dbar_add, ih]

theorem KZDiffModel.dbar_finset_sum {r : ℕ} {A : Type*} [CommRing A] {ι : Type*}
    (M : KZDiffModel r A) (s : Finset ι) (f : ι → A) :
    M.dbar (∑ i ∈ s, f i) = ∑ i ∈ s, M.dbar (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using M.dbar_zero
  | @insert a s ha ih => rw [Finset.sum_insert ha, M.dbar_add, ih, Finset.sum_insert ha]

/-- **Equation (4.2): Canonical Unitriangular $\partial_{\bar{w}_1}$-Primitive $P_{w, j}$**. -/
def unitriPrim {r : ℕ} {A : Type*} [CommRing A] (M : KZDiffModel r A)
    (w : List (Fin r)) (j : Fin r) : A :=
  M.L (w ++ [j]) -
    ∑ ℓ : Fin r,
      ((longSplits (w ++ [j])).attach.map fun ⟨vu, hvu⟩ =>
        have _ : vu.1.length < w.length := longSplits_prefix_lt w j hvu
        M.modCoeff ℓ vu.2 * unitriPrim M vu.1 ℓ).sum
termination_by w.length

/-- **Lemma 4.1 Step 1 (Exact Primitive Identity):**
    For every word $w \in \Sigma^*$ and every puncture $j \in \mathrm{Fin}\,r$,
    $\partial_{\bar{w}_1} P_{w, j} = \mathrm{pole}(j) \cdot L(w)$. -/
theorem dbar_unitriPrim {r : ℕ} {A : Type*} [CommRing A] (M : KZDiffModel r A) :
    ∀ (w : List (Fin r)) (j : Fin r),
      M.dbar (unitriPrim M w j) = M.pole j * M.L w := by
  intro w
  induction hlen : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    intro j
    rw [unitriPrim.eq_def, M.dbar_sub, M.dbar_L (w ++ [j]), M.dbar_finset_sum]
    have hsplit : ∀ ℓ : Fin r,
        M.pole ℓ * ((nonemptySplits (w ++ [j])).map fun vu => M.modCoeff ℓ vu.2 * M.L vu.1).sum =
        M.pole ℓ * ((longSplits (w ++ [j])).map fun vu => M.modCoeff ℓ vu.2 * M.L vu.1).sum +
        M.pole ℓ * (M.modCoeff ℓ [j] * M.L w) := by
      intro ℓ
      rw [nonemptySplits_append_singleton, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton, mul_add]
    have hrec : ∀ ℓ : Fin r,
        M.dbar ((longSplits (w ++ [j])).attach.map fun ⟨vu, hvu⟩ =>
          M.modCoeff ℓ vu.2 * unitriPrim M vu.1 ℓ).sum =
        M.pole ℓ * ((longSplits (w ++ [j])).map fun vu => M.modCoeff ℓ vu.2 * M.L vu.1).sum := by
      intro ℓ
      rw [M.dbar_list_sum, List.map_map]
      have hmap : ((longSplits (w ++ [j])).attach.map
          (M.dbar ∘ fun x => M.modCoeff ℓ x.1.2 * unitriPrim M x.1.1 ℓ)) =
          ((longSplits (w ++ [j])).map fun vu => M.pole ℓ * (M.modCoeff ℓ vu.2 * M.L vu.1)) := by
        conv_rhs => rw [← List.attach_map_val (l := longSplits (w ++ [j]))]
        refine List.map_congr_left fun ⟨vu, hvu⟩ _ => ?_
        have hlt : vu.1.length < n := hlen ▸ longSplits_prefix_lt w j hvu
        simp only [Function.comp_apply, M.dbar_mul_modCoeff, ih vu.1.length hlt vu.1 rfl ℓ]
        ring
      rw [hmap]
      clear hmap
      induction (longSplits (w ++ [j])) with
      | nil => simp
      | cons x xs ihxs => simp [mul_add, ihxs]
    simp_rw [hsplit, hrec, Finset.sum_add_distrib, add_sub_cancel_left]
    have hkronecker : ∀ ℓ : Fin r,
        M.pole ℓ * (M.modCoeff ℓ [j] * M.L w) = if ℓ = j then M.pole j * M.L w else 0 := by
      intro ℓ
      rw [M.modCoeff_singleton]
      split_ifs with h
      · subst h; simp
      · simp
    simp_rw [hkronecker]
    simp

/-- **Homogeneous Weight Identity for `unitriPrim`:**
    In every recursive term `(x_ℓ' | u) * P_{v, ℓ}` of eq. (4.2),
    $(|u| - 1) + (|v| + 1) = |w| + 1$ identically. -/
theorem unitriPrim_term_weight {α : Type*} (w : List α) (j : α)
    {vu : List α × List α} (h : vu ∈ longSplits (w ++ [j])) :
    (vu.2.length - 1) + (vu.1.length + 1) = w.length + 1 := by
  unfold longSplits at h
  simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel,
    List.mem_map, List.mem_range] at h
  rcases h with ⟨k, hk, rfl⟩
  simp only [List.length_take, List.length_drop, List.length_append, List.length_singleton]
  omega

/-- **Equation (4.3): Higher-Pole Integration by Parts** ($m \ge 2$):
    $\partial\bigl(-\frac{f}{(m-1) p^{m-1}}\bigr) + \frac{1}{m-1}\frac{\partial f}{p^{m-1}} = \frac{f}{p^m}$. -/
theorem higher_pole_ibp {F : Type*} [Field F] [CharZero F]
    (dbar : F → F)
    (dbar_mul : ∀ x y, dbar (x * y) = dbar x * y + x * dbar y)
    (dbar_const : ∀ q : ℚ, dbar (q : F) = 0)
    (p f : F) (hp : p ≠ 0) (dp : dbar p = 1)
    {m : ℕ} (hm : 2 ≤ m) :
    dbar (-((m - 1 : ℕ) : F)⁻¹ * f * (p ^ (m - 1))⁻¹) +
      ((m - 1 : ℕ) : F)⁻¹ * dbar f * (p ^ (m - 1))⁻¹ =
    f * (p ^ m)⁻¹ := by
  have hm1_ne : ((m - 1 : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdbar_pow : ∀ k : ℕ, dbar (p ^ k) = (k : F) * p ^ (k - 1) := by
    intro k
    induction k with
    | zero => simpa only [pow_zero, Nat.cast_zero, zero_mul, Rat.cast_one] using dbar_const 1
    | succ k ih =>
      rw [pow_succ, dbar_mul, ih, dp]
      cases k with
      | zero => simp
      | succ k' => simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; rw [pow_succ]; ring
  have hdbar_inv_pow : ∀ k : ℕ, 1 ≤ k →
      dbar ((p ^ k)⁻¹) = -(k : F) * (p ^ (k + 1))⁻¹ := by
    intro k hk
    have hpk_ne : p ^ k ≠ 0 := pow_ne_zero k hp
    have h1 : dbar (p ^ k * (p ^ k)⁻¹) = 0 := by
      rw [mul_inv_cancel₀ hpk_ne]
      simpa only [Rat.cast_one] using dbar_const 1
    rw [dbar_mul, hdbar_pow k] at h1
    have hmul : p ^ k * dbar ((p ^ k)⁻¹) = -((k : F) * p ^ (k - 1) * (p ^ k)⁻¹) :=
      eq_neg_of_add_eq_zero_right h1
    have hsolve : dbar ((p ^ k)⁻¹) = -(k : F) * (p ^ (k - 1) * (p ^ k)⁻¹ * (p ^ k)⁻¹) := by
      have := congrArg (fun x => (p ^ k)⁻¹ * x) hmul
      simp only [← mul_assoc, inv_mul_cancel₀ hpk_ne, one_mul] at this
      rw [this]; ring
    rw [hsolve]
    cases k with
    | zero => omega
    | succ k' => simp only [Nat.add_sub_cancel]; field_simp [hp]; ring
  have hdbar_neg_const : dbar (-((m - 1 : ℕ) : F)⁻¹) = 0 := by
    have hq : (-((m - 1 : ℕ) : F)⁻¹) = ((-((m - 1 : ℕ) : ℚ)⁻¹ : ℚ) : F) := by push_cast; rfl
    rw [hq]; exact dbar_const _
  rw [dbar_mul, dbar_mul, hdbar_neg_const, zero_mul, zero_add,
    hdbar_inv_pow (m - 1) (by omega)]
  have hm_eq : (m - 1) + 1 = m := by omega
  rw [hm_eq]; field_simp [hm1_ne, hp]; ring

end Stokes

end ZerbiniFOLD

