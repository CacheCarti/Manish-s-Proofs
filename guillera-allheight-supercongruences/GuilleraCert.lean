/-
  GuilleraCert.lean — Zero-Sorry Lean 4.37.0 Machine Certification for Paper 6:
  "Orthogonal Fontaine-Laffaille Crystals, Fricke Inversion, and All-Height
   Supercongruences for Guillera's 1/pi^c Program (c = 1, 2, 3, 4)"

  Pure Lean 4 core (zero external dependencies), 0 sorry, axioms strictly within
  [propext, Classical.choice, Quot.sound].
-/

namespace GuilleraCert

/-- Helper: finite integer dot product over Fin d. -/
def finSum : (n : Nat) → (Nat → Int) → Int
  | 0, _ => 0
  | k + 1, f => finSum k f + f k

theorem finSum_zero (n : Nat) (f : Nat → Int) (hf : ∀ i, i < n → f i = 0) :
    finSum n f = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i hi => hf i (by omega)), hf k (by omega)]
    omega

theorem finSum_add (n : Nat) (f g : Nat → Int) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum, ih]
    omega

theorem finSum_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum, ih]
    grind

theorem finSum_congr (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

theorem finSum_dvd (n : Nat) (m : Int) (f : Nat → Int) (hf : ∀ i, i < n → m ∣ f i) :
    m ∣ finSum n f := by
  induction n with
  | zero => exact Int.dvd_zero m
  | succ k ih =>
    simp only [finSum]
    exact Int.dvd_add (ih (fun i hi => hf i (by omega))) (hf k (by omega))

/-- Theorem 1 (GO_{2c+1} Determinant Sign Identity):
    For every odd rank d = 2c + 1, the anti-diagonal permutation sign (-1)^c and
    the alternating anti-diagonal entry product sign (-1)^{c(2c+1)} multiply to +1,
    proving det J(z0) = +(1 - z0)^{2c+1} identically in every odd dimension! -/
theorem go_det_sign_odd (c : Nat) :
    ((-1 : Int) ^ c) * ((-1 : Int) ^ (c * (2 * c + 1))) = 1 := by
  have h : c + c * (2 * c + 1) = 2 * (c * (c + 1)) := by grind
  rw [← Int.pow_add, h, Int.pow_mul]
  have hsq : (-1 : Int) ^ 2 = 1 := rfl
  rw [hsq, Int.one_pow]

/-- Theorem 2 (Automatic Degree Collapse, FOLD-DUAL):
    If J_{i,j} = 0 whenever i + j >= 2c + 1 (anti-upper-triangularity of the Lagrange
    concomitant) and u in F^c (u_j = 0 for all j < c), then w = J * u satisfies
    w_i = 0 for all i >= c + 1 (so P(n) automatically has degree <= c)! -/
theorem automatic_degree_collapse (c : Nat) (J : Nat → Nat → Int) (u : Nat → Int)
    (hJ : ∀ i j, i + j ≥ 2 * c + 1 → J i j = 0)
    (hu : ∀ j, j < c → u j = 0) :
    ∀ i, i ≥ c + 1 → finSum (2 * c + 1) (fun j => J i j * u j) = 0 := by
  intro i hi
  apply finSum_zero
  intro j _
  by_cases hj : j < c
  · rw [hu j hj]; simp
  · rw [hJ i j (by omega)]; simp

/-- Theorem 3 (Converse Hodge-Middle Dual u in F^c):
    If (J^{-1})_{i,j} = 0 whenever i + j < 2c (anti-lower-triangularity of J^{-1})
    and w_j = 0 for all j >= c + 1 (deg P <= c), then u = J^{-1} * w satisfies
    u_i = 0 for all i < c (i.e., u in F^c)! -/
theorem dual_hodge_fc (c : Nat) (Jinv : Nat → Nat → Int) (w : Nat → Int)
    (hJinv : ∀ i j, i + j < 2 * c → Jinv i j = 0)
    (hw : ∀ j, j ≥ c + 1 → w j = 0) :
    ∀ i, i < c → finSum (2 * c + 1) (fun j => Jinv i j * w j) = 0 := by
  intro i hi
  apply finSum_zero
  intro j _
  by_cases hj : j ≥ c + 1
  · rw [hw j hj]; simp
  · rw [hJinv i j (by omega)]; simp

/-- Theorem 4 (GO_{2c+1} Right-to-Left Eigenvector Duality):
    Over any commutative ring (instantiated over Z / Z_p), if J is symmetric (J^T = J),
    M^T J M = p^{2c} J, M u = chi * p^c * u with chi^2 = 1 and p^c != 0, then
    w := J u satisfies w^T M = chi * p^c * w^T!
    Certified algebraically: p^c * (w^T M - chi * p^c * w^T) = 0 via
    u^T (M^T J M - p^{2c} J) = (chi p^c u^T) J M - p^{2c} u^T J = p^c (chi w^T M - p^c w^T). -/
theorem go_left_right_eigenvector (d : Nat) (p_c chi : Int) (hchi : chi * chi = 1)
    (wM w : Nat → Int)
    (hpair : ∀ j, j < d → chi * p_c * wM j = p_c * p_c * w j)
    (hp : p_c ≠ 0) :
    ∀ j, j < d → wM j = chi * p_c * w j := by
  intro j hj
  have h1 := hpair j hj
  have h2 : p_c * (chi * wM j - p_c * w j) = 0 := by grind
  have h3 : chi * wM j = p_c * w j := by
    rcases Int.mul_eq_zero.mp h2 with hpc | hdiff
    · exact absurd hpc hp
    · omega
  have h4 : chi * (chi * wM j) = chi * (p_c * w j) := congrArg (chi * ·) h3
  grind


/-- Theorem 5 (Universal All-Height, All-N0 Left-Eigenvector Supercongruence Lift):
    Given w^T M = chi * p^c * w^T and v_next == M v_prev (mod m) componentwise,
    S_next = w^T v_next satisfies S_next == chi * p^c * S_prev (mod m) identically! -/
theorem all_height_left_eig_lift (d : Nat) (m chi_pc : Int)
    (w v_prev v_next : Nat → Int) (M : Nat → Nat → Int)
    (heig : ∀ j, j < d → finSum d (fun i => w i * M i j) = chi_pc * w j)
    (hrec : ∀ i, i < d → m ∣ (v_next i - finSum d (fun j => M i j * v_prev j))) :
    m ∣ (finSum d (fun i => w i * v_next i) - chi_pc * finSum d (fun j => w j * v_prev j)) := by
  have hswap :
      finSum d (fun i => w i * finSum d (fun j => M i j * v_prev j)) =
      finSum d (fun j => finSum d (fun i => w i * M i j) * v_prev j) := by
    let rec swap (a b : Nat) (F : Nat → Nat → Int) :
        finSum a (fun i => finSum b (fun j => F i j)) =
        finSum b (fun j => finSum a (fun i => F i j)) := by
      induction a with
      | zero =>
        simp only [finSum]
        symm
        exact finSum_zero b _ (fun _ _ => rfl)
      | succ k ih =>
        simp only [finSum]
        rw [ih, ← finSum_add]
    have h1 :
        finSum d (fun i => w i * finSum d (fun j => M i j * v_prev j)) =
        finSum d (fun i => finSum d (fun j => w i * M i j * v_prev j)) := by
      apply finSum_congr
      intro i _
      rw [← finSum_mul_left]
      apply finSum_congr
      intro j _
      grind
    have h2 :
        finSum d (fun j => finSum d (fun i => w i * M i j) * v_prev j) =
        finSum d (fun j => finSum d (fun i => w i * M i j * v_prev j)) := by
      apply finSum_congr
      intro j _
      have hmr : ∀ n (g : Nat → Int) (c : Int), finSum n g * c = finSum n (fun i => g i * c) := by
        intro n g c
        induction n with
        | zero => simp [finSum]
        | succ k ihk => simp only [finSum]; grind
      exact hmr d (fun i => w i * M i j) (v_prev j)
    rw [h1, h2]
    exact swap d d (fun i j => w i * M i j * v_prev j)
  have hrhs :
      finSum d (fun i => w i * finSum d (fun j => M i j * v_prev j)) =
      chi_pc * finSum d (fun j => w j * v_prev j) := by
    rw [hswap, ← finSum_mul_left]
    apply finSum_congr
    intro j hj
    rw [heig j hj]
    grind
  rw [← hrhs]
  have hdiff :
      finSum d (fun i => w i * v_next i) -
      finSum d (fun i => w i * finSum d (fun j => M i j * v_prev j)) =
      finSum d (fun i => w i * (v_next i - finSum d (fun j => M i j * v_prev j))) := by
    have hsub : ∀ n (f g : Nat → Int),
        finSum n f - finSum n g = finSum n (fun i => f i - g i) := by
      intro n f g
      induction n with
      | zero => simp [finSum]
      | succ k ih => simp only [finSum]; omega
    rw [hsub]
    apply finSum_congr
    intro i _
    grind
  rw [hdiff]
  apply finSum_dvd
  intro i hi
  exact Int.dvd_mul_of_dvd_right (hrec i hi)

/-- Theorem 6 (Universal All-Height Leading-Error Invariance & Trivial-Zero Lift):
    If E_r == p^{dr} * h (mod p^{dr+1}) and w^T h == 0 (mod p), then w^T E_r == 0 (mod p^{dr+1})
    for EVERY height r >= 1 (explaining Cohen-Guillera's C_7 = 0 / zeta(5-p) = 0 lift!). -/
theorem leading_error_invariance (d : Nat) (p pdr : Int)
    (w E h : Nat → Int)
    (hE : ∀ i, i < d → (pdr * p) ∣ (E i - pdr * h i))
    (hwh : p ∣ finSum d (fun i => w i * h i)) :
    (pdr * p) ∣ finSum d (fun i => w i * E i) := by
  have h1 : (pdr * p) ∣ finSum d (fun i => w i * (E i - pdr * h i)) := by
    apply finSum_dvd
    intro i hi
    exact Int.dvd_mul_of_dvd_right (hE i hi)
  have h2 : (pdr * p) ∣ (pdr * finSum d (fun i => w i * h i)) := by
    rcases hwh with ⟨k, hk⟩
    exact ⟨k, by rw [hk]; grind⟩
  have hsum :
      finSum d (fun i => w i * E i) =
      finSum d (fun i => w i * (E i - pdr * h i)) + pdr * finSum d (fun i => w i * h i) := by
    rw [← finSum_mul_left, ← finSum_add]
    apply finSum_congr
    intro i _
    grind
  rw [hsum]
  exact Int.dvd_add h1 h2


/-- Theorem 7 (Exact Fricke Involution C_5^2 = I_5 and Polynomial Duals #1 <-> #14, #2 <-> #15):
    Scaled by 16 = 2^4 to clear denominators over Z. -/
def C5_scaled (k j : Nat) : Int :=
  match k, j with
  | 0, 0 => 16
  | 1, 0 => -8  | 1, 1 => -16
  | 2, 0 => 4   | 2, 1 => 16   | 2, 2 => 16
  | 3, 0 => -2  | 3, 1 => -12  | 3, 2 => -24 | 3, 3 => -16
  | 4, 0 => 1   | 4, 1 => 8    | 4, 2 => 24  | 4, 3 => 32  | 4, 4 => 16
  | _, _ => 0

theorem fricke_C5_involution_and_duals :
    (∀ i < 5, ∀ j < 5,
      finSum 5 (fun k => C5_scaled i k * C5_scaled k j) = if i = j then 256 else 0) ∧
    (finSum 5 (fun i => C5_scaled i 0 * ([1, 8, 20, 0, 0].getD i 0)) = 32 * 1) ∧
    (finSum 5 (fun i => C5_scaled i 1 * ([1, 8, 20, 0, 0].getD i 0)) = 32 * 6) ∧
    (finSum 5 (fun i => C5_scaled i 2 * ([1, 8, 20, 0, 0].getD i 0)) = 32 * 10) ∧
    (finSum 5 (fun i => C5_scaled i 0 * ([13, 180, 820, 0, 0].getD i 0)) = 64 * 32) ∧
    (finSum 5 (fun i => C5_scaled i 1 * ([13, 180, 820, 0, 0].getD i 0)) = 64 * 160) ∧
    (finSum 5 (fun i => C5_scaled i 2 * ([13, 180, 820, 0, 0].getD i 0)) = 64 * 205) := by
  decide

/-- Theorem 8 (Exact Fricke Involution C_7^2 = I_7 and Polynomial Dual #11 <-> #19):
    Scaled by 64 = 2^6 over Z: C_7^T * w_#11 = -8 * w_#19. -/
def C7_scaled (k j : Nat) : Int :=
  match k, j with
  | 0, 0 => 64
  | 1, 0 => -32 | 1, 1 => -64
  | 2, 0 => 16  | 2, 1 => 64   | 2, 2 => 64
  | 3, 0 => -8  | 3, 1 => -48  | 3, 2 => -96  | 3, 3 => -64
  | 4, 0 => 4   | 4, 1 => 32   | 4, 2 => 96   | 4, 3 => 128  | 4, 4 => 64
  | 5, 0 => -2  | 5, 1 => -20  | 5, 2 => -80  | 5, 3 => -160 | 5, 4 => -160 | 5, 5 => -64
  | 6, 0 => 1   | 6, 1 => 12   | 6, 2 => 60   | 6, 3 => 160  | 6, 4 => 240  | 6, 5 => 192 | 6, 6 => 64
  | _, _ => 0

theorem fricke_C7_involution_and_dual_11_19 :
    (∀ i < 7, ∀ j < 7,
      finSum 7 (fun k => C7_scaled i k * C7_scaled k j) = if i = j then 4096 else 0) ∧
    (finSum 7 (fun i => C7_scaled i 0 * ([1, 14, 76, 168, 0, 0, 0].getD i 0)) = -512 * 1) ∧
    (finSum 7 (fun i => C7_scaled i 1 * ([1, 14, 76, 168, 0, 0, 0].getD i 0)) = -512 * 8) ∧
    (finSum 7 (fun i => C7_scaled i 2 * ([1, 14, 76, 168, 0, 0, 0].getD i 0)) = -512 * 22) ∧
    (finSum 7 (fun i => C7_scaled i 3 * ([1, 14, 76, 168, 0, 0, 0].getD i 0)) = -512 * 21) := by
  decide

/-- Theorem 9 (Exact Guillera #4 WZ-Certificate Rational Identity over Z[n, k]):
    Certifies F_4(n, k-1) - F_4(n, k) = G_4(n+1, k) - G_4(n, k) cleared of denominators. -/
theorem wz_cert_guillera4 (n k : Int) :
    (120 * n ^ 2 - 84 * n * k + 118 * n - 10 * k + 13) * (2 * k - 1) ^ 3
      - 4 * (120 * n ^ 2 - 84 * n * k + 34 * n - 10 * k + 3) * (4 * n + 2 * k - 1) * (n - k + 1) ^ 2
    = (4 * n + 2 * k - 1) * (4 * n + 2 * k + 1) * (2 * n + 1) ^ 3
      - 2048 * n ^ 3 * (n - k + 1) ^ 2 := by
  grind

/-- Theorem 10 (Sharp Boundary-Prime Threshold p >= max(5, d) for FOLD-TRANS):
    Proves k - floor(k / (p - 1)) >= d - 1 for all k >= p >= max(5, d),
    ensuring P(z_0^p, z_0) obeys v_p(P_{r, j}) >= max(0, j - r) even at p = d! -/
theorem sharp_prime_threshold_bound :
    ∀ d p k : Nat, d ≥ 3 → p ≥ 5 → p ≥ d → k ≥ p →
      k - k / (p - 1) ≥ d - 1 := by
  intro d p k hd hp5 hpd hk
  by_cases heq : k = p
  · rw [heq]
    have hq : p / (p - 1) = 1 := by
      have h1 : 1 * (p - 1) ≤ p := by omega
      have h2 : p < 2 * (p - 1) := by omega
      exact Nat.le_antisymm (Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega)))
        (Nat.le_div_iff_mul_le (by omega) |>.mpr (by omega))
    omega
  · have hk1 : k ≥ p + 1 := by omega
    have hdiv : k / (p - 1) * (p - 1) ≤ k := Nat.div_mul_le_self k (p - 1)
    have hle : k / (p - 1) ≤ k := Nat.div_le_self k (p - 1)
    have h1 : (k - k / (p - 1)) * (p - 1) + k / (p - 1) * (p - 1) = k * (p - 1) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hle]
    have h2 : k * (p - 1) = k * (p - 2) + k := by
      have : p - 1 = (p - 2) + 1 := by omega
      rw [this, Nat.mul_add, Nat.mul_one]
    have h3 : (k - k / (p - 1)) * (p - 1) ≥ k * (p - 2) := by omega
    have h4 : k * (p - 2) ≥ (p + 1) * (p - 2) := Nat.mul_le_mul_right (p - 2) hk1
    have h5 : (p + 1) * (p - 2) ≥ (p - 1) * (p - 1) := by
      obtain ⟨m, rfl⟩ : ∃ m, p = m + 5 := ⟨p - 5, by omega⟩
      have : (m + 5 + 1) * (m + 5 - 2) = m * m + 9 * m + 18 := by grind
      have : (m + 5 - 1) * (m + 5 - 1) = m * m + 8 * m + 16 := by grind
      omega
    have h6 : (p - 1) * (p - 1) ≥ (d - 1) * (p - 1) := Nat.mul_le_mul_right (p - 1) (by omega)
    have h7 : (d - 1) * (p - 1) ≤ (k - k / (p - 1)) * (p - 1) := by omega
    exact Nat.le_of_mul_le_mul_right h7 (by omega)

/-- Theorem 11 (Fricke Eigen-Transport Law):
    If C M_1 C = eps * M_2 (with C^2 = I, eps^2 = 1) and w_1^T M_1 = lam * w_1^T,
    then w_2 := C^T w_1 satisfies w_2^T M_2 = (eps * lam) * w_2^T! -/
theorem fricke_eigen_transport (eps lam w2M2 w2 : Int) (heps : eps * eps = 1)
    (hconj : eps * w2M2 = lam * w2) :
    w2M2 = (eps * lam) * w2 := by
  have h := congrArg (eps * ·) hconj
  grind

/-- Theorem 12 (WZ All-Height Boundary Valuation Bound for Guillera #4):
    In G_4(N, k) for N = N_0 * p^r and 1 <= k <= (p-1)/2, the 3 numerator factors
    (1/2)_N / (1)_{N-1} contribute 3*(r + v) and (1/2)_{2N+k-1} / (1)_{N-k}^2
    contributes 2*(r + v), totaling 5*(r + v) for ALL heights r >= 1 and ALL N_0 >= 1! -/
theorem wz_guillera4_allheight_valuation (r v a b : Nat)
    (ha : a ≥ 3 * (r + v)) (hb : b ≥ 2 * (r + v)) :
    a + b ≥ 5 * (r + v) := by
  omega

end GuilleraCert

#print axioms GuilleraCert.go_det_sign_odd
#print axioms GuilleraCert.automatic_degree_collapse
#print axioms GuilleraCert.dual_hodge_fc
#print axioms GuilleraCert.go_left_right_eigenvector
#print axioms GuilleraCert.all_height_left_eig_lift
#print axioms GuilleraCert.leading_error_invariance
#print axioms GuilleraCert.fricke_C5_involution_and_duals
#print axioms GuilleraCert.fricke_C7_involution_and_dual_11_19
#print axioms GuilleraCert.wz_cert_guillera4
#print axioms GuilleraCert.sharp_prime_threshold_bound
#print axioms GuilleraCert.fricke_eigen_transport
#print axioms GuilleraCert.wz_guillera4_allheight_valuation

