import ZerbiniFOLD.Interfaces.BrownVZ

/-!
# External Interface 4: Brown (2014) Motivic Lift & Cosmic Galois Coaction

Isolates Brown (2014, *Single-valued motivic periods and multiple zeta values*, Forum Math. Sigma 2,
Prop. 3.4) used solely in **Corollary 7.2**:
- Coaction-stable motivic period algebra $\mathcal{P}^{\mathfrak{m},\mathrm{sv}}(\mathsf{MT}(\mathbb{Z}))$,
- Period map $\operatorname{per} : \mathcal{P}^{\mathfrak{m},\mathrm{sv}} \to \mathbb{R}$ surjective
  from weight-$w$ motivic pieces onto $\mathbb{Q}[\zeta^{\mathrm{sv}}]_w$,
- Cosmic Galois coaction $\Delta$ and vanishing of the weight-$2$ derivation $D_2 = 0$
  ($\zeta^{\mathfrak{m},\mathrm{sv}}(2) = 0$).

Passed as an explicit `structure` hypothesis — **zero global Lean axioms**.
-/

namespace ZerbiniFOLD

namespace Interfaces

/-- Brown (2014, Prop. 3.4) motivic single-valued period algebra $\mathcal{P}^{\mathfrak{m},\mathrm{sv}}(\mathsf{MT}(\mathbb{Z}))$. -/
structure MotivicInterface (bvz : BrownVZInterface) where
  /-- Motivic single-valued period algebra $\mathcal{P}^{\mathfrak{m},\mathrm{sv}}(\mathsf{MT}(\mathbb{Z}))$. -/
  Pmsv : Type
  /-- $\mathbb{Q}$-algebra structure on $\mathcal{P}^{\mathfrak{m},\mathrm{sv}}(\mathsf{MT}(\mathbb{Z}))$. -/
  [commRing : CommRing Pmsv]
  [algQ : Algebra ℚ Pmsv]
  /-- Weight-$w$ graded piece $\mathcal{P}_w^{\mathfrak{m},\mathrm{sv}} \subseteq \mathcal{P}^{\mathfrak{m},\mathrm{sv}}$. -/
  wtPiece : ℕ → Set Pmsv
  /-- Zero lies in every weight piece and weight pieces are closed under addition. -/
  wtPiece_zero : ∀ w, (0 : Pmsv) ∈ wtPiece w
  wtPiece_add : ∀ w {a b}, a ∈ wtPiece w → b ∈ wtPiece w → a + b ∈ wtPiece w
  /-- Period homomorphism $\operatorname{per} : \mathcal{P}^{\mathfrak{m},\mathrm{sv}} \to \mathbb{R}$. -/
  per : Pmsv →+* ℝ
  /-- Surjectivity of $\operatorname{per}$ from $\mathcal{P}_w^{\mathfrak{m},\mathrm{sv}}$
      onto $\mathbb{Q}[\zeta^{\mathrm{sv}}]_w$ (Brown 2014, §3). -/
  per_surj_wt : ∀ w {x : ℝ}, x ∈ bvz.svMZV_wt w → ∃ m : Pmsv, m ∈ wtPiece w ∧ per m = x
  /-- Coaction-stability predicate (Brown 2014, Prop. 3.4):
      every element of $\mathcal{P}^{\mathfrak{m},\mathrm{sv}}(\mathsf{MT}(\mathbb{Z}))$ is stable
      under $\Delta : \mathcal{P}^{\mathfrak{m},\mathrm{sv}} \to \mathcal{P}^{\mathfrak{m},\mathrm{sv}} \otimes \mathcal{P}^{\mathfrak{dr}}$. -/
  coactionStable : Pmsv → Prop
  all_coactionStable : ∀ m : Pmsv, coactionStable m
  /-- Infinitesimal weight-$2$ derivation $D_2 : \mathcal{P}^{\mathfrak{m},\mathrm{sv}} \to \mathcal{P}^{\mathfrak{m},\mathrm{sv}}$ vanishes identically
      (reflecting $\zeta^{\mathfrak{m},\mathrm{sv}}(2) = 0$). -/
  D2 : Pmsv → Pmsv
  D2_eq_zero : ∀ m : Pmsv, D2 m = 0

attribute [instance] MotivicInterface.commRing MotivicInterface.algQ

end Interfaces

end ZerbiniFOLD
