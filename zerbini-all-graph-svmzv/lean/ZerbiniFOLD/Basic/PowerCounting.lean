import ZerbiniFOLD.Basic.Graph
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

/-!
# Strict Power-Counting Consequences: Greedy Spanning Tree & Hepp Weight-1 Bound

Proves the two key combinatorial consequences of Definition 1.1 (`StrictPowerCounting`):
1. **Greedy spanning-tree prefix exponent** (Section 1.1): for any non-empty prefix edge set $E_{\le j}$,
   $W_{\le j} - 2 h_j \ge 1$ (guaranteeing geometric convergence of the momentum lattice sum).
2. **Hepp-sector weight-$1$ inequality** (Lemma 3.1 core): for any vertex subset $S$ with $|S| \ge 2$,
   $|E_1(S)| \le 2(|S| - 1) - 1$, so the radial Hepp exponent $2(|S| - 1) - 1 - |E_1(S)| \ge 0$.
3. **Certified Concrete Witnesses**:
   - The weight-drop sunset $C[(3,0),(0,2),(0,1)]$ (Corollary 7.1) **satisfies** `StrictPowerCounting`.
   - The conditionally convergent graph $K_4(P_4^{\mathrm{hol}}, P_4^{\mathrm{anti}})$ (Remark 6.4,
     $W(K_4) = 6 = 2 h(K_4)$) **fails** `StrictPowerCounting`.
-/

namespace ZerbiniFOLD

open scoped BigOperators

namespace MGFGraph

/-- The full-vertex subgraph associated to an arbitrary subset of edges $E_0 \subseteq E$. -/
def edgeSubgraph (Γ : MGFGraph) (E₀ : Finset (Fin Γ.numEdges)) : Subgraph Γ where
  Vsub := Finset.univ
  Esub := E₀
  endpoints_mem := fun _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩

/-- **Section 1.1 (Greedy Spanning-Tree Prefix Exponent):**
    Under `StrictPowerCounting`, every nonempty subset of edges $E_0$ (in particular every
    dyadic scale prefix $E_{\le j}$) satisfies $W(E_0) \ge 2 h(E_0) + 1$. -/
theorem greedy_prefix_exponent {Γ : MGFGraph} (hPC : Γ.StrictPowerCounting)
    (E₀ : Finset (Fin Γ.numEdges)) (hE₀ : E₀.Nonempty) :
    2 * (Γ.edgeSubgraph E₀).betti + 1 ≤ (Γ.edgeSubgraph E₀).totalWeight := by
  have h := hPC (Γ.edgeSubgraph E₀) hE₀
  omega

/-- **Lemma 3.1 Combinatorial Core (Hepp-Sector Weight-1 Bound):**
    Under `StrictPowerCounting`, for every vertex subset $S \subseteq V$ with $|S| \ge 2$,
    the weight-$1$ edge set $E_1(S)$ satisfies $|E_1(S)| \le 2(|S| - 1) - 1$. -/
theorem hepp_weightOne_card_le {Γ : MGFGraph} (hPC : Γ.StrictPowerCounting)
    (S : Finset (Fin Γ.N)) (hS : 2 ≤ S.card) :
    (Subgraph.weightOneEdges Γ S).card ≤ 2 * (S.card - 1) - 1 := by
  by_cases hE : (Subgraph.weightOneEdges Γ S).Nonempty
  · let γ := Subgraph.weightOneSubgraph Γ S
    have hstrict : 2 * γ.betti < γ.totalWeight := hPC γ hE
    have hwt : γ.totalWeight = (Subgraph.weightOneEdges Γ S).card := by
      unfold Subgraph.totalWeight
      calc
        ∑ e ∈ Subgraph.weightOneEdges Γ S, Γ.edgeWeight e
            = ∑ _e ∈ Subgraph.weightOneEdges Γ S, 1 := by
              refine Finset.sum_congr rfl ?_
              intro e he
              simp only [Subgraph.weightOneEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
              exact he.2.2
        _ = (Subgraph.weightOneEdges Γ S).card := by simp
    have hbetti : γ.betti + S.card = (Subgraph.weightOneEdges Γ S).card + γ.numComponents :=
      γ.betti_add_card_Vsub
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hcc : 1 ≤ γ.numComponents := γ.one_le_numComponents_of_nonempty hS_ne
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hE
    rw [hE, Finset.card_empty]
    omega

/-- Equivalently, the Hepp-sector radial exponent $2(|S| - 1) - 1 - |E_1(S)|$ is nonnegative. -/
theorem hepp_radial_exponent_nonneg {Γ : MGFGraph} (hPC : Γ.StrictPowerCounting)
    (S : Finset (Fin Γ.N)) (hS : 2 ≤ S.card) :
    (0 : ℤ) ≤ 2 * ((S.card : ℤ) - 1) - 1 - ((Subgraph.weightOneEdges Γ S).card : ℤ) := by
  have h := hepp_weightOne_card_le hPC S hS
  omega

/-! ### Certified Graph Witnesses (Corollary 7.1 and Remark 6.4) -/

/-- The 2-vertex weight-drop sunset $C[(3,0),(0,2),(0,1)]$ ($A = 3$) from Corollary 7.1. -/
def sunset30_02_01 : MGFGraph where
  N := 2
  hN := le_rfl
  numEdges := 3
  src := fun _ => 0
  dst := fun _ => 1
  loopless := fun _ => by decide
  a := ![3, 0, 0]
  b := ![0, 2, 1]
  weight_pos := fun e => by fin_cases e <;> decide

theorem sunset30_02_01_balanced : sunset30_02_01.IsBalanced 3 := by
  refine ⟨?_, ?_, by decide⟩ <;>
    (simp [totalHolWeight, totalAntiWeight, sunset30_02_01]; decide)

theorem sunset30_02_01_strictPowerCounting : sunset30_02_01.StrictPowerCounting := by
  intro γ hE
  rcases hE with ⟨e₀, he₀⟩
  have h01 := γ.endpoints_mem e₀ he₀
  have h0 : (⟨0, by decide⟩ : Fin sunset30_02_01.N) ∈ γ.Vsub := h01.1
  have h1 : (⟨1, by decide⟩ : Fin sunset30_02_01.N) ∈ γ.Vsub := h01.2
  have hVcard : γ.Vsub.card = 2 := by
    have hsub : Finset.univ ⊆ γ.Vsub := by
      intro x _
      rcases x with ⟨v, hv⟩
      have hv2 : v = 0 ∨ v = 1 := by simp [sunset30_02_01] at hv; omega
      rcases hv2 with rfl | rfl
      · exact h0
      · exact h1
    have hle := Finset.card_le_card hsub
    have hle2 := Finset.card_le_univ γ.Vsub
    rw [Finset.card_univ, Fintype.card_fin] at hle
    rw [Fintype.card_fin] at hle2
    change 2 ≤ γ.Vsub.card at hle
    change γ.Vsub.card ≤ 2 at hle2
    omega
  have hcc : γ.numComponents = 1 := by
    classical
    unfold Subgraph.numComponents
    have hreach : γ.toSimpleGraph.Reachable ⟨⟨0, by decide⟩, h0⟩ ⟨⟨1, by decide⟩, h1⟩ :=
      SimpleGraph.Adj.reachable ⟨e₀, he₀, Or.inl ⟨rfl, rfl⟩⟩
    have hsub : Subsingleton γ.toSimpleGraph.ConnectedComponent := by
      refine ⟨fun c₁ c₂ => ?_⟩
      induction c₁ using SimpleGraph.ConnectedComponent.ind with | _ x =>
      induction c₂ using SimpleGraph.ConnectedComponent.ind with | _ y =>
      rcases x with ⟨⟨vx, hvx⟩, hx⟩
      rcases y with ⟨⟨vy, hvy⟩, hy⟩
      have hvx2 : vx = 0 ∨ vx = 1 := by simp [sunset30_02_01] at hvx; omega
      have hvy2 : vy = 0 ∨ vy = 1 := by simp [sunset30_02_01] at hvy; omega
      rcases hvx2 with rfl | rfl <;> rcases hvy2 with rfl | rfl
      · rfl
      · exact SimpleGraph.ConnectedComponent.sound hreach
      · exact SimpleGraph.ConnectedComponent.sound hreach.symm
      · rfl
    have : Nonempty γ.toSimpleGraph.ConnectedComponent :=
      ⟨γ.toSimpleGraph.connectedComponentMk ⟨⟨0, by decide⟩, h0⟩⟩
    exact Nat.card_unique
  have hbetti : γ.betti = γ.Esub.card - 1 := by
    have hb := γ.betti_add_card_Vsub
    have hpos : 1 ≤ γ.Esub.card := Finset.card_pos.mpr ⟨e₀, he₀⟩
    omega
  have hcheck : ∀ S : Finset (Fin 3), S.Nonempty →
      2 * (S.card - 1) < ∑ e ∈ S, (![3, 2, 1] : Fin 3 → ℕ) e := by decide
  have h := hcheck γ.Esub ⟨e₀, he₀⟩
  have hsum : ∑ e ∈ γ.Esub, sunset30_02_01.edgeWeight e =
      ∑ e ∈ γ.Esub, (![3, 2, 1] : Fin 3 → ℕ) e := by
    refine Finset.sum_congr rfl fun e _ => ?_
    fin_cases e <;> rfl
  change 2 * γ.betti < ∑ e ∈ γ.Esub, sunset30_02_01.edgeWeight e
  rw [hbetti, hsum]
  exact h

/-- The conditionally convergent graph $K_4(P_4^{\mathrm{hol}}, P_4^{\mathrm{anti}})$
    ($N = 4$, 6 weight-1 edges, $W(K_4) = 6 = 2 h(K_4)$) from Remark 6.4. -/
def K4_mixed_weight1 : MGFGraph where
  N := 4
  hN := by decide
  numEdges := 6
  src := ![0, 1, 2, 0, 2, 1]
  dst := ![1, 2, 3, 2, 1, 3]
  loopless := fun e => by fin_cases e <;> decide
  a := ![1, 1, 1, 0, 0, 0]
  b := ![0, 0, 0, 1, 1, 1]
  weight_pos := fun e => by fin_cases e <;> decide

theorem K4_mixed_weight1_balanced : K4_mixed_weight1.IsBalanced 3 := by
  refine ⟨?_, ?_, by decide⟩ <;>
    (simp [totalHolWeight, totalAntiWeight, K4_mixed_weight1]; decide)

/-- **Remark 6.4 Witness:** $K_4(P_4^{\mathrm{hol}}, P_4^{\mathrm{anti}})$ fails
    `StrictPowerCounting` because $W(K_4) = 6 = 2 h(K_4)$. -/
theorem K4_mixed_weight1_not_strictPowerCounting : ¬ K4_mixed_weight1.StrictPowerCounting := by
  intro hPC
  have huniv : (Finset.univ : Finset (Fin K4_mixed_weight1.N)).card = 4 := by
    rw [Finset.card_univ, Fintype.card_fin]; rfl
  have h := hepp_weightOne_card_le hPC Finset.univ (by omega)
  have hall : Subgraph.weightOneEdges K4_mixed_weight1 Finset.univ = Finset.univ := by
    ext e
    simp only [Subgraph.weightOneEdges, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    fin_cases e <;> simp [edgeWeight, K4_mixed_weight1]
  rw [hall, Finset.card_univ, Fintype.card_fin, huniv] at h
  simp [K4_mixed_weight1] at h

end MGFGraph

end ZerbiniFOLD

