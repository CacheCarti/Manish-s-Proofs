import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Definition 1.1: Genus-One MGF Multigraphs and Strict Power-Counting Class

Formalizes Section 1.1 of *Proof of Zerbini's All-Graph Single-Valued Multiple Zeta Value
Conjecture for Genus-One Modular Graph Forms in the Strict Power-Counting Class*:
- Loopless directed weighted multigraphs `MGFGraph` with $N \ge 2$ vertices.
- Balancing condition $\sum_{e\in E} a_e = \sum_{e\in E} b_e = A \ge 1$ (`IsBalanced`)
  and all-mixed condition $a_e, b_e \ge 1$ (`IsAllMixed`).
- Subgraphs $\gamma = (V(\gamma), E(\gamma))$, connected component count $c(\gamma)$,
  and first Betti number $h(\gamma) = |E(\gamma)| - |V(\gamma)| + c(\gamma)$ with proof
  that $|V(\gamma)| \le |E(\gamma)| + c(\gamma)$ (no truncated $\mathbb{N}$-subtraction).
- **Definition 1.1 (`StrictPowerCounting`)**: $\sum_{e\in E(\gamma)} (a_e + b_e) > 2 h(\gamma)$
  for every edge-nonempty subgraph $\gamma \subseteq \Gamma$.
-/

namespace ZerbiniFOLD

open scoped BigOperators

/-- A loopless directed weighted multigraph $\Gamma = (V, E)$ with $N \ge 2$ vertices
    and edge weights $(a_e, b_e) \in \mathbb{Z}_{\ge 0}^2$ satisfying $a_e + b_e \ge 1$. -/
structure MGFGraph where
  /-- Number of vertices $N = |V|$. -/
  N : ℕ
  /-- At least two vertices ($N \ge 2$). -/
  hN : 2 ≤ N
  /-- Number of directed edges $|E|$. -/
  numEdges : ℕ
  /-- Source vertex of edge $e$. -/
  src : Fin numEdges → Fin N
  /-- Target vertex of edge $e$. -/
  dst : Fin numEdges → Fin N
  /-- Multigraph is loopless (self-loops factor out trivially). -/
  loopless : ∀ e, src e ≠ dst e
  /-- Holomorphic edge weight $a_e \ge 0$. -/
  a : Fin numEdges → ℕ
  /-- Antiholomorphic edge weight $b_e \ge 0$. -/
  b : Fin numEdges → ℕ
  /-- Total edge weight $W_e = a_e + b_e \ge 1$. -/
  weight_pos : ∀ e, 1 ≤ a e + b e

namespace MGFGraph

/-- Total weight $W_e = a_e + b_e$ of an edge $e$. -/
def edgeWeight (Γ : MGFGraph) (e : Fin Γ.numEdges) : ℕ :=
  Γ.a e + Γ.b e

/-- Total holomorphic weight $\sum_{e\in E} a_e$. -/
def totalHolWeight (Γ : MGFGraph) : ℕ :=
  ∑ e : Fin Γ.numEdges, Γ.a e

/-- Total antiholomorphic weight $\sum_{e\in E} b_e$. -/
def totalAntiWeight (Γ : MGFGraph) : ℕ :=
  ∑ e : Fin Γ.numEdges, Γ.b e

/-- Balancing condition (eq. 1.1): $\sum_{e\in E} a_e = \sum_{e\in E} b_e = A \ge 1$. -/
def IsBalanced (Γ : MGFGraph) (A : ℕ) : Prop :=
  Γ.totalHolWeight = A ∧ Γ.totalAntiWeight = A ∧ 1 ≤ A

/-- All-mixed condition (Corollary 7.1(2)): $a_e \ge 1$ and $b_e \ge 1$ for every edge. -/
def IsAllMixed (Γ : MGFGraph) : Prop :=
  ∀ e : Fin Γ.numEdges, 1 ≤ Γ.a e ∧ 1 ≤ Γ.b e

/-- Signed vertex-edge incidence matrix $\varepsilon_{v,e} \in \{-1, 0, +1\}$. -/
def incidence (Γ : MGFGraph) (v : Fin Γ.N) (e : Fin Γ.numEdges) : ℤ :=
  (if Γ.dst e = v then 1 else 0) - (if Γ.src e = v then 1 else 0)

/-- Sum of total edge weights over all edges equals $2A$ for a balanced graph of weight $(A, A)$. -/
theorem sum_edgeWeight_eq_two_mul {Γ : MGFGraph} {A : ℕ} (hbal : Γ.IsBalanced A) :
    ∑ e : Fin Γ.numEdges, Γ.edgeWeight e = 2 * A := by
  unfold edgeWeight
  rw [Finset.sum_add_distrib]
  have ha : ∑ e : Fin Γ.numEdges, Γ.a e = A := hbal.1
  have hb : ∑ e : Fin Γ.numEdges, Γ.b e = A := hbal.2.1
  omega

/-- A subgraph $\gamma = (V(\gamma), E(\gamma)) \subseteq \Gamma$. -/
structure Subgraph (Γ : MGFGraph) where
  Vsub : Finset (Fin Γ.N)
  Esub : Finset (Fin Γ.numEdges)
  endpoints_mem : ∀ e ∈ Esub, Γ.src e ∈ Vsub ∧ Γ.dst e ∈ Vsub

namespace Subgraph

/-- Underlying undirected simple graph on the vertex subtype `{v // v ∈ γ.Vsub}`. -/
def toSimpleGraph {Γ : MGFGraph} (γ : Subgraph Γ) :
    SimpleGraph { v : Fin Γ.N // v ∈ γ.Vsub } where
  Adj u v :=
    ∃ e ∈ γ.Esub, (Γ.src e = u.1 ∧ Γ.dst e = v.1) ∨ (Γ.src e = v.1 ∧ Γ.dst e = u.1)
  symm := ⟨by
    intro u v ⟨e, he, h⟩
    exact ⟨e, he, h.symm⟩⟩
  loopless := ⟨by
    intro u ⟨e, _, h⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Γ.loopless e (h1.trans h2.symm)
    · exact Γ.loopless e (h1.trans h2.symm)⟩

/-- Total edge weight $\sum_{e \in E(\gamma)} (a_e + b_e)$ of a subgraph. -/
def totalWeight {Γ : MGFGraph} (γ : Subgraph Γ) : ℕ :=
  ∑ e ∈ γ.Esub, Γ.edgeWeight e

/-- Number of connected components $c(\gamma)$ of a subgraph. -/
noncomputable def numComponents {Γ : MGFGraph} (γ : Subgraph Γ) : ℕ :=
  Nat.card γ.toSimpleGraph.ConnectedComponent

/-- First Betti number (loop order) $h(\gamma) = |E(\gamma)| + c(\gamma) - |V(\gamma)|$. -/
noncomputable def betti {Γ : MGFGraph} (γ : Subgraph Γ) : ℕ :=
  γ.Esub.card + γ.numComponents - γ.Vsub.card

/-- Connected components of a simple graph on a finite type are finite. -/
private theorem finite_cc {V : Type*} [Finite V] (G : SimpleGraph V) :
    Finite G.ConnectedComponent :=
  Finite.of_surjective G.connectedComponentMk (fun c => c.exists_rep)

/-- Every nonempty vertex subset has at least $1$ connected component. -/
theorem one_le_numComponents_of_nonempty {Γ : MGFGraph} (γ : Subgraph Γ)
    (hV : γ.Vsub.Nonempty) : 1 ≤ γ.numComponents := by
  unfold numComponents
  rcases hV with ⟨v, hv⟩
  have : Nonempty γ.toSimpleGraph.ConnectedComponent :=
    ⟨γ.toSimpleGraph.connectedComponentMk ⟨v, hv⟩⟩
  have : Finite γ.toSimpleGraph.ConnectedComponent := finite_cc _
  exact Nat.card_pos

/-- Adding one edge to a simple graph reduces the number of connected components by at most $1$. -/
private theorem card_cc_le_insert_edge {V : Type*} [Finite V] [DecidableEq V]
    (G H : SimpleGraph V) (u₀ v₀ : V)
    (hGH : ∀ x y, G.Adj x y → H.Adj x y)
    (hHG : ∀ x y, H.Adj x y → G.Adj x y ∨ (x = u₀ ∧ y = v₀) ∨ (x = v₀ ∧ y = u₀)) :
    Nat.card G.ConnectedComponent ≤ Nat.card H.ConnectedComponent + 1 := by
  classical
  have : Finite G.ConnectedComponent := finite_cc G
  have : Finite H.ConnectedComponent := finite_cc H
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let cG_v := G.connectedComponentMk v₀
  let homGH : G →g H := ⟨id, fun {x y} h => hGH x y h⟩
  let φ : G.ConnectedComponent → H.ConnectedComponent :=
    SimpleGraph.ConnectedComponent.map homGH
  have hreach : ∀ x y : V, H.Reachable x y →
      G.Reachable x y ∨
      ((G.Reachable x u₀ ∨ G.Reachable x v₀) ∧ (G.Reachable y u₀ ∨ G.Reachable y v₀)) := by
    intro x y ⟨p⟩
    induction p with
    | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
    | @cons a b c hab p ih =>
      rcases hHG a b hab with hG | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases ih with hbc | ⟨hb, hc⟩
        · exact Or.inl ((SimpleGraph.Adj.reachable hG).trans hbc)
        · refine Or.inr ⟨?_, hc⟩
          rcases hb with hbu | hbv
          · exact Or.inl ((SimpleGraph.Adj.reachable hG).trans hbu)
          · exact Or.inr ((SimpleGraph.Adj.reachable hG).trans hbv)
      · rcases ih with hbc | ⟨_, hc⟩
        · exact Or.inr ⟨Or.inl (SimpleGraph.Reachable.refl _), Or.inr hbc.symm⟩
        · exact Or.inr ⟨Or.inl (SimpleGraph.Reachable.refl _), hc⟩
      · rcases ih with hbc | ⟨_, hc⟩
        · exact Or.inr ⟨Or.inr (SimpleGraph.Reachable.refl _), Or.inl hbc.symm⟩
        · exact Or.inr ⟨Or.inr (SimpleGraph.Reachable.refl _), hc⟩
  have hinj : Function.Injective (fun c : { c : G.ConnectedComponent // c ≠ cG_v } => φ c.1) := by
    intro ⟨c1, hc1⟩ ⟨c2, hc2⟩ heq
    apply Subtype.ext
    induction c1 using SimpleGraph.ConnectedComponent.ind with | _ x =>
    induction c2 using SimpleGraph.ConnectedComponent.ind with | _ y =>
    have hH : H.Reachable x y := by
      have : H.connectedComponentMk x = H.connectedComponentMk y := by
        simpa [φ, homGH] using heq
      exact SimpleGraph.ConnectedComponent.exact this
    rcases hreach x y hH with hG | ⟨hx, hy⟩
    · exact SimpleGraph.ConnectedComponent.sound hG
    · have hxu : G.Reachable x u₀ := by
        rcases hx with h | h
        · exact h
        · exfalso; exact hc1 (SimpleGraph.ConnectedComponent.sound h)
      have hyu : G.Reachable y u₀ := by
        rcases hy with h | h
        · exact h
        · exfalso; exact hc2 (SimpleGraph.ConnectedComponent.sound h)
      exact SimpleGraph.ConnectedComponent.sound (hxu.trans hyu.symm)
  have hle := Fintype.card_le_of_injective _ hinj
  have hsub : Fintype.card { c : G.ConnectedComponent // c ≠ cG_v } + 1 =
      Fintype.card G.ConnectedComponent := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have hpos : 1 ≤ Fintype.card G.ConnectedComponent := by
      have : Nonempty G.ConnectedComponent := ⟨cG_v⟩
      exact Fintype.card_pos
    omega
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  omega

/-- Fundamental graph-theoretic bound: $|V(\gamma)| \le |E(\gamma)| + c(\gamma)$. -/
theorem card_Vsub_le_card_Esub_add_numComponents {Γ : MGFGraph} (γ : Subgraph Γ) :
    γ.Vsub.card ≤ γ.Esub.card + γ.numComponents := by
  classical
  rcases γ with ⟨Vsub, Esub, hend⟩
  induction Esub using Finset.induction_on with
  | empty =>
    have hcc : ({ Vsub := Vsub, Esub := ∅, endpoints_mem := hend } : Subgraph Γ).numComponents =
        Vsub.card := by
      unfold numComponents
      have hinj : Function.Injective
          (fun v : { x : Fin Γ.N // x ∈ Vsub } =>
            ({ Vsub := Vsub, Esub := ∅, endpoints_mem := hend } : Subgraph Γ).toSimpleGraph.connectedComponentMk v) := by
        intro x y hxy
        have hreach := SimpleGraph.ConnectedComponent.exact hxy
        rcases hreach with ⟨p⟩
        cases p with
        | nil => rfl
        | cons hadj _ =>
          rcases hadj with ⟨e, he, _⟩
          exact (Finset.notMem_empty e he).elim
      have hsurj : Function.Surjective
          (fun v : { x : Fin Γ.N // x ∈ Vsub } =>
            ({ Vsub := Vsub, Esub := ∅, endpoints_mem := hend } : Subgraph Γ).toSimpleGraph.connectedComponentMk v) :=
        fun c => c.exists_rep
      have hcard := Nat.card_congr (Equiv.ofBijective _ ⟨hinj, hsurj⟩)
      simpa [Nat.card_eq_fintype_card, Fintype.card_coe] using hcard.symm
    simp [hcc]
  | @insert e S heS ih =>
    have hendS : ∀ e' ∈ S, Γ.src e' ∈ Vsub ∧ Γ.dst e' ∈ Vsub :=
      fun e' he' => hend e' (Finset.mem_insert_of_mem he')
    have hih := ih hendS
    let γS : Subgraph Γ := ⟨Vsub, S, hendS⟩
    let γE : Subgraph Γ := ⟨Vsub, insert e S, hend⟩
    have heV := hend e (Finset.mem_insert_self e S)
    have hcc : γS.numComponents ≤ γE.numComponents + 1 := by
      unfold numComponents
      refine card_cc_le_insert_edge γS.toSimpleGraph γE.toSimpleGraph
        ⟨Γ.src e, heV.1⟩ ⟨Γ.dst e, heV.2⟩ ?_ ?_
      · intro x y ⟨e', he', h⟩
        exact ⟨e', Finset.mem_insert_of_mem he', h⟩
      · intro x y ⟨e', he', h⟩
        rcases Finset.mem_insert.mp he' with rfl | heS'
        · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr (Or.inl ⟨Subtype.ext h1.symm, Subtype.ext h2.symm⟩)
          · exact Or.inr (Or.inr ⟨Subtype.ext h2.symm, Subtype.ext h1.symm⟩)
        · exact Or.inl ⟨e', heS', h⟩
    have hcard : (insert e S).card = S.card + 1 := Finset.card_insert_of_notMem heS
    change Vsub.card ≤ (insert e S).card + γE.numComponents
    change Vsub.card ≤ S.card + γS.numComponents at hih
    omega

/-- Exact identity without $\mathbb{N}$-subtraction truncation:
    $h(\gamma) + |V(\gamma)| = |E(\gamma)| + c(\gamma)$. -/
theorem betti_add_card_Vsub {Γ : MGFGraph} (γ : Subgraph Γ) :
    γ.betti + γ.Vsub.card = γ.Esub.card + γ.numComponents := by
  unfold betti
  have h := γ.card_Vsub_le_card_Esub_add_numComponents
  omega

/-- Weight-$1$ edges with both endpoints in $S \subseteq V$. -/
def weightOneEdges (Γ : MGFGraph) (S : Finset (Fin Γ.N)) : Finset (Fin Γ.numEdges) :=
  Finset.univ.filter fun e => Γ.src e ∈ S ∧ Γ.dst e ∈ S ∧ Γ.edgeWeight e = 1

/-- Weight-$1$ subgraph $\gamma_1(S) = (S, E_1(S))$ used in Lemma 3.1. -/
def weightOneSubgraph (Γ : MGFGraph) (S : Finset (Fin Γ.N)) : Subgraph Γ where
  Vsub := S
  Esub := weightOneEdges Γ S
  endpoints_mem := by
    intro e he
    simp only [weightOneEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
    exact ⟨he.1, he.2.1⟩

end Subgraph

/-- **Definition 1.1 (Strict Power-Counting Class, eq. 1.3):**
    Every edge-nonempty subgraph $\gamma = (V(\gamma), E(\gamma)) \subseteq \Gamma$ satisfies
    $\sum_{e\in E(\gamma)} (a_e + b_e) > 2 h(\gamma)$. -/
def StrictPowerCounting (Γ : MGFGraph) : Prop :=
  ∀ γ : Subgraph Γ, γ.Esub.Nonempty → 2 * γ.betti < γ.totalWeight

end MGFGraph

end ZerbiniFOLD


