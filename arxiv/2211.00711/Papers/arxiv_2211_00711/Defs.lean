module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain Guillemot, "Alternative
   polynomial-time algorithm for Bipartite Matching", arXiv:2211.00711,
   https://arxiv.org/abs/2211.00711. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Set.Card

import Mathlib.Tactic.Linarith

/-!
# Definitions for the Bipartite Matching Game and Assignments

This module defines the graph-theoretic constructions from Sections 2.1 and 2.2 of
Sylvain Guillemot, *"Alternative polynomial-time algorithm for Bipartite Matching"*
(`arXiv:2211.00711`, `main.tex:46-72`).

## Main definitions

* `Papers.«arxiv-2211.00711».graphNeighborSet`: the open neighborhood `N_G(S)` of a vertex set `S`.
* `Papers.«arxiv-2211.00711».AugVertex` and `Papers.«arxiv-2211.00711».augGraph`: the augmented
  bipartite graph `(G', v₀)` obtained by adding `v₁` adjacent to `V₁` and `v₀` adjacent to `v₁`.
* `Papers.«arxiv-2211.00711».IsGraphPath`, `Papers.«arxiv-2211.00711».IsGamePlay`,
  `Papers.«arxiv-2211.00711».Player1HasWinningStrategy`, and
  `Papers.«arxiv-2211.00711».Player2HasWinningStrategy`: the two-player path game `𝒢(G', v₀)`.
* `Papers.«arxiv-2211.00711».GraphAssignment`: an assignment `(R, σ)` for `(G', v₀)` satisfying
  conditions `(C₁)`–`(C₃)`.
-/

public section

namespace Papers.arxiv_2211_00711

section Neighborhood

variable {V : Type*}

/-- The neighborhood `N_G(U) = { v ∈ V \ U | ∃ u ∈ U, G.Adj u v }` of a vertex set `U` in `G`
(`main.tex:50`). -/
def graphNeighborSet (G : SimpleGraph V) (U : Set V) : Set V :=
  {v : V | v ∉ U ∧ ∃ u ∈ U, G.Adj u v}

/-- Membership characterization for `graphNeighborSet`. -/
theorem mem_graphNeighborSet {G : SimpleGraph V} {U : Set V} {v : V} :
    v ∈ graphNeighborSet G U ↔ v ∉ U ∧ ∃ u ∈ U, G.Adj u v :=
  Iff.rfl

/-- In a bipartite graph `(V₁, V₂)`, the neighborhood of `S ⊆ V₁` is contained in `V₂`. -/
theorem graphNeighborSet_subset_right {G : SimpleGraph V} {V₁ V₂ S : Set V}
    (hG : G.IsBipartiteWith V₁ V₂) (hS : S ⊆ V₁) :
    graphNeighborSet G S ⊆ V₂ := by
  rintro v ⟨_, u, hu, hadj⟩
  exact hG.mem_of_mem_adj (hS hu) hadj

/-- In a bipartite graph `(V₁, V₂)`, a vertex `v` belongs to `N_G(S)` for `S ⊆ V₁` iff some
`u ∈ S` is adjacent to `v`. -/
theorem mem_graphNeighborSet_of_bipartite {G : SimpleGraph V} {V₁ V₂ S : Set V}
    (hG : G.IsBipartiteWith V₁ V₂) (hS : S ⊆ V₁) {v : V} :
    v ∈ graphNeighborSet G S ↔ ∃ u ∈ S, G.Adj u v := by
  refine ⟨fun h ↦ h.2, fun ⟨u, hu, hadj⟩ ↦ ⟨?_, u, hu, hadj⟩⟩
  intro hv
  have hv₂ : v ∈ V₂ := hG.mem_of_mem_adj (hS hu) hadj
  exact Set.disjoint_left.mp hG.disjoint (hS hv) hv₂

end Neighborhood

section AugmentedGraph

variable {V : Type*}

/-- The vertex set `V' = V ∪ {v₀, v₁}` of the augmented graph `G'` (`main.tex:62`). -/
inductive AugVertex (V : Type*)
  | v₀ : AugVertex V
  | v₁ : AugVertex V
  | orig (v : V) : AugVertex V
  deriving DecidableEq

/-- Explicit equivalence `AugVertex V ≃ Option (Option V)` used to derive `Fintype`. -/
@[expose] def augVertexEquiv (V : Type*) : AugVertex V ≃ Option (Option V) where
  toFun
    | .v₀ => none
    | .v₁ => some none
    | .orig v => some (some v)
  invFun
    | none => .v₀
    | some none => .v₁
    | some (some v) => .orig v
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | (_ | v) <;> rfl

instance [Fintype V] : Fintype (AugVertex V) :=
  Fintype.ofEquiv (Option (Option V)) (augVertexEquiv V).symm

/-- The augmented graph has `|V| + 2` vertices. -/
theorem card_augVertex [Fintype V] :
    Fintype.card (AugVertex V) = Fintype.card V + 2 := by
  rw [Fintype.card_congr (augVertexEquiv V)]
  simp [Fintype.card_option]

/-- Adjacency predicate for the augmented graph `G'` (`main.tex:62`). -/
private def augAdj (G : SimpleGraph V) (V₁ : Set V) : AugVertex V → AugVertex V → Prop
  | .v₀, .v₁ => True
  | .v₁, .v₀ => True
  | .v₁, .orig u => u ∈ V₁
  | .orig u, .v₁ => u ∈ V₁
  | .orig u, .orig v => G.Adj u v
  | _, _ => False

/-- The augmented graph `G'` obtained from `G` by adding `v₁` adjacent to all of `V₁` and `v₀`
adjacent only to `v₁` (`main.tex:62`). -/
def augGraph (G : SimpleGraph V) (V₁ : Set V) : SimpleGraph (AugVertex V) where
  Adj := augAdj G V₁
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y <;> simp only [augAdj] at h ⊢ <;> first | exact h | exact h.symm⟩
  loopless := ⟨fun x h ↦ by
    cases x <;> simp only [augAdj] at h
    exact G.loopless.irrefl _ h⟩

@[simp] theorem augGraph_adj_v₀_v₁ (G : SimpleGraph V) (V₁ : Set V) :
    (augGraph G V₁).Adj .v₀ .v₁ := trivial

@[simp] theorem augGraph_adj_v₁_v₀ (G : SimpleGraph V) (V₁ : Set V) :
    (augGraph G V₁).Adj .v₁ .v₀ := trivial

@[simp] theorem augGraph_adj_v₀_orig (G : SimpleGraph V) (V₁ : Set V) (u : V) :
    ¬ (augGraph G V₁).Adj .v₀ (.orig u) := by
  change ¬ augAdj G V₁ .v₀ (.orig u); simp [augAdj]

@[simp] theorem augGraph_adj_orig_v₀ (G : SimpleGraph V) (V₁ : Set V) (u : V) :
    ¬ (augGraph G V₁).Adj (.orig u) .v₀ := by
  change ¬ augAdj G V₁ (.orig u) .v₀; simp [augAdj]

@[simp] theorem augGraph_adj_v₁_orig (G : SimpleGraph V) (V₁ : Set V) (u : V) :
    (augGraph G V₁).Adj .v₁ (.orig u) ↔ u ∈ V₁ := Iff.rfl

@[simp] theorem augGraph_adj_orig_v₁ (G : SimpleGraph V) (V₁ : Set V) (u : V) :
    (augGraph G V₁).Adj (.orig u) .v₁ ↔ u ∈ V₁ := Iff.rfl

@[simp] theorem augGraph_adj_orig_orig (G : SimpleGraph V) (V₁ : Set V) (u v : V) :
    (augGraph G V₁).Adj (.orig u) (.orig v) ↔ G.Adj u v := Iff.rfl

instance {G : SimpleGraph V} {V₁ : Set V} [DecidableRel G.Adj] [DecidablePred (· ∈ V₁)] :
    DecidableRel (augGraph G V₁).Adj := fun x y ↦ by
  cases x with
  | v₀ =>
    cases y with
    | v₀ => exact isFalse ((augGraph G V₁).loopless.irrefl .v₀)
    | v₁ => exact isTrue (augGraph_adj_v₀_v₁ G V₁)
    | orig u => exact isFalse (augGraph_adj_v₀_orig G V₁ u)
  | v₁ =>
    cases y with
    | v₀ => exact isTrue (augGraph_adj_v₁_v₀ G V₁)
    | v₁ => exact isFalse ((augGraph G V₁).loopless.irrefl .v₁)
    | orig u => exact decidable_of_iff (u ∈ V₁) (augGraph_adj_v₁_orig G V₁ u).symm
  | orig u =>
    cases y with
    | v₀ => exact isFalse (augGraph_adj_orig_v₀ G V₁ u)
    | v₁ => exact decidable_of_iff (u ∈ V₁) (augGraph_adj_orig_v₁ G V₁ u).symm
    | orig v => exact decidable_of_iff (G.Adj u v) (augGraph_adj_orig_orig G V₁ u v).symm

/-- `v₁` is the unique neighbor of `v₀` in `augGraph G V₁`. -/
theorem augGraph_adj_v₀_iff {G : SimpleGraph V} {V₁ : Set V} {w : AugVertex V} :
    (augGraph G V₁).Adj .v₀ w ↔ w = .v₁ := by
  cases w with
  | v₀ => simp
  | v₁ => simp
  | orig u => simp

/-- If `G` is bipartite with bipartition `(V₁, V₂)`, then `augGraph G V₁` is bipartite with
bipartition `({v₀} ∪ orig '' V₁, {v₁} ∪ orig '' V₂)`. -/
theorem augGraph_isBipartiteWith {G : SimpleGraph V} {V₁ V₂ : Set V}
    (hG : G.IsBipartiteWith V₁ V₂) :
    (augGraph G V₁).IsBipartiteWith
      ({AugVertex.v₀} ∪ AugVertex.orig '' V₁)
      ({AugVertex.v₁} ∪ AugVertex.orig '' V₂) where
  disjoint := by
    rw [Set.disjoint_left]
    rintro x (rfl | ⟨u, hu, rfl⟩) (h | ⟨v, hv, h⟩)
    · simp at h
    · cases h
    · simp at h
    · cases h
      exact Set.disjoint_left.mp hG.disjoint hu hv
  mem_of_adj x y hxy := by
    cases x <;> cases y
    · exact False.elim (by exact (augGraph G V₁).loopless.irrefl _ hxy)
    · left; exact ⟨Or.inl rfl, Or.inl rfl⟩
    · exact False.elim ((augGraph_adj_v₀_orig G V₁ _) hxy)
    · right; exact ⟨Or.inl rfl, Or.inl rfl⟩
    · exact False.elim (by exact (augGraph G V₁).loopless.irrefl _ hxy)
    · right
      have hu : _ ∈ V₁ := (augGraph_adj_v₁_orig G V₁ _).mp hxy
      exact ⟨Or.inl rfl, Or.inr ⟨_, hu, rfl⟩⟩
    · exact False.elim ((augGraph_adj_orig_v₀ G V₁ _) hxy)
    · left
      have hu : _ ∈ V₁ := (augGraph_adj_orig_v₁ G V₁ _).mp hxy
      exact ⟨Or.inr ⟨_, hu, rfl⟩, Or.inl rfl⟩
    · have h' : G.Adj _ _ := (augGraph_adj_orig_orig G V₁ _ _).mp hxy
      rcases hG.mem_of_adj h' with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · left; exact ⟨Or.inr ⟨_, hu, rfl⟩, Or.inr ⟨_, hv, rfl⟩⟩
      · right; exact ⟨Or.inr ⟨_, hu, rfl⟩, Or.inr ⟨_, hv, rfl⟩⟩

end AugmentedGraph

section GraphGame

variable {V' : Type*}

/-- A sequence of vertices `P` is a path in `G'` iff its vertices are pairwise distinct and
consecutive vertices are adjacent (`main.tex:50`). -/
def IsGraphPath (G' : SimpleGraph V') (P : List V') : Prop :=
  P.Nodup ∧ P.IsChain G'.Adj

/-- Characterization of `IsGraphPath`. -/
theorem isGraphPath_iff {G' : SimpleGraph V'} {P : List V'} :
    IsGraphPath G' P ↔ P.Nodup ∧ P.IsChain G'.Adj := Iff.rfl

/-- A play of `𝒢(G', v₀)` is a path starting at `v₀` (`main.tex:62`). -/
def IsGamePlay (G' : SimpleGraph V') (v₀ : V') (P : List V') : Prop :=
  P.head? = some v₀ ∧ IsGraphPath G' P

/-- Characterization of `IsGamePlay`. -/
theorem isGamePlay_iff {G' : SimpleGraph V'} {v₀ : V'} {P : List V'} :
    IsGamePlay G' v₀ P ↔ P.head? = some v₀ ∧ P.Nodup ∧ P.IsChain G'.Adj := Iff.rfl

/-- A game play is nonempty. -/
theorem IsGamePlay.length_pos {G' : SimpleGraph V'} {v₀ : V'} {P : List V'}
    (hP : IsGamePlay G' v₀ P) : 0 < P.length := by
  rcases hP with ⟨hhead, _⟩
  cases P with
  | nil => simp at hhead
  | cons _ _ => simp

/-- A vertex `v` is a legal move from play `P` iff `v ∉ V(P)` and `v` is adjacent to the last
vertex of `P` (`main.tex:62`). -/
def IsLegalMove (G' : SimpleGraph V') (P : List V') (v : V') : Prop :=
  v ∉ P ∧ ∃ last, P.getLast? = some last ∧ G'.Adj last v

/-- Characterization of `IsLegalMove`. -/
theorem isLegalMove_iff {G' : SimpleGraph V'} {P : List V'} {v : V'} :
    IsLegalMove G' P v ↔ v ∉ P ∧ ∃ last, P.getLast? = some last ∧ G'.Adj last v := Iff.rfl

/-- Appending a legal move to a play produces a valid play. -/
theorem IsGamePlay.append_legal {G' : SimpleGraph V'} {v₀ : V'} {P : List V'} {v : V'}
    (hP : IsGamePlay G' v₀ P) (hv : IsLegalMove G' P v) :
    IsGamePlay G' v₀ (P ++ [v]) := by
  rcases hP with ⟨hhead, hnodup, hchain⟩
  rcases hv with ⟨hnotmem, last, hlast, hadj⟩
  refine ⟨?_, ?_, ?_⟩
  · cases P with
    | nil => simp at hhead
    | cons a l => simpa using hhead
  · rw [List.nodup_append]
    exact ⟨hnodup, List.nodup_singleton v, fun x hx y hy hxy ↦
      hnotmem (by simpa [List.mem_singleton.mp hy, hxy] using hx)⟩
  · exact hchain.append (List.isChain_singleton v) (fun x hx y hy ↦ by
      rw [hlast] at hx
      cases Option.some.inj hx
      cases Option.some.inj hy
      exact hadj)

/-- Plays reachable when Player 1 follows strategy `f` and Player 2 makes arbitrary legal moves. -/
inductive Player1Reachable (G' : SimpleGraph V') (v₀ : V') (f : List V' → Option V') :
    List V' → Prop
  | base : Player1Reachable G' v₀ f [v₀]
  | p1_step {P : List V'} {v : V'} :
      Player1Reachable G' v₀ f P → (P.length - 1) % 2 = 0 →
      f P = some v → IsLegalMove G' P v →
      Player1Reachable G' v₀ f (P ++ [v])
  | p2_step {P : List V'} {v : V'} :
      Player1Reachable G' v₀ f P → (P.length - 1) % 2 = 1 →
      IsLegalMove G' P v →
      Player1Reachable G' v₀ f (P ++ [v])

/-- Plays reachable when Player 2 follows strategy `f` and Player 1 makes arbitrary legal moves. -/
inductive Player2Reachable (G' : SimpleGraph V') (v₀ : V') (f : List V' → Option V') :
    List V' → Prop
  | base : Player2Reachable G' v₀ f [v₀]
  | p1_step {P : List V'} {v : V'} :
      Player2Reachable G' v₀ f P → (P.length - 1) % 2 = 0 →
      IsLegalMove G' P v →
      Player2Reachable G' v₀ f (P ++ [v])
  | p2_step {P : List V'} {v : V'} :
      Player2Reachable G' v₀ f P → (P.length - 1) % 2 = 1 →
      f P = some v → IsLegalMove G' P v →
      Player2Reachable G' v₀ f (P ++ [v])

/-- Every play reachable under a Player 1 strategy is a valid game play. -/
theorem Player1Reachable.isGamePlay {G' : SimpleGraph V'} {v₀ : V'}
    {f : List V' → Option V'} {P : List V'} (h : Player1Reachable G' v₀ f P) :
    IsGamePlay G' v₀ P := by
  induction h with
  | base => exact ⟨rfl, List.nodup_singleton v₀, List.isChain_singleton v₀⟩
  | p1_step _ _ _ hmov ih => exact ih.append_legal hmov
  | p2_step _ _ hmov ih => exact ih.append_legal hmov

/-- Every play reachable under a Player 2 strategy is a valid game play. -/
theorem Player2Reachable.isGamePlay {G' : SimpleGraph V'} {v₀ : V'}
    {f : List V' → Option V'} {P : List V'} (h : Player2Reachable G' v₀ f P) :
    IsGamePlay G' v₀ P := by
  induction h with
  | base => exact ⟨rfl, List.nodup_singleton v₀, List.isChain_singleton v₀⟩
  | p1_step _ _ hmov ih => exact ih.append_legal hmov
  | p2_step _ _ _ hmov ih => exact ih.append_legal hmov

/-- Strategy `f` is a winning strategy for Player 1 in `𝒢(G', v₀)` if at every reachable play on
Player 1's turn (`(P.length - 1) % 2 = 0`), `f` produces a legal move (on a finite graph, plays
have length at most `|V'|`, so every maximal play ends on Player 2's turn with no legal move). -/
def IsPlayer1WinningStrategy (G' : SimpleGraph V') (v₀ : V')
    (f : List V' → Option V') : Prop :=
  ∀ P, Player1Reachable G' v₀ f P → (P.length - 1) % 2 = 0 →
    ∃ v, f P = some v ∧ IsLegalMove G' P v

/-- Strategy `f` is a winning strategy for Player 2 in `𝒢(G', v₀)` if at every reachable play on
Player 2's turn (`(P.length - 1) % 2 = 1`), `f` produces a legal move. -/
def IsPlayer2WinningStrategy (G' : SimpleGraph V') (v₀ : V')
    (f : List V' → Option V') : Prop :=
  ∀ P, Player2Reachable G' v₀ f P → (P.length - 1) % 2 = 1 →
    ∃ v, f P = some v ∧ IsLegalMove G' P v

/-- Player 1 has a winning strategy in `𝒢(G', v₀)`. -/
def Player1HasWinningStrategy (G' : SimpleGraph V') (v₀ : V') : Prop :=
  ∃ f, IsPlayer1WinningStrategy G' v₀ f

/-- Player 2 has a winning strategy in `𝒢(G', v₀)`. -/
def Player2HasWinningStrategy (G' : SimpleGraph V') (v₀ : V') : Prop :=
  ∃ f, IsPlayer2WinningStrategy G' v₀ f

/-- Introduction lemma for `Player1HasWinningStrategy`. -/
theorem player1HasWinningStrategy_of {G' : SimpleGraph V'} {v₀ : V'}
    (f : List V' → Option V')
    (hf : ∀ P, Player1Reachable G' v₀ f P → (P.length - 1) % 2 = 0 →
      ∃ v, f P = some v ∧ IsLegalMove G' P v) :
    Player1HasWinningStrategy G' v₀ :=
  ⟨f, hf⟩

/-- Introduction lemma for `Player2HasWinningStrategy`. -/
theorem player2HasWinningStrategy_of {G' : SimpleGraph V'} {v₀ : V'}
    (f : List V' → Option V')
    (hf : ∀ P, Player2Reachable G' v₀ f P → (P.length - 1) % 2 = 1 →
      ∃ v, f P = some v ∧ IsLegalMove G' P v) :
    Player2HasWinningStrategy G' v₀ :=
  ⟨f, hf⟩

/-- On a finite graph, Player 1 and Player 2 cannot both have winning strategies in `𝒢(G', v₀)`. -/
theorem not_both_winning_strategies [Finite V'] {G' : SimpleGraph V'} {v₀ : V'} :
    ¬ (Player1HasWinningStrategy G' v₀ ∧ Player2HasWinningStrategy G' v₀) := by
  have _ : Fintype V' := Fintype.ofFinite V'
  rintro ⟨⟨f₁, hf₁⟩, ⟨f₂, hf₂⟩⟩
  have hbuild : ∀ m : ℕ, ∃ P : List V',
      P.length = m + 1 ∧ Player1Reachable G' v₀ f₁ P ∧ Player2Reachable G' v₀ f₂ P := by
    intro m
    induction m with
    | zero => exact ⟨[v₀], rfl, .base, .base⟩
    | succ m ih =>
      rcases ih with ⟨P, hlen, hr₁, hr₂⟩
      by_cases hpar : m % 2 = 0
      · have hpar' : (P.length - 1) % 2 = 0 := by omega
        obtain ⟨v, hfv, hmov⟩ := hf₁ P hr₁ hpar'
        refine ⟨P ++ [v], by simp [hlen], .p1_step hr₁ hpar' hfv hmov,
          .p1_step hr₂ hpar' hmov⟩
      · have hpar' : (P.length - 1) % 2 = 1 := by omega
        obtain ⟨v, hfv, hmov⟩ := hf₂ P hr₂ hpar'
        refine ⟨P ++ [v], by simp [hlen], .p2_step hr₁ hpar' hmov,
          .p2_step hr₂ hpar' hfv hmov⟩
  obtain ⟨P, hlen, hr₁, _⟩ := hbuild (Fintype.card V')
  have hnodup : P.Nodup := hr₁.isGamePlay.2.1
  have hle : P.length ≤ Fintype.card V' := hnodup.length_le_card
  omega

end GraphGame

section Assignment

variable {V' : Type*}

/-- An assignment `(R, σ)` for `(G', v₀)` satisfying conditions `(C₁)`–`(C₃)` (`main.tex:64-69`). -/
@[ext]
structure GraphAssignment (G' : SimpleGraph V') (v₀ : V') where
  /-- Reachable vertex set `R ⊆ V'`. -/
  R : Set V'
  /-- Strategy map `σ : V' → Option V'` (`none` denotes `⊥`). -/
  σ : V' → Option V'
  /-- `v₀ ∈ R`. -/
  v₀_mem : v₀ ∈ R
  /-- `(C₁)`: for `v ∈ R`, if `σ v = some u` then `u ∈ N_{G'}(v) ∩ R` and `σ u = none`. -/
  c1 : ∀ v ∈ R, ∀ u, σ v = some u → G'.Adj v u ∧ u ∈ R ∧ σ u = none
  /-- `(C₂)`: for `v ∈ R`, if `σ v = none` then every `u ∈ N_{G'}(v)` has `u ∈ R` and
  `σ u ≠ none`. -/
  c2 : ∀ v ∈ R, σ v = none → ∀ u, G'.Adj v u → u ∈ R ∧ σ u ≠ none
  /-- `(C₃)` (uniqueness of preimages): for `v ∈ R`, `|σ⁻¹(v)| ≤ 1`. -/
  c3_card : ∀ v ∈ R, ({w : V' | σ w = some v}).Subsingleton
  /-- `(C₃)` (initial vertex): `σ⁻¹(v₀) = ∅`. -/
  c3_v₀ : ∀ w : V', σ w ≠ some v₀

/-- In an assignment, `|σ⁻¹(v)| ≤ 1` in `Set.ncard` form for every `v ∈ R`. -/
theorem GraphAssignment.preimage_ncard_le_one {G' : SimpleGraph V'} {v₀ : V'}
    (A : GraphAssignment G' v₀) {v : V'} (hv : v ∈ A.R) :
    ({w : V' | A.σ w = some v}).ncard ≤ 1 := by
  have _ : Finite {w : V' | A.σ w = some v} := (A.c3_card v hv).finite.to_subtype
  exact Set.ncard_le_one_iff_subsingleton.mpr (A.c3_card v hv)

end Assignment

end Papers.arxiv_2211_00711
