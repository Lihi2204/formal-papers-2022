module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raed Jaberi, "Minimum strongly biconnected
   spanning directed subgraph problem", arXiv:2207.04321, https://arxiv.org/abs/2207.04321.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_04321.Defs

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Figure 1 Example: Separating Optimal MSCSS and Min-SBSS Solutions

This module formalizes Figure 1 (`\label{figure:exampleoptimalsol}`, `main.tex:69-201`) of
Raed Jaberi, *Minimum strongly biconnected spanning directed subgraph problem* (`arXiv:2207.04321`).

Vertices `0, …, 12 : Fin 13` correspond to paper labels `1, …, 13` (shifted by `-1`, so `4 : Fin 13`
is paper vertex `5`).

## Main definitions

- `fig1Graph`: the 13-vertex, 16-arc strongly biconnected digraph of Figure 1(a).
- `fig1OptSCSS`: the 14-arc optimal MSCSS subgraph of Figure 1(b).
- `fig1OptSBSS`: the 15-arc optimal Min-SBSS subgraph of Figure 1(c).

## Main results

- `fig1Graph_isStronglyBiconnected`, `fig1OptSCSS_isOptimal`,
  `fig1OptSCSS_not_isStronglyBiconnected`, `fig1OptSBSS_isOptimal`,
  `fig1OptSBSS_hasStrongArticulationPoint`.
- `exists_optSCSS_not_isStronglyBiconnected`: optimal solutions for the minimum strongly connected
  spanning subgraph problem are not necessarily strongly biconnected (`main.tex:69`).
-/

public section

namespace Papers.arxiv_2207_04321

/-- The 14 arcs of Figure 1(b) (0-indexed from paper labels `1..13`). -/
private def fig1OptSCSSArcs : List (Fin 13 × Fin 13) :=
  [(4, 12), (12, 6), (6, 5), (5, 7), (7, 3), (3, 11), (11, 10), (10, 4),
   (4, 0), (0, 9), (9, 8), (8, 1), (1, 2), (2, 4)]

/-- The 15 arcs of Figure 1(c) (adding `12 → 2`, i.e., `(11, 1)`). -/
private def fig1OptSBSSArcs : List (Fin 13 × Fin 13) :=
  (11, 1) :: fig1OptSCSSArcs

/-- The 16 arcs of Figure 1(a) (adding `7 → 8`, i.e., `(6, 7)`). -/
private def fig1GraphArcs : List (Fin 13 × Fin 13) :=
  (6, 7) :: fig1OptSBSSArcs

/-- Figure 1(b): the 14-arc optimal strongly connected spanning subgraph on `Fin 13`. -/
def fig1OptSCSS : Digraph (Fin 13) where
  Adj u v := (u, v) ∈ fig1OptSCSSArcs

/-- Figure 1(c): the 15-arc optimal strongly biconnected spanning subgraph on `Fin 13`. -/
def fig1OptSBSS : Digraph (Fin 13) where
  Adj u v := (u, v) ∈ fig1OptSBSSArcs

/-- Figure 1(a): the 16-arc strongly biconnected directed graph on `Fin 13`. -/
def fig1Graph : Digraph (Fin 13) where
  Adj u v := (u, v) ∈ fig1GraphArcs

private instance instDecidableRelFig1OptSCSS : DecidableRel fig1OptSCSS.Adj :=
  fun u v => inferInstanceAs (Decidable ((u, v) ∈ fig1OptSCSSArcs))

private instance instDecidableRelFig1OptSBSS : DecidableRel fig1OptSBSS.Adj :=
  fun u v => inferInstanceAs (Decidable ((u, v) ∈ fig1OptSBSSArcs))

private instance instDecidableRelFig1Graph : DecidableRel fig1Graph.Adj :=
  fun u v => inferInstanceAs (Decidable ((u, v) ∈ fig1GraphArcs))

/-- Figure 1(b) is a spanning subgraph of Figure 1(c). -/
theorem fig1OptSCSS_le_fig1OptSBSS : fig1OptSCSS ≤ fig1OptSBSS :=
  fun _ _ h => List.mem_cons_of_mem _ h

/-- Figure 1(c) is a spanning subgraph of Figure 1(a). -/
theorem fig1OptSBSS_le_fig1Graph : fig1OptSBSS ≤ fig1Graph :=
  fun _ _ h => List.mem_cons_of_mem _ h

/-- Figure 1(b) is a spanning subgraph of Figure 1(a). -/
theorem fig1OptSCSS_le_fig1Graph : fig1OptSCSS ≤ fig1Graph :=
  fig1OptSCSS_le_fig1OptSBSS.trans fig1OptSBSS_le_fig1Graph

/-- Figure 1(a) is loopless. -/
theorem fig1Graph_isLoopless : IsLoopless fig1Graph := by
  rw [isLoopless_iff]
  intro v
  fin_cases v <;> decide

/-- Figure 1(b) has `14` arcs. -/
theorem fig1OptSCSS_arcCount : arcCount fig1OptSCSS = 14 := by
  rw [arcCount_eq_card_filter]
  decide

/-- Figure 1(c) has `15` arcs. -/
theorem fig1OptSBSS_arcCount : arcCount fig1OptSBSS = 15 := by
  rw [arcCount_eq_card_filter]
  decide

/-- Figure 1(a) has `16` arcs. -/
theorem fig1Graph_arcCount : arcCount fig1Graph = 16 := by
  rw [arcCount_eq_card_filter]
  decide

/-- Helper: reachability along a list of edges. -/
private theorem reflTransGen_of_path {G : Digraph (Fin 13)} :
    ∀ {a b : Fin 13} (l : List (Fin 13)),
      l.head? = some a → l.getLast? = some b → l.IsChain G.Adj →
      Relation.ReflTransGen G.Adj a b
  | _, _, [], hh, _, _ => by simp at hh
  | a, b, [x], hh, hl, _ => by
    simp only [List.head?_cons, Option.some.injEq] at hh
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    subst hh; subst hl
    exact Relation.ReflTransGen.refl
  | a, b, x :: y :: rest, hh, hl, hch => by
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    have hxy : G.Adj x y := by
      cases hch with
      | cons_cons h _ => exact h
    have hch' : (y :: rest).IsChain G.Adj := by
      cases hch with
      | cons_cons _ h' => exact h'
    have hl' : (y :: rest).getLast? = some b := by
      simpa using hl
    exact Relation.ReflTransGen.head hxy (reflTransGen_of_path (y :: rest) rfl hl' hch')

/-- Figure 1(b) is strongly connected (every vertex reaches `4` and is reached from `4`). -/
theorem fig1OptSCSS_isStronglyConnected : IsStronglyConnected fig1OptSCSS := by
  have hto : ∀ v : Fin 13, Relation.ReflTransGen fig1OptSCSS.Adj v 4 := by
    intro v
    have h4 : ∀ w : Fin 13, fig1OptSCSS.Adj w 4 → Relation.ReflTransGen fig1OptSCSS.Adj w 4 :=
      fun _ h => Relation.ReflTransGen.single h
    fin_cases v
    · exact reflTransGen_of_path [0, 9, 8, 1, 2, 4] rfl rfl (by decide)
    · exact reflTransGen_of_path [1, 2, 4] rfl rfl (by decide)
    · exact h4 2 (by decide)
    · exact reflTransGen_of_path [3, 11, 10, 4] rfl rfl (by decide)
    · exact Relation.ReflTransGen.refl
    · exact reflTransGen_of_path [5, 7, 3, 11, 10, 4] rfl rfl (by decide)
    · exact reflTransGen_of_path [6, 5, 7, 3, 11, 10, 4] rfl rfl (by decide)
    · exact reflTransGen_of_path [7, 3, 11, 10, 4] rfl rfl (by decide)
    · exact reflTransGen_of_path [8, 1, 2, 4] rfl rfl (by decide)
    · exact reflTransGen_of_path [9, 8, 1, 2, 4] rfl rfl (by decide)
    · exact h4 10 (by decide)
    · exact reflTransGen_of_path [11, 10, 4] rfl rfl (by decide)
    · exact reflTransGen_of_path [12, 6, 5, 7, 3, 11, 10, 4] rfl rfl (by decide)
  have hfrom : ∀ v : Fin 13, Relation.ReflTransGen fig1OptSCSS.Adj 4 v := by
    intro v
    fin_cases v
    · exact reflTransGen_of_path [4, 0] rfl rfl (by decide)
    · exact reflTransGen_of_path [4, 0, 9, 8, 1] rfl rfl (by decide)
    · exact reflTransGen_of_path [4, 0, 9, 8, 1, 2] rfl rfl (by decide)
    · exact reflTransGen_of_path [4, 12, 6, 5, 7, 3] rfl rfl (by decide)
    · exact Relation.ReflTransGen.refl
    · exact reflTransGen_of_path [4, 12, 6, 5] rfl rfl (by decide)
    · exact reflTransGen_of_path [4, 12, 6] rfl rfl (by decide)
    · exact reflTransGen_of_path [4, 12, 6, 5, 7] rfl rfl (by decide)
    · exact reflTransGen_of_path [4, 0, 9, 8] rfl rfl (by decide)
    · exact reflTransGen_of_path [4, 0, 9] rfl rfl (by decide)
    · exact reflTransGen_of_path [4, 12, 6, 5, 7, 3, 11, 10] rfl rfl (by decide)
    · exact reflTransGen_of_path [4, 12, 6, 5, 7, 3, 11] rfl rfl (by decide)
    · exact reflTransGen_of_path [4, 12] rfl rfl (by decide)
  rw [isStronglyConnected_iff]
  intro u v
  exact (hto u).trans (hfrom v)

/-- Every strongly connected spanning subgraph of Figure 1(a) contains Figure 1(b). -/
theorem fig1OptSCSS_le_of_isStronglyConnected {H : Digraph (Fin 13)}
    (hle : H ≤ fig1Graph) (hH : IsStronglyConnected H) : fig1OptSCSS ≤ H := by
  have hout : ∀ u : Fin 13, ∃ w : Fin 13, H.Adj u w := by
    intro u
    obtain ⟨v, hvu⟩ := exists_ne u
    cases hH.reachable u v using Relation.ReflTransGen.head_induction_on with
    | refl => exact (hvu rfl).elim
    | @head _ w huw _ _ => exact ⟨w, huw⟩
  have hin : ∀ w : Fin 13, ∃ u : Fin 13, H.Adj u w := by
    intro w
    obtain ⟨v, hvw⟩ := exists_ne w
    cases hH.reachable v w with
    | refl => exact (hvw rfl).elim
    | @tail u _ _ huw => exact ⟨u, huw⟩
  have forced_out : ∀ u w : Fin 13, (∀ z : Fin 13, fig1Graph.Adj u z → z = w) → H.Adj u w := by
    intro u w huniq
    obtain ⟨z, huz⟩ := hout u
    rwa [← huniq z (hle huz)]
  have forced_in : ∀ u w : Fin 13, (∀ z : Fin 13, fig1Graph.Adj z w → z = u) → H.Adj u w := by
    intro u w huniq
    obtain ⟨z, hzw⟩ := hin w
    rwa [← huniq z (hle hzw)]
  intro u v huv
  fin_cases u <;> fin_cases v <;> simp only [fig1OptSCSS, fig1OptSCSSArcs] at huv
  all_goals first
    | (exfalso; revert huv; decide)
    | (exact forced_out _ _ (by decide))
    | (exact forced_in _ _ (by decide))

/-- Figure 1(b) is an optimal solution for MSCSS on Figure 1(a): `optSCSS fig1Graph = 14`. -/
theorem fig1Graph_optSCSS : optSCSS fig1Graph = 14 := by
  apply le_antisymm
  · rw [← fig1OptSCSS_arcCount]
    exact optSCSS_le fig1OptSCSS_le_fig1Graph fig1OptSCSS_isStronglyConnected
  · obtain ⟨H, hle, hH, hcount⟩ :=
      exists_optSCSS (fig1OptSCSS_isStronglyConnected.mono fig1OptSCSS_le_fig1Graph)
    rw [← hcount, ← fig1OptSCSS_arcCount]
    exact arcCount_mono (fig1OptSCSS_le_of_isStronglyConnected hle hH)

/-- Side partition separating `{0, 1, 2, 8, 9}` from `{3, 5, 6, 7, 10, 11, 12}` in Figure 1(b). -/
private def fig1LeftSide (v : Fin 13) : Bool :=
  v ∈ ([0, 1, 2, 8, 9] : List (Fin 13))

/-- Paper vertex `5` (`4 : Fin 13`) is an articulation point of `underlyingGraph fig1OptSCSS`. -/
theorem fig1OptSCSS_isCutVertex_four : (underlyingGraph fig1OptSCSS).IsCutVertex 4 := by
  rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support]
  refine ⟨0, 12, by decide, by decide,
    (fig1OptSCSS_isStronglyConnected.connected_underlyingGraph 0 12), ?_⟩
  intro p
  by_contra hnot
  have hstep : ∀ {a b : Fin 13}, (underlyingGraph fig1OptSCSS).Adj a b →
      a ≠ 4 → b ≠ 4 → fig1LeftSide a = fig1LeftSide b := by
    intro a b hab ha hb
    rw [underlyingGraph_adj] at hab
    fin_cases a <;> fin_cases b <;> revert hab ha hb <;> decide
  have hwalk : ∀ {a b : Fin 13} (q : (underlyingGraph fig1OptSCSS).Walk a b),
      (4 : Fin 13) ∉ q.support → fig1LeftSide a = fig1LeftSide b := by
    intro a b q
    induction q with
    | nil => intro _; rfl
    | @cons a c b hac q ih =>
      intro hq
      have ha4 : a ≠ 4 := fun h => hq (by simp [h])
      have hc4 : c ≠ 4 := fun h => hq (List.mem_cons_of_mem _ (h ▸ q.start_mem_support))
      exact (hstep hac ha4 hc4).trans (ih fun h => hq (List.mem_cons_of_mem _ h))
  have hEq := hwalk p hnot
  revert hEq
  decide

/-- Figure 1(b) is not strongly biconnected. -/
theorem fig1OptSCSS_not_isStronglyBiconnected : ¬IsStronglyBiconnected fig1OptSCSS :=
  fun h => h.isBiconnected_underlyingGraph.not_isCutVertex 4 fig1OptSCSS_isCutVertex_four

/-- Boolean check for adjacency in `underlyingGraph fig1OptSBSS`. -/
private def fig1SBSSUndirAdjBool (u v : Fin 13) : Bool :=
  decide (u ≠ v ∧ ((u, v) ∈ fig1OptSBSSArcs ∨ (v, u) ∈ fig1OptSBSSArcs))

private theorem fig1SBSSUndirAdj_of_bool {u v : Fin 13}
    (h : fig1SBSSUndirAdjBool u v = true) : (underlyingGraph fig1OptSBSS).Adj u v := by
  rw [underlyingGraph_adj]
  exact of_decide_eq_true h

/-- One step of undirected reachability from a base vertex `r` avoiding `c` in Figure 1(c). -/
private def fig1ReachStep (c : Fin 13) (vis : Fin 13 → Bool) (x : Fin 13) : Bool :=
  vis x || (x != c && (List.finRange 13).any fun y => vis y && fig1SBSSUndirAdjBool y x)

/-- Iterated reachability in `underlyingGraph fig1OptSBSS \ {c}` from `r`. -/
private def fig1Reach (c r : Fin 13) : ℕ → Fin 13 → Bool
  | 0 => fun x => decide (x = r)
  | k + 1 => fig1ReachStep c (fig1Reach c r k)

private theorem fig1Reach_sound {c r : Fin 13} (hrc : r ≠ c) :
    ∀ k x, fig1Reach c r k x = true →
      ∃ p : (underlyingGraph fig1OptSBSS).Walk r x, c ∉ p.support
  | 0, x, hx => by
    have hEq : x = r := of_decide_eq_true hx
    subst hEq
    exact ⟨.nil, by simp [hrc.symm]⟩
  | k + 1, x, hx => by
    unfold fig1Reach fig1ReachStep at hx
    simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, List.any_eq_true] at hx
    rcases hx with hprev | ⟨hxc, y, -, hyvis, hadj⟩
    · exact fig1Reach_sound hrc k x hprev
    · obtain ⟨p, hp⟩ := fig1Reach_sound hrc k y hyvis
      refine ⟨p.concat (fig1SBSSUndirAdj_of_bool hadj), ?_⟩
      rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton]
      push Not
      exact ⟨hp, hxc.symm⟩

/-- Figure 1(c) is strongly biconnected. -/
theorem fig1OptSBSS_isStronglyBiconnected : IsStronglyBiconnected fig1OptSBSS := by
  have hsc : IsStronglyConnected fig1OptSBSS :=
    fig1OptSCSS_isStronglyConnected.mono fig1OptSCSS_le_fig1OptSBSS
  rw [isStronglyBiconnected_iff, isBiconnected_iff]
  refine ⟨hsc, hsc.connected_underlyingGraph, fun c hc => ?_⟩
  rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support] at hc
  obtain ⟨u, w, huc, hwc, -, hall⟩ := hc
  let r : Fin 13 := if c = 0 then 1 else 0
  have hrc : r ≠ c := by fin_cases c <;> decide
  have hallReach : ∀ x : Fin 13, x ≠ c → fig1Reach c r 13 x = true := by
    intro x hxc
    fin_cases c <;> fin_cases x <;> first | exact (hxc rfl).elim | decide
  obtain ⟨pu, hpu⟩ := fig1Reach_sound hrc 13 u (hallReach u huc)
  obtain ⟨pw, hpw⟩ := fig1Reach_sound hrc 13 w (hallReach w hwc)
  have hmem := hall (pu.reverse.append pw)
  rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
    List.mem_reverse] at hmem
  rcases hmem with h1 | h2
  · exact hpu h1
  · exact hpw h2

/-- Figure 1(a) is strongly biconnected. -/
theorem fig1Graph_isStronglyBiconnected : IsStronglyBiconnected fig1Graph :=
  fig1OptSBSS_isStronglyBiconnected.mono fig1OptSBSS_le_fig1Graph

/-- Every strongly biconnected spanning subgraph of Figure 1(a) contains Figure 1(c). -/
theorem fig1OptSBSS_le_of_isStronglyBiconnected {H : Digraph (Fin 13)}
    (hle : H ≤ fig1Graph) (hH : IsStronglyBiconnected H) : fig1OptSBSS ≤ H := by
  have h14 : fig1OptSCSS ≤ H :=
    fig1OptSCSS_le_of_isStronglyConnected hle hH.isStronglyConnected
  have hcross : H.Adj 11 1 := by
    by_contra hno
    -- Without `(11, 1)`, vertex `4` separates `0` from `12` in `underlyingGraph H`.
    have hstep : ∀ {a b : Fin 13}, (underlyingGraph H).Adj a b →
        a ≠ 4 → b ≠ 4 → fig1LeftSide a = fig1LeftSide b := by
      intro a b hab ha hb
      have hab' : (underlyingGraph fig1Graph).Adj a b := underlyingGraph_mono hle hab
      rw [underlyingGraph_adj] at hab hab'
      by_cases h11 : (a = 11 ∧ b = 1) ∨ (a = 1 ∧ b = 11)
      · rcases h11 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases hab.2 with h1 | h2
          · exact (hno h1).elim
          · exact ((show ¬fig1Graph.Adj 1 11 by decide) (hle h2)).elim
        · rcases hab.2 with h1 | h2
          · exact ((show ¬fig1Graph.Adj 1 11 by decide) (hle h1)).elim
          · exact (hno h2).elim
      · fin_cases a <;> fin_cases b <;> revert hab' ha hb h11 <;> decide
    have hwalk : ∀ {a b : Fin 13} (q : (underlyingGraph H).Walk a b),
        (4 : Fin 13) ∉ q.support → fig1LeftSide a = fig1LeftSide b := by
      intro a b q
      induction q with
      | nil => intro _; rfl
      | @cons a c b hac q ih =>
        intro hq
        have ha4 : a ≠ 4 := fun h => hq (by simp [h])
        have hc4 : c ≠ 4 := fun h => hq (List.mem_cons_of_mem _ (h ▸ q.start_mem_support))
        exact (hstep hac ha4 hc4).trans (ih fun h => hq (List.mem_cons_of_mem _ h))
    obtain ⟨p, hp⟩ :=
      (hH.isBiconnected_underlyingGraph.connected 0
        12).exists_walk_notMem_support_of_not_isCutVertex
        (hH.isBiconnected_underlyingGraph.not_isCutVertex 4) (by decide) (by decide)
    have hEq := hwalk p hp
    revert hEq
    decide
  intro u v huv
  rcases List.mem_cons.mp huv with hEq | hmem
  · cases hEq
    exact hcross
  · exact h14 hmem

/-- Figure 1(c) is an optimal solution for Min-SBSS on Figure 1(a): `optSBSS fig1Graph = 15`. -/
theorem fig1Graph_optSBSS : optSBSS fig1Graph = 15 := by
  apply le_antisymm
  · rw [← fig1OptSBSS_arcCount]
    exact optSBSS_le fig1OptSBSS_le_fig1Graph fig1OptSBSS_isStronglyBiconnected
  · obtain ⟨H, hle, hH, hcount⟩ := exists_optSBSS fig1Graph_isStronglyBiconnected
    rw [← hcount, ← fig1OptSBSS_arcCount]
    exact arcCount_mono (fig1OptSBSS_le_of_isStronglyBiconnected hle hH)

/-- Paper vertex `5` (`4 : Fin 13`) is a *strong articulation point* of Figure 1(c): removing it
destroys strong connectivity, even though the underlying undirected graph has no articulation
points (`main.tex:199`). -/
theorem fig1OptSBSS_hasStrongArticulationPoint :
    ¬IsStronglyConnected (fig1OptSBSS.induce ({(4 : Fin 13)}ᶜ : Set (Fin 13))) := by
  intro hsc
  have hreach := hsc.reachable ⟨1, by decide⟩ ⟨0, by decide⟩
  cases hreach with
  | @tail b _ _ hb0 =>
    rw [Digraph.induce_adj] at hb0
    have hne : b.1 ≠ 4 := Set.mem_compl_singleton_iff.mp b.2
    have h4 : b.1 = 4 := by
      have hadj : fig1OptSBSS.Adj b.1 0 := hb0
      generalize b.1 = bv at hadj
      fin_cases bv <;> first | rfl | (exfalso; revert hadj; decide)
    exact hne h4

/-- **Observation (Introduction, `main.tex:69`)**: Optimal solutions for the minimum strongly
connected spanning subgraph problem are not necessarily strongly biconnected, and `optSCSS G`
can be strictly smaller than `optSBSS G`. -/
theorem exists_optSCSS_not_isStronglyBiconnected :
    ∃ (G H : Digraph (Fin 13)),
      IsStronglyBiconnected G ∧ H ≤ G ∧ IsStronglyConnected H ∧
      arcCount H = optSCSS G ∧ ¬IsStronglyBiconnected H ∧ optSCSS G < optSBSS G :=
  ⟨fig1Graph, fig1OptSCSS, fig1Graph_isStronglyBiconnected, fig1OptSCSS_le_fig1Graph,
    fig1OptSCSS_isStronglyConnected,
    by rw [fig1OptSCSS_arcCount, fig1Graph_optSCSS],
    fig1OptSCSS_not_isStronglyBiconnected,
    by rw [fig1Graph_optSCSS, fig1Graph_optSBSS]; omega⟩

end Papers.arxiv_2207_04321
