module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitri Bertsekas, "New Auction Algorithms
   for Path Planning, Network Transport, and Reinforcement Learning", arXiv:2207.09588 (v1),
   https://arxiv.org/abs/2207.09588. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_09588.Defs
public import Papers.arxiv_2207_09588.Invariants
public import Papers.arxiv_2207_09588.Termination
public import Papers.arxiv_2207_09588.NetworkTransport
public import Papers.arxiv_2207_09588.BipartiteMatching
public import PaperLib.Combinatorics.Network.BipartiteCoupling
public import PaperLib.Combinatorics.Optimization.BipartiteAssignment
public import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
# Example 5.1 (Figure 5.1): Unweighted Matching via Sequential APC

Formalization of the worked `3 × 3` bipartite matching instance of Example 5.1 / Figure 5.1
(`Auction_Path_Planning.tex` L728-744, `matching.eps`): equivalence with `bipartiteFlowDigraph`,
illustrative Phases 1 and 2 APC trajectories `(s, 1, 2', t)` and `(s, 2, 3', t)`, exact 13-arc
reduced graph after Phase 2, exhaustive classification of the 3 reduced `s`-to-`t` simple paths,
and Phase-3 APC termination/augmentation to the 3 corresponding perfect matchings (with canonical
bridges to `SimpleGraph.Subgraph.IsPerfectMatching` and `TauCeti.IsEdgeSupportedCoupling`).

## Main declarations
- `Papers.arxiv_2207_09588.ex51Rel`, `Papers.arxiv_2207_09588.ex51Graph`,
  `Papers.arxiv_2207_09588.ex51Equiv`, `Papers.arxiv_2207_09588.ex51Graph_adj_equiv`
- `Papers.arxiv_2207_09588.ex51Walk1`, `Papers.arxiv_2207_09588.ex51Walk2`,
  `Papers.arxiv_2207_09588.ex51Flow1`, `Papers.arxiv_2207_09588.ex51Flow2`
- `Papers.arxiv_2207_09588.ex51_reduced_adj_iff`,
  `Papers.arxiv_2207_09588.ex51AugPath1`, `Papers.arxiv_2207_09588.ex51AugPath2`,
  `Papers.arxiv_2207_09588.ex51AugPath3`, `Papers.arxiv_2207_09588.ex51_reduced_simple_paths`
- `Papers.arxiv_2207_09588.ex51_phase1_illustrative_apc`,
  `Papers.arxiv_2207_09588.ex51_phase2_illustrative_apc`,
  `Papers.arxiv_2207_09588.ex51_apc_augments_to_perfect_matching`,
  `Papers.arxiv_2207_09588.ex51_matchings_subgraph_and_coupling`,
  `Papers.arxiv_2207_09588.ex51_bipartiteFlow_apc_3_phases`

## Source correspondence
- `Auction_Path_Planning.tex` (`arXiv:2207.09588v1`):
  - Example 5.1 & Figure 5.1 (L728-744, `matching.eps`): `3 × 3` matching instance, initial
    paths `(s, 1, 2', t)` and `(s, 2, 3', t)`, 13-arc reduced graph (`7` forward + `6` reversed),
    exact 3 augmenting paths, and resulting 3 perfect matchings.

## Formalization Notes
None; Figure 5.1 caption (L741) omits a closing parenthesis in `(2,2',(3,3')` (typographical
only; mathematical content unaffected).
-/

public section

namespace Papers.arxiv_2207_09588

open TauCeti
open Finset

section Example51

/-- Bipartite preference relation for Example 5.1 / Figure 5.1 (`matching.eps`):
person `0` (`1`) likes `{0,1}` (`1',2'`); person `1` (`2`) likes `{0,1,2}` (`1',2',3'`);
person `2` (`3`) likes `{1,2}` (`2',3'`). -/
def ex51Rel (i j : Fin 3) : Prop :=
  (i = 0 ∧ (j = 0 ∨ j = 1)) ∨ (i = 1) ∨ (i = 2 ∧ (j = 1 ∨ j = 2))

lemma ex51Rel_def (i j : Fin 3) :
    ex51Rel i j = ((i = 0 ∧ (j = 0 ∨ j = 1)) ∨ (i = 1) ∨ (i = 2 ∧ (j = 1 ∨ j = 2))) := by
  unfold ex51Rel; rfl

@[simp] lemma ex51Rel_iff (i j : Fin 3) :
    ex51Rel i j ↔ (i = 0 ∧ (j = 0 ∨ j = 1)) ∨ (i = 1) ∨ (i = 2 ∧ (j = 1 ∨ j = 2)) :=
  Iff.rfl

/-- Decidability of the Example 5.1 bipartite preference relation `ex51Rel`. -/
scoped instance instDecidableEx51Rel (i j : Fin 3) : Decidable (ex51Rel i j) :=
  decidable_of_iff _ (ex51Rel_iff i j).symm

/-- Explicit 13-arc list of the top graph in Figure 5.1 (`0 = s`, `1..3 = 1..3`,
`4..6 = 1'..3'`, `7 = t`). -/
def ex51Arcs : List (Fin 8 × Fin 8) :=
  [(0, 1), (0, 2), (0, 3),
   (1, 4), (1, 5), (2, 4), (2, 5), (2, 6), (3, 5), (3, 6),
   (4, 7), (5, 7), (6, 7)]

/-- Eight-node network of Example 5.1 / Figure 5.1 (`0 = s`, `1..3 = persons`,
`4..6 = objects`, `7 = t`). -/
abbrev ex51Graph : Digraph (Fin 8) where
  Adj u v := (u, v) ∈ ex51Arcs

lemma ex51Graph_isLoopless : ex51Graph.IsLoopless := fun u hu ↦ by
  dsimp only [ex51Graph] at hu
  fin_cases u <;> simp [ex51Arcs] at hu

/-- Unit capacities `1` on every arc of `ex51Graph`. -/
def ex51Cap : Assignment ex51Graph.AdjHom ℝ := fun _ _ _ ↦ 1

@[simp] lemma ex51Cap_apply {u v : Fin 8} (e : ex51Graph.AdjHom u v) : ex51Cap e = 1 := by
  unfold ex51Cap; rfl

lemma ex51Cap_nonneg : (0 : Assignment ex51Graph.AdjHom ℝ) ≤ ex51Cap := fun _ _ _ ↦ by
  rw [ex51Cap_apply]; exact zero_le_one

/-- Vertex equivalence identifying `Bool ⊕ (Fin 3 ⊕ Fin 3)` with `Fin 8` in Figure 5.1. -/
def ex51Equiv : Bool ⊕ (Fin 3 ⊕ Fin 3) ≃ Fin 8 where
  toFun
    | .inl false => 0
    | .inl true => 7
    | .inr (.inl i) => ⟨i.1 + 1, by omega⟩
    | .inr (.inr j) => ⟨j.1 + 4, by omega⟩
  invFun v :=
    if h0 : v.1 = 0 then .inl false
    else if h7 : v.1 = 7 then .inl true
    else if h3 : v.1 ≤ 3 then .inr (.inl ⟨v.1 - 1, by omega⟩)
    else .inr (.inr ⟨v.1 - 4, by omega⟩)
  left_inv x := by
    rcases x with (b | (i | j))
    · cases b <;> rfl
    · fin_cases i <;> rfl
    · fin_cases j <;> rfl
  right_inv v := by
    fin_cases v <;> rfl

/-- Graph isomorphism between `bipartiteFlowDigraph ex51Rel` and `ex51Graph`. -/
theorem ex51Graph_adj_equiv (u v : Bool ⊕ (Fin 3 ⊕ Fin 3)) :
    (bipartiteFlowDigraph ex51Rel).Adj u v ↔
      ex51Graph.Adj (ex51Equiv u) (ex51Equiv v) := by
  rw [bipartiteFlowDigraph_adj_iff]
  rcases u with (bu | (iu | ju)) <;> rcases v with (bv | (iv | jv))
  · cases bu <;> cases bv <;> simp [ex51Equiv, ex51Arcs]
  · cases bu <;> fin_cases iv <;> simp [ex51Equiv, ex51Arcs]
  · cases bu <;> fin_cases jv <;> simp [ex51Equiv, ex51Arcs]
  · cases bv <;> fin_cases iu <;> simp [ex51Equiv, ex51Arcs]
  · fin_cases iu <;> fin_cases iv <;> simp [ex51Equiv, ex51Arcs]
  · fin_cases iu <;> fin_cases jv <;> simp [ex51Rel, ex51Equiv, ex51Arcs]
  · cases bv <;> fin_cases ju <;> simp [ex51Equiv, ex51Arcs]
  · fin_cases ju <;> fin_cases iv <;> simp [ex51Equiv, ex51Arcs]
  · fin_cases ju <;> fin_cases jv <;> simp [ex51Equiv, ex51Arcs]

/-- Phase-1 illustrative augmenting walk `(s, 1, 2', t)` (`[0, 1, 5, 7]`) in `ex51Graph`. -/
def ex51Walk1 : ArrowWalk ex51Graph.AdjHom 0 7 :=
  (((ArrowWalk.nil 0).cons (⟨by decide⟩ : ex51Graph.AdjHom 0 1)).cons
    (⟨by decide⟩ : ex51Graph.AdjHom 1 5)).cons (⟨by decide⟩ : ex51Graph.AdjHom 5 7)

/-- Phase-2 illustrative walk `(s, 2, 3', t)` (`[0, 2, 6, 7]`) in `ex51Graph`. -/
def ex51Walk2 : ArrowWalk ex51Graph.AdjHom 0 7 :=
  (((ArrowWalk.nil 0).cons (⟨by decide⟩ : ex51Graph.AdjHom 0 2)).cons
    (⟨by decide⟩ : ex51Graph.AdjHom 2 6)).cons (⟨by decide⟩ : ex51Graph.AdjHom 6 7)

private def ex51Fwd (u v : Fin 8) (h : ex51Graph.Adj u v) :
    ResidualHom ex51Graph.AdjHom u v := Sum.inl ⟨h⟩

private def ex51Bwd (u v : Fin 8) (h : ex51Graph.Adj v u) :
    ResidualHom ex51Graph.AdjHom u v := Sum.inr ⟨h⟩

/-- Lifted residual walk corresponding to `(s, 1, 2', t)`. -/
def ex51ResWalk1 : ArrowWalk (ResidualHom ex51Graph.AdjHom) 0 7 :=
  (((ArrowWalk.nil 0).cons (ex51Fwd 0 1 (by decide))).cons
    (ex51Fwd 1 5 (by decide))).cons (ex51Fwd 5 7 (by decide))

lemma ex51ResWalk1_isPath : ex51ResWalk1.IsPath := by
  rw [ArrowWalk.isPath_def]; simp [ex51ResWalk1]

/-- Flow of value `1` obtained after augmenting `Flow.zero` along `(s, 1, 2', t)` (L730). -/
noncomputable def ex51Flow1 : Flow ex51Cap 0 7 :=
  (Flow.zero ex51Cap_nonneg).augmentWalk ex51ResWalk1 ex51ResWalk1_isPath.nodup_arrows
    zero_le_one (fun a ha ↦ by
      simp only [ex51ResWalk1, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.mem_append,
        List.mem_singleton, List.not_mem_nil, false_or] at ha
      rcases ha with (rfl | rfl) | rfl <;>
        simp [ex51Fwd, residualCapacity_inl, Flow.zero_toFun])

private lemma notMem_resWalk1_inr {u v : Fin 8} (e : ex51Graph.AdjHom v u) :
    ⟨u, v, (Sum.inr e : ResidualHom ex51Graph.AdjHom u v)⟩ ∉ ex51ResWalk1.arrows := by
  intro h
  simp only [ex51ResWalk1, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.mem_append,
    List.mem_singleton, List.not_mem_nil, false_or] at h
  rcases h with (h | h) | h <;> cases h

private lemma ex51Flow1_eval {u v : Fin 8} (e : ex51Graph.AdjHom u v) :
    ex51Flow1.toFun e = if (u, v) ∈ [(0, 1), (1, 5), (5, 7)] then 1 else 0 := by
  have heq : ex51Flow1.toFun e =
      walkAssignment ex51ResWalk1 1 (Sum.inl e : ResidualHom ex51Graph.AdjHom u v) -
        walkAssignment ex51ResWalk1 1 (Sum.inr e : ResidualHom ex51Graph.AdjHom v u) := by
    simp [ex51Flow1, Flow.augmentWalk_toFun, residualUpdate_apply, Flow.zero_toFun]
  rw [heq, walkAssignment_eq_zero_of_notMem _ 1 (notMem_resWalk1_inr e), sub_zero]
  by_cases h01 : u = 0 ∧ v = 1
  · obtain ⟨rfl, rfl⟩ := h01
    obtain rfl : e = ⟨by decide⟩ := Subsingleton.elim _ _
    rw [walkAssignment_eq_of_mem ex51ResWalk1_isPath.nodup_arrows 1
      (by simp [ex51ResWalk1, ex51Fwd])]; simp
  · by_cases h15 : u = 1 ∧ v = 5
    · obtain ⟨rfl, rfl⟩ := h15
      obtain rfl : e = ⟨by decide⟩ := Subsingleton.elim _ _
      rw [walkAssignment_eq_of_mem ex51ResWalk1_isPath.nodup_arrows 1
        (by simp [ex51ResWalk1, ex51Fwd])]; simp
    · by_cases h57 : u = 5 ∧ v = 7
      · obtain ⟨rfl, rfl⟩ := h57
        obtain rfl : e = ⟨by decide⟩ := Subsingleton.elim _ _
        rw [walkAssignment_eq_of_mem ex51ResWalk1_isPath.nodup_arrows 1
          (by simp [ex51ResWalk1, ex51Fwd])]; simp
      · have hnot : (u, v) ∉ [(0, 1), (1, 5), (5, 7)] := by simp [h01, h15, h57]
        rw [ite_eq_right hnot, walkAssignment_eq_zero_of_notMem]
        intro hm
        simp only [ex51ResWalk1, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.mem_append,
          List.mem_singleton, List.not_mem_nil, false_or] at hm
        rcases hm with (hm | hm) | hm <;> cases hm <;>
          first | exact h01 ⟨rfl, rfl⟩ | exact h15 ⟨rfl, rfl⟩ | exact h57 ⟨rfl, rfl⟩

/-- Phase-2 illustrative residual walk `(s, 2, 3', t)` (`[0, 2, 6, 7]`). -/
def ex51ResWalk2 : ArrowWalk (ResidualHom ex51Graph.AdjHom) 0 7 :=
  (((ArrowWalk.nil 0).cons (ex51Fwd 0 2 (by decide))).cons
    (ex51Fwd 2 6 (by decide))).cons (ex51Fwd 6 7 (by decide))

lemma ex51ResWalk2_isPath : ex51ResWalk2.IsPath := by
  rw [ArrowWalk.isPath_def]; simp [ex51ResWalk2]

private lemma notMem_resWalk2_inr {u v : Fin 8} (e : ex51Graph.AdjHom v u) :
    ⟨u, v, (Sum.inr e : ResidualHom ex51Graph.AdjHom u v)⟩ ∉ ex51ResWalk2.arrows := by
  intro h
  simp only [ex51ResWalk2, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.mem_append,
    List.mem_singleton, List.not_mem_nil, false_or] at h
  rcases h with (h | h) | h <;> cases h

/-- Flow of value `2` matching `1 ↔ 2'` and `2 ↔ 3'` (L730, Fig. 5.1 bottom). -/
noncomputable def ex51Flow2 : Flow ex51Cap 0 7 :=
  ex51Flow1.augmentWalk ex51ResWalk2 ex51ResWalk2_isPath.nodup_arrows zero_le_one (fun a ha ↦ by
    simp only [ex51ResWalk2, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.mem_append,
      List.mem_singleton, List.not_mem_nil, false_or] at ha
    rcases ha with (rfl | rfl) | rfl <;>
      (simp only [ex51Fwd, residualCapacity_inl, ex51Cap_apply, ex51Flow1_eval]; norm_num))

private lemma ex51Flow2_eval {u v : Fin 8} (e : ex51Graph.AdjHom u v) :
    ex51Flow2.toFun e =
      if (u, v) ∈ [(0, 1), (1, 5), (5, 7), (0, 2), (2, 6), (6, 7)] then 1 else 0 := by
  have heq : ex51Flow2.toFun e =
      ex51Flow1.toFun e +
        walkAssignment ex51ResWalk2 1 (Sum.inl e : ResidualHom ex51Graph.AdjHom u v) -
        walkAssignment ex51ResWalk2 1 (Sum.inr e : ResidualHom ex51Graph.AdjHom v u) := by
    simp [ex51Flow2, Flow.augmentWalk_toFun, residualUpdate_apply]
  rw [heq, ex51Flow1_eval e, walkAssignment_eq_zero_of_notMem _ 1 (notMem_resWalk2_inr e),
    sub_zero]
  by_cases h02 : u = 0 ∧ v = 2
  · obtain ⟨rfl, rfl⟩ := h02
    obtain rfl : e = ⟨by decide⟩ := Subsingleton.elim _ _
    rw [walkAssignment_eq_of_mem ex51ResWalk2_isPath.nodup_arrows 1
      (by simp [ex51ResWalk2, ex51Fwd])]; simp
  · by_cases h26 : u = 2 ∧ v = 6
    · obtain ⟨rfl, rfl⟩ := h26
      obtain rfl : e = ⟨by decide⟩ := Subsingleton.elim _ _
      rw [walkAssignment_eq_of_mem ex51ResWalk2_isPath.nodup_arrows 1
        (by simp [ex51ResWalk2, ex51Fwd])]; simp
    · by_cases h67 : u = 6 ∧ v = 7
      · obtain ⟨rfl, rfl⟩ := h67
        obtain rfl : e = ⟨by decide⟩ := Subsingleton.elim _ _
        rw [walkAssignment_eq_of_mem ex51ResWalk2_isPath.nodup_arrows 1
          (by simp [ex51ResWalk2, ex51Fwd])]; simp
      · have hnot : walkAssignment ex51ResWalk2 (1 : ℝ)
            (Sum.inl e : ResidualHom ex51Graph.AdjHom u v) = 0 :=
          walkAssignment_eq_zero_of_notMem _ 1 fun hm ↦ by
            simp only [ex51ResWalk2, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.mem_append,
              List.mem_singleton, List.not_mem_nil, false_or] at hm
            rcases hm with (hm | hm) | hm <;> cases hm <;>
              first | exact h02 ⟨rfl, rfl⟩ | exact h26 ⟨rfl, rfl⟩ | exact h67 ⟨rfl, rfl⟩
        rw [hnot, add_zero]
        simp [h02, h26, h67]

/-- Exact 13-arc list of the bottom reduced graph in Figure 5.1 (`matching.eps`):
7 forward green arcs `(0,3),(3,5),(3,6),(2,4),(2,5),(1,4),(4,7)` and
6 reversed red arcs `(1,0),(5,1),(7,5),(2,0),(6,2),(7,6)`. -/
def ex51ReducedArcs : List (Fin 8 × Fin 8) :=
  [(0, 3), (3, 5), (3, 6), (2, 4), (2, 5), (1, 4), (4, 7),
   (1, 0), (5, 1), (7, 5), (2, 0), (6, 2), (7, 6)]

/-- **Figure 5.1 Bottom Reduced Graph Characterization (L739-743)**:
`reducedDigraph ex51Cap ex51Flow2` has an arc `(u, v)` if and only if `(u, v) ∈ ex51ReducedArcs`. -/
theorem ex51_reduced_adj_iff (u v : Fin 8) :
    (reducedDigraph ex51Cap ex51Flow2).Adj u v ↔ (u, v) ∈ ex51ReducedArcs := by
  rw [reducedDigraph_adj]
  constructor
  · rintro ⟨_, a, ha⟩
    rcases a with e | e
    · have hlt : ex51Flow2.toFun e < 1 := by
        simpa [residualCapacity_inl, sub_pos] using ha
      rw [ex51Flow2_eval e] at hlt
      have he := e.down
      dsimp only [ex51Graph] at he
      fin_cases u <;> fin_cases v <;> simp_all [ex51Arcs, ex51ReducedArcs]
    · have hpos : 0 < ex51Flow2.toFun e := by
        simpa [residualCapacity_inr] using ha
      rw [ex51Flow2_eval e] at hpos
      have he := e.down
      dsimp only [ex51Graph] at he
      fin_cases u <;> fin_cases v <;> simp_all [ex51Arcs, ex51ReducedArcs]
  · intro hmem
    have hne : u ≠ v := by fin_cases u <;> fin_cases v <;> simp_all [ex51ReducedArcs]
    refine ⟨hne, ?_⟩
    fin_cases u <;> fin_cases v <;> simp only [ex51ReducedArcs, List.mem_cons, Prod.mk.injEq,
      List.not_mem_nil, or_false] at hmem
    all_goals first
      | (exfalso; simp_all; done)
      | (refine ⟨Sum.inl (⟨by decide⟩ : ex51Graph.AdjHom _ _), ?_⟩;
         rw [residualCapacity_inl, ex51Cap_apply, ex51Flow2_eval]; simp)
      | (refine ⟨Sum.inr (⟨by decide⟩ : ex51Graph.AdjHom _ _), ?_⟩;
         rw [residualCapacity_inr, ex51Flow2_eval]; simp)

private lemma ex51_red1_adj_iff (u v : Fin 8) :
    (reducedDigraph ex51Cap ex51Flow1).Adj u v ↔
      (u, v) ∈ [(0, 2), (0, 3), (1, 4), (2, 4), (2, 5), (2, 6), (3, 5), (3, 6),
        (4, 7), (6, 7), (1, 0), (5, 1), (7, 5)] := by
  rw [reducedDigraph_adj]
  constructor
  · rintro ⟨_, a, ha⟩
    rcases a with e | e
    · have hlt : ex51Flow1.toFun e < 1 := by
        simpa [residualCapacity_inl, sub_pos] using ha
      rw [ex51Flow1_eval e] at hlt
      have he := e.down; dsimp only [ex51Graph] at he
      fin_cases u <;> fin_cases v <;> simp_all [ex51Arcs]
    · have hpos : 0 < ex51Flow1.toFun e := by
        simpa [residualCapacity_inr] using ha
      rw [ex51Flow1_eval e] at hpos
      have he := e.down; dsimp only [ex51Graph] at he
      fin_cases u <;> fin_cases v <;> simp_all [ex51Arcs]
  · intro hmem
    have hne : u ≠ v := by fin_cases u <;> fin_cases v <;> simp_all
    refine ⟨hne, ?_⟩
    fin_cases u <;> fin_cases v <;> simp only [List.mem_cons, Prod.mk.injEq,
      List.not_mem_nil, or_false] at hmem
    all_goals first
      | (exfalso; simp_all; done)
      | (refine ⟨Sum.inl (⟨by decide⟩ : ex51Graph.AdjHom _ _), ?_⟩;
         rw [residualCapacity_inl, ex51Cap_apply, ex51Flow1_eval]; simp)
      | (refine ⟨Sum.inr (⟨by decide⟩ : ex51Graph.AdjHom _ _), ?_⟩;
         rw [residualCapacity_inr, ex51Flow1_eval]; simp)

private lemma ex51_red_0 (v : Fin 8) :
    (reducedDigraph ex51Cap ex51Flow2).Adj 0 v ↔ v = 3 := by
  rw [ex51_reduced_adj_iff]; fin_cases v <;> decide
private lemma ex51_red_3 (v : Fin 8) :
    (reducedDigraph ex51Cap ex51Flow2).Adj 3 v ↔ v = 5 ∨ v = 6 := by
  rw [ex51_reduced_adj_iff]; fin_cases v <;> decide
private lemma ex51_red_5 (v : Fin 8) :
    (reducedDigraph ex51Cap ex51Flow2).Adj 5 v ↔ v = 1 := by
  rw [ex51_reduced_adj_iff]; fin_cases v <;> decide
private lemma ex51_red_6 (v : Fin 8) :
    (reducedDigraph ex51Cap ex51Flow2).Adj 6 v ↔ v = 2 := by
  rw [ex51_reduced_adj_iff]; fin_cases v <;> decide
private lemma ex51_red_2 (v : Fin 8) :
    (reducedDigraph ex51Cap ex51Flow2).Adj 2 v ↔ v = 0 ∨ v = 4 ∨ v = 5 := by
  rw [ex51_reduced_adj_iff]; fin_cases v <;> decide
private lemma ex51_red_1 (v : Fin 8) :
    (reducedDigraph ex51Cap ex51Flow2).Adj 1 v ↔ v = 0 ∨ v = 4 := by
  rw [ex51_reduced_adj_iff]; fin_cases v <;> decide
private lemma ex51_red_4 (v : Fin 8) :
    (reducedDigraph ex51Cap ex51Flow2).Adj 4 v ↔ v = 7 := by
  rw [ex51_reduced_adj_iff]; fin_cases v <;> decide

/-- First Figure 5.1 augmenting path `(s, 3, 3', 2, 1', t)` (`[0, 3, 6, 2, 4, 7]`). -/
def ex51AugPath1 : ArrowWalk (reducedDigraph ex51Cap ex51Flow2).AdjHom 0 7 :=
  (((((ArrowWalk.nil 0).cons ⟨(ex51_reduced_adj_iff 0 3).mpr (by decide)⟩).cons
    ⟨(ex51_reduced_adj_iff 3 6).mpr (by decide)⟩).cons
    ⟨(ex51_reduced_adj_iff 6 2).mpr (by decide)⟩).cons
    ⟨(ex51_reduced_adj_iff 2 4).mpr (by decide)⟩).cons
    ⟨(ex51_reduced_adj_iff 4 7).mpr (by decide)⟩

/-- Second Figure 5.1 augmenting path `(s, 3, 3', 2, 2', 1, 1', t)` (`[0, 3, 6, 2, 5, 1, 4, 7]`). -/
def ex51AugPath2 : ArrowWalk (reducedDigraph ex51Cap ex51Flow2).AdjHom 0 7 :=
  (((((((ArrowWalk.nil 0).cons ⟨(ex51_reduced_adj_iff 0 3).mpr (by decide)⟩).cons
    ⟨(ex51_reduced_adj_iff 3 6).mpr (by decide)⟩).cons
    ⟨(ex51_reduced_adj_iff 6 2).mpr (by decide)⟩).cons
    ⟨(ex51_reduced_adj_iff 2 5).mpr (by decide)⟩).cons
    ⟨(ex51_reduced_adj_iff 5 1).mpr (by decide)⟩).cons
    ⟨(ex51_reduced_adj_iff 1 4).mpr (by decide)⟩).cons
    ⟨(ex51_reduced_adj_iff 4 7).mpr (by decide)⟩

/-- Third Figure 5.1 augmenting path `(s, 3, 2', 1, 1', t)` (`[0, 3, 5, 1, 4, 7]`). -/
def ex51AugPath3 : ArrowWalk (reducedDigraph ex51Cap ex51Flow2).AdjHom 0 7 :=
  (((((ArrowWalk.nil 0).cons ⟨(ex51_reduced_adj_iff 0 3).mpr (by decide)⟩).cons
    ⟨(ex51_reduced_adj_iff 3 5).mpr (by decide)⟩).cons
    ⟨(ex51_reduced_adj_iff 5 1).mpr (by decide)⟩).cons
    ⟨(ex51_reduced_adj_iff 1 4).mpr (by decide)⟩).cons
    ⟨(ex51_reduced_adj_iff 4 7).mpr (by decide)⟩

private lemma ex51_vertices_getLast {V : Type*} {Q : V → V → Type*} {s : V} :
    ∀ {t : V} (w : ArrowWalk Q s t), (ArrowWalk.vertices w).getLast? = some t
  | _, .nil _ => rfl
  | _, .cons q _ => by
    rw [ArrowWalk.vertices_cons, List.concat_eq_append,
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    rfl

private lemma ex51_reduced_prefix {u : Fin 8}
    (q : ArrowWalk (reducedDigraph ex51Cap ex51Flow2).AdjHom 0 u)
    (hqp : q.IsPath) (h7 : (7 : Fin 8) ∉ q.vertices) :
    q.vertices = [0] ∨ q.vertices = [0, 3] ∨ q.vertices = [0, 3, 5] ∨
    q.vertices = [0, 3, 5, 1] ∨ q.vertices = [0, 3, 5, 1, 4] ∨
    q.vertices = [0, 3, 6] ∨ q.vertices = [0, 3, 6, 2] ∨
    q.vertices = [0, 3, 6, 2, 4] ∨ q.vertices = [0, 3, 6, 2, 5] ∨
    q.vertices = [0, 3, 6, 2, 5, 1] ∨ q.vertices = [0, 3, 6, 2, 5, 1, 4] := by
  let _ : Quiver (Fin 8) := ⟨(reducedDigraph ex51Cap ex51Flow2).AdjHom⟩
  induction q with
  | nil => exact Or.inl rfl
  | @cons m z q₀ e ih =>
    have hv : ArrowWalk.vertices (q₀.cons e) = ArrowWalk.vertices q₀ ++ [z] :=
      (Quiver.Path.vertices_cons q₀ e).trans List.concat_eq_append
    have h7_q₀ : (7 : Fin 8) ∉ ArrowWalk.vertices q₀ := fun hmem ↦ h7 (by
      rw [hv]; exact List.mem_append_left _ hmem)
    have hz7 : z ≠ 7 := fun h ↦ h7 (by
      rw [hv, h]; simp)
    have hz_not : z ∉ ArrowWalk.vertices q₀ :=
      ArrowWalk.IsPath.target_notMem_vertices_of_cons (p := q₀) (e := e) hqp
    have hm_last : (ArrowWalk.vertices q₀).getLast? = some m := ex51_vertices_getLast q₀
    rcases ih (ArrowWalk.IsPath.of_cons (p := q₀) (e := e) hqp) h7_q₀ with
      h | h | h | h | h | h | h | h | h | h | h
    · have hm0 : m = 0 := by simpa [h] using hm_last.symm
      subst hm0; obtain rfl := (ex51_red_0 z).mp e.down
      right; left; rw [hv, h]; rfl
    · have hm3 : m = 3 := by simpa [h] using hm_last.symm
      subst hm3
      rcases (ex51_red_3 z).mp e.down with rfl | rfl
      · right; right; left; rw [hv, h]; rfl
      · right; right; right; right; right; left; rw [hv, h]; rfl
    · have hm5 : m = 5 := by simpa [h] using hm_last.symm
      subst hm5; obtain rfl := (ex51_red_5 z).mp e.down
      right; right; right; left; rw [hv, h]; rfl
    · have hm1 : m = 1 := by simpa [h] using hm_last.symm
      subst hm1
      rcases (ex51_red_1 z).mp e.down with rfl | rfl
      · exfalso; apply hz_not; rw [h]; simp
      · right; right; right; right; left; rw [hv, h]; rfl
    · have hm4 : m = 4 := by simpa [h] using hm_last.symm
      subst hm4; exact absurd ((ex51_red_4 z).mp e.down) hz7
    · have hm6 : m = 6 := by simpa [h] using hm_last.symm
      subst hm6; obtain rfl := (ex51_red_6 z).mp e.down
      right; right; right; right; right; right; left; rw [hv, h]; rfl
    · have hm2 : m = 2 := by simpa [h] using hm_last.symm
      subst hm2
      rcases (ex51_red_2 z).mp e.down with rfl | rfl | rfl
      · exfalso; apply hz_not; rw [h]; simp
      · right; right; right; right; right; right; right; left; rw [hv, h]; rfl
      · right; right; right; right; right; right; right; right; left; rw [hv, h]; rfl
    · have hm4 : m = 4 := by simpa [h] using hm_last.symm
      subst hm4; exact absurd ((ex51_red_4 z).mp e.down) hz7
    · have hm5 : m = 5 := by simpa [h] using hm_last.symm
      subst hm5; obtain rfl := (ex51_red_5 z).mp e.down
      right; right; right; right; right; right; right; right; right; left; rw [hv, h]; rfl
    · have hm1 : m = 1 := by simpa [h] using hm_last.symm
      subst hm1
      rcases (ex51_red_1 z).mp e.down with rfl | rfl
      · exfalso; apply hz_not; rw [h]; simp
      · right; right; right; right; right; right; right; right; right; right; rw [hv, h]; rfl
    · have hm4 : m = 4 := by simpa [h] using hm_last.symm
      subst hm4; exact absurd ((ex51_red_4 z).mp e.down) hz7

/-- **Figure 5.1 Simple-Path Classification (L739-743)**:
every simple `0`-to-`7` path in `reducedDigraph ex51Cap ex51Flow2` equals one of the exact three
paths `ex51AugPath1`, `ex51AugPath2`, or `ex51AugPath3` (and all three are simple). -/
theorem ex51_reduced_simple_paths :
    ex51AugPath1.IsPath ∧ ex51AugPath2.IsPath ∧ ex51AugPath3.IsPath ∧
      ∀ w : ArrowWalk (reducedDigraph ex51Cap ex51Flow2).AdjHom 0 7, w.IsPath →
        w = ex51AugPath1 ∨ w = ex51AugPath2 ∨ w = ex51AugPath3 := by
  refine ⟨by rw [ArrowWalk.isPath_def]; simp [ex51AugPath1],
    by rw [ArrowWalk.isPath_def]; simp [ex51AugPath2],
    by rw [ArrowWalk.isPath_def]; simp [ex51AugPath3], fun w hw ↦ ?_⟩
  let _ : Quiver (Fin 8) := ⟨(reducedDigraph ex51Cap ex51Flow2).AdjHom⟩
  cases w with
  | @cons m _ q e =>
    have h7_q : (7 : Fin 8) ∉ ArrowWalk.vertices q :=
      ArrowWalk.IsPath.target_notMem_vertices_of_cons (p := q) (e := e) hw
    have hm4 : m = 4 := by
      have hadj := (ex51_reduced_adj_iff m 7).mp e.down
      fin_cases m <;> simp_all [ex51ReducedArcs]
    subst hm4
    have hm_last : (ArrowWalk.vertices q).getLast? = some 4 := ex51_vertices_getLast q
    have hv_eq : ArrowWalk.vertices (q.cons e) = ArrowWalk.vertices q ++ [7] :=
      (Quiver.Path.vertices_cons q e).trans List.concat_eq_append
    rcases ex51_reduced_prefix q (ArrowWalk.IsPath.of_cons (p := q) (e := e) hw) h7_q with
      h | h | h | h | h | h | h | h | h | h | h
    all_goals first
      | (exfalso; rw [h] at hm_last; simp at hm_last; done)
      | (have hwv : ArrowWalk.vertices (q.cons e) = ArrowWalk.vertices ex51AugPath1 := by
           rw [hv_eq, h]; simp [ex51AugPath1]
         exact Or.inl (ArrowWalk.vertices_injective hwv))
      | (have hwv : ArrowWalk.vertices (q.cons e) = ArrowWalk.vertices ex51AugPath2 := by
           rw [hv_eq, h]; simp [ex51AugPath2]
         exact Or.inr (Or.inl (ArrowWalk.vertices_injective hwv)))
      | (have hwv : ArrowWalk.vertices (q.cons e) = ArrowWalk.vertices ex51AugPath3 := by
           rw [hv_eq, h]; simp [ex51AugPath3]
         exact Or.inr (Or.inr (ArrowWalk.vertices_injective hwv)))

private lemma ex51_residual_subsingleton (u v : Fin 8) :
    Subsingleton (ResidualHom ex51Graph.AdjHom u v) := by
  constructor
  rintro (a | a) (b | b)
  · exact congrArg Sum.inl (Subsingleton.elim a b)
  · have h1 := a.down; have h2 := b.down
    dsimp only [ex51Graph] at h1 h2
    fin_cases u <;> fin_cases v <;> simp_all [ex51Arcs]
  · have h1 := a.down; have h2 := b.down
    dsimp only [ex51Graph] at h1 h2
    fin_cases u <;> fin_cases v <;> simp_all [ex51Arcs]
  · exact congrArg Sum.inr (Subsingleton.elim a b)

/-- Explicit lifted residual walk for `ex51AugPath1` (`[0, 3, 6, 2, 4, 7]`). -/
def ex51ResAug1 : ArrowWalk (ResidualHom ex51Graph.AdjHom) 0 7 :=
  (((((ArrowWalk.nil 0).cons (ex51Fwd 0 3 (by decide))).cons
    (ex51Fwd 3 6 (by decide))).cons
    (ex51Bwd 6 2 (by decide))).cons
    (ex51Fwd 2 4 (by decide))).cons
    (ex51Fwd 4 7 (by decide))

/-- Explicit lifted residual walk for `ex51AugPath2` (`[0, 3, 6, 2, 5, 1, 4, 7]`). -/
def ex51ResAug2 : ArrowWalk (ResidualHom ex51Graph.AdjHom) 0 7 :=
  (((((((ArrowWalk.nil 0).cons (ex51Fwd 0 3 (by decide))).cons
    (ex51Fwd 3 6 (by decide))).cons
    (ex51Bwd 6 2 (by decide))).cons
    (ex51Fwd 2 5 (by decide))).cons
    (ex51Bwd 5 1 (by decide))).cons
    (ex51Fwd 1 4 (by decide))).cons
    (ex51Fwd 4 7 (by decide))

/-- Explicit lifted residual walk for `ex51AugPath3` (`[0, 3, 5, 1, 4, 7]`). -/
def ex51ResAug3 : ArrowWalk (ResidualHom ex51Graph.AdjHom) 0 7 :=
  (((((ArrowWalk.nil 0).cons (ex51Fwd 0 3 (by decide))).cons
    (ex51Fwd 3 5 (by decide))).cons
    (ex51Bwd 5 1 (by decide))).cons
    (ex51Fwd 1 4 (by decide))).cons
    (ex51Fwd 4 7 (by decide))

private lemma ex51_lift_aug_eq (w : ArrowWalk (reducedDigraph ex51Cap ex51Flow2).AdjHom 0 7)
    (P0 : ArrowWalk (ResidualHom ex51Graph.AdjHom) 0 7)
    (hv : P0.vertices = w.vertices) :
    liftReducedWalk ex51Cap ex51Flow2 w = P0 :=
  @ArrowWalk.vertices_injective _ _ ex51_residual_subsingleton _ _ _ _
    (by simp [liftReducedWalk_vertices, hv])

private lemma ex51_isPath_resAug1 : ex51ResAug1.IsPath := by
  rw [ArrowWalk.isPath_def]; simp [ex51ResAug1]

private lemma ex51_isPath_resAug2 : ex51ResAug2.IsPath := by
  rw [ArrowWalk.isPath_def]; simp [ex51ResAug2]

private lemma ex51_isPath_resAug3 : ex51ResAug3.IsPath := by
  rw [ArrowWalk.isPath_def]; simp [ex51ResAug3]

private lemma ex51_flow2_fwd_cap {u v : Fin 8} (h : ex51Graph.Adj u v)
    (h0 : (u, v) ∉ [(0, 1), (1, 5), (5, 7), (0, 2), (2, 6), (6, 7)]) :
    1 ≤ residualCapacity 0 ex51Cap ex51Flow2.toFun (ex51Fwd u v h) := by
  rw [ex51Fwd, residualCapacity_inl, ex51Cap_apply, ex51Flow2_eval, ite_eq_right h0]; norm_num

private lemma ex51_flow2_bwd_cap {u v : Fin 8} (h : ex51Graph.Adj v u)
    (h1 : (v, u) ∈ [(0, 1), (1, 5), (5, 7), (0, 2), (2, 6), (6, 7)]) :
    1 ≤ residualCapacity 0 ex51Cap ex51Flow2.toFun (ex51Bwd u v h) := by
  rw [ex51Bwd, residualCapacity_inr, ex51Flow2_eval, ite_eq_left h1]; simp

private lemma ex51_resAug1_cap :
    ∀ a ∈ ex51ResAug1.arrows, 1 ≤ residualCapacity 0 ex51Cap ex51Flow2.toFun a.2.2 := by
  intro a ha
  simp only [ex51ResAug1, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.mem_append,
    List.mem_singleton, List.not_mem_nil, false_or] at ha
  rcases ha with (((rfl | rfl) | rfl) | rfl) | rfl <;>
    first | exact ex51_flow2_fwd_cap _ (by decide) | exact ex51_flow2_bwd_cap _ (by decide)

private lemma ex51_resAug2_cap :
    ∀ a ∈ ex51ResAug2.arrows, 1 ≤ residualCapacity 0 ex51Cap ex51Flow2.toFun a.2.2 := by
  intro a ha
  simp only [ex51ResAug2, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.mem_append,
    List.mem_singleton, List.not_mem_nil, false_or] at ha
  rcases ha with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;>
    first | exact ex51_flow2_fwd_cap _ (by decide) | exact ex51_flow2_bwd_cap _ (by decide)

private lemma ex51_resAug3_cap :
    ∀ a ∈ ex51ResAug3.arrows, 1 ≤ residualCapacity 0 ex51Cap ex51Flow2.toFun a.2.2 := by
  intro a ha
  simp only [ex51ResAug3, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.mem_append,
    List.mem_singleton, List.not_mem_nil, false_or] at ha
  rcases ha with (((rfl | rfl) | rfl) | rfl) | rfl <;>
    first | exact ex51_flow2_fwd_cap _ (by decide) | exact ex51_flow2_bwd_cap _ (by decide)

private lemma ex51Flow1_val : ex51Flow1.val = 1 := by
  rw [ex51Flow1, Flow.val_augmentWalk (by decide), Flow.val_zero]; ring

lemma ex51Flow2_val : ex51Flow2.val = 2 := by
  rw [ex51Flow2, Flow.val_augmentWalk (by decide), ex51Flow1_val]; ring

/-- Flow `f` on `ex51Graph` is a fixed flow of value `3` realizing perfect matching
`m : Fin 3 ≃ Fin 3` on `ex51Rel` (with matching arcs carrying flow `1` and non-matching `0`). -/
def FlowRealizesEx51Matching (f : Flow ex51Cap 0 7) (m : Fin 3 ≃ Fin 3) : Prop :=
  IsFixedFlow ex51Cap 0 7 3 f ∧ BipartiteAssignment.IsPerfectMatching ex51Rel m ∧
    ∀ (i j : Fin 3) (h : ex51Rel i j),
      f.toFun ⟨(ex51Graph_adj_equiv (bfPerson i) (bfObject j)).mp
        ((bipartiteFlowDigraph_adj_person_object ex51Rel i j).mpr h)⟩ =
        if j = m i then 1 else 0

private lemma ex51_flowRealizes_of_aug (P : ArrowWalk (ResidualHom ex51Graph.AdjHom) 0 7)
    (hP_nd : P.arrows.Nodup)
    (hle : ∀ a ∈ P.arrows, 1 ≤ residualCapacity 0 ex51Cap ex51Flow2.toFun a.2.2)
    (m : Fin 3 ≃ Fin 3) (hm : BipartiteAssignment.IsPerfectMatching ex51Rel m)
    (hspec : ∀ (i j : Fin 3) (h : ex51Rel i j),
      (ex51Flow2.augmentWalk P hP_nd zero_le_one hle).toFun
        ⟨(ex51Graph_adj_equiv (bfPerson i) (bfObject j)).mp
          ((bipartiteFlowDigraph_adj_person_object ex51Rel i j).mpr h)⟩ =
        if j = m i then 1 else 0) :
    FlowRealizesEx51Matching (ex51Flow2.augmentWalk P hP_nd zero_le_one hle) m :=
  ⟨by rw [isFixedFlow_iff, Flow.val_augmentWalk (by decide), ex51Flow2_val]; ring, hm, hspec⟩

/-- **Example 5.1 Phases 1 and 2 Illustrative APC Trajectories (L730)**:
Phase-1 `IsAPCRun` execution constructing `(s, 1, 2', t)` in `ex51Graph` (`[0, 1, 5, 7]`). -/
theorem ex51_phase1_illustrative_apc :
    ∃ (p₀ : Fin 8 → ℝ) (seq : ℕ → AuctionIterate ex51Graph 0),
      IsAPCRun (D := ex51Graph) 1 0 7 p₀ seq ∧ (seq 3).path = ⟨7, ex51Walk1⟩ := by
  let p₀ : Fin 8 → ℝ := ![1, 0, 1, 1, 1, 0, 1, 0]
  let w01 : ArrowWalk ex51Graph.AdjHom 0 1 := (ArrowWalk.nil 0).cons (⟨by decide⟩ :
    ex51Graph.AdjHom 0 1)
  let w015 : ArrowWalk ex51Graph.AdjHom 0 5 := w01.cons (⟨by decide⟩ : ex51Graph.AdjHom 1 5)
  let pLift : Fin 8 → WithTop ℝ := fun v ↦ (p₀ v : WithTop ℝ)
  let p2 := Function.update pLift 1 ((1 : ℝ) : WithTop ℝ)
  let p3 := Function.update p2 5 ((1 : ℝ) : WithTop ℝ)
  let seq : ℕ → AuctionIterate ex51Graph 0
    | 0 => AuctionIterate.init ex51Graph 0 p₀
    | 1 => AuctionIterate.mkWalk w01 pLift
    | 2 => AuctionIterate.mkWalk w015 p2
    | _ + 3 => AuctionIterate.mkWalk ex51Walk1 p3
  refine ⟨p₀, seq, (isAPCRun_iff _ _ _ _ _).mpr ((isAWPCRun_iff _ _ _ _ _ _).mpr ⟨rfl, fun m ↦ ?_⟩),
    rfl⟩
  rcases m with _ | _ | _ | k
  · right
    have hext := AWPCStep.extendOrigin (D := ex51Graph) (a := fun _ _ ↦ 0) (ε := (1 : ℝ))
      (t := (7 : Fin 8)) pLift (by decide) ((isMinSucc_iff _ _ _ _ _).mpr
        ⟨by decide, fun k hk ↦ by fin_cases k <;> simp_all [ex51Arcs, pLift, p₀]⟩)
      (⟨by decide⟩ : ex51Graph.AdjHom 0 1)
    have hupd : Function.update pLift 0
        (max (pLift 0) (((0 : ℝ) : WithTop ℝ) + pLift 1 + (1 : ℝ))) = pLift := by
      ext v; fin_cases v <;> simp [pLift, p₀]
    have h0 : AuctionIterate.init ex51Graph 0 p₀ = AuctionIterate.mkWalk (.nil 0) pLift := rfl
    rw [hupd] at hext
    simpa [seq, h0, w01] using hext
  · right
    have hext := AWPCStep.extend (D := ex51Graph) (a := fun _ _ ↦ 0) (ε := (1 : ℝ))
      (t := (7 : Fin 8)) pLift (.nil 0) (⟨by decide⟩ : ex51Graph.AdjHom 0 1) (by decide)
      ((isMinSucc_iff _ _ _ _ _).mpr
        ⟨by decide, fun k hk ↦ by fin_cases k <;> simp_all [ex51Arcs, pLift, p₀]⟩)
      (⟨by decide⟩ : ex51Graph.AdjHom 1 5) (by simp [pLift, p₀])
    simpa [seq, w01, w015, p2, pLift, p₀] using hext
  · right
    have hext := AWPCStep.extend (D := ex51Graph) (a := fun _ _ ↦ 0) (ε := (1 : ℝ))
      (t := (7 : Fin 8)) p2 w01 (⟨by decide⟩ : ex51Graph.AdjHom 1 5) (by decide)
      ((isMinSucc_iff _ _ _ _ _).mpr
        ⟨by decide, fun k hk ↦ by fin_cases k <;> simp_all [ex51Arcs, p2, pLift, p₀]⟩)
      (⟨by decide⟩ : ex51Graph.AdjHom 5 7) (by simp [p2, pLift, p₀])
    simpa [seq, w01, w015, ex51Walk1, p3, p2] using hext
  · exact Or.inl ⟨rfl, rfl⟩

/-- Phase-2 illustrative APC trajectory constructing `(s, 2, 3', t)` in
`reducedDigraph ex51Cap ex51Flow1` (L730). -/
theorem ex51_phase2_illustrative_apc :
    ∃ (p₁ : Fin 8 → ℝ) (seq : ℕ → AuctionIterate (reducedDigraph ex51Cap ex51Flow1) 0),
      IsAPCRun (D := reducedDigraph ex51Cap ex51Flow1) 1 0 7 p₁ seq ∧
      (seq 3).walk.vertices = [0, 2, 6, 7] ∧ (seq 3).term = 7 := by
  let D1 := reducedDigraph ex51Cap ex51Flow1
  let p₁ : Fin 8 → ℝ := ![2, 0, 0, 2, 2, 2, 0, 0]
  have h02 : D1.Adj 0 2 := (ex51_red1_adj_iff 0 2).mpr (by decide)
  have h26 : D1.Adj 2 6 := (ex51_red1_adj_iff 2 6).mpr (by decide)
  have h67 : D1.Adj 6 7 := (ex51_red1_adj_iff 6 7).mpr (by decide)
  let w02 : ArrowWalk D1.AdjHom 0 2 := (ArrowWalk.nil 0).cons ⟨h02⟩
  let w026 : ArrowWalk D1.AdjHom 0 6 := w02.cons ⟨h26⟩
  let w0267 : ArrowWalk D1.AdjHom 0 7 := w026.cons ⟨h67⟩
  let pLift : Fin 8 → WithTop ℝ := fun v ↦ (p₁ v : WithTop ℝ)
  let p2 := Function.update pLift 2 ((2 : ℝ) : WithTop ℝ)
  let p3 := Function.update p2 6 ((2 : ℝ) : WithTop ℝ)
  let seq : ℕ → AuctionIterate D1 0
    | 0 => AuctionIterate.init D1 0 p₁
    | 1 => AuctionIterate.mkWalk w02 pLift
    | 2 => AuctionIterate.mkWalk w026 p2
    | _ + 3 => AuctionIterate.mkWalk w0267 p3
  refine ⟨p₁, seq, (isAPCRun_iff _ _ _ _ _).mpr ((isAWPCRun_iff _ _ _ _ _ _).mpr ⟨rfl, fun m ↦ ?_⟩),
    by simp [seq, w0267, w026, w02], rfl⟩
  rcases m with _ | _ | _ | k
  · right
    have hext := AWPCStep.extendOrigin (D := D1) (a := fun _ _ ↦ 0) (ε := (1 : ℝ))
      (t := (7 : Fin 8)) pLift (by decide) ((isMinSucc_iff _ _ _ _ _).mpr ⟨h02, fun k hk ↦ by
        rw [ex51_red1_adj_iff] at hk; fin_cases k <;> simp_all [pLift, p₁]⟩) ⟨h02⟩
    have hupd : Function.update pLift 0
        (max (pLift 0) (((0 : ℝ) : WithTop ℝ) + pLift 2 + (1 : ℝ))) = pLift := by
      ext v; fin_cases v <;> simp [pLift, p₁]
    have h0 : AuctionIterate.init D1 0 p₁ = AuctionIterate.mkWalk (.nil 0) pLift := rfl
    rw [hupd] at hext
    simpa [seq, h0, w02] using hext
  · right
    have hext := AWPCStep.extend (D := D1) (a := fun _ _ ↦ 0) (ε := (1 : ℝ))
      (t := (7 : Fin 8)) pLift (.nil 0) ⟨h02⟩ (by decide) ((isMinSucc_iff _ _ _ _ _).mpr
        ⟨h26, fun k hk ↦ by rw [ex51_red1_adj_iff] at hk; fin_cases k <;> simp_all [pLift, p₁]⟩)
      ⟨h26⟩ (by simp [pLift, p₁])
    simpa [seq, w02, w026, p2, pLift, p₁] using hext
  · right
    have hext := AWPCStep.extend (D := D1) (a := fun _ _ ↦ 0) (ε := (1 : ℝ))
      (t := (7 : Fin 8)) p2 w02 ⟨h26⟩ (by decide) ((isMinSucc_iff _ _ _ _ _).mpr
        ⟨h67, fun k hk ↦ by rw [ex51_red1_adj_iff] at hk; fin_cases k <;> simp_all [p2, pLift, p₁]⟩)
      ⟨h67⟩ (by simp [p2, pLift, p₁])
    simpa [seq, w02, w026, w0267, p3, p2] using hext
  · exact Or.inl ⟨rfl, rfl⟩

private lemma ex51_wa1_inl {u v : Fin 8} (e : ex51Graph.AdjHom u v) :
    walkAssignment ex51ResAug1 (1 : ℝ) (Sum.inl e : ResidualHom ex51Graph.AdjHom u v) =
      if (u, v) ∈ [(0, 3), (3, 6), (2, 4), (4, 7)] then 1 else 0 := by
  by_cases h03 : u = 0 ∧ v = 3
  · obtain ⟨rfl, rfl⟩ := h03; obtain rfl : e = ⟨by decide⟩ := Subsingleton.elim _ _
    rw [walkAssignment_eq_of_mem ex51_isPath_resAug1.nodup_arrows 1
      (by simp [ex51ResAug1, ex51Fwd])]; simp
  · by_cases h36 : u = 3 ∧ v = 6
    · obtain ⟨rfl, rfl⟩ := h36; obtain rfl : e = ⟨by decide⟩ := Subsingleton.elim _ _
      rw [walkAssignment_eq_of_mem ex51_isPath_resAug1.nodup_arrows 1
        (by simp [ex51ResAug1, ex51Fwd])]; simp
    · by_cases h24 : u = 2 ∧ v = 4
      · obtain ⟨rfl, rfl⟩ := h24; obtain rfl : e = ⟨by decide⟩ := Subsingleton.elim _ _
        rw [walkAssignment_eq_of_mem ex51_isPath_resAug1.nodup_arrows 1
          (by simp [ex51ResAug1, ex51Fwd])]; simp
      · by_cases h47 : u = 4 ∧ v = 7
        · obtain ⟨rfl, rfl⟩ := h47; obtain rfl : e = ⟨by decide⟩ := Subsingleton.elim _ _
          rw [walkAssignment_eq_of_mem ex51_isPath_resAug1.nodup_arrows 1
            (by simp [ex51ResAug1, ex51Fwd])]; simp
        · have hnot : (u, v) ∉ [(0, 3), (3, 6), (2, 4), (4, 7)] := by simp [h03, h36, h24, h47]
          rw [ite_eq_right hnot, walkAssignment_eq_zero_of_notMem]
          intro hm
          simp only [ex51ResAug1, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.mem_append,
            List.mem_singleton, List.not_mem_nil, false_or] at hm
          rcases hm with (((hm | hm) | hm) | hm) | hm <;> cases hm <;>
            first | exact h03 ⟨rfl, rfl⟩ | exact h36 ⟨rfl, rfl⟩ | exact h24 ⟨rfl, rfl⟩ |
              exact h47 ⟨rfl, rfl⟩

private lemma ex51_wa1_inr {u v : Fin 8} (e : ex51Graph.AdjHom u v) :
    walkAssignment ex51ResAug1 (1 : ℝ) (Sum.inr e : ResidualHom ex51Graph.AdjHom v u) =
      if (u, v) = (2, 6) then 1 else 0 := by
  by_cases h26 : u = 2 ∧ v = 6
  · obtain ⟨rfl, rfl⟩ := h26; obtain rfl : e = ⟨by decide⟩ := Subsingleton.elim _ _
    rw [walkAssignment_eq_of_mem ex51_isPath_resAug1.nodup_arrows 1
      (by simp [ex51ResAug1, ex51Bwd])]; simp
  · have hnot : (u, v) ≠ (2, 6) := by simp [h26]
    rw [ite_eq_right hnot, walkAssignment_eq_zero_of_notMem]
    intro hm
    simp only [ex51ResAug1, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.mem_append,
      List.mem_singleton, List.not_mem_nil, false_or] at hm
    rcases hm with (((hm | hm) | hm) | hm) | hm <;> cases hm
    exact h26 ⟨rfl, rfl⟩

private lemma ex51_wa2_inl {u v : Fin 8} (e : ex51Graph.AdjHom u v) :
    walkAssignment ex51ResAug2 (1 : ℝ) (Sum.inl e : ResidualHom ex51Graph.AdjHom u v) =
      if (u, v) ∈ [(0, 3), (3, 6), (2, 5), (1, 4), (4, 7)] then 1 else 0 := by
  by_cases h03 : u = 0 ∧ v = 3
  · obtain ⟨rfl, rfl⟩ := h03; obtain rfl : e = ⟨by decide⟩ := Subsingleton.elim _ _
    rw [walkAssignment_eq_of_mem ex51_isPath_resAug2.nodup_arrows 1
      (by simp [ex51ResAug2, ex51Fwd])]; simp
  · by_cases h36 : u = 3 ∧ v = 6
    · obtain ⟨rfl, rfl⟩ := h36; obtain rfl : e = ⟨by decide⟩ := Subsingleton.elim _ _
      rw [walkAssignment_eq_of_mem ex51_isPath_resAug2.nodup_arrows 1
        (by simp [ex51ResAug2, ex51Fwd])]; simp
    · by_cases h25 : u = 2 ∧ v = 5
      · obtain ⟨rfl, rfl⟩ := h25; obtain rfl : e = ⟨by decide⟩ := Subsingleton.elim _ _
        rw [walkAssignment_eq_of_mem ex51_isPath_resAug2.nodup_arrows 1
          (by simp [ex51ResAug2, ex51Fwd])]; simp
      · by_cases h14 : u = 1 ∧ v = 4
        · obtain ⟨rfl, rfl⟩ := h14; obtain rfl : e = ⟨by decide⟩ := Subsingleton.elim _ _
          rw [walkAssignment_eq_of_mem ex51_isPath_resAug2.nodup_arrows 1
            (by simp [ex51ResAug2, ex51Fwd])]; simp
        · by_cases h47 : u = 4 ∧ v = 7
          · obtain ⟨rfl, rfl⟩ := h47; obtain rfl : e = ⟨by decide⟩ := Subsingleton.elim _ _
            rw [walkAssignment_eq_of_mem ex51_isPath_resAug2.nodup_arrows 1
              (by simp [ex51ResAug2, ex51Fwd])]; simp
          · have hnot : (u, v) ∉ [(0, 3), (3, 6), (2, 5), (1, 4), (4, 7)] := by
              simp [h03, h36, h25, h14, h47]
            rw [ite_eq_right hnot, walkAssignment_eq_zero_of_notMem]
            intro hm
            simp only [ex51ResAug2, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.mem_append,
              List.mem_singleton, List.not_mem_nil, false_or] at hm
            rcases hm with (((((hm | hm) | hm) | hm) | hm) | hm) | hm <;> cases hm <;>
              first | exact h03 ⟨rfl, rfl⟩ | exact h36 ⟨rfl, rfl⟩ | exact h25 ⟨rfl, rfl⟩ |
                exact h14 ⟨rfl, rfl⟩ | exact h47 ⟨rfl, rfl⟩

private lemma ex51_wa2_inr {u v : Fin 8} (e : ex51Graph.AdjHom u v) :
    walkAssignment ex51ResAug2 (1 : ℝ) (Sum.inr e : ResidualHom ex51Graph.AdjHom v u) =
      if (u, v) ∈ [(2, 6), (1, 5)] then 1 else 0 := by
  by_cases h26 : u = 2 ∧ v = 6
  · obtain ⟨rfl, rfl⟩ := h26; obtain rfl : e = ⟨by decide⟩ := Subsingleton.elim _ _
    rw [walkAssignment_eq_of_mem ex51_isPath_resAug2.nodup_arrows 1
      (by simp [ex51ResAug2, ex51Bwd])]; simp
  · by_cases h15 : u = 1 ∧ v = 5
    · obtain ⟨rfl, rfl⟩ := h15; obtain rfl : e = ⟨by decide⟩ := Subsingleton.elim _ _
      rw [walkAssignment_eq_of_mem ex51_isPath_resAug2.nodup_arrows 1
        (by simp [ex51ResAug2, ex51Bwd])]; simp
    · have hnot : (u, v) ∉ [(2, 6), (1, 5)] := by simp [h26, h15]
      rw [ite_eq_right hnot, walkAssignment_eq_zero_of_notMem]
      intro hm
      simp only [ex51ResAug2, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.mem_append,
        List.mem_singleton, List.not_mem_nil, false_or] at hm
      rcases hm with (((((hm | hm) | hm) | hm) | hm) | hm) | hm <;> cases hm <;>
        first | exact h26 ⟨rfl, rfl⟩ | exact h15 ⟨rfl, rfl⟩

private lemma ex51_wa3_inl {u v : Fin 8} (e : ex51Graph.AdjHom u v) :
    walkAssignment ex51ResAug3 (1 : ℝ) (Sum.inl e : ResidualHom ex51Graph.AdjHom u v) =
      if (u, v) ∈ [(0, 3), (3, 5), (1, 4), (4, 7)] then 1 else 0 := by
  by_cases h03 : u = 0 ∧ v = 3
  · obtain ⟨rfl, rfl⟩ := h03; obtain rfl : e = ⟨by decide⟩ := Subsingleton.elim _ _
    rw [walkAssignment_eq_of_mem ex51_isPath_resAug3.nodup_arrows 1
      (by simp [ex51ResAug3, ex51Fwd])]; simp
  · by_cases h35 : u = 3 ∧ v = 5
    · obtain ⟨rfl, rfl⟩ := h35; obtain rfl : e = ⟨by decide⟩ := Subsingleton.elim _ _
      rw [walkAssignment_eq_of_mem ex51_isPath_resAug3.nodup_arrows 1
        (by simp [ex51ResAug3, ex51Fwd])]; simp
    · by_cases h14 : u = 1 ∧ v = 4
      · obtain ⟨rfl, rfl⟩ := h14; obtain rfl : e = ⟨by decide⟩ := Subsingleton.elim _ _
        rw [walkAssignment_eq_of_mem ex51_isPath_resAug3.nodup_arrows 1
          (by simp [ex51ResAug3, ex51Fwd])]; simp
      · by_cases h47 : u = 4 ∧ v = 7
        · obtain ⟨rfl, rfl⟩ := h47; obtain rfl : e = ⟨by decide⟩ := Subsingleton.elim _ _
          rw [walkAssignment_eq_of_mem ex51_isPath_resAug3.nodup_arrows 1
            (by simp [ex51ResAug3, ex51Fwd])]; simp
        · have hnot : (u, v) ∉ [(0, 3), (3, 5), (1, 4), (4, 7)] := by simp [h03, h35, h14, h47]
          rw [ite_eq_right hnot, walkAssignment_eq_zero_of_notMem]
          intro hm
          simp only [ex51ResAug3, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.mem_append,
            List.mem_singleton, List.not_mem_nil, false_or] at hm
          rcases hm with (((hm | hm) | hm) | hm) | hm <;> cases hm <;>
            first | exact h03 ⟨rfl, rfl⟩ | exact h35 ⟨rfl, rfl⟩ | exact h14 ⟨rfl, rfl⟩ |
              exact h47 ⟨rfl, rfl⟩

private lemma ex51_wa3_inr {u v : Fin 8} (e : ex51Graph.AdjHom u v) :
    walkAssignment ex51ResAug3 (1 : ℝ) (Sum.inr e : ResidualHom ex51Graph.AdjHom v u) =
      if (u, v) = (1, 5) then 1 else 0 := by
  by_cases h15 : u = 1 ∧ v = 5
  · obtain ⟨rfl, rfl⟩ := h15; obtain rfl : e = ⟨by decide⟩ := Subsingleton.elim _ _
    rw [walkAssignment_eq_of_mem ex51_isPath_resAug3.nodup_arrows 1
      (by simp [ex51ResAug3, ex51Bwd])]; simp
  · have hnot : (u, v) ≠ (1, 5) := by simp [h15]
    rw [ite_eq_right hnot, walkAssignment_eq_zero_of_notMem]
    intro hm
    simp only [ex51ResAug3, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.mem_append,
      List.mem_singleton, List.not_mem_nil, false_or] at hm
    rcases hm with (((hm | hm) | hm) | hm) | hm <;> cases hm
    exact h15 ⟨rfl, rfl⟩

/-- **Example 5.1 Third-Phase APC Augmentation & Matchings (L730-743, Fig. 5.1)**:
from `ex51Flow2` (with `1 ↔ 2'` and `2 ↔ 3'`), for every `ε > 0`, arbitrary initial prices
`p₀ : Fin 8 → ℝ`, and every `IsAPCRun` on `reducedDigraph ex51Cap ex51Flow2`, the APC
algorithm terminates at one of the exact 3 reduced-graph paths `ex51AugPath1`, `ex51AugPath2`,
`ex51AugPath3`, and unit augmentation produces an `IsFixedFlow` of value `3` realizing the exact
corresponding perfect matching `(1,2'),(2,1'),(3,3')`, `(1,1'),(2,2'),(3,3')`, or
`(1,1'),(2,3'),(3,2')`. -/
theorem ex51_apc_augments_to_perfect_matching {ε : ℝ} (hε : 0 < ε) (p₀ : Fin 8 → ℝ)
    {seq : ℕ → AuctionIterate (reducedDigraph ex51Cap ex51Flow2) 0}
    (hrun : IsAPCRun (D := reducedDigraph ex51Cap ex51Flow2) ε 0 7 p₀ seq) :
    ∃ (m : ℕ) (w : ArrowWalk (reducedDigraph ex51Cap ex51Flow2).AdjHom 0 7),
      (seq m).path = ⟨7, w⟩ ∧ w.IsPath ∧
      let P := liftReducedWalk ex51Cap ex51Flow2 w
      ∃ (hP_nd : P.arrows.Nodup)
        (hle : ∀ a ∈ P.arrows, 1 ≤ residualCapacity 0 ex51Cap ex51Flow2.toFun a.2.2),
      let f' := ex51Flow2.augmentWalk P hP_nd zero_le_one hle
      (w = ex51AugPath1 ∧ FlowRealizesEx51Matching f' (Equiv.swap 0 1)) ∨
      (w = ex51AugPath2 ∧ FlowRealizesEx51Matching f' (Equiv.refl _)) ∨
      (w = ex51AugPath3 ∧ FlowRealizesEx51Matching f' (Equiv.swap 1 2)) := by
  have hreach : Nonempty (ArrowWalk (reducedDigraph ex51Cap ex51Flow2).AdjHom 0 7) :=
    ⟨ex51AugPath1⟩
  obtain ⟨m, hm⟩ := apc_terminates (reducedDigraph_isLoopless ex51Cap ex51Flow2) hε hrun hreach
  have hinv := (awpcInvariant_iff _ _).mp
    (((isAPCRun_iff _ _ _ _ _).mp hrun).invariant (reducedDigraph_isLoopless ex51Cap ex51Flow2)
      (nonnegCycleWeights_zero _) hε.le m)
  have hterm : ∀ {u : Fin 8} (w₀ : ArrowWalk (reducedDigraph ex51Cap ex51Flow2).AdjHom 0 u),
      u = 7 → w₀.IsPath →
      ∃ (w : ArrowWalk (reducedDigraph ex51Cap ex51Flow2).AdjHom 0 7),
        (⟨u, w₀⟩ : Σ v, ArrowWalk (reducedDigraph ex51Cap ex51Flow2).AdjHom 0 v) = ⟨7, w⟩ ∧
        w.IsPath ∧
        ∃ (hP_nd : (liftReducedWalk ex51Cap ex51Flow2 w).arrows.Nodup)
          (hle : ∀ a ∈ (liftReducedWalk ex51Cap ex51Flow2 w).arrows,
            1 ≤ residualCapacity 0 ex51Cap ex51Flow2.toFun a.2.2),
          let f' := ex51Flow2.augmentWalk (liftReducedWalk ex51Cap ex51Flow2 w) hP_nd
            zero_le_one hle
          (w = ex51AugPath1 ∧ FlowRealizesEx51Matching f' (Equiv.swap 0 1)) ∨
          (w = ex51AugPath2 ∧ FlowRealizesEx51Matching f' (Equiv.refl _)) ∨
          (w = ex51AugPath3 ∧ FlowRealizesEx51Matching f' (Equiv.swap 1 2)) := by
    rintro _ w rfl hw
    refine ⟨w, rfl, hw, ?_⟩
    rcases (ex51_reduced_simple_paths.2.2.2 w hw) with rfl | rfl | rfl
    · have hl : liftReducedWalk ex51Cap ex51Flow2 ex51AugPath1 = ex51ResAug1 :=
        ex51_lift_aug_eq ex51AugPath1 ex51ResAug1 (by simp [ex51AugPath1, ex51ResAug1])
      have hP_nd : (liftReducedWalk ex51Cap ex51Flow2 ex51AugPath1).arrows.Nodup :=
        hl ▸ ex51_isPath_resAug1.nodup_arrows
      have hle : ∀ a ∈ (liftReducedWalk ex51Cap ex51Flow2 ex51AugPath1).arrows,
          1 ≤ residualCapacity 0 ex51Cap ex51Flow2.toFun a.2.2 :=
        hl ▸ ex51_resAug1_cap
      refine ⟨hP_nd, hle, Or.inl ⟨rfl, ex51_flowRealizes_of_aug _ hP_nd hle (Equiv.swap 0 1)
        (fun i ↦ by fin_cases i <;> decide) (fun i j h ↦ ?_)⟩⟩
      simp only [hl, Flow.augmentWalk_toFun, residualUpdate_apply, ex51Flow2_eval,
        ex51_wa1_inl, ex51_wa1_inr]
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd h (by decide)
        | simp [ex51Equiv, Equiv.swap_apply_def]
    · have hl : liftReducedWalk ex51Cap ex51Flow2 ex51AugPath2 = ex51ResAug2 :=
        ex51_lift_aug_eq ex51AugPath2 ex51ResAug2 (by simp [ex51AugPath2, ex51ResAug2])
      have hP_nd : (liftReducedWalk ex51Cap ex51Flow2 ex51AugPath2).arrows.Nodup :=
        hl ▸ ex51_isPath_resAug2.nodup_arrows
      have hle : ∀ a ∈ (liftReducedWalk ex51Cap ex51Flow2 ex51AugPath2).arrows,
          1 ≤ residualCapacity 0 ex51Cap ex51Flow2.toFun a.2.2 :=
        hl ▸ ex51_resAug2_cap
      refine ⟨hP_nd, hle, Or.inr (Or.inl ⟨rfl, ex51_flowRealizes_of_aug _ hP_nd hle (Equiv.refl _)
        (fun i ↦ by fin_cases i <;> decide) (fun i j h ↦ ?_)⟩)⟩
      simp only [hl, Flow.augmentWalk_toFun, residualUpdate_apply, ex51Flow2_eval,
        ex51_wa2_inl, ex51_wa2_inr]
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd h (by decide)
        | simp [ex51Equiv]
    · have hl : liftReducedWalk ex51Cap ex51Flow2 ex51AugPath3 = ex51ResAug3 :=
        ex51_lift_aug_eq ex51AugPath3 ex51ResAug3 (by simp [ex51AugPath3, ex51ResAug3])
      have hP_nd : (liftReducedWalk ex51Cap ex51Flow2 ex51AugPath3).arrows.Nodup :=
        hl ▸ ex51_isPath_resAug3.nodup_arrows
      have hle : ∀ a ∈ (liftReducedWalk ex51Cap ex51Flow2 ex51AugPath3).arrows,
          1 ≤ residualCapacity 0 ex51Cap ex51Flow2.toFun a.2.2 :=
        hl ▸ ex51_resAug3_cap
      refine ⟨hP_nd, hle, Or.inr (Or.inr ⟨rfl, ex51_flowRealizes_of_aug _ hP_nd hle (Equiv.swap 1 2)
        (fun i ↦ by fin_cases i <;> decide) (fun i j h ↦ ?_)⟩)⟩
      simp only [hl, Flow.augmentWalk_toFun, residualUpdate_apply, ex51Flow2_eval,
        ex51_wa3_inl, ex51_wa3_inr]
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd h (by decide)
        | simp [ex51Equiv, Equiv.swap_apply_def]
  obtain ⟨w, hpath, hw, hP_nd, hle, hres⟩ := hterm (seq m).walk hm hinv.2.1
  exact ⟨m, w, hpath, hw, hP_nd, hle, hres⟩

/-- Canonical bridge for Example 5.1: every perfect matching on `ex51Rel` (in particular the 3
matchings realized in `ex51_apc_augments_to_perfect_matching`) induces both a Mathlib
`SimpleGraph.Subgraph.IsPerfectMatching` on `bipartiteSimpleGraph ex51Rel` and an integral `0`-`1`
`TauCeti.IsEdgeSupportedCoupling` on `ex51Rel`. -/
theorem ex51_matchings_subgraph_and_coupling :
    (∃ M : (bipartiteSimpleGraph ex51Rel).Subgraph, M.IsPerfectMatching) ∧
      ∃ c : Fin 3 → Fin 3 → ℝ,
        IsEdgeSupportedCoupling ex51Rel (fun _ ↦ (1 : ℝ)) (fun _ ↦ 1) c ∧
        ∀ x y, c x y ∈ AddSubgroup.zmultiples (1 : ℝ) := by
  have hex : ∃ m : Fin 3 ≃ Fin 3, BipartiteAssignment.IsPerfectMatching ex51Rel m :=
    ⟨Equiv.refl _, fun i ↦ by fin_cases i <;> decide⟩
  exact ⟨(bipartite_isPerfectMatching_iff_subgraph ex51Rel).mp hex,
    (bipartite_isPerfectMatching_iff_coupling ex51Rel).mp hex⟩

/-- End-to-end 3-phase APC non-vacuity witness for Example 5.1 instantiating
`bipartiteFlow_apc_n_phases` on `ex51Rel` from `Flow.zero` and `p₀ = 0` (`ε = 1`). -/
theorem ex51_bipartiteFlow_apc_3_phases :
    ∃ (fs : Fin 4 → Flow (bipartiteFlowCap ex51Rel) bfSource bfSink)
      (ps : Fin 4 → Bool ⊕ (Fin 3 ⊕ Fin 3) → ℝ)
      (m : Fin 3 ≃ Fin 3),
      fs 0 = Flow.zero (bipartiteFlowCap_nonneg ex51Rel) ∧ ps 0 = (fun _ ↦ 0) ∧
      (∀ i : Fin 4, (fs i).val = i.1) ∧
      (∀ i : Fin 3, ∃ (step : ℕ)
          (seq : ℕ → AuctionIterate (reducedDigraph (bipartiteFlowCap ex51Rel) (fs i.castSucc))
            bfSource)
          (P : ArrowWalk (ResidualHom (bipartiteFlowDigraph ex51Rel).AdjHom) bfSource bfSink)
          (hP_nd : P.arrows.Nodup)
          (hle : ∀ a ∈ P.arrows,
            1 ≤ residualCapacity 0 (bipartiteFlowCap ex51Rel) (fs i.castSucc).toFun a.2.2),
        IsAPCRun (D := reducedDigraph (bipartiteFlowCap ex51Rel) (fs i.castSucc))
          1 bfSource bfSink (ps i.castSucc) seq ∧
        (seq step).term = bfSink ∧ (seq step).walk.IsPath ∧
        (∀ v, (ps i.castSucc v : WithTop ℝ) ≤ (seq step).price v) ∧
        (∀ v, ps i.castSucc v ≤ ps i.succ v) ∧
        (∀ v, (seq step).price v ≠ ⊤ →
          (seq step).price v = (ps i.succ v : WithTop ℝ)) ∧
        fs i.succ = (fs i.castSucc).augmentWalk P hP_nd zero_le_one hle) ∧
      BipartiteAssignment.IsPerfectMatching ex51Rel m := by
  have hex : ∃ m : Fin 3 ≃ Fin 3, BipartiteAssignment.IsPerfectMatching ex51Rel m :=
    ⟨Equiv.refl _, fun i ↦ by fin_cases i <;> decide⟩
  exact (bipartiteFlow_apc_n_phases (R := ex51Rel) rfl zero_lt_one (fun _ ↦ 0)).resolve_right
    fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hno⟩ ↦ hno hex

end Example51

end Papers.arxiv_2207_09588
