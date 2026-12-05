module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domagoj Vrgoč, "Evaluating regular path
   queries under the all-shortest paths semantics", arXiv:2204.11137,
   https://arxiv.org/abs/2204.11137. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11137.Defs
public import Papers.arxiv_2204_11137.UnlabelledBFS
public import Papers.arxiv_2204_11137.UnlabelledEnum
public import Papers.arxiv_2204_11137.LabelledBFS
public import Papers.arxiv_2204_11137.LabelledEnum
public import Papers.arxiv_2204_11137.RPQEval

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Worked Example, Non-Degenerate Witnesses, and Sharpness Results

Provides concrete instantiations and sharpness theorems accompanying Vrgoč (`arXiv:2204.11137`):

1. **Example 1 & Figure 1** (`main.tex:250-305`): `fig1Graph` and
   `example1_fig1_distances_and_dag`, verifying exact shortest distances `(0, 1, 1, 1, 2, 3)`,
   the three predecessor pointers from `(n₄, 2)` to `(n₁, 1), (n₂, 1), (n₃, 1)`, and the three
   shortest paths each to `n₄` and `n₅`.
2. **Non-degenerate joint-hypothesis witness** (`witnessGraphDB`, `witnessRegex`, `witnessNFA`,
   `rpq_headline_witness`): a cyclic 3-vertex graph database with parallel differently-labelled
   edges and a deterministic single-accepting-state automaton jointly instantiating Algorithms
   3–5 and Theorems 4–5.
3. **Sharpness of Theorem 4's unambiguity hypothesis** (`ambiguous_nfa_repeats_path`): an
   ambiguous single-accepting-state automaton causes Algorithm 4 (`alg:paths`) to emit a
   duplicate projected shortest path.
4. **Sharpness of Theorem 4's single-accepting-state hypothesis**
   (`multi_accept_unmodified_emits_nonshortest`): without the `bestDist` dictionary
   (`main.tex:454`), a deterministic 2-accepting-state automaton causes Algorithm 4 to emit a
   non-shortest path of length `2` alongside a shortest path of length `1`.
5. **Expressiveness gap of single-accepting ε-free NFAs**
   (`no_single_accept_nfa_for_epsilon_or_char`): no ε-free `FinNFA` with a single initial and
   single accepting state recognizes `L(ε + a)`, showing that the multi-accepting-state
   `bestDist` lifting (`main.tex:454`) is mathematically necessary to cover all regular
   expressions.
6. **Regular-expression-to-unambiguous-NFA exponential blow-up** (`disjComplRegex`,
   `regex_to_unambiguous_nfa_exp_blowup`): explicit family of regular expressions of AST size
   `≤ 10 n² + 1` over `Bool` such that every finite unambiguous `FinNFA` recognizing the
   language has at least `2ⁿ - 1` states, clarifying that `|q|` in Theorem 5 (`main.tex:458-461`)
   measures the size of an unambiguous automaton rather than raw regular-expression syntax size.
-/

public section

namespace Papers.arxiv_2204_11137

open Cslib

/-! ## 1. Example 1 and Figure 1 (`main.tex:250-305`) -/

/-- The 6-vertex directed graph of Example 1 and Figure 1 (`main.tex:250-305`), with vertex
coding `0 = v`, `1 = n₁`, `2 = n₂`, `3 = n₃`, `4 = n₄`, `5 = n₅`. -/
def fig1Graph : AdjGraph (Fin 6) where
  adj
    | 0 => [1, 2, 3]
    | 1 => [4]
    | 2 => [4]
    | 3 => [4]
    | 4 => [5]
    | 5 => []
  nodup u := by
    fin_cases u <;> decide

private theorem fig1_adj_0 : fig1Graph.toDigraph.Adj 0 1 ∧ fig1Graph.toDigraph.Adj 0 2 ∧
    fig1Graph.toDigraph.Adj 0 3 := by
  simp [AdjGraph.toDigraph_adj, fig1Graph]

private theorem fig1_adj_4 : fig1Graph.toDigraph.Adj 1 4 ∧ fig1Graph.toDigraph.Adj 2 4 ∧
    fig1Graph.toDigraph.Adj 3 4 ∧ fig1Graph.toDigraph.Adj 4 5 := by
  simp [AdjGraph.toDigraph_adj, fig1Graph]

private theorem fig1_adj_cases {u w : Fin 6} (h : fig1Graph.toDigraph.Adj u w) :
    (u = 0 ∧ (w = 1 ∨ w = 2 ∨ w = 3)) ∨
    ((u = 1 ∨ u = 2 ∨ u = 3) ∧ w = 4) ∨
    (u = 4 ∧ w = 5) := by
  rw [AdjGraph.toDigraph_adj] at h
  fin_cases u <;> fin_cases w <;> simp [fig1Graph] at h ⊢

private theorem fig1_path_len_ge {u w : Fin 6} (p : GPath fig1Graph.toDigraph u w) :
    (u = 0 → w = 1 ∨ w = 2 ∨ w = 3 → 1 ≤ p.length) ∧
    (u = 0 → w = 4 → 2 ≤ p.length) ∧
    (u = 0 → w = 5 → 3 ≤ p.length) := by
  cases p with
  | nil _ =>
    refine ⟨?_, ?_, ?_⟩ <;> intro h1 h2 <;> subst h1 <;> simp at h2
  | cons h1 p1 =>
    rcases fig1_adj_cases h1 with ⟨rfl, rfl | rfl | rfl⟩ | ⟨hmid, rfl⟩ | ⟨rfl, rfl⟩
    all_goals
      refine ⟨fun _ _ ↦ by simp, fun _ hw ↦ ?_, fun _ hw ↦ ?_⟩
    · cases p1 with
      | nil _ => simp at hw
      | cons _ _ => simp
    · cases p1 with
      | nil _ => simp at hw
      | cons h2 p2 =>
        rcases fig1_adj_cases h2 with ⟨h0, _⟩ | ⟨_, rfl⟩ | ⟨h0, _⟩
        · cases h0
        · cases p2 with
          | nil _ => simp at hw
          | cons _ _ => simp
        · cases h0
    · cases p1 with
      | nil _ => simp at hw
      | cons _ _ => simp
    · cases p1 with
      | nil _ => simp at hw
      | cons h2 p2 =>
        rcases fig1_adj_cases h2 with ⟨h0, _⟩ | ⟨_, rfl⟩ | ⟨h0, _⟩
        · cases h0
        · cases p2 with
          | nil _ => simp at hw
          | cons _ _ => simp
        · cases h0
    · cases p1 with
      | nil _ => simp at hw
      | cons _ _ => simp
    · cases p1 with
      | nil _ => simp at hw
      | cons h2 p2 =>
        rcases fig1_adj_cases h2 with ⟨h0, _⟩ | ⟨_, rfl⟩ | ⟨h0, _⟩
        · cases h0
        · cases p2 with
          | nil _ => simp at hw
          | cons _ _ => simp
        · cases h0
    · rcases hmid with rfl | rfl | rfl <;> simp at *
    · rcases hmid with rfl | rfl | rfl <;> simp at *
    · simp at *
    · simp at *

private theorem fig1_dist_spec :
    HasShortestGDist fig1Graph.toDigraph 0 0 0 ∧
    HasShortestGDist fig1Graph.toDigraph 0 1 1 ∧
    HasShortestGDist fig1Graph.toDigraph 0 2 1 ∧
    HasShortestGDist fig1Graph.toDigraph 0 3 1 ∧
    HasShortestGDist fig1Graph.toDigraph 0 4 2 ∧
    HasShortestGDist fig1Graph.toDigraph 0 5 3 := by
  obtain ⟨h01, h02, h03⟩ := fig1_adj_0
  obtain ⟨h14, h24, h34, h45⟩ := fig1_adj_4
  refine ⟨hasShortestGDist_self _ 0, ?_, ?_, ?_, ?_, ?_⟩
  · exact hasShortestGDist_iff.mpr
      ⟨⟨GPath.cons h01 (.nil 1), by simp⟩, fun p ↦ (fig1_path_len_ge p).1 rfl (Or.inl rfl)⟩
  · exact hasShortestGDist_iff.mpr
      ⟨⟨GPath.cons h02 (.nil 2), by simp⟩, fun p ↦ (fig1_path_len_ge p).1 rfl (Or.inr (Or.inl rfl))⟩
  · exact hasShortestGDist_iff.mpr
      ⟨⟨GPath.cons h03 (.nil 3), by simp⟩, fun p ↦ (fig1_path_len_ge p).1 rfl (Or.inr (Or.inr rfl))⟩
  · exact hasShortestGDist_iff.mpr
      ⟨⟨GPath.cons h01 (GPath.cons h14 (.nil 4)), by simp⟩,
        fun p ↦ (fig1_path_len_ge p).2.1 rfl rfl⟩
  · exact hasShortestGDist_iff.mpr
      ⟨⟨GPath.cons h01 (GPath.cons h14 (GPath.cons h45 (.nil 5))), by simp⟩,
        fun p ↦ (fig1_path_len_ge p).2.2 rfl rfl⟩

/-- **Example 1 & Figure 1** (`main.tex:250-305`): running Algorithm 2 on `fig1Graph` from `v = 0`
computes exact shortest distances `(0, 1, 1, 1, 2, 3)`, populates `prevList` of `n₄ = 4` with the
three distinct predecessors `{n₁, n₂, n₃}`, populates `prevList` of `n₅ = 5` with `{n₄}`, and
enumerates all three shortest paths to `n₄` and all three shortest paths to `n₅` without
duplicates. -/
theorem example1_fig1_distances_and_dag :
    let s := bfsRun fig1Graph 0
    let paths := alg2AllShortestPaths fig1Graph 0
    (∃ e4, s.visited 4 = some e4 ∧ e4.depth = 2 ∧ e4.preds.Nodup ∧
      (∀ p, p ∈ e4.preds ↔ p = 1 ∨ p = 2 ∨ p = 3)) ∧
    (∃ e5, s.visited 5 = some e5 ∧ e5.depth = 3 ∧ e5.preds = [4]) ∧
    paths.Nodup ∧
    [0, 1, 4] ∈ paths ∧ [0, 2, 4] ∈ paths ∧ [0, 3, 4] ∈ paths ∧
    [0, 1, 4, 5] ∈ paths ∧ [0, 2, 4, 5] ∈ paths ∧ [0, 3, 4, 5] ∈ paths := by
  obtain ⟨_, hd1, hd2, hd3, hd4, hd5⟩ := fig1_dist_spec
  obtain ⟨h01, h02, h03⟩ := fig1_adj_0
  obtain ⟨h14, h24, h34, h45⟩ := fig1_adj_4
  have h4vis : ((bfsRun fig1Graph 0).visited 4).isSome :=
    (bfsRun_visited_iff_reachable fig1Graph 0 4).mpr
      (gReachable_iff.mpr ⟨GPath.cons h01 (GPath.cons h14 (.nil 4))⟩)
  obtain ⟨e4, he4⟩ := Option.isSome_iff_exists.mp h4vis
  have hd4_eq : e4.depth = 2 :=
    hasShortestGDist_unique (bfsRun_dist fig1Graph 0 4 e4 he4) hd4
  have h5vis : ((bfsRun fig1Graph 0).visited 5).isSome :=
    (bfsRun_visited_iff_reachable fig1Graph 0 5).mpr
      (gReachable_iff.mpr ⟨GPath.cons h01 (GPath.cons h14 (GPath.cons h45 (.nil 5)))⟩)
  obtain ⟨e5, he5⟩ := Option.isSome_iff_exists.mp h5vis
  have hd5_eq : e5.depth = 3 :=
    hasShortestGDist_unique (bfsRun_dist fig1Graph 0 5 e5 he5) hd5
  have he5_preds : e5.preds = [4] := by
    have hnod := bfsRun_preds_nodup fig1Graph 0 5 e5 he5
    have hmem : ∀ p, p ∈ e5.preds ↔ p = 4 := by
      intro p
      rw [bfsRun_mem_preds_iff fig1Graph 0 5 e5 he5 p, hd5_eq]
      constructor
      · rintro ⟨hadj, _, _⟩
        rcases fig1_adj_cases hadj with ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, _⟩
        · rcases h with h | h | h <;> cases h
        · cases h
        · rfl
      · rintro rfl
        exact ⟨h45, by omega, hd4⟩
    cases hps : e5.preds with
    | nil =>
      have := (hmem 4).mpr rfl
      simp [hps] at this
    | cons x xs =>
      have hx : x = 4 := (hmem x).mp (by simp [hps])
      subst hx
      cases xs with
      | nil => rfl
      | cons y ys =>
        have hy : y = 4 := (hmem y).mp (by simp [hps])
        subst hy
        rw [hps, List.nodup_cons] at hnod
        exact absurd (List.mem_cons_self ..) hnod.1
  obtain ⟨_, hnodup, hmem_all, _, _⟩ := theorem_enum_all_shortest_paths fig1Graph 0
  have hsp4 : ∀ {w : Fin 6} (h0w : fig1Graph.toDigraph.Adj 0 w) (hw4 : fig1Graph.toDigraph.Adj w 4),
      [0, w, 4] ∈ alg2AllShortestPaths fig1Graph 0 := by
    intro w h0w hw4
    rw [hmem_all, isShortestGPathNodes_iff]
    refine ⟨4, GPath.cons h0w (GPath.cons hw4 (.nil 4)), ?_, by simp⟩
    exact isShortestGPath_iff.mpr fun q ↦ by
      simpa using hd4.le_length q
  have hsp5 : ∀ {w : Fin 6} (h0w : fig1Graph.toDigraph.Adj 0 w) (hw4 : fig1Graph.toDigraph.Adj w 4),
      [0, w, 4, 5] ∈ alg2AllShortestPaths fig1Graph 0 := by
    intro w h0w hw4
    rw [hmem_all, isShortestGPathNodes_iff]
    refine ⟨5, GPath.cons h0w (GPath.cons hw4 (GPath.cons h45 (.nil 5))), ?_, by simp⟩
    exact isShortestGPath_iff.mpr fun q ↦ by
      simpa using hd5.le_length q
  refine ⟨⟨e4, he4, hd4_eq, bfsRun_preds_nodup fig1Graph 0 4 e4 he4, fun p ↦ ?_⟩,
    ⟨e5, he5, hd5_eq, he5_preds⟩, hnodup,
    hsp4 h01 h14, hsp4 h02 h24, hsp4 h03 h34,
    hsp5 h01 h14, hsp5 h02 h24, hsp5 h03 h34⟩
  rw [bfsRun_mem_preds_iff fig1Graph 0 4 e4 he4 p, hd4_eq]
  constructor
  · rintro ⟨hadj, _, _⟩
    rcases fig1_adj_cases hadj with ⟨_, h⟩ | ⟨hp, _⟩ | ⟨_, h⟩
    · rcases h with h | h | h <;> cases h
    · exact hp
    · cases h
  · rintro (rfl | rfl | rfl)
    · exact ⟨h14, by omega, hd1⟩
    · exact ⟨h24, by omega, hd2⟩
    · exact ⟨h34, by omega, hd3⟩

/-! ## 2. Non-Degenerate Joint-Hypothesis Witness for Algorithms 3–5 & Theorems 4–5 -/

/-- A cyclic 3-vertex graph database over `Bool` featuring parallel differently-labelled edges
`(0, false, 1)` and `(0, true, 1)`, a cycle `(1, true, 0)`, edge `(1, false, 2)`, and a self-loop
`(2, false, 2)`. -/
def witnessGraphDB : GraphDB (Fin 3) Bool where
  adj
    | 0 => [(false, 1), (true, 1)]
    | 1 => [(false, 2), (true, 0)]
    | 2 => [(false, 2)]
  nodup u := by
    fin_cases u <;> decide

/-- Regular expression `(false + true) · false` over `Bool`. -/
def witnessRegex : RegularExpression Bool :=
  (RegularExpression.char false + RegularExpression.char true) * RegularExpression.char false

/-- Deterministic, unambiguous, single-accepting-state `FinNFA` recognizing `witnessRegex`. -/
def witnessNFA : FinNFA (Fin 3) Bool where
  trans
    | 0, _ => [1]
    | 1, false => [2]
    | 1, true => []
    | 2, _ => []
  nodup q a := by
    fin_cases q <;> cases a <;> decide
  start := 0
  isAccept q := q == 2

private theorem witnessNFA_accepts : witnessNFA.accepts = witnessRegex.matches' := by
  ext w
  rw [FinNFA.mem_accepts_iff_exists_path]
  have hreg : w ∈ witnessRegex.matches' ↔ w = [false, false] ∨ w = [true, false] := by
    simp only [witnessRegex, RegularExpression.matches'_mul, RegularExpression.matches'_add,
      RegularExpression.matches'_char, Language.mem_mul, Language.mem_add]
    constructor
    · rintro ⟨u, hu, v, rfl, rfl⟩
      rcases hu with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨[false], Or.inl rfl, [false], rfl, rfl⟩
      · exact ⟨[true], Or.inr rfl, [false], rfl, rfl⟩
  rw [hreg]
  constructor
  · rintro ⟨qf, hqf, ⟨p⟩⟩
    have hqf2 : qf = 2 := by simpa [witnessNFA] using hqf
    subst hqf2
    cases p with
    | cons q1 _ _ a1 w1 h1 p1 =>
      have hq1 : q1 = 1 := by simpa [witnessNFA] using h1
      subst hq1
      cases p1 with
      | cons q2 _ _ a2 w2 h2 p2 =>
        have ha2 : a2 = false ∧ q2 = 2 := by
          cases a2 with
          | false => exact ⟨rfl, by simpa [witnessNFA] using h2⟩
          | true => simp [witnessNFA] at h2
        rcases ha2 with ⟨rfl, rfl⟩
        cases p2 with
        | nil _ =>
          cases a1
          · exact Or.inl rfl
          · exact Or.inr rfl
        | cons _ _ _ a3 _ h3 _ =>
          cases a3 <;> simp [witnessNFA] at h3
  · rintro (rfl | rfl)
    · refine ⟨2, by simp [witnessNFA], ⟨.cons 1 0 2 false [false]
        (by simp [witnessNFA])
        (.cons 2 1 2 false [] (by simp [witnessNFA]) (.nil 2))⟩⟩
    · refine ⟨2, by simp [witnessNFA], ⟨.cons 1 0 2 true [false]
        (by simp [witnessNFA])
        (.cons 2 1 2 false [] (by simp [witnessNFA]) (.nil 2))⟩⟩

/-- **Unconditional non-degenerate joint-hypothesis witness** for Algorithms 3–5 and Theorems 4–5:
on `witnessGraphDB`, `witnessNFA` is deterministic, unambiguous, single-accepting, and recognizes
`witnessRegex`; vertex `2 ∈ ⟦q⟧_G` has two distinct parallel shortest matching paths
`0 —false→ 1 —false→ 2` and `0 —true→ 1 —false→ 2`, both emitted by Algorithm 4 (`alg4SinglePaths`)
and counted accurately as `2` by Algorithm 5 (`alg5SingleCount`). -/
theorem rpq_headline_witness :
    let q : RPQ (Fin 3) Bool := ⟨0, witnessRegex⟩
    let s1 : LPathSeq (Fin 3) Bool := ⟨0, [(false, 1), (false, 2)]⟩
    let s2 : LPathSeq (Fin 3) Bool := ⟨0, [(true, 1), (false, 2)]⟩
    witnessNFA.IsDeterministic ∧
    witnessNFA.IsUnambiguous ∧
    witnessNFA.HasSingleAccept 2 ∧
    witnessNFA.accepts = q.regex.matches' ∧
    (2 : Fin 3) ∈ rpqEval witnessGraphDB.toLTS q ∧
    s1 ≠ s2 ∧
    s1 ∈ alg4SinglePaths witnessGraphDB witnessNFA q 2 ∧
    s2 ∈ alg4SinglePaths witnessGraphDB witnessNFA q 2 ∧
    alg5SingleCount witnessGraphDB witnessNFA q 2 2 = 2 := by
  have hdet : witnessNFA.IsDeterministic := by
    rw [FinNFA.isDeterministic_iff]
    intro q a
    fin_cases q <;> cases a <;> decide
  have hunamb : witnessNFA.IsUnambiguous := hdet.isUnambiguous
  have hsingle : witnessNFA.HasSingleAccept 2 := by
    rw [FinNFA.hasSingleAccept_iff]
    intro q
    simp [witnessNFA]
  have hacc : witnessNFA.accepts = witnessRegex.matches' := witnessNFA_accepts
  have hlen2 : ∀ {w : List Bool}, w ∈ witnessRegex.matches' → w.length = 2 := by
    intro w hw
    rw [← hacc, FinNFA.mem_accepts_iff_exists_path] at hw
    obtain ⟨qf, hqf, ⟨p⟩⟩ := hw
    have hqf2 : qf = 2 := by simpa [witnessNFA] using hqf
    subst hqf2
    cases p with
    | cons q1 _ _ a1 w1 h1 p1 =>
      have hq1 : q1 = 1 := by simpa [witnessNFA] using h1
      subst hq1
      cases p1 with
      | cons q2 _ _ a2 w2 h2 p2 =>
        have ha2 : a2 = false ∧ q2 = 2 := by
          cases a2 with
          | false => exact ⟨rfl, by simpa [witnessNFA] using h2⟩
          | true => simp [witnessNFA] at h2
        rcases ha2 with ⟨rfl, rfl⟩
        cases p2 with
        | nil _ => rfl
        | cons _ _ _ a3 _ h3 _ =>
          cases a3 <;> simp [witnessNFA] at h3
  have ht01f : witnessGraphDB.toLTS.Tr 0 false 1 := by
    simp [GraphDB.toLTS_tr, witnessGraphDB]
  have ht01t : witnessGraphDB.toLTS.Tr 0 true 1 := by
    simp [GraphDB.toLTS_tr, witnessGraphDB]
  have ht12f : witnessGraphDB.toLTS.Tr 1 false 2 := by
    simp [GraphDB.toLTS_tr, witnessGraphDB]
  let p1 : LPath witnessGraphDB.toLTS 0 2 :=
    LPath.cons false ht01f (LPath.cons false ht12f (.nil 2))
  let p2 : LPath witnessGraphDB.toLTS 0 2 :=
    LPath.cons true ht01t (LPath.cons false ht12f (.nil 2))
  have hp1_match : p1.label ∈ witnessRegex.matches' := by
    rw [← hacc, FinNFA.mem_accepts_iff_exists_path]
    exact ⟨2, by simp [witnessNFA], ⟨.cons 1 0 2 false [false]
      (by simp [witnessNFA])
      (.cons 2 1 2 false [] (by simp [witnessNFA]) (.nil 2))⟩⟩
  have hp2_match : p2.label ∈ witnessRegex.matches' := by
    rw [← hacc, FinNFA.mem_accepts_iff_exists_path]
    exact ⟨2, by simp [witnessNFA], ⟨.cons 1 0 2 true [false]
      (by simp [witnessNFA])
      (.cons 2 1 2 false [] (by simp [witnessNFA]) (.nil 2))⟩⟩
  have hp1_short : IsShortestMatchingPath witnessGraphDB.toLTS witnessRegex.matches' p1 := by
    rw [isShortestMatchingPath_iff]
    refine ⟨hp1_match, fun p' hp' ↦ ?_⟩
    have hle := hlen2 hp'
    rw [LPath.label_length] at hle
    simp [p1, hle]
  have hp2_short : IsShortestMatchingPath witnessGraphDB.toLTS witnessRegex.matches' p2 := by
    rw [isShortestMatchingPath_iff]
    refine ⟨hp2_match, fun p' hp' ↦ ?_⟩
    have hle := hlen2 hp'
    rw [LPath.label_length] at hle
    simp [p2, hle]
  obtain ⟨_, _, hmem4, _, _⟩ :=
    theorem_rpq_all_shortest_correct witnessGraphDB witnessNFA ⟨0, witnessRegex⟩ 2 hacc hunamb
      hsingle
  obtain ⟨_, _, hcnt5⟩ :=
    alg5_correct witnessGraphDB witnessNFA ⟨0, witnessRegex⟩ 2 hacc hunamb hsingle
  obtain ⟨cpaths, hcnodup, hclen, hcmem⟩ := hcnt5 2
  have hsub_eq : ∀ s, s ∈ cpaths ↔
      s = ⟨0, [(false, 1), (false, 2)]⟩ ∨ s = ⟨0, [(true, 1), (false, 2)]⟩ := by
    intro s
    rw [hcmem s]
    constructor
    · rintro ⟨p, hsp, rfl⟩
      obtain ⟨hpL, _⟩ := isShortestMatchingPath_iff.mp hsp
      have hplen : p.length = 2 := by rw [← LPath.label_length]; exact hlen2 hpL
      cases p with
      | cons a1 h1 q1 =>
        cases q1 with
        | nil _ => simp at hplen
        | cons a2 h2 q2 =>
          cases q2 with
          | nil _ =>
            rw [GraphDB.toLTS_tr] at h1 h2
            simp only [witnessGraphDB, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
              at h1
            rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simp only [witnessGraphDB, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
                at h2
              rcases h2 with ⟨rfl, _⟩ | ⟨_, hbad⟩
              · exact Or.inl (by simp [LPathSeq.ext_iff])
              · cases hbad
            · simp only [witnessGraphDB, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
                at h2
              rcases h2 with ⟨rfl, _⟩ | ⟨_, hbad⟩
              · exact Or.inr (by simp [LPathSeq.ext_iff])
              · cases hbad
          | cons _ _ _ => simp at hplen
    · rintro (rfl | rfl)
      · exact ⟨p1, hp1_short, by simp [p1, LPathSeq.ext_iff]⟩
      · exact ⟨p2, hp2_short, by simp [p2, LPathSeq.ext_iff]⟩
  have hcnt2 : cpaths.length = 2 := by
    have hperm : cpaths.Perm [⟨0, [(false, 1), (false, 2)]⟩, ⟨0, [(true, 1), (false, 2)]⟩] := by
      refine (List.perm_ext_iff_of_nodup hcnodup (by simp [LPathSeq.ext_iff])).mpr fun s ↦ ?_
      simpa using hsub_eq s
    simpa using hperm.length_eq
  refine ⟨hdet, hunamb, hsingle, hacc, mem_rpqEval_iff.mpr ⟨p1, hp1_match⟩,
    by simp [LPathSeq.ext_iff],
    (hmem4 _).mpr (isShortestMatchingPathSeq_iff.mpr ⟨2, p1, hp1_short,
      by simp [p1, LPathSeq.ext_iff]⟩),
    (hmem4 _).mpr (isShortestMatchingPathSeq_iff.mpr ⟨2, p2, hp2_short,
      by simp [p2, LPathSeq.ext_iff]⟩),
    by rw [← hclen, hcnt2]⟩

/-! ## 3. Sharpness of Theorem 4's Unambiguity Hypothesis (`main.tex:441-448`) -/

private theorem not_nodup_map_of_ne_of_eq {α β : Type*} {f : α → β} {l : List α}
    {x y : α} (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y) (hfeq : f x = f y) :
    ¬ (l.map f).Nodup := by
  induction l with
  | nil => cases hx
  | cons a as ih =>
    rw [List.map_cons, List.nodup_cons]
    rintro ⟨hnotmem, hnod⟩
    simp only [List.mem_cons] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact hne rfl
    · exact hnotmem (List.mem_map.mpr ⟨y, hy, hfeq.symm⟩)
    · exact hnotmem (List.mem_map.mpr ⟨x, hx, hfeq⟩)
    · exact ih hx hy hnod

/-- A 3-vertex chain `0 —()→ 1 —()→ 2` over `Unit`. -/
def ambGraph : GraphDB (Fin 3) Unit where
  adj
    | 0 => [((), 1)]
    | 1 => [((), 2)]
    | 2 => []
  nodup u := by fin_cases u <;> decide

/-- Regular expression `() · ()` matching only the length-2 word `[(), ()]`. -/
def ambRegex : RegularExpression Unit :=
  RegularExpression.char () * RegularExpression.char ()

/-- An ambiguous single-accepting-state `FinNFA` recognizing `ambRegex` via two parallel runs
`0 → 1 → 3` and `0 → 2 → 3`. -/
def ambNFA : FinNFA (Fin 4) Unit where
  trans
    | 0, () => [1, 2]
    | 1, () => [3]
    | 2, () => [3]
    | 3, () => []
  nodup q a := by cases a; fin_cases q <;> decide
  start := 0
  isAccept q := q == 3

/-- **Sharpness of Theorem 4 (unambiguity)**: `ambNFA` has a single accepting state `3` and
recognizes `ambRegex`, yet is ambiguous (`¬ ambNFA.IsUnambiguous`), causing Algorithm 4
(`alg4SinglePaths`) to emit the unique shortest path `0 —()→ 1 —()→ 2` more than once
(`¬ (alg4SinglePaths ...).Nodup`). -/
theorem ambiguous_nfa_repeats_path :
    let q : RPQ (Fin 3) Unit := ⟨0, ambRegex⟩
    ambNFA.HasSingleAccept 3 ∧
    ambNFA.accepts = q.regex.matches' ∧
    ¬ ambNFA.IsUnambiguous ∧
    ¬ (alg4SinglePaths ambGraph ambNFA q 3).Nodup := by
  have hsingle : ambNFA.HasSingleAccept 3 := by
    rw [FinNFA.hasSingleAccept_iff]; intro q; simp [ambNFA]
  let hr1 : ambNFA.toMathlibNFA.Path 0 3 [(), ()] :=
    .cons 1 0 3 () [()] (by simp [ambNFA])
      (.cons 3 1 3 () [] (by simp [ambNFA]) (.nil 3))
  let hr2 : ambNFA.toMathlibNFA.Path 0 3 [(), ()] :=
    .cons 2 0 3 () [()] (by simp [ambNFA])
      (.cons 3 2 3 () [] (by simp [ambNFA]) (.nil 3))
  have hacc : ambNFA.accepts = ambRegex.matches' := by
    ext w
    rw [FinNFA.mem_accepts_iff_exists_path]
    have hreg : w ∈ ambRegex.matches' ↔ w = [(), ()] := by
      simp [ambRegex, Language.mem_mul, eq_comm]
    rw [hreg]
    constructor
    · rintro ⟨qf, hqf, ⟨p⟩⟩
      have hqf3 : qf = 3 := by simpa [ambNFA] using hqf
      subst hqf3
      cases p with
      | cons q1 _ _ a1 w1 h1 p1 =>
        have hq1 : q1 = 1 ∨ q1 = 2 := by
          cases a1; simpa [ambNFA] using h1
        rcases hq1 with rfl | rfl <;>
          cases p1 with
          | cons q2 _ _ a2 w2 h2 p2 =>
            have hq2 : q2 = 3 := by cases a2; simpa [ambNFA] using h2
            subst hq2
            cases p2 with
            | nil _ => cases a1; cases a2; rfl
            | cons _ _ _ a3 _ h3 _ => cases a3; simp [ambNFA] at h3
    · rintro rfl
      exact ⟨3, by simp [ambNFA], ⟨hr1⟩⟩
  have hnot_unamb : ¬ ambNFA.IsUnambiguous := by
    rw [FinNFA.isUnambiguous_iff]
    intro h
    have hsub := h [(), ()]
    let run1 : ambNFA.AcceptingRun [(), ()] := ⟨⟨3, by simp [ambNFA]⟩, hr1⟩
    let run2 : ambNFA.AcceptingRun [(), ()] := ⟨⟨3, by simp [ambNFA]⟩, hr2⟩
    have heq : run1 = run2 := hsub.elim run1 run2
    have hpeq : hr1 = hr2 := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
    dsimp only [hr1, hr2] at hpeq
    injection hpeq with hstate
    cases hstate
  refine ⟨hsingle, hacc, hnot_unamb, ?_⟩
  let q : RPQ (Fin 3) Unit := ⟨0, ambRegex⟩
  have ht01 : ambGraph.toLTS.Tr 0 () 1 := by simp [GraphDB.toLTS_tr, ambGraph]
  have ht12 : ambGraph.toLTS.Tr 1 () 2 := by simp [GraphDB.toLTS_tr, ambGraph]
  let pg : LPath ambGraph.toLTS 0 2 := LPath.cons () ht01 (LPath.cons () ht12 (.nil 2))
  let pp1 : LPath (productGraph ambGraph ambNFA).toLTS (0, 0) (2, 3) := liftProductPath pg hr1
  let pp2 : LPath (productGraph ambGraph ambNFA).toLTS (0, 0) (2, 3) := liftProductPath pg hr2
  have hlen_ge : ∀ p : LPath (productGraph ambGraph ambNFA).toLTS (0, 0) (2, 3), 2 ≤ p.length := by
    intro p
    have hw : (projectProductPath p).label ∈ ambRegex.matches' := by
      rw [← hacc, FinNFA.mem_accepts_iff_exists_path]
      exact ⟨3, by simp [ambNFA], ⟨productPathRun p⟩⟩
    have hEq : (projectProductPath p).label = [(), ()] := by
      simpa [ambRegex, Language.mem_mul, eq_comm] using hw
    have hl := congrArg List.length hEq
    rw [LPath.label_length, projectProductPath_length] at hl
    simp at hl
    omega
  have hp1_proj : projectProductPath pp1 = pg :=
    project_liftProductPath pg (hr1 : ambNFA.toMathlibNFA.Path 0 3 pg.label)
  have hp2_proj : projectProductPath pp2 = pg :=
    project_liftProductPath pg (hr2 : ambNFA.toMathlibNFA.Path 0 3 pg.label)
  have hsp1 : IsShortestLPath (productGraph ambGraph ambNFA).toLTS pp1 :=
    isShortestLPath_iff.mpr fun p' ↦ by
      have : pp1.length = 2 := by
        rw [← projectProductPath_length, hp1_proj]; simp [pg]
      rw [this]; exact hlen_ge p'
  have hsp2 : IsShortestLPath (productGraph ambGraph ambNFA).toLTS pp2 :=
    isShortestLPath_iff.mpr fun p' ↦ by
      have : pp2.length = 2 := by
        rw [← projectProductPath_length, hp2_proj]; simp [pg]
      rw [this]; exact hlen_ge p'
  let s := lBfsRun (productGraph ambGraph ambNFA) (0, 0)
  let distOf : (Fin 3 × Fin 4) → ℕ :=
    fun x ↦ match s.visited x with | some e => e.depth | none => 0
  let predsOf : (Fin 3 × Fin 4) → List (Unit × (Fin 3 × Fin 4)) :=
    fun x ↦ match s.visited x with | some e => e.preds | none => []
  have hdag : IsShortestLPathDag (productGraph ambGraph ambNFA).toLTS (0, 0)
      (fun u ↦ (s.visited u).isSome = true) distOf predsOf := by
    convert isShortestLPathDag_lBfsRun (productGraph ambGraph ambNFA) (0, 0) using 1
    · funext u; dsimp only [distOf, s]
      cases (lBfsRun (productGraph ambGraph ambNFA) (0, 0)).visited u <;> rfl
    · funext u; dsimp only [predsOf, s]
      cases (lBfsRun (productGraph ambGraph ambNFA) (0, 0)).visited u <;> rfl
  have hreach_all : ∀ u, LReachable (productGraph ambGraph ambNFA).toLTS (0, 0) u →
      (s.visited u).isSome = true :=
    fun u hu ↦ (lBfsRun_visited_iff_reachable (productGraph ambGraph ambNFA) (0, 0) u).mpr hu
  have ht_mem : ((2 : Fin 3), (3 : Fin 4)) ∈ alg4SingleTargets ambGraph ambNFA q 3 := by
    rw [alg4SingleTargets_eq, List.mem_filter, lBfsRun_mem_reachedList_iff]
    exact ⟨lReachable_iff.mpr ⟨pp1⟩, by simp⟩
  have hvis23 : (s.visited (2, 3)).isSome = true := hreach_all (2, 3) (lReachable_iff.mpr ⟨pp1⟩)
  have hmem_raw : ∀ p : LPath (productGraph ambGraph ambNFA).toLTS (0, 0) (2, 3),
      IsShortestLPath (productGraph ambGraph ambNFA).toLTS p →
      p.toSeq ∈ lSmartEnumRemaining (0, 0) distOf predsOf
        (lSmartEnumInit (alg4SingleTargets ambGraph ambNFA q 3)) := by
    intro p hsp
    rw [lSmartEnumRemaining_init, List.mem_flatMap]
    refine ⟨(2, 3), ht_mem, ?_⟩
    have hspec := lDagPathsAux_spec hdag hreach_all (distOf (2, 3)) (2, 3) [] hvis23 rfl
    exact (hspec.2 p.toSeq).mpr ⟨p, hsp, LPathSeq.ext (by simp) (by simp)⟩
  have hne : pp1.toSeq ≠ pp2.toSeq := by
    intro hEq
    have hp := LPath.toSeq_injective hEq
    have hsig : (⟨projectProductPath pp1, productPathRun pp1⟩ :
        Σ p' : LPath ambGraph.toLTS 0 2, ambNFA.toMathlibNFA.Path 0 3 p'.label) =
        ⟨projectProductPath pp2, productPathRun pp2⟩ := by
      rw [hp]
    rw [run_liftProductPath pg hr1, run_liftProductPath pg hr2] at hsig
    have hhr : hr1 = hr2 := eq_of_heq (Sigma.mk.inj_iff.mp hsig).2
    dsimp only [hr1, hr2] at hhr
    injection hhr with hst
    cases hst
  have hproj_eq : projectLPathSeq pp1.toSeq = projectLPathSeq pp2.toSeq := by
    rw [← projectProductPath_toSeq, ← projectProductPath_toSeq, hp1_proj, hp2_proj]
  have hraw_eq : alg4SinglePaths ambGraph ambNFA q 3 =
      (lSmartEnumRemaining (0, 0) distOf predsOf
        (lSmartEnumInit (alg4SingleTargets ambGraph ambNFA q 3))).map projectLPathSeq := by
    rw [alg4SinglePaths_eq, alg4EnumPaths_eq]
    congr 2
    · funext x
      rw [show (q.source, ambNFA.start) = ((0 : Fin 3), (0 : Fin 4)) from rfl]
      dsimp only [distOf, s]
      cases (lBfsRun (productGraph ambGraph ambNFA) (0, 0)).visited x <;> rfl
    · funext x
      rw [show (q.source, ambNFA.start) = ((0 : Fin 3), (0 : Fin 4)) from rfl]
      dsimp only [predsOf, s]
      cases (lBfsRun (productGraph ambGraph ambNFA) (0, 0)).visited x <;> rfl
  rw [hraw_eq]
  exact not_nodup_map_of_ne_of_eq (hmem_raw pp1 hsp1) (hmem_raw pp2 hsp2) hne hproj_eq

/-! ## 4. Sharpness of Single-Accepting-State Assumption (`main.tex:447`, `main.tex:454`) -/

/-- A 2-vertex graph database with edge `0 —false→ 1` and self-loop `0 —true→ 0`. -/
def maGraph : GraphDB (Fin 2) Bool where
  adj
    | 0 => [(false, 1), (true, 0)]
    | 1 => []
  nodup u := by fin_cases u <;> decide

/-- Regular expression `false + true · false`. -/
def maRegex : RegularExpression Bool :=
  RegularExpression.char false + (RegularExpression.char true * RegularExpression.char false)

/-- A deterministic (hence unambiguous) 2-accepting-state `FinNFA` recognizing `maRegex`, with
accepting states `1` (for `[false]`) and `3` (for `[true, false]`). -/
def maNFA : FinNFA (Fin 4) Bool where
  trans
    | 0, false => [1]
    | 0, true => [2]
    | 1, _ => []
    | 2, false => [3]
    | 2, true => []
    | 3, _ => []
  nodup q a := by fin_cases q <;> cases a <;> decide
  start := 0
  isAccept q := (q == 1) || (q == 3)

/-- **Sharpness of Theorem 4 (single accepting state) & necessity of `bestDist`**:
`maNFA` is deterministic (hence unambiguous) and recognizes `maRegex`, with two accepting states
`1` and `3`. Without the `bestDist` dictionary filter (`main.tex:454`), selecting all reachable
accepting product nodes emits the length-2 path `0 —true→ 0 —false→ 1`, which is NOT a shortest
matching path to `1` (since `0 —false→ 1` has length `1`). -/
theorem multi_accept_unmodified_emits_nonshortest :
    let q : RPQ (Fin 2) Bool := ⟨0, maRegex⟩
    let unmodifiedTargets :=
      (lBfsReachedList (alg4BfsState maGraph maNFA q)).filter fun x ↦ maNFA.isAccept x.2
    let sLong : LPathSeq (Fin 2) Bool := ⟨0, [(true, 0), (false, 1)]⟩
    maNFA.IsDeterministic ∧
    maNFA.IsUnambiguous ∧
    maNFA.accepts = q.regex.matches' ∧
    sLong ∈ alg4EnumPaths maGraph maNFA q unmodifiedTargets ∧
    ¬ IsShortestMatchingPathSeq maGraph.toLTS q.regex.matches' 0 sLong ∧
    sLong ∉ alg4MultiPaths maGraph maNFA q := by
  have hdet : maNFA.IsDeterministic := by
    rw [FinNFA.isDeterministic_iff]; intro q a; fin_cases q <;> cases a <;> decide
  have hunamb : maNFA.IsUnambiguous := hdet.isUnambiguous
  have hacc : maNFA.accepts = maRegex.matches' := by
    ext w
    rw [FinNFA.mem_accepts_iff_exists_path]
    have hreg : w ∈ maRegex.matches' ↔ w = [false] ∨ w = [true, false] := by
      simp [maRegex, Language.mem_add, Language.mem_mul, eq_comm]
    rw [hreg]
    constructor
    · rintro ⟨qf, hqf, ⟨p⟩⟩
      have hqf13 : qf = 1 ∨ qf = 3 := by simpa [maNFA] using hqf
      cases p with
      | nil _ => rcases hqf13 with h | h <;> cases h
      | cons q1 _ _ a1 w1 h1 p1 =>
        cases a1
        · have hq1 : q1 = 1 := by simpa [maNFA] using h1
          subst hq1
          cases p1 with
          | nil _ => exact Or.inl rfl
          | cons _ _ _ a2 _ h2 _ => cases a2 <;> simp [maNFA] at h2
        · have hq1 : q1 = 2 := by simpa [maNFA] using h1
          subst hq1
          cases p1 with
          | nil _ => rcases hqf13 with h | h <;> cases h
          | cons q2 _ _ a2 w2 h2 p2 =>
            cases a2
            · have hq2 : q2 = 3 := by simpa [maNFA] using h2
              subst hq2
              cases p2 with
              | nil _ => exact Or.inr rfl
              | cons _ _ _ a3 _ h3 _ => cases a3 <;> simp [maNFA] at h3
            · simp [maNFA] at h2
    · rintro (rfl | rfl)
      · exact ⟨1, by simp [maNFA], ⟨.cons 1 0 1 false []
          (by simp [maNFA]) (.nil 1)⟩⟩
      · exact ⟨3, by simp [maNFA], ⟨.cons 2 0 3 true [false]
          (by simp [maNFA])
          (.cons 3 2 3 false [] (by simp [maNFA]) (.nil 3))⟩⟩
  let q : RPQ (Fin 2) Bool := ⟨0, maRegex⟩
  let unmodifiedTargets :=
    (lBfsReachedList (alg4BfsState maGraph maNFA q)).filter fun x ↦ maNFA.isAccept x.2
  have ht01f : maGraph.toLTS.Tr 0 false 1 := by simp [GraphDB.toLTS_tr, maGraph]
  have ht00t : maGraph.toLTS.Tr 0 true 0 := by simp [GraphDB.toLTS_tr, maGraph]
  let pShort : LPath maGraph.toLTS 0 1 := LPath.cons false ht01f (.nil 1)
  let pLong : LPath maGraph.toLTS 0 1 := LPath.cons true ht00t (LPath.cons false ht01f (.nil 1))
  let rLong : maNFA.toMathlibNFA.Path 0 3 pLong.label :=
    .cons 2 0 3 true [false] (by simp [maNFA])
      (.cons 3 2 3 false [] (by simp [maNFA]) (.nil 3))
  let ppLong : LPath (productGraph maGraph maNFA).toLTS (0, 0) (1, 3) :=
    liftProductPath pLong rLong
  have hma_run3 : ∀ {w : List Bool}, maNFA.toMathlibNFA.Path 0 3 w → w = [true, false] := by
    intro w r
    cases r with
    | cons q1 _ _ a1 w1 h1 r1 =>
      cases a1
      · have hq1 : q1 = 1 := by simpa [maNFA] using h1
        subst hq1
        cases r1 with
        | cons _ _ _ a2 _ h2 _ => cases a2 <;> simp [maNFA] at h2
      · have hq1 : q1 = 2 := by simpa [maNFA] using h1
        subst hq1
        cases r1 with
        | cons q2 _ _ a2 w2 h2 r2 =>
          cases a2
          · have hq2 : q2 = 3 := by simpa [maNFA] using h2
            subst hq2
            cases r2 with
            | nil _ => rfl
            | cons _ _ _ a3 _ h3 _ => cases a3 <;> simp [maNFA] at h3
          · simp [maNFA] at h2
  have hppLong_short : IsShortestLPath (productGraph maGraph maNFA).toLTS ppLong := by
    rw [isShortestLPath_iff]
    intro p'
    have hlen_pp : ppLong.length = 2 := by
      rw [← projectProductPath_length, project_liftProductPath]; simp [pLong]
    have hw := hma_run3 (productPathRun p')
    have hlen_p' : p'.length = 2 := by
      have := congrArg List.length hw
      rw [LPath.label_length, projectProductPath_length] at this
      simpa using this
    omega
  have hnot_short : ¬ IsShortestMatchingPathSeq maGraph.toLTS q.regex.matches' 0
      ⟨0, [(true, 0), (false, 1)]⟩ := by
    rw [isShortestMatchingPathSeq_iff]
    rintro ⟨v', p, hsp, hseq⟩
    have hv' : v' = 1 := by
      have := congrArg LPathSeq.target hseq
      rw [LPath.toSeq_target] at this
      simpa using this
    subst hv'
    have hplen : p.length = 2 := by
      have := congrArg LPathSeq.length hseq
      rw [LPath.toSeq_length] at this
      simpa using this
    have hle := (isShortestMatchingPath_iff.mp hsp).2 pShort
      (by simp [q, pShort, maRegex, Language.mem_add])
    simp [pShort, hplen] at hle
  have hnot_multi : ⟨0, [(true, 0), (false, 1)]⟩ ∉ alg4MultiPaths maGraph maNFA q := by
    obtain ⟨_, _, hmem, _, _⟩ := theorem_rpq_all_shortest_multi_accept maGraph maNFA q hacc hunamb
    exact (hmem _).not.mpr hnot_short
  refine ⟨hdet, hunamb, hacc, ?_, hnot_short, hnot_multi⟩
  let s := lBfsRun (productGraph maGraph maNFA) (0, 0)
  let distOf : (Fin 2 × Fin 4) → ℕ :=
    fun x ↦ match s.visited x with | some e => e.depth | none => 0
  let predsOf : (Fin 2 × Fin 4) → List (Bool × (Fin 2 × Fin 4)) :=
    fun x ↦ match s.visited x with | some e => e.preds | none => []
  have hdag : IsShortestLPathDag (productGraph maGraph maNFA).toLTS (0, 0)
      (fun u ↦ (s.visited u).isSome = true) distOf predsOf := by
    convert isShortestLPathDag_lBfsRun (productGraph maGraph maNFA) (0, 0) using 1
    · funext u; dsimp only [distOf, s]
      cases (lBfsRun (productGraph maGraph maNFA) (0, 0)).visited u <;> rfl
    · funext u; dsimp only [predsOf, s]
      cases (lBfsRun (productGraph maGraph maNFA) (0, 0)).visited u <;> rfl
  have hreach_all : ∀ u, LReachable (productGraph maGraph maNFA).toLTS (0, 0) u →
      (s.visited u).isSome = true :=
    fun u hu ↦ (lBfsRun_visited_iff_reachable (productGraph maGraph maNFA) (0, 0) u).mpr hu
  have ht_mem : ((1 : Fin 2), (3 : Fin 4)) ∈ unmodifiedTargets := by
    dsimp only [unmodifiedTargets]
    rw [alg4BfsState_eq, List.mem_filter, lBfsRun_mem_reachedList_iff]
    exact ⟨lReachable_iff.mpr ⟨ppLong⟩, by simp [maNFA]⟩
  have hvis13 : (s.visited (1, 3)).isSome = true := hreach_all (1, 3) (lReachable_iff.mpr ⟨ppLong⟩)
  have hmem_raw : ppLong.toSeq ∈ lSmartEnumRemaining (0, 0) distOf predsOf
      (lSmartEnumInit unmodifiedTargets) := by
    rw [lSmartEnumRemaining_init, List.mem_flatMap]
    refine ⟨(1, 3), ht_mem, ?_⟩
    have hspec := lDagPathsAux_spec hdag hreach_all (distOf (1, 3)) (1, 3) [] hvis13 rfl
    exact (hspec.2 ppLong.toSeq).mpr ⟨ppLong, hppLong_short, LPathSeq.ext (by simp) (by simp)⟩
  have henum_eq : alg4EnumPaths maGraph maNFA q unmodifiedTargets =
      (lSmartEnumRemaining (0, 0) distOf predsOf (lSmartEnumInit unmodifiedTargets)).map
        projectLPathSeq := by
    rw [alg4EnumPaths_eq]
    congr 2
    · funext x
      rw [show (q.source, maNFA.start) = ((0 : Fin 2), (0 : Fin 4)) from rfl]
      dsimp only [distOf, s]
      cases (lBfsRun (productGraph maGraph maNFA) (0, 0)).visited x <;> rfl
    · funext x
      rw [show (q.source, maNFA.start) = ((0 : Fin 2), (0 : Fin 4)) from rfl]
      dsimp only [predsOf, s]
      cases (lBfsRun (productGraph maGraph maNFA) (0, 0)).visited x <;> rfl
  rw [henum_eq, List.mem_map]
  refine ⟨ppLong.toSeq, hmem_raw, ?_⟩
  rw [← projectProductPath_toSeq, project_liftProductPath]
  simp [pLong, LPathSeq.ext_iff]

/-! ## 5. Expressiveness Gap of Single-Accepting ε-Free NFAs (`main.tex:350, 454`) -/

private def nfaPathAppend {Q α : Type*} {M : NFA α Q} {s t u : Q} {w₁ w₂ : List α} :
    M.Path s t w₁ → M.Path t u w₂ → M.Path s u (w₁ ++ w₂)
  | .nil _, p₂ => p₂
  | .cons _ _ _ a _ h p₁, p₂ => .cons _ _ _ a _ h (nfaPathAppend p₁ p₂)

/-- **Expressiveness gap of single-initial, single-accepting ε-free NFAs**: no ε-free `FinNFA`
with a single initial state `A.start` and a single accepting state `qF` recognizes the regular
language `L(ε + a) = {ε, a}`. Hence the multi-accepting-state `bestDist` lifting (`main.tex:454`)
is strictly necessary to cover all regular expressions without ε-transitions. -/
theorem no_single_accept_nfa_for_epsilon_or_char {Q α : Type*} (a : α) :
    ¬ ∃ (A : FinNFA Q α) (qF : Q),
      A.HasSingleAccept qF ∧
      A.accepts = (RegularExpression.epsilon + RegularExpression.char a).matches' := by
  rintro ⟨A, qF, hsingle, hacc⟩
  have hsing := (FinNFA.hasSingleAccept_iff A qF).mp hsingle
  have hnil_mem : ([] : List α) ∈ A.accepts := by
    rw [hacc]; simp [Language.mem_add, Language.mem_one]
  rw [FinNFA.mem_accepts_iff_exists_path] at hnil_mem
  obtain ⟨qf₀, hqf₀, ⟨p₀⟩⟩ := hnil_mem
  have hqf₀_eq : qf₀ = qF := (hsing qf₀).mp hqf₀
  subst hqf₀_eq
  cases p₀ with
  | nil _ =>
    have ha_mem : [a] ∈ A.accepts := by
      rw [hacc]; simp [Language.mem_add]
    rw [FinNFA.mem_accepts_iff_exists_path] at ha_mem
    obtain ⟨qf₁, hqf₁, ⟨p₁⟩⟩ := ha_mem
    have hqf₁_eq : qf₁ = A.start := (hsing qf₁).mp hqf₁
    subst hqf₁_eq
    have haa_mem : [a, a] ∈ A.accepts := by
      rw [FinNFA.mem_accepts_iff_exists_path]
      exact ⟨A.start, hqf₀, ⟨nfaPathAppend p₁ p₁⟩⟩
    rw [hacc] at haa_mem
    simp [Language.mem_add, Language.mem_one] at haa_mem

/-! ## 6. Exponential Regular-Expression-to-Unambiguous-NFA Lower Bound (`main.tex:451, 458`) -/

/-- AST node count of a `RegularExpression α`. -/
def regexSize {α : Type*} : RegularExpression α → ℕ
  | .zero => 1
  | .epsilon => 1
  | .char _ => 1
  | .plus r₁ r₂ => 1 + regexSize r₁ + regexSize r₂
  | .comp r₁ r₂ => 1 + regexSize r₁ + regexSize r₂
  | .star r => 1 + regexSize r

/-- Wildcard expression `false + true` matching any single Boolean symbol. -/
def anyBit : RegularExpression Bool :=
  RegularExpression.char false + RegularExpression.char true

/-- Expression matching all Boolean words of exact length `k`. -/
def anyLen : ℕ → RegularExpression Bool
  | 0 => RegularExpression.epsilon
  | k + 1 => anyBit * anyLen k

/-- Expression matching length-`2n` words `u ++ v` (`|u| = |v| = n`) with `u[i] = v[i] = true`. -/
def hitAtRegex (n i : ℕ) : RegularExpression Bool :=
  anyLen i * RegularExpression.char true * anyLen (n - 1) *
    RegularExpression.char true * anyLen (n - 1 - i)

private def disjComplAux (n : ℕ) : ℕ → RegularExpression Bool
  | 0 => RegularExpression.zero
  | k + 1 => disjComplAux n k + hitAtRegex n k

/-- Explicit quadratic-size regular expression family `disjComplRegex n` over `Bool` recognizing
`Lₙ = { u ++ v | |u| = |v| = n ∧ ∃ i < n, u[i] = true ∧ v[i] = true }`. -/
def disjComplRegex (n : ℕ) : RegularExpression Bool :=
  disjComplAux n n

private theorem regexSize_anyLen (k : ℕ) : regexSize (anyLen k) = 4 * k + 1 := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp [anyLen, anyBit, regexSize, ih]
    omega

/-- Quadratic AST-size upper bound: `regexSize (disjComplRegex n) ≤ 10 n² + 1`. -/
theorem regexSize_disjComplRegex_le (n : ℕ) : regexSize (disjComplRegex n) ≤ 10 * n ^ 2 + 1 := by
  cases n with
  | zero => simp [disjComplRegex, disjComplAux, regexSize]
  | succ m =>
    have hhit_exact : ∀ j < m + 1, regexSize (hitAtRegex (m + 1) j) = 8 * (m + 1) + 1 := by
      intro j hj
      simp only [hitAtRegex, regexSize, regexSize_anyLen]
      omega
    have haux_exact : ∀ k ≤ m + 1,
        regexSize (disjComplAux (m + 1) k) = k * (8 * (m + 1) + 2) + 1 := by
      intro k
      induction k with
      | zero => intro _; simp [disjComplAux, regexSize]
      | succ j ihj =>
        intro hj
        simp only [disjComplAux, regexSize, ihj (by omega), hhit_exact j (by omega)]
        ring
    have hex := haux_exact (m + 1) le_rfl
    change regexSize (disjComplAux (m + 1) (m + 1)) ≤ _
    rw [hex]
    nlinarith

private theorem mem_anyLen_matches_iff (k : ℕ) (w : List Bool) :
    w ∈ (anyLen k).matches' ↔ w.length = k := by
  induction k generalizing w with
  | zero =>
    simp [anyLen]
  | succ m ih =>
    simp only [anyLen, anyBit, RegularExpression.matches'_mul, RegularExpression.matches'_add,
      RegularExpression.matches'_char, Language.mem_mul, Language.mem_add]
    constructor
    · rintro ⟨u, rfl | rfl, v, hv, rfl⟩ <;> simp [(ih v).mp hv]
    · intro hlen
      cases w with
      | nil => simp at hlen
      | cons b rest =>
        cases b
        · exact ⟨[false], Or.inl rfl, rest, (ih rest).mpr (by simpa using hlen), rfl⟩
        · exact ⟨[true], Or.inr rfl, rest, (ih rest).mpr (by simpa using hlen), rfl⟩

private theorem mem_hitAtRegex_iff {n i : ℕ} (hi : i < n) (x y : Fin n → Bool) :
    List.ofFn x ++ List.ofFn y ∈ (hitAtRegex n i).matches' ↔
      x ⟨i, hi⟩ = true ∧ y ⟨i, hi⟩ = true := by
  simp only [hitAtRegex, RegularExpression.matches'_mul, RegularExpression.matches'_char,
    Language.mem_mul, mem_anyLen_matches_iff]
  constructor
  · rintro ⟨w1234, ⟨w123, ⟨w12, ⟨w1, hw1, w2, rfl, rfl⟩, w3, hw3, rfl⟩, w4, rfl, rfl⟩, w5, hw5, hEq⟩
    have hidx1 : (List.ofFn x ++ List.ofFn y)[i]'(by simp; omega) = true := by
      have := congrArg (fun l : List Bool ↦ l[i]?) hEq
      simp only [List.getElem?_eq_getElem
        (by simp; omega : i < (List.ofFn x ++ List.ofFn y).length)] at this
      rw [List.append_assoc, List.append_assoc, List.append_assoc,
        List.getElem?_append_right (by simp [hw1]), hw1, Nat.sub_self] at this
      simpa using this.symm
    have hidx2 : (List.ofFn x ++ List.ofFn y)[n + i]'(by simp; omega) = true := by
      have := congrArg (fun l : List Bool ↦ l[n + i]?) hEq
      simp only [List.getElem?_eq_getElem
        (by simp; omega : n + i < (List.ofFn x ++ List.ofFn y).length)] at this
      have hlen123 : (w1 ++ [true] ++ w3).length = n + i := by simp [hw1, hw3]; omega
      rw [List.append_assoc, List.getElem?_append_right (by omega), hlen123, Nat.sub_self] at this
      simpa using this.symm
    rw [List.getElem_append_left (by simp [hi]), List.getElem_ofFn] at hidx1
    rw [List.getElem_append_right (by simp)] at hidx2
    simp only [List.length_ofFn, Nat.add_sub_cancel_left, List.getElem_ofFn] at hidx2
    exact ⟨hidx1, hidx2⟩
  · rintro ⟨hx, hy⟩
    let w1 := (List.ofFn x).take i
    let w3 := (List.ofFn x).drop (i + 1) ++ (List.ofFn y).take i
    let w5 := (List.ofFn y).drop (i + 1)
    have hfx : List.ofFn x = w1 ++ [true] ++ (List.ofFn x).drop (i + 1) := by
      have hdrop : (List.ofFn x).drop i = true :: (List.ofFn x).drop (i + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [hi])]
        simp [hx]
      calc
        List.ofFn x = (List.ofFn x).take i ++ (List.ofFn x).drop i :=
          (List.take_append_drop i (List.ofFn x)).symm
        _ = w1 ++ [true] ++ (List.ofFn x).drop (i + 1) := by
          rw [hdrop]; simp [w1]
    have hfy : List.ofFn y = (List.ofFn y).take i ++ [true] ++ w5 := by
      have hdrop : (List.ofFn y).drop i = true :: (List.ofFn y).drop (i + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [hi])]
        simp [hy]
      calc
        List.ofFn y = (List.ofFn y).take i ++ (List.ofFn y).drop i :=
          (List.take_append_drop i (List.ofFn y)).symm
        _ = (List.ofFn y).take i ++ [true] ++ w5 := by
          rw [hdrop]; simp [w5]
    refine ⟨w1 ++ [true] ++ w3 ++ [true],
      ⟨w1 ++ [true] ++ w3, ⟨w1 ++ [true], ⟨w1, by simp [w1]; omega, [true], rfl, rfl⟩,
        w3, by simp [w3]; omega, rfl⟩, [true], rfl, rfl⟩,
      w5, by simp [w5]; omega, ?_⟩
    rw [hfx, hfy]
    simp [w3, List.append_assoc]

private theorem mem_disjComplRegex_iff (n : ℕ) (x y : Fin n → Bool) :
    List.ofFn x ++ List.ofFn y ∈ (disjComplRegex n).matches' ↔
      ∃ i : Fin n, x i = true ∧ y i = true := by
  suffices ∀ k (hk : k ≤ n),
      List.ofFn x ++ List.ofFn y ∈ (disjComplAux n k).matches' ↔
        ∃ i : Fin n, i.val < k ∧ x i = true ∧ y i = true by
    simpa [disjComplRegex] using this n le_rfl
  intro k
  induction k with
  | zero =>
    intro _
    simp [disjComplAux]
  | succ m ih =>
    intro hm
    simp only [disjComplAux, RegularExpression.matches'_add, Language.mem_add,
      ih (by omega), mem_hitAtRegex_iff (by omega : m < n)]
    constructor
    · rintro (⟨i, hi, hx, hy⟩ | ⟨hx, hy⟩)
      · exact ⟨i, by omega, hx, hy⟩
      · exact ⟨⟨m, by omega⟩, by simp, hx, hy⟩
    · rintro ⟨i, hi, hx, hy⟩
      by_cases him : i.val = m
      · right
        have hEq : (⟨m, by omega⟩ : Fin n) = i := Fin.ext him.symm
        rw [hEq]
        exact ⟨hx, hy⟩
      · left
        exact ⟨i, by omega, hx, hy⟩

private theorem nfaPath_split_append {Q α : Type*} {M : NFA α Q} {s t : Q} {w₁ w₂ : List α}
    (p : M.Path s t (w₁ ++ w₂)) :
    ∃ (q : Q) (p₁ : M.Path s q w₁) (p₂ : M.Path q t w₂), nfaPathAppend p₁ p₂ = p := by
  induction w₁ generalizing s with
  | nil =>
    exact ⟨s, .nil s, p, rfl⟩
  | cons a rest ih =>
    cases p with
    | cons s' _ _ _ _ h p' =>
      obtain ⟨q, p₁, p₂, heq⟩ := ih p'
      exact ⟨q, .cons s' s q a rest h p₁, p₂, by simp [nfaPathAppend, heq]⟩

private def nfaPathStep {Q α : Type*} {M : NFA α Q} {s t : Q} {a : α} {w : List α} :
    M.Path s t (a :: w) → Σ s' : Q, M.Path s' t w
  | .cons s' _ _ _ _ _ p => ⟨s', p⟩

private theorem nfaPathAppend_mid_eq {Q α : Type*} {M : NFA α Q} {s t q₁ q₂ : Q}
    {w₁ w₂ : List α} {p₁ : M.Path s q₁ w₁} {r₁ : M.Path q₁ t w₂}
    {p₂ : M.Path s q₂ w₁} {r₂ : M.Path q₂ t w₂}
    (h : nfaPathAppend p₁ r₁ = nfaPathAppend p₂ r₂) : q₁ = q₂ := by
  induction w₁ generalizing s with
  | nil =>
    cases p₁ with
    | nil _ =>
      cases p₂ with
      | nil _ => rfl
  | cons a rest ih =>
    cases p₁ with
    | cons s₁ _ _ _ _ h₁ p₁' =>
      cases p₂ with
      | cons s₂ _ _ _ _ h₂ p₂' =>
        have hstep := congrArg nfaPathStep h
        simp only [nfaPathAppend, nfaPathStep] at hstep
        have hs : s₁ = s₂ := congrArg Sigma.fst hstep
        subst hs
        have hp' : nfaPathAppend p₁' r₁ = nfaPathAppend p₂' r₂ :=
          eq_of_heq (Sigma.mk.inj_iff.mp hstep).2
        exact ih hp'

/-- **Exponential regular-expression-to-unambiguous-NFA lower bound**: for every `n : ℕ`,
`disjComplRegex n` has AST size `≤ 10 n² + 1`, yet every finite unambiguous `FinNFA Q Bool`
recognizing `(disjComplRegex n).matches'` requires at least `2ⁿ - 1` states. This clarifies that
the query-size parameter `|q|` in Theorem 5 (`main.tex:458-461`) measures the size of an
unambiguous automaton for `regex` rather than raw regular-expression AST size. -/
theorem regex_to_unambiguous_nfa_exp_blowup (n : ℕ) {Q : Type*} [Fintype Q]
    (A : FinNFA Q Bool) (hunamb : A.IsUnambiguous)
    (hacc : A.accepts = (disjComplRegex n).matches') :
    2 ^ n - 1 ≤ Fintype.card Q := by
  classical
  let I := Fin n → Bool
  let t1 : Bool → Bool → ℚ := fun a b ↦ if a = true → b = true then 1 else 0
  let m1 : Bool → Bool → ℚ := fun b c ↦
    if b = true → c = true then (if c = true ∧ b = false then -1 else 1) else 0
  let T : Matrix I I ℚ := Matrix.of fun x y ↦ ∏ i : Fin n, t1 (x i) (y i)
  let μ : Matrix I I ℚ := Matrix.of fun y z ↦ ∏ i : Fin n, m1 (y i) (z i)
  have hcoord_tm : ∀ a c : Bool, ∑ b : Bool, t1 a b * m1 b c = if a = c then 1 else 0 := by
    intro a c; cases a <;> cases c <;> simp [t1, m1]
  have hcoord_mt : ∀ a c : Bool, ∑ b : Bool, m1 a b * t1 b c = if a = c then 1 else 0 := by
    intro a c; cases a <;> cases c <;> simp [t1, m1]
  have hTμ : T * μ = 1 := by
    ext x z
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, T, μ]
    have hprod : ∑ y : I, (∏ i : Fin n, t1 (x i) (y i)) * (∏ i : Fin n, m1 (y i) (z i)) =
        ∏ i : Fin n, ∑ b : Bool, t1 (x i) b * m1 b (z i) := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← Finset.prod_mul_distrib]
    rw [hprod]
    simp only [hcoord_tm]
    by_cases hxz : x = z
    · subst hxz; simp
    · simp only [hxz, ↓reduceIte]
      have hne : ∃ i : Fin n, x i ≠ z i := by
        by_contra hall
        push Not at hall
        exact hxz (funext hall)
      obtain ⟨i, hi⟩ := hne
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  have hμT : μ * T = 1 := by
    ext x z
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, T, μ]
    have hprod : ∑ y : I, (∏ i : Fin n, m1 (x i) (y i)) * (∏ i : Fin n, t1 (y i) (z i)) =
        ∏ i : Fin n, ∑ b : Bool, m1 (x i) b * t1 b (z i) := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← Finset.prod_mul_distrib]
    rw [hprod]
    simp only [hcoord_mt]
    by_cases hxz : x = z
    · subst hxz; simp
    · simp only [hxz, ↓reduceIte]
      have hne : ∃ i : Fin n, x i ≠ z i := by
        by_contra hall
        push Not at hall
        exact hxz (funext hall)
      obtain ⟨i, hi⟩ := hne
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  have hunit : IsUnit T := isUnit_iff_exists.mpr ⟨μ, hTμ, hμT⟩
  have hrankT : T.rank = 2 ^ n := by
    rw [Matrix.rank_of_isUnit T hunit]
    simp [I]
  let P_left : I → Q → Prop := fun x q ↦ Nonempty (A.toMathlibNFA.Path A.start q (List.ofFn x))
  let P_right : Q → I → Prop := fun q y ↦
    ∃ qf, A.isAccept qf = true ∧ Nonempty (A.toMathlibNFA.Path q qf (List.ofFn y))
  let U : Matrix I (Option Q) ℚ := Matrix.of fun x oq ↦
    match oq with
    | none => 1
    | some q => if P_left x q then -1 else 0
  let V : Matrix (Option Q) I ℚ := Matrix.of fun oq y ↦
    match oq with
    | none => 1
    | some q => if P_right q (fun i ↦ !(y i)) then 1 else 0
  have hT_fac : T = U * V := by
    ext x y
    rw [Matrix.mul_apply, Fintype.sum_option]
    simp only [Matrix.of_apply, T, U, V, mul_one]
    let yc : I := fun i ↦ !(y i)
    have hT_val : (∏ i : Fin n, t1 (x i) (y i)) =
        if ∃ i : Fin n, x i = true ∧ yc i = true then 0 else 1 := by
      by_cases hex : ∃ i : Fin n, x i = true ∧ yc i = true
      · simp only [hex, ↓reduceIte]
        obtain ⟨i, hxi, hyci⟩ := hex
        have hyi : y i = false := by simpa [yc] using hyci
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [t1, hxi, hyi])
      · simp only [hex, ↓reduceIte]
        refine Finset.prod_eq_one fun i _ ↦ ?_
        have hnot : ¬ (x i = true ∧ yc i = true) := fun h ↦ hex ⟨i, h⟩
        cases hxi : x i <;> cases hyi : y i <;> simp [t1, yc, hxi, hyi] at hnot ⊢
    rw [hT_val]
    by_cases hmem : List.ofFn x ++ List.ofFn yc ∈ A.accepts
    · have hex : ∃ i : Fin n, x i = true ∧ yc i = true := by
        rw [hacc, mem_disjComplRegex_iff] at hmem
        exact hmem
      simp only [hex, ↓reduceIte]
      rw [FinNFA.mem_accepts_iff_exists_path] at hmem
      obtain ⟨qf, hqf, ⟨p⟩⟩ := hmem
      obtain ⟨q0, p1, p2, _⟩ := nfaPath_split_append p
      have huniq : ∀ q : Q, P_left x q ∧ P_right q yc ↔ q = q0 := by
        intro q
        constructor
        · rintro ⟨⟨pl⟩, qf', hqf', ⟨pr⟩⟩
          let r1 : A.AcceptingRun (List.ofFn x ++ List.ofFn yc) :=
            ⟨⟨qf, hqf⟩, nfaPathAppend p1 p2⟩
          let r2 : A.AcceptingRun (List.ofFn x ++ List.ofFn yc) :=
            ⟨⟨qf', hqf'⟩, nfaPathAppend pl pr⟩
          have hreq : r1 = r2 := ((FinNFA.isUnambiguous_iff A).mp hunamb _).elim r1 r2
          have hqfeq : qf = qf' := congrArg (fun r ↦ r.1.val) hreq
          subst hqfeq
          have hpeq : nfaPathAppend p1 p2 = nfaPathAppend pl pr :=
            eq_of_heq (Sigma.mk.inj_iff.mp hreq).2
          exact (nfaPathAppend_mid_eq hpeq).symm
        · rintro rfl
          exact ⟨⟨p1⟩, qf, hqf, ⟨p2⟩⟩
      have hsum : ∑ q : Q, (if P_left x q then (-1 : ℚ) else 0) *
          (if P_right q yc then 1 else 0) = -1 := by
        rw [Finset.sum_eq_single q0]
        · obtain ⟨hL, hR⟩ := (huniq q0).mpr rfl
          simp [hL, hR]
        · intro q _ hne
          by_cases hL : P_left x q
          · have hnotR : ¬ P_right q yc := fun hR ↦ hne ((huniq q).mp ⟨hL, hR⟩)
            simp [hL, hnotR]
          · simp [hL]
        · intro h; exact absurd (Finset.mem_univ q0) h
      have : (1 : ℚ) + ∑ q : Q, (if P_left x q then (-1 : ℚ) else 0) *
          (if P_right q yc then 1 else 0) = 0 := by
        rw [hsum]; norm_num
      exact this.symm
    · have hnotex : ¬ ∃ i : Fin n, x i = true ∧ yc i = true := by
        rwa [← mem_disjComplRegex_iff, ← hacc]
      simp only [hnotex, ↓reduceIte]
      have hsum : ∑ q : Q, (if P_left x q then (-1 : ℚ) else 0) *
          (if P_right q yc then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun q _ ↦ ?_
        by_cases hL : P_left x q
        · have hnotR : ¬ P_right q yc := by
            rintro ⟨qf, hqf, ⟨pr⟩⟩
            obtain ⟨pl⟩ := hL
            exact hmem ((FinNFA.mem_accepts_iff_exists_path A).mpr
              ⟨qf, hqf, ⟨nfaPathAppend pl pr⟩⟩)
          simp [hL, hnotR]
        · simp [hL]
      have : (1 : ℚ) + ∑ q : Q, (if P_left x q then (-1 : ℚ) else 0) *
          (if P_right q yc then 1 else 0) = 1 := by
        rw [hsum]; norm_num
      exact this.symm
  have hle : 2 ^ n ≤ Fintype.card Q + 1 := by
    calc
      2 ^ n = T.rank := hrankT.symm
      _ = (U * V).rank := by rw [hT_fac]
      _ ≤ U.rank := Matrix.rank_mul_le_left U V
      _ ≤ Fintype.card (Option Q) := Matrix.rank_le_card_width U
      _ = Fintype.card Q + 1 := Fintype.card_option
  omega

end Papers.arxiv_2204_11137

end
