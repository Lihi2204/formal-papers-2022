module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marisa Gutierrez, Fábio Protti, Silvia B.
   Tondato, "Convex geometries over induced paths with bounded length", arXiv:2203.05588,
   https://arxiv.org/abs/2203.05588. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphConvexity.Monophonic
public import Papers.arxiv_2203_05588.L3Characterization

import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination

/-!
# Concrete Separation Graphs, Non-Hereditary $l^3$-Witnesses, and Solved-Gem Witnesses

This module constructs and analyzes the concrete finite chordal graphs of Gutierrez, Protti, and
Tondato, *Convex geometries over induced paths with bounded length*
(`main.tex`, Section 3 and Subsection 4.1), together with a
`9`-vertex joint intended-domain non-vacuity witness containing a genuine solved `4`-gem:

1. **The `7`-vertex chordal benchmark graph (`SimpleGraph.figureTwoGraph`, Figure 2, `main.tex`
lines 260–288 and 629–635)**:
   - Vertices `0, …, 6 : Fin 7` represent `{1, …, 7}` in Figure 2 of `main.tex`, with maximal
     cliques `{0, 1, 2}`, `{1, 2, 3}`, `{1, 3, 4}`, `{3, 4, 5}`, and `{4, 5, 6}` (`11` edges).
   - Connected (`connected_figureTwoGraph`), chordal (`isChordal_figureTwoGraph`), diameter `3`
     (`diam_figureTwoGraph`), contains an induced `P_5` (`figureTwoSpineEmbedding` on
     `![0, 2, 3, 5, 6]`, certifying `nonempty_pathGraph_five_figureTwoGraph`), admits no induced
     `n`-gem for `4 ≤ n` (`isEmpty_gemGraph_figureTwoGraph`), and is an $l^3$-convex geometry
     (`isLkConvexGeometry_three_figureTwoGraph`, `figureTwoGraph_not_p5_free_witness`).
   - Exact $l^3$-extreme-point and iterated-interval identities:
     `lkExt 3 Set.univ = {0, 6}` (`lkExt_three_figureTwoGraph_univ`),
     `lkStep 3 {0, 6} = {0, 1, 4, 6} ≠ Set.univ` (`lkStep_three_figureTwoGraph_zero_six`,
     `lkStep_three_figureTwoGraph_zero_six_ne_univ`), and two-step capture
     `lkIterStep 3 2 {0, 6} = lkHull 3 {0, 6} = Set.univ`
     (`lkIterStep_two_three_figureTwoGraph_zero_six`, `lkHull_three_figureTwoGraph_zero_six`).
   - Monophonic contrast: `monophonicExt Set.univ = {0, 6}`, one-step capture
     `monophonicStep {0, 6} = Set.univ`, and hereditary monophonic convex-geometry structure on all
     induced subgraphs (`isMonophonicConvexGeometry_figureTwoGraph_induce`).
2. **The class of $l^3$-convex geometries is not hereditary (`\label{sec:not-hered}`, `main.tex`
   lines 625–646)**:
   - Deleting either bridge endpoint `x = 1` or `x = 4` (`x ∈ {2, 5}` in `1`-indexed notation)
     leaves a connected chordal induced subgraph `figureTwoGraph.induce ({x}ᶜ)`
     (`connected_figureTwoGraph_induce_compl`) whose $l^3$-extreme points on `Set.univ` remain
     `{⟨0, _⟩, ⟨6, _⟩}` (`lkExt_three_figureTwoGraph_induce_compl_univ`), while every walk from `0`
     to `6` avoiding `x` has length at least `4`, collapsing `lkHull 3 (lkExt 3 Set.univ)` to
     `{⟨0, _⟩, ⟨6, _⟩}` (`lkHull_three_figureTwoGraph_induce_compl_ext`) and refuting
     `IsLkConvexGeometry 3` (`not_isLkConvexGeometry_three_figureTwoGraph_induce_compl`,
     `exists_connected_isLkConvexGeometry_three_not_hereditary`).
3. **Joint intended-domain non-vacuity witness with a genuine solved `4`-gem
   (`SimpleGraph.solvedFourGemGraph`)**:
   - Extends `figureTwoGraph` on `0..6` by an apex vertex `7` adjacent to `0..6` and a pendant
     vertex `8` adjacent solely to `0`.
   - Connected (`connected_solvedFourGemGraph`), chordal (`isChordal_solvedFourGemGraph`), of exact
     diameter `3` (`diam_solvedFourGemGraph`), embeds `gemGraph 4` (`solvedFourGemEmbedding`, solved
     via `0 - 1 - 4 - 6` avoiding `7` in `isSolvedGem_solvedFourGemEmbedding`), satisfies
     `isSolvedGem_of_four_le_solvedFourGemGraph`, and is therefore a non-vacuous $l^3$-convex
     geometry (`isLkConvexGeometry_three_solvedFourGemGraph`, `solvedFourGemGraph_joint_witness`).

## Main declarations

- `SimpleGraph.figureTwoGraph`, `SimpleGraph.connected_figureTwoGraph`,
  `SimpleGraph.isChordal_figureTwoGraph`, `SimpleGraph.diam_figureTwoGraph`,
  `SimpleGraph.figureTwoSpineEmbedding`, `SimpleGraph.nonempty_pathGraph_five_figureTwoGraph`,
  `SimpleGraph.isEmpty_gemGraph_figureTwoGraph`,
  `SimpleGraph.isLkConvexGeometry_three_figureTwoGraph`,
  `SimpleGraph.figureTwoGraph_not_p5_free_witness`
- `SimpleGraph.isSimplicial_figureTwoGraph_iff`, `SimpleGraph.lkExt_three_figureTwoGraph_univ`,
  `SimpleGraph.lkStep_three_figureTwoGraph_zero_six`,
  `SimpleGraph.lkStep_three_figureTwoGraph_zero_six_ne_univ`,
  `SimpleGraph.lkIterStep_two_three_figureTwoGraph_zero_six`,
  `SimpleGraph.lkHull_three_figureTwoGraph_zero_six`,
  `SimpleGraph.monophonicExt_figureTwoGraph_univ`,
  `SimpleGraph.monophonicStep_figureTwoGraph_zero_six`,
  `SimpleGraph.isMonophonicConvexGeometry_figureTwoGraph_induce`
- `SimpleGraph.connected_figureTwoGraph_induce_compl`,
  `SimpleGraph.lkExt_three_figureTwoGraph_induce_compl_univ`,
  `SimpleGraph.lkHull_three_figureTwoGraph_induce_compl_ext`,
  `SimpleGraph.not_isLkConvexGeometry_three_figureTwoGraph_induce_compl`,
  `SimpleGraph.exists_connected_isLkConvexGeometry_three_not_hereditary`
- `SimpleGraph.solvedFourGemGraph`, `SimpleGraph.connected_solvedFourGemGraph`,
  `SimpleGraph.isChordal_solvedFourGemGraph`, `SimpleGraph.diam_solvedFourGemGraph`,
  `SimpleGraph.solvedFourGemEmbedding`, `SimpleGraph.isSolvedGem_solvedFourGemEmbedding`,
  `SimpleGraph.isSolvedGem_of_four_le_solvedFourGemGraph`,
  `SimpleGraph.isLkConvexGeometry_three_solvedFourGemGraph`,
  `SimpleGraph.solvedFourGemGraph_joint_witness`

## Source correspondence

- `main.tex`:
  - Section 3, Figure 2 (`\label{figure-example}`, lines 260–288):
    `SimpleGraph.figureTwoGraph`, `SimpleGraph.connected_figureTwoGraph`,
    `SimpleGraph.isChordal_figureTwoGraph`, `SimpleGraph.diam_figureTwoGraph`,
    `SimpleGraph.figureTwoSpineEmbedding`, `SimpleGraph.nonempty_pathGraph_five_figureTwoGraph`,
    `SimpleGraph.isEmpty_gemGraph_figureTwoGraph`, `SimpleGraph.isSimplicial_figureTwoGraph_iff`,
    `SimpleGraph.lkExt_three_figureTwoGraph_univ`,
    `SimpleGraph.lkStep_three_figureTwoGraph_zero_six`,
    `SimpleGraph.lkStep_three_figureTwoGraph_zero_six_ne_univ`,
    `SimpleGraph.lkIterStep_two_three_figureTwoGraph_zero_six`,
    `SimpleGraph.lkHull_three_figureTwoGraph_zero_six`,
    `SimpleGraph.isLkConvexGeometry_three_figureTwoGraph`,
    `SimpleGraph.figureTwoGraph_not_p5_free_witness`.
  - Subsection 4.1 (`\label{sec:not-hered}`, lines 625–646):
    `SimpleGraph.monophonicExt_figureTwoGraph_univ`,
    `SimpleGraph.monophonicStep_figureTwoGraph_zero_six`,
    `SimpleGraph.isMonophonicConvexGeometry_figureTwoGraph_induce`,
    `SimpleGraph.connected_figureTwoGraph_induce_compl`,
    `SimpleGraph.lkExt_three_figureTwoGraph_induce_compl_univ`,
    `SimpleGraph.lkHull_three_figureTwoGraph_induce_compl_ext`,
    `SimpleGraph.not_isLkConvexGeometry_three_figureTwoGraph_induce_compl`,
    `SimpleGraph.exists_connected_isLkConvexGeometry_three_not_hereditary`.
  - Section 4 joint intended-domain solved-gem witness (`\label{thm:l3}`, lines 296–297 and
    310–322):
    `SimpleGraph.solvedFourGemGraph`, `SimpleGraph.connected_solvedFourGemGraph`,
    `SimpleGraph.isChordal_solvedFourGemGraph`, `SimpleGraph.diam_solvedFourGemGraph`,
    `SimpleGraph.solvedFourGemEmbedding`, `SimpleGraph.isSolvedGem_solvedFourGemEmbedding`,
    `SimpleGraph.isSolvedGem_of_four_le_solvedFourGemGraph`,
    `SimpleGraph.isLkConvexGeometry_three_solvedFourGemGraph`,
    `SimpleGraph.solvedFourGemGraph_joint_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace SimpleGraph

/-! ### Shared Finite-Walk and Diameter Helpers -/

section SharedHelpers

private lemma isInducedPath_cons3 {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hac_ne : a ≠ c) (hbd_ne : b ≠ d)
    (hnac : ¬ G.Adj a c) (hnad : ¬ G.Adj a d) (hnbd : ¬ G.Adj b d) :
    (Walk.cons hab (Walk.cons hbc (Walk.cons hcd .nil))).IsInducedPath := by
  have had_ne : a ≠ d := fun h ↦ hnbd (h ▸ hab.symm)
  rw [Walk.isInducedPath_iff]
  refine ⟨(Walk.cons_isPath_iff hab _).mpr
      ⟨(Walk.cons_isPath_iff hbc _).mpr ⟨hcd.isPath_toWalk, ?_⟩, ?_⟩,
    fun x hx y hy hadj ↦ ?_⟩
  · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false,
      not_or]
    exact ⟨hbc.ne, hbd_ne⟩
  · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false,
      not_or]
    exact ⟨hab.ne, hac_ne, had_ne⟩
  · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hx hy
    simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      first
      | exact (hadj.ne rfl).elim
      | exact (hnac hadj).elim | exact (hnac hadj.symm).elim
      | exact (hnad hadj).elim | exact (hnad hadj.symm).elim
      | exact (hnbd hadj).elim | exact (hnbd hadj.symm).elim
      | exact .inl rfl | exact .inl Sym2.eq_swap
      | exact .inr (.inl rfl) | exact .inr (.inl Sym2.eq_swap)
      | exact .inr (.inr rfl) | exact .inr (.inr Sym2.eq_swap)

private lemma diam_eq_of_dist_le_of_le_dist {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) {k : ℕ} (hle : ∀ u v : V, G.dist u v ≤ k)
    {u₀ v₀ : V} (hge : k ≤ G.dist u₀ v₀) :
    G.diam = k := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  exact le_antisymm (huv ▸ hle u v)
    (hge.trans (G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hconn)))

end SharedHelpers

/-! ### 1. The `7`-Vertex Chordal Benchmark Graph (`figureTwoGraph`) -/

section FigureTwoGraph

/-- The `7`-vertex chordal simple graph on `Fin 7` whose maximal cliques are `{0, 1, 2}`,
`{1, 2, 3}`, `{1, 3, 4}`, `{3, 4, 5}`, and `{4, 5, 6}` (`11` edges in total). -/
def figureTwoGraph : SimpleGraph (Fin 7) where
  Adj u v :=
    u ≠ v ∧
      ((u ≤ 2 ∧ v ≤ 2) ∨
        (1 ≤ u ∧ u ≤ 3 ∧ 1 ≤ v ∧ v ≤ 3) ∨
        ((u = 1 ∨ u = 3 ∨ u = 4) ∧ (v = 1 ∨ v = 3 ∨ v = 4)) ∨
        (3 ≤ u ∧ u ≤ 5 ∧ 3 ≤ v ∧ v ≤ 5) ∨
        (4 ≤ u ∧ 4 ≤ v))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩
    · exact .inl ⟨h2, h1⟩
    · exact .inr (.inl ⟨h3, h4, h1, h2⟩)
    · exact .inr (.inr (.inl ⟨h2, h1⟩))
    · exact .inr (.inr (.inr (.inl ⟨h3, h4, h1, h2⟩)))
    · exact .inr (.inr (.inr (.inr ⟨h2, h1⟩)))⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional equality for `SimpleGraph.figureTwoGraph`. -/
theorem figureTwoGraph_def :
    figureTwoGraph =
      { Adj := fun (u v : Fin 7) ↦
          u ≠ v ∧
            ((u ≤ 2 ∧ v ≤ 2) ∨
              (1 ≤ u ∧ u ≤ 3 ∧ 1 ≤ v ∧ v ≤ 3) ∨
              ((u = 1 ∨ u = 3 ∨ u = 4) ∧ (v = 1 ∨ v = 3 ∨ v = 4)) ∨
              (3 ≤ u ∧ u ≤ 5 ∧ 3 ≤ v ∧ v ≤ 5) ∨
              (4 ≤ u ∧ 4 ≤ v))
        symm := figureTwoGraph.symm
        loopless := figureTwoGraph.loopless } :=
  rfl

/-- Adjacency characterization of `SimpleGraph.figureTwoGraph`. -/
@[simp, grind =]
theorem figureTwoGraph_adj {u v : Fin 7} :
    figureTwoGraph.Adj u v ↔
      u ≠ v ∧
        ((u ≤ 2 ∧ v ≤ 2) ∨
          (1 ≤ u ∧ u ≤ 3 ∧ 1 ≤ v ∧ v ≤ 3) ∨
          ((u = 1 ∨ u = 3 ∨ u = 4) ∧ (v = 1 ∨ v = 3 ∨ v = 4)) ∨
          (3 ≤ u ∧ u ≤ 5 ∧ 3 ≤ v ∧ v ≤ 5) ∨
          (4 ≤ u ∧ 4 ≤ v)) :=
  Iff.rfl

/-- Decidable adjacency instance for `SimpleGraph.figureTwoGraph`. -/
instance instDecidableRelFigureTwoGraphAdj : DecidableRel figureTwoGraph.Adj := fun u v ↦
  inferInstanceAs <| Decidable <|
    u ≠ v ∧
      ((u ≤ 2 ∧ v ≤ 2) ∨
        (1 ≤ u ∧ u ≤ 3 ∧ 1 ≤ v ∧ v ≤ 3) ∨
        ((u = 1 ∨ u = 3 ∨ u = 4) ∧ (v = 1 ∨ v = 3 ∨ v = 4)) ∨
        (3 ≤ u ∧ u ≤ 5 ∧ 3 ≤ v ∧ v ≤ 5) ∨
        (4 ≤ u ∧ 4 ≤ v))

private lemma exists_walk_one_or_four_figureTwoGraph (v : Fin 7) :
    (∃ p : figureTwoGraph.Walk 1 v, p.length ≤ 1) ∨
      (∃ p : figureTwoGraph.Walk 4 v, p.length ≤ 1) := by
  fin_cases v
  · exact .inl ⟨(by decide : figureTwoGraph.Adj 1 0).toWalk, by decide⟩
  · exact .inl ⟨.nil, by decide⟩
  · exact .inl ⟨(by decide : figureTwoGraph.Adj 1 2).toWalk, by decide⟩
  · exact .inl ⟨(by decide : figureTwoGraph.Adj 1 3).toWalk, by decide⟩
  · exact .inr ⟨.nil, by decide⟩
  · exact .inr ⟨(by decide : figureTwoGraph.Adj 4 5).toWalk, by decide⟩
  · exact .inr ⟨(by decide : figureTwoGraph.Adj 4 6).toWalk, by decide⟩

private lemma exists_walk_length_le_three_figureTwoGraph (u v : Fin 7) :
    ∃ p : figureTwoGraph.Walk u v, p.length ≤ 3 := by
  have e14 : figureTwoGraph.Adj 1 4 := by decide
  rcases exists_walk_one_or_four_figureTwoGraph u with ⟨pu, hpu⟩ | ⟨pu, hpu⟩ <;>
    rcases exists_walk_one_or_four_figureTwoGraph v with ⟨pv, hpv⟩ | ⟨pv, hpv⟩
  · exact ⟨pu.reverse.append pv, by simp; omega⟩
  · exact ⟨pu.reverse.append (.cons e14 pv), by simp; omega⟩
  · exact ⟨pu.reverse.append (.cons e14.symm pv), by simp; omega⟩
  · exact ⟨pu.reverse.append pv, by simp; omega⟩

/-- `figureTwoGraph` is connected. -/
theorem connected_figureTwoGraph : figureTwoGraph.Connected where
  preconnected u v :=
    let ⟨p, _⟩ := exists_walk_length_le_three_figureTwoGraph u v
    p.reachable

private def figureTwoPEO : Fin 7 ≃ Fin 7 where
  toFun := ![0, 2, 1, 6, 5, 4, 3]
  invFun := ![0, 2, 1, 6, 5, 4, 3]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private lemma isPerfectElimination_figureTwoPEO :
    figureTwoGraph.IsPerfectElimination figureTwoPEO := by
  rw [isPerfectElimination_iff]
  intro i j k hij hik hjk hadj1 hadj2
  fin_cases i <;> (revert j k hij hik hjk hadj1 hadj2; decide)

/-- `figureTwoGraph` is chordal, witnessed by the perfect elimination ordering
`![0, 2, 1, 6, 5, 4, 3]`. -/
theorem isChordal_figureTwoGraph : figureTwoGraph.IsChordal :=
  isChordal_iff_exists_isPerfectElimination.mpr ⟨figureTwoPEO, isPerfectElimination_figureTwoPEO⟩

private lemma support_walk_zero_six_of_length_le_three (q : figureTwoGraph.Walk 0 6)
    (hq : q.length ≤ 3) : q.support = [0, 1, 4, 6] := by
  cases q with
  | @cons _ u _ h1 r =>
    cases r with
    | nil => exact absurd h1 (by decide)
    | @cons _ v _ h2 s =>
      cases s with
      | nil => exfalso; revert u h1 h2; decide
      | cons h3 t =>
        cases t with
        | nil =>
          have ⟨rfl, rfl⟩ : u = 1 ∧ v = 4 := by revert u v h1 h2 h3; decide
          rfl
        | cons _ _ => simp only [Walk.length_cons] at hq; omega

private lemma dist_figureTwoGraph_le_three (u v : Fin 7) :
    figureTwoGraph.dist u v ≤ 3 := by
  obtain ⟨p, hp⟩ := exists_walk_length_le_three_figureTwoGraph u v
  exact (dist_le p).trans hp

/-- `figureTwoGraph` has diameter `3`, attained at `dist 0 6 = 3` via `0 - 1 - 4 - 6`. -/
theorem diam_figureTwoGraph : figureTwoGraph.diam = 3 := by
  refine diam_eq_of_dist_le_of_le_dist connected_figureTwoGraph dist_figureTwoGraph_le_three
    (u₀ := 0) (v₀ := 6) ?_
  obtain ⟨q, hq⟩ := (connected_figureTwoGraph 0 6).exists_walk_length_eq_dist
  have hsupp := support_walk_zero_six_of_length_le_three q
    (hq.trans_le (dist_figureTwoGraph_le_three 0 6))
  have hlen := congrArg List.length hsupp
  rw [Walk.length_support, hq] at hlen
  simp only [List.length_cons, List.length_nil] at hlen
  omega

/-- Induced embedding `![0, 2, 3, 5, 6] : pathGraph 5 ↪g figureTwoGraph` witnessing that
`figureTwoGraph` contains an induced `5`-vertex path `P_5`. -/
def figureTwoSpineEmbedding : pathGraph 5 ↪g figureTwoGraph where
  toFun := ![0, 2, 3, 5, 6]
  inj' i j hij := by revert i j hij; decide
  map_rel_iff' {i j} := by revert i j; decide

/-- Definitional equality for `SimpleGraph.figureTwoSpineEmbedding`. -/
theorem figureTwoSpineEmbedding_def :
    (figureTwoSpineEmbedding : Fin 5 → Fin 7) = ![0, 2, 3, 5, 6] :=
  rfl

/-- Evaluation of `SimpleGraph.figureTwoSpineEmbedding`. -/
@[simp, grind =]
theorem figureTwoSpineEmbedding_apply (i : Fin 5) :
    figureTwoSpineEmbedding i = (![0, 2, 3, 5, 6] : Fin 5 → Fin 7) i :=
  rfl

/-- `figureTwoGraph` embeds `pathGraph 5` as an induced subgraph (and is therefore not
`P_5`-free). -/
theorem nonempty_pathGraph_five_figureTwoGraph :
    Nonempty (pathGraph 5 ↪g figureTwoGraph) :=
  ⟨figureTwoSpineEmbedding⟩

/-- For every `4 ≤ n`, `figureTwoGraph` contains no induced `n`-gem `gemGraph n ↪g figureTwoGraph`,
because every vertex of `figureTwoGraph` has at most `4` neighbors while the apex `none` of
`gemGraph n` has `n + 1 ≥ 5` distinct neighbors. -/
theorem isEmpty_gemGraph_figureTwoGraph ⦃n : ℕ⦄ (hn : 4 ≤ n) :
    IsEmpty (gemGraph n ↪g figureTwoGraph) := by
  refine ⟨fun f ↦ ?_⟩
  let g : Fin (n + 1) ↪ Fin 7 :=
    { toFun := fun i ↦ f (some i)
      inj' := fun i j hij ↦ Option.some.inj (f.injective hij) }
  have hsub : Finset.univ.map g ⊆ figureTwoGraph.neighborFinset (f none) := by
    intro w hw
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hw
    exact (mem_neighborFinset figureTwoGraph (f none) (g i)).mpr
      (f.map_adj_iff.mpr (gemGraph_adj_none_some n i))
  have hle : n + 1 ≤ (figureTwoGraph.neighborFinset (f none)).card := by
    simpa [Finset.card_map] using Finset.card_le_card hsub
  have hmax : (figureTwoGraph.neighborFinset (f none)).card ≤ 4 := by
    generalize f none = u
    fin_cases u <;> decide
  omega

/-- A vertex `v : Fin 7` of `figureTwoGraph` is simplicial if and only if `v = 0` or `v = 6`. -/
@[simp, grind =]
theorem isSimplicial_figureTwoGraph_iff (v : Fin 7) :
    figureTwoGraph.IsSimplicial v ↔ v = 0 ∨ v = 6 := by
  rw [isSimplicial_iff]
  fin_cases v
  · refine ⟨fun _ ↦ .inl rfl, fun _ a ha b hb hne ↦ ?_⟩
    rw [mem_neighborSet] at ha hb; revert a b ha hb hne; decide
  · exact ⟨fun h ↦ absurd (h (by decide : figureTwoGraph.Adj 1 0)
      (by decide : figureTwoGraph.Adj 1 4) (by decide)) (by decide), fun h ↦ absurd h (by decide)⟩
  · exact ⟨fun h ↦ absurd (h (by decide : figureTwoGraph.Adj 2 0)
      (by decide : figureTwoGraph.Adj 2 3) (by decide)) (by decide), fun h ↦ absurd h (by decide)⟩
  · exact ⟨fun h ↦ absurd (h (by decide : figureTwoGraph.Adj 3 2)
      (by decide : figureTwoGraph.Adj 3 5) (by decide)) (by decide), fun h ↦ absurd h (by decide)⟩
  · exact ⟨fun h ↦ absurd (h (by decide : figureTwoGraph.Adj 4 1)
      (by decide : figureTwoGraph.Adj 4 6) (by decide)) (by decide), fun h ↦ absurd h (by decide)⟩
  · exact ⟨fun h ↦ absurd (h (by decide : figureTwoGraph.Adj 5 3)
      (by decide : figureTwoGraph.Adj 5 6) (by decide)) (by decide), fun h ↦ absurd h (by decide)⟩
  · refine ⟨fun _ ↦ .inr rfl, fun _ a ha b hb hne ↦ ?_⟩
    rw [mem_neighborSet] at ha hb; revert a b ha hb hne; decide

/-- The $l^3$-extreme points of `Set.univ` in `figureTwoGraph` are `{0, 6}`. -/
theorem lkExt_three_figureTwoGraph_univ :
    figureTwoGraph.lkExt 3 Set.univ = {0, 6} := by
  ext v
  rw [lkExt_univ_of_two_le (by omega), Set.mem_ofPred_eq, isSimplicial_figureTwoGraph_iff,
    Set.mem_insert_iff, Set.mem_singleton_iff]

private lemma lkInterval_three_figureTwoGraph_zero_six :
    figureTwoGraph.lkInterval 3 0 6 = {0, 1, 4, 6} := by
  apply Set.Subset.antisymm
  · intro w hw
    rcases mem_lkInterval_iff.mp hw with rfl | rfl | ⟨p, -, hlen, hwp⟩
    · simp
    · simp
    · rw [support_walk_zero_six_of_length_le_three p hlen] at hwp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hwp
      rcases hwp with rfl | rfl | rfl | rfl <;> simp
  · let p : figureTwoGraph.Walk 0 6 :=
      .cons (by decide : figureTwoGraph.Adj 0 1)
        (.cons (by decide : figureTwoGraph.Adj 1 4)
          (.cons (by decide : figureTwoGraph.Adj 4 6) .nil))
    have hp : p.IsInducedPath :=
      isInducedPath_cons3 _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl <;>
      exact mem_lkInterval_of_isInducedPath hp le_rfl (by simp [p])

/-- One application of `lkStep 3` to `{0, 6}` in `figureTwoGraph` yields `{0, 1, 4, 6}` via the
unique induced path `0 - 1 - 4 - 6` of length at most `3` between `0` and `6`. -/
theorem lkStep_three_figureTwoGraph_zero_six :
    figureTwoGraph.lkStep 3 {0, 6} = {0, 1, 4, 6} := by
  apply Set.Subset.antisymm
  · intro w hw
    obtain ⟨u, hu, v, hv, hwuv⟩ := mem_lkStep_iff.mp hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · rw [lkInterval_self, Set.mem_singleton_iff] at hwuv
      simp [hwuv]
    · rwa [lkInterval_three_figureTwoGraph_zero_six] at hwuv
    · rwa [lkInterval_comm, lkInterval_three_figureTwoGraph_zero_six] at hwuv
    · rw [lkInterval_self, Set.mem_singleton_iff] at hwuv
      simp [hwuv]
  · intro w hw
    refine mem_lkStep_iff.mpr ⟨0, by simp, 6, by simp, ?_⟩
    rwa [lkInterval_three_figureTwoGraph_zero_six]

/-- In `figureTwoGraph`, a single $l^3$-interval step from `{0, 6}` does not capture the whole
vertex set (`3 ∉ figureTwoGraph.lkStep 3 {0, 6}`). -/
theorem lkStep_three_figureTwoGraph_zero_six_ne_univ :
    figureTwoGraph.lkStep 3 {0, 6} ≠ Set.univ := by
  rw [lkStep_three_figureTwoGraph_zero_six]
  intro h
  have h3 : (3 : Fin 7) ∈ ({0, 1, 4, 6} : Set (Fin 7)) := h.symm ▸ Set.mem_univ 3
  revert h3
  decide

/-- Two iterations of `lkStep 3` on `{0, 6}` in `figureTwoGraph` capture all `7` vertices
(`lkIterStep 3 2 {0, 6} = Set.univ`), using `0 - 2 - 3 - 4` and `1 - 3 - 5 - 6`. -/
theorem lkIterStep_two_three_figureTwoGraph_zero_six :
    figureTwoGraph.lkIterStep 3 2 {0, 6} = Set.univ := by
  rw [lkIterStep_succ, lkIterStep_one, lkStep_three_figureTwoGraph_zero_six]
  apply Set.eq_univ_of_forall
  intro v
  have hsub := figureTwoGraph.subset_lkStep 3 ({0, 1, 4, 6} : Set (Fin 7))
  let p₁ : figureTwoGraph.Walk 0 4 :=
    .cons (by decide : figureTwoGraph.Adj 0 2)
      (.cons (by decide : figureTwoGraph.Adj 2 3)
        (.cons (by decide : figureTwoGraph.Adj 3 4) .nil))
  have hp₁ : p₁.IsInducedPath :=
    isInducedPath_cons3 _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
  let p₂ : figureTwoGraph.Walk 1 6 :=
    .cons (by decide : figureTwoGraph.Adj 1 3)
      (.cons (by decide : figureTwoGraph.Adj 3 5)
        (.cons (by decide : figureTwoGraph.Adj 5 6) .nil))
  have hp₂ : p₂.IsInducedPath :=
    isInducedPath_cons3 _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
  fin_cases v
  · exact hsub (by simp)
  · exact hsub (by simp)
  · exact mem_lkStep_iff.mpr ⟨0, by simp, 4, by simp,
      mem_lkInterval_of_isInducedPath hp₁ le_rfl (by simp [p₁])⟩
  · exact mem_lkStep_iff.mpr ⟨0, by simp, 4, by simp,
      mem_lkInterval_of_isInducedPath hp₁ le_rfl (by simp [p₁])⟩
  · exact hsub (by simp)
  · exact mem_lkStep_iff.mpr ⟨1, by simp, 6, by simp,
      mem_lkInterval_of_isInducedPath hp₂ le_rfl (by simp [p₂])⟩
  · exact hsub (by simp)

/-- The $l^3$-convex hull of `{0, 6}` in `figureTwoGraph` is `Set.univ`. -/
theorem lkHull_three_figureTwoGraph_zero_six :
    figureTwoGraph.lkHull 3 {0, 6} = Set.univ :=
  Set.eq_univ_of_univ_subset <|
    lkIterStep_two_three_figureTwoGraph_zero_six.symm.trans_subset
      (figureTwoGraph.lkIterStep_subset_lkHull 3 2 {0, 6})

/-- The monophonic extreme points of `Set.univ` in `figureTwoGraph` are `{0, 6}`. -/
theorem monophonicExt_figureTwoGraph_univ :
    figureTwoGraph.monophonicExt Set.univ = {0, 6} := by
  ext v
  simp [isSimplicial_figureTwoGraph_iff]

/-- In contrast to `lkStep 3 {0, 6} = {0, 1, 4, 6}`, a single monophonic interval step from
`{0, 6}` in `figureTwoGraph` already generates `Set.univ`. -/
theorem monophonicStep_figureTwoGraph_zero_six :
    figureTwoGraph.monophonicStep {0, 6} = Set.univ := by
  have h := isChordal_figureTwoGraph.monophonicStep_monophonicExt_eq
    figureTwoGraph.isMonophonicConvex_univ
  rwa [monophonicExt_figureTwoGraph_univ] at h

/-- Every induced subgraph `figureTwoGraph.induce S` (in particular every vertex-deleted subgraph
`G - x`) is a monophonic convex geometry. -/
theorem isMonophonicConvexGeometry_figureTwoGraph_induce (S : Set (Fin 7)) :
    (figureTwoGraph.induce S).IsMonophonicConvexGeometry :=
  (isChordal_figureTwoGraph.induce S).isMonophonicConvexGeometry

/-- `figureTwoGraph` is an $l^3$-convex geometry. -/
theorem isLkConvexGeometry_three_figureTwoGraph :
    figureTwoGraph.IsLkConvexGeometry 3 :=
  (isLkConvexGeometry_three_iff connected_figureTwoGraph).mpr
    ⟨isChordal_figureTwoGraph, diam_figureTwoGraph.le,
      fun _ hn f ↦ (isEmpty_gemGraph_figureTwoGraph hn).elim f⟩

/-- `figureTwoGraph` is a finite connected chordal $l^3$-convex geometry that contains an induced
`P_5` (`pathGraph 5`), refuting the naive replacement of chordal `P_4`-freeness by chordal
`P_5`-freeness at `k = 3`. -/
theorem figureTwoGraph_not_p5_free_witness :
    figureTwoGraph.Connected ∧ figureTwoGraph.IsChordal ∧
      figureTwoGraph.IsLkConvexGeometry 3 ∧ Nonempty (pathGraph 5 ↪g figureTwoGraph) :=
  ⟨connected_figureTwoGraph, isChordal_figureTwoGraph,
    isLkConvexGeometry_three_figureTwoGraph, nonempty_pathGraph_five_figureTwoGraph⟩

end FigureTwoGraph

/-! ### 2. Vertex Deletion Breaks $l^3$-Convex Geometries -/

section NonHereditaryL3

/-- Deleting either bridge vertex `x = 1` or `x = 4` from `figureTwoGraph` yields a connected
`6`-vertex induced subgraph `figureTwoGraph.induce ({x}ᶜ)`. -/
theorem connected_figureTwoGraph_induce_compl {x : Fin 7} (hx : x = 1 ∨ x = 4) :
    (figureTwoGraph.induce ({x}ᶜ : Set (Fin 7))).Connected := by
  let G' := figureTwoGraph.induce ({x}ᶜ : Set (Fin 7))
  let c : ↥({x}ᶜ : Set (Fin 7)) := ⟨3, by rcases hx with rfl | rfl <;> decide⟩
  let v₂ : ↥({x}ᶜ : Set (Fin 7)) := ⟨2, by rcases hx with rfl | rfl <;> decide⟩
  let v₅ : ↥({x}ᶜ : Set (Fin 7)) := ⟨5, by rcases hx with rfl | rfl <;> decide⟩
  have : Nonempty ↥({x}ᶜ : Set (Fin 7)) := ⟨c⟩
  have adj_c {u : Fin 7} (hu : u ∈ ({x}ᶜ : Set (Fin 7))) (h : figureTwoGraph.Adj 3 u) :
      G'.Reachable c ⟨u, hu⟩ :=
    (induce_adj.mpr h : G'.Adj c ⟨u, hu⟩).reachable
  have hreach (u : ↥({x}ᶜ : Set (Fin 7))) : G'.Reachable c u := by
    rcases u with ⟨u, hu⟩
    fin_cases u
    · exact (adj_c (u := 2) v₂.2 (by decide)).trans
        ((induce_adj.mpr (show figureTwoGraph.Adj 2 0 by decide) : G'.Adj v₂ ⟨0, hu⟩).reachable)
    · rcases hx with rfl | rfl
      · exact (hu rfl).elim
      · exact adj_c hu (by decide)
    · exact adj_c hu (by decide)
    · exact Reachable.refl c
    · rcases hx with rfl | rfl
      · exact adj_c hu (by decide)
      · exact (hu rfl).elim
    · exact adj_c hu (by decide)
    · exact (adj_c (u := 5) v₅.2 (by decide)).trans
        ((induce_adj.mpr (show figureTwoGraph.Adj 5 6 by decide) : G'.Adj v₅ ⟨6, hu⟩).reachable)
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

/-- For `x = 1` or `x = 4`, the $l^3$-extreme points of `Set.univ` in
`figureTwoGraph.induce ({x}ᶜ)` are `{⟨0, _⟩, ⟨6, _⟩}`. -/
theorem lkExt_three_figureTwoGraph_induce_compl_univ {x : Fin 7} (hx : x = 1 ∨ x = 4) :
    (figureTwoGraph.induce ({x}ᶜ : Set (Fin 7))).lkExt 3 Set.univ =
      {⟨0, by rcases hx with rfl | rfl <;> decide⟩,
       ⟨6, by rcases hx with rfl | rfl <;> decide⟩} := by
  let S : Set (Fin 7) := {x}ᶜ
  let z₀ : ↥S := ⟨0, by rcases hx with rfl | rfl <;> decide⟩
  let z₂ : ↥S := ⟨2, by rcases hx with rfl | rfl <;> decide⟩
  let z₃ : ↥S := ⟨3, by rcases hx with rfl | rfl <;> decide⟩
  let z₅ : ↥S := ⟨5, by rcases hx with rfl | rfl <;> decide⟩
  let z₆ : ↥S := ⟨6, by rcases hx with rfl | rfl <;> decide⟩
  have hne03 : z₀ ≠ z₃ :=
    fun h ↦ absurd (show (0 : Fin 7) = 3 from congrArg Subtype.val h) (by decide)
  have hne25 : z₂ ≠ z₅ :=
    fun h ↦ absurd (show (2 : Fin 7) = 5 from congrArg Subtype.val h) (by decide)
  have hne36 : z₃ ≠ z₆ :=
    fun h ↦ absurd (show (3 : Fin 7) = 6 from congrArg Subtype.val h) (by decide)
  have hn03 : ¬ (figureTwoGraph.induce S).Adj z₀ z₃ := show ¬ figureTwoGraph.Adj 0 3 by decide
  have hn25 : ¬ (figureTwoGraph.induce S).Adj z₂ z₅ := show ¬ figureTwoGraph.Adj 2 5 by decide
  have hn36 : ¬ (figureTwoGraph.induce S).Adj z₃ z₆ := show ¬ figureTwoGraph.Adj 3 6 by decide
  ext u
  rw [lkExt_univ_of_two_le (by omega), Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  refine ⟨fun hsimp ↦ ?_, fun h ↦ ?_⟩
  · rw [isSimplicial_iff] at hsimp
    rcases u with ⟨u, hu⟩
    fin_cases u
    · exact .inl rfl
    · exact absurd (hsimp (show figureTwoGraph.Adj 1 0 by decide)
        (show figureTwoGraph.Adj 1 3 by decide) hne03) hn03
    · exact absurd (hsimp (show figureTwoGraph.Adj 2 0 by decide)
        (show figureTwoGraph.Adj 2 3 by decide) hne03) hn03
    · exact absurd (hsimp (show figureTwoGraph.Adj 3 2 by decide)
        (show figureTwoGraph.Adj 3 5 by decide) hne25) hn25
    · exact absurd (hsimp (show figureTwoGraph.Adj 4 3 by decide)
        (show figureTwoGraph.Adj 4 6 by decide) hne36) hn36
    · exact absurd (hsimp (show figureTwoGraph.Adj 5 3 by decide)
        (show figureTwoGraph.Adj 5 6 by decide) hne36) hn36
    · exact .inr rfl
  · rcases h with rfl | rfl
    · exact ((isSimplicial_figureTwoGraph_iff 0).mpr (.inl rfl)).induce z₀.2
    · exact ((isSimplicial_figureTwoGraph_iff 6).mpr (.inr rfl)).induce z₆.2

/-- Deleting `x = 1` or `x = 4` destroys the unique bridge edge `1 - 4` between `N(0) = {1, 2}`
and `N(6) = {4, 5}`, so every walk between `0` and `6` in `figureTwoGraph.induce ({x}ᶜ)` has
length at least `4` and `lkHull 3 (lkExt 3 Set.univ)` collapses to `{⟨0, _⟩, ⟨6, _⟩}`. -/
theorem lkHull_three_figureTwoGraph_induce_compl_ext {x : Fin 7} (hx : x = 1 ∨ x = 4) :
    (figureTwoGraph.induce ({x}ᶜ : Set (Fin 7))).lkHull 3
      ((figureTwoGraph.induce ({x}ᶜ : Set (Fin 7))).lkExt 3 Set.univ) =
      {⟨0, by rcases hx with rfl | rfl <;> decide⟩,
       ⟨6, by rcases hx with rfl | rfl <;> decide⟩} := by
  let G' := figureTwoGraph.induce ({x}ᶜ : Set (Fin 7))
  let z₀ : ↥({x}ᶜ : Set (Fin 7)) := ⟨0, by rcases hx with rfl | rfl <;> decide⟩
  let z₆ : ↥({x}ᶜ : Set (Fin 7)) := ⟨6, by rcases hx with rfl | rfl <;> decide⟩
  rw [lkExt_three_figureTwoGraph_induce_compl_univ hx]
  have hint : G'.lkInterval 3 z₀ z₆ = {z₀, z₆} := by
    refine lkInterval_eq_pair_of_forall_gt fun p _ ↦ ?_
    by_contra! hle
    have hq_len : (p.map (Embedding.induce ({x}ᶜ : Set (Fin 7))).toHom).length ≤ 3 :=
      (Walk.length_map _ _).trans_le hle
    have hsupp := support_walk_zero_six_of_length_le_three
      (p.map (Embedding.induce ({x}ᶜ : Set (Fin 7))).toHom) hq_len
    have hx_list : x ∈ ([0, 1, 4, 6] : List (Fin 7)) := by rcases hx with rfl | rfl <;> simp
    have hx_mem : x ∈ (p.map (Embedding.induce ({x}ᶜ : Set (Fin 7))).toHom).support :=
      hsupp.symm ▸ hx_list
    rw [Walk.support_map, List.mem_map] at hx_mem
    obtain ⟨w, -, hwx⟩ := hx_mem
    exact w.2 hwx
  have hconv : G'.IsLkConvex 3 ({z₀, z₆} : Set ↥({x}ᶜ : Set (Fin 7))) := by
    intro a b ha hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rw [lkInterval_self]; exact Set.singleton_subset_iff.mpr (.inl rfl)
    · rw [hint]
    · rw [lkInterval_comm, hint]
    · rw [lkInterval_self]; exact Set.singleton_subset_iff.mpr (.inr rfl)
  exact hconv.lkHull_eq

/-- For `x = 1` or `x = 4`, the connected chordal vertex-deleted subgraph
`figureTwoGraph.induce ({x}ᶜ)` is not an $l^3$-convex geometry. -/
theorem not_isLkConvexGeometry_three_figureTwoGraph_induce_compl {x : Fin 7}
    (hx : x = 1 ∨ x = 4) :
    ¬ (figureTwoGraph.induce ({x}ᶜ : Set (Fin 7))).IsLkConvexGeometry 3 := by
  intro hCG
  have huniv := hCG.lkHull_lkExt ((figureTwoGraph.induce ({x}ᶜ : Set (Fin 7))).isLkConvex_univ 3)
  rw [lkHull_three_figureTwoGraph_induce_compl_ext hx] at huniv
  let z₃ : ↥({x}ᶜ : Set (Fin 7)) := ⟨3, by rcases hx with rfl | rfl <;> decide⟩
  have hmem : z₃ ∈
      ({⟨0, by rcases hx with rfl | rfl <;> decide⟩,
        ⟨6, by rcases hx with rfl | rfl <;> decide⟩} : Set ↥({x}ᶜ : Set (Fin 7))) :=
    huniv.symm ▸ Set.mem_univ z₃
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff] at hmem
  change (3 : Fin 7) = 0 ∨ (3 : Fin 7) = 6 at hmem
  revert hmem; decide

/-- The class of finite connected $l^3$-convex geometries is not hereditary, even with respect to
connected induced subgraphs (`figureTwoGraph` vs. `figureTwoGraph.induce ({1}ᶜ)`). -/
theorem exists_connected_isLkConvexGeometry_three_not_hereditary :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (S : Set V),
      G.Connected ∧ G.IsLkConvexGeometry 3 ∧
        (G.induce S).Connected ∧ ¬ (G.induce S).IsLkConvexGeometry 3 :=
  ⟨Fin 7, inferInstance, figureTwoGraph, ({1}ᶜ : Set (Fin 7)),
    connected_figureTwoGraph,
    (isLkConvexGeometry_three_iff connected_figureTwoGraph).mpr
      ⟨isChordal_figureTwoGraph, diam_figureTwoGraph.le,
        fun _ hn f ↦ (isEmpty_gemGraph_figureTwoGraph hn).elim f⟩,
    connected_figureTwoGraph_induce_compl (.inl rfl),
    not_isLkConvexGeometry_three_figureTwoGraph_induce_compl (.inl rfl)⟩

end NonHereditaryL3

/-! ### 3. Joint Intended-Domain Solved-`4`-Gem Witness (`solvedFourGemGraph`) -/

section SolvedFourGemGraph

/-- The `9`-vertex chordal simple graph on `Fin 9` obtained from `figureTwoGraph` on `0..6` by
adjoining an apex vertex `7` adjacent to all of `0..6` and a pendant vertex `8` adjacent only to
`0`. -/
def solvedFourGemGraph : SimpleGraph (Fin 9) where
  Adj u v :=
    (∃ (hu : u.val < 7) (hv : v.val < 7), figureTwoGraph.Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩) ∨
      (u = 7 ∧ v.val < 7) ∨ (v = 7 ∧ u.val < 7) ∨
      (u = 8 ∧ v = 0) ∨ (u = 0 ∧ v = 8)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hu, hv, hadj⟩ | h7 | h7 | h8 | h8
    · exact .inl ⟨hv, hu, hadj.symm⟩
    · exact .inr (.inr (.inl h7))
    · exact .inr (.inl h7)
    · exact .inr (.inr (.inr (.inr h8.symm)))
    · exact .inr (.inr (.inr (.inl h8.symm)))⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨_, _, hadj⟩ | ⟨rfl, hlt⟩ | ⟨rfl, hlt⟩ | ⟨rfl, h0⟩ | ⟨rfl, h8⟩
    · exact hadj.ne rfl
    · exact absurd hlt (by decide)
    · exact absurd hlt (by decide)
    · exact absurd h0 (by decide)
    · exact absurd h8 (by decide)⟩

/-- Definitional equality for `SimpleGraph.solvedFourGemGraph`. -/
theorem solvedFourGemGraph_def :
    solvedFourGemGraph =
      { Adj := fun (u v : Fin 9) ↦
          (∃ (hu : u.val < 7) (hv : v.val < 7), figureTwoGraph.Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩) ∨
            (u = 7 ∧ v.val < 7) ∨ (v = 7 ∧ u.val < 7) ∨
            (u = 8 ∧ v = 0) ∨ (u = 0 ∧ v = 8)
        symm := solvedFourGemGraph.symm
        loopless := solvedFourGemGraph.loopless } :=
  rfl

/-- Adjacency characterization of `SimpleGraph.solvedFourGemGraph`. -/
@[simp, grind =]
theorem solvedFourGemGraph_adj {u v : Fin 9} :
    solvedFourGemGraph.Adj u v ↔
      (∃ (hu : u.val < 7) (hv : v.val < 7), figureTwoGraph.Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩) ∨
        (u = 7 ∧ v.val < 7) ∨ (v = 7 ∧ u.val < 7) ∨
        (u = 8 ∧ v = 0) ∨ (u = 0 ∧ v = 8) :=
  Iff.rfl

/-- Decidable adjacency instance for `SimpleGraph.solvedFourGemGraph`. -/
instance instDecidableRelSolvedFourGemGraphAdj : DecidableRel solvedFourGemGraph.Adj :=
  fun u v ↦ inferInstanceAs <| Decidable <|
    (∃ (hu : u.val < 7) (hv : v.val < 7), figureTwoGraph.Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩) ∨
      (u = 7 ∧ v.val < 7) ∨ (v = 7 ∧ u.val < 7) ∨
      (u = 8 ∧ v = 0) ∨ (u = 0 ∧ v = 8)

private lemma exists_walk_seven_solvedFourGemGraph (v : Fin 9) :
    ∃ p : solvedFourGemGraph.Walk 7 v, p.length ≤ if v = 8 then 2 else 1 := by
  fin_cases v
  · exact ⟨(by decide : solvedFourGemGraph.Adj 7 0).toWalk, by decide⟩
  · exact ⟨(by decide : solvedFourGemGraph.Adj 7 1).toWalk, by decide⟩
  · exact ⟨(by decide : solvedFourGemGraph.Adj 7 2).toWalk, by decide⟩
  · exact ⟨(by decide : solvedFourGemGraph.Adj 7 3).toWalk, by decide⟩
  · exact ⟨(by decide : solvedFourGemGraph.Adj 7 4).toWalk, by decide⟩
  · exact ⟨(by decide : solvedFourGemGraph.Adj 7 5).toWalk, by decide⟩
  · exact ⟨(by decide : solvedFourGemGraph.Adj 7 6).toWalk, by decide⟩
  · exact ⟨.nil, by decide⟩
  · exact ⟨.cons (by decide : solvedFourGemGraph.Adj 7 0)
      (.cons (by decide : solvedFourGemGraph.Adj 0 8) .nil), by decide⟩

/-- `solvedFourGemGraph` is connected. -/
theorem connected_solvedFourGemGraph : solvedFourGemGraph.Connected where
  preconnected u v := by
    obtain ⟨pu, _⟩ := exists_walk_seven_solvedFourGemGraph u
    obtain ⟨pv, _⟩ := exists_walk_seven_solvedFourGemGraph v
    exact pu.reachable.symm.trans pv.reachable

private def solvedFourGemPEO : Fin 9 ≃ Fin 9 where
  toFun := ![8, 0, 2, 1, 6, 5, 4, 3, 7]
  invFun := ![1, 3, 2, 7, 6, 5, 4, 8, 0]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private lemma isPerfectElimination_solvedFourGemPEO :
    solvedFourGemGraph.IsPerfectElimination solvedFourGemPEO := by
  rw [isPerfectElimination_iff]
  intro i j k hij hik hjk hadj1 hadj2
  fin_cases i <;>
    (revert j k hij hik hjk hadj1 hadj2; decide)

/-- `solvedFourGemGraph` is chordal, witnessed by the perfect elimination ordering
`![8, 0, 2, 1, 6, 5, 4, 3, 7]`. -/
theorem isChordal_solvedFourGemGraph : solvedFourGemGraph.IsChordal :=
  isChordal_iff_exists_isPerfectElimination.mpr
    ⟨solvedFourGemPEO, isPerfectElimination_solvedFourGemPEO⟩

/-- `solvedFourGemGraph` has diameter `3`, attained at `dist 8 6 = 3` via `8 - 0 - 7 - 6`. -/
theorem diam_solvedFourGemGraph : solvedFourGemGraph.diam = 3 := by
  have hle (u v : Fin 9) : solvedFourGemGraph.dist u v ≤ 3 := by
    by_cases huv : u = v
    · subst huv; simp
    · obtain ⟨pu, hpu⟩ := exists_walk_seven_solvedFourGemGraph u
      obtain ⟨pv, hpv⟩ := exists_walk_seven_solvedFourGemGraph v
      refine (dist_le (pu.reverse.append pv)).trans ?_
      rw [Walk.length_append, Walk.length_reverse]
      by_cases hu8 : u = 8 <;> by_cases hv8 : v = 8
      · exact (huv (hu8.trans hv8.symm)).elim
      · simp only [hu8, hv8, ↓reduceIte] at hpu hpv; omega
      · simp only [hu8, hv8, ↓reduceIte] at hpu hpv; omega
      · simp only [hu8, hv8, ↓reduceIte] at hpu hpv; omega
  refine diam_eq_of_dist_le_of_le_dist connected_solvedFourGemGraph hle (u₀ := 8) (v₀ := 6) ?_
  obtain ⟨q, hq⟩ := (connected_solvedFourGemGraph 8 6).exists_walk_length_eq_dist
  rw [← hq]
  cases q with
  | @cons _ w _ h1 r =>
    cases r with
    | nil => exact absurd h1 (by decide)
    | cons h2 s =>
      cases s with
      | nil =>
        exfalso
        revert w h1 h2
        decide
      | cons _ _ => simp

/-- Canonical induced `4`-gem embedding `gemGraph 4 ↪g solvedFourGemGraph` sending the apex `none`
to `7` and the spine `0, 1, 2, 3, 4` to `0, 2, 3, 5, 6`. -/
def solvedFourGemEmbedding : gemGraph 4 ↪g solvedFourGemGraph where
  toFun
    | none => 7
    | some i => (![0, 2, 3, 5, 6] : Fin 5 → Fin 9) i
  inj'
    | none, none, _ => rfl
    | none, some j, h => by revert j h; decide
    | some i, none, h => by revert i h; decide
    | some i, some j, h => by revert i j h; decide
  map_rel_iff' {x y} := by
    rcases x with _ | i <;> rcases y with _ | j
    · simp
    · simp only [gemGraph_adj_none_some, iff_true]; revert j; decide
    · simp only [gemGraph_adj_some_none, iff_true]; revert i; decide
    · rw [gemGraph_adj_some_some]; revert i j; decide

/-- Definitional equality for `SimpleGraph.solvedFourGemEmbedding`. -/
theorem solvedFourGemEmbedding_def :
    (solvedFourGemEmbedding : Option (Fin 5) → Fin 9) =
      fun x ↦ match x with
        | none => 7
        | some i => (![0, 2, 3, 5, 6] : Fin 5 → Fin 9) i :=
  rfl

/-- Evaluation of `SimpleGraph.solvedFourGemEmbedding` at the apex `none`. -/
@[simp, grind =]
theorem solvedFourGemEmbedding_none : solvedFourGemEmbedding none = 7 :=
  rfl

/-- Evaluation of `SimpleGraph.solvedFourGemEmbedding` on spine vertices `some i`. -/
@[simp, grind =]
theorem solvedFourGemEmbedding_some (i : Fin 5) :
    solvedFourGemEmbedding (some i) = (![0, 2, 3, 5, 6] : Fin 5 → Fin 9) i :=
  rfl

private def solvingPathZeroSix : solvedFourGemGraph.Walk 0 6 :=
  .cons (by decide : solvedFourGemGraph.Adj 0 1)
    (.cons (by decide : solvedFourGemGraph.Adj 1 4)
      (.cons (by decide : solvedFourGemGraph.Adj 4 6) .nil))

private lemma isInducedPath_solvingPathZeroSix : solvingPathZeroSix.IsInducedPath :=
  isInducedPath_cons3 _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The embedded `4`-gem `solvedFourGemEmbedding` is solved in `solvedFourGemGraph` via the
length-`3` induced path `0 - 1 - 4 - 6` avoiding `7`. -/
theorem isSolvedGem_solvedFourGemEmbedding :
    solvedFourGemGraph.IsSolvedGem solvedFourGemEmbedding :=
  ⟨solvingPathZeroSix, isInducedPath_solvingPathZeroSix, rfl, by simp [solvingPathZeroSix]⟩

private lemma card_filter_mem_clique_le_two {m : ℕ} {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (g : pathGraph m ↪g G) {K : Finset V} (hK : G.IsClique (K : Set V)) :
    (Finset.univ.filter (fun i : Fin m ↦ g i ∈ K)).card ≤ 2 := by
  by_contra! hgt
  obtain ⟨t, hts, hcard⟩ := Finset.exists_subset_card_eq hgt
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
  have haK : g a ∈ (K : Set V) := (Finset.mem_filter.mp (hts (by simp))).2
  have hbK : g b ∈ (K : Set V) := (Finset.mem_filter.mp (hts (by simp))).2
  have hcK : g c ∈ (K : Set V) := (Finset.mem_filter.mp (hts (by simp))).2
  have hab' := pathGraph_adj.mp (g.map_adj_iff.mp (hK haK hbK (g.injective.ne hab)))
  have hac' := pathGraph_adj.mp (g.map_adj_iff.mp (hK haK hcK (g.injective.ne hac)))
  have hbc' := pathGraph_adj.mp (g.map_adj_iff.mp (hK hbK hcK (g.injective.ne hbc)))
  omega

private lemma apply_ne_eight_of_gemGraph_embedding {n : ℕ} (hn : 4 ≤ n)
    (f : gemGraph n ↪g solvedFourGemGraph) (u : Option (Fin (n + 1))) :
    f u ≠ 8 := by
  have hex : ∃ x y : Option (Fin (n + 1)), x ≠ y ∧ (gemGraph n).Adj u x ∧ (gemGraph n).Adj u y := by
    cases u with
    | none =>
      exact ⟨some ⟨0, by omega⟩, some ⟨1, by omega⟩, by simp,
        gemGraph_adj_none_some n _, gemGraph_adj_none_some n _⟩
    | some i =>
      by_cases hi : i.val = 0
      · refine ⟨none, some ⟨1, by omega⟩, by simp, gemGraph_adj_some_none n i, ?_⟩
        rw [gemGraph_adj_some_some, pathGraph_adj]; exact .inl (by dsimp; omega)
      · refine ⟨none, some ⟨i.val - 1, by omega⟩, by simp, gemGraph_adj_some_none n i, ?_⟩
        rw [gemGraph_adj_some_some, pathGraph_adj]; exact .inr (by dsimp; omega)
  obtain ⟨x, y, hxy, hux, huy⟩ := hex
  intro hu8
  have hx8 : solvedFourGemGraph.Adj 8 (f x) := hu8 ▸ f.map_adj_iff.mpr hux
  have hy8 : solvedFourGemGraph.Adj 8 (f y) := hu8 ▸ f.map_adj_iff.mpr huy
  have adj8_zero (z : Fin 9) (hz : solvedFourGemGraph.Adj 8 z) : z = 0 := by revert z hz; decide
  exact hxy (f.injective ((adj8_zero (f x) hx8).trans (adj8_zero (f y) hy8).symm))

private lemma val_some_lt_seven_of_gemGraph_embedding {n : ℕ} (hn : 4 ≤ n)
    (f : gemGraph n ↪g solvedFourGemGraph) (i : Fin (n + 1)) :
    (f (some i)).val < 7 := by
  have hne8 : f (some i) ≠ 8 := apply_ne_eight_of_gemGraph_embedding hn f (some i)
  have hex_j : ∃ j : Fin (n + 1), i ≠ j ∧ ¬ (pathGraph (n + 1)).Adj i j := by
    by_cases hle : i.val ≤ 1
    · refine ⟨⟨3, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, ?_⟩
      rw [pathGraph_adj]; dsimp; omega
    · refine ⟨⟨0, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, ?_⟩
      rw [pathGraph_adj]; dsimp; omega
  have hne7 : f (some i) ≠ 7 := by
    intro hi7
    obtain ⟨j, hij_ne, hnadj_p⟩ := hex_j
    have hnadj : ¬ (gemGraph n).Adj (some i) (some j) := by rwa [gemGraph_adj_some_some]
    have hj8 : f (some j) ≠ 8 := apply_ne_eight_of_gemGraph_embedding hn f (some j)
    have hj7 : f (some j) ≠ 7 :=
      fun hj7 ↦ hij_ne (Option.some.inj (f.injective (hi7.trans hj7.symm)))
    have hj_lt : (f (some j)).val < 7 := by
      have := (f (some j)).isLt
      have : (f (some j)).val ≠ 7 := Fin.val_ne_of_ne hj7
      have : (f (some j)).val ≠ 8 := Fin.val_ne_of_ne hj8
      omega
    have hadjG : solvedFourGemGraph.Adj (f (some i)) (f (some j)) := by
      rw [hi7, solvedFourGemGraph_adj]; exact .inr (.inl ⟨rfl, hj_lt⟩)
    exact hnadj (f.map_adj_iff.mp hadjG)
  have := (f (some i)).isLt
  have : (f (some i)).val ≠ 7 := Fin.val_ne_of_ne hne7
  have : (f (some i)).val ≠ 8 := Fin.val_ne_of_ne hne8
  omega

private lemma endpoints_of_pathGraph_embedding_figureTwoGraph {n : ℕ} (hn : 4 ≤ n)
    (g : pathGraph (n + 1) ↪g figureTwoGraph) :
    n = 4 ∧ ((g 0 = 0 ∧ g (Fin.last n) = 6) ∨ (g 0 = 6 ∧ g (Fin.last n) = 0)) := by
  have hcl_012 : figureTwoGraph.IsClique (({0, 1, 2} : Finset (Fin 7)) : Set (Fin 7)) := by
    intro a ha b hb hne; revert a b ha hb hne; decide
  have hcl_123 : figureTwoGraph.IsClique (({1, 2, 3} : Finset (Fin 7)) : Set (Fin 7)) := by
    intro a ha b hb hne; revert a b ha hb hne; decide
  have hcl_345 : figureTwoGraph.IsClique (({3, 4, 5} : Finset (Fin 7)) : Set (Fin 7)) := by
    intro a ha b hb hne; revert a b ha hb hne; decide
  have hcl_456 : figureTwoGraph.IsClique (({4, 5, 6} : Finset (Fin 7)) : Set (Fin 7)) := by
    intro a ha b hb hne; revert a b ha hb hne; decide
  have hn_le : n ≤ 4 := by
    let F₁ := Finset.univ.filter (fun i : Fin (n + 1) ↦ g i ∈ ({0, 1, 2} : Finset (Fin 7)))
    let F₂ := Finset.univ.filter (fun i : Fin (n + 1) ↦ g i ∈ ({3} : Finset (Fin 7)))
    let F₃ := Finset.univ.filter (fun i : Fin (n + 1) ↦ g i ∈ ({4, 5, 6} : Finset (Fin 7)))
    have hcov : (Finset.univ : Finset (Fin (n + 1))) ⊆ F₁ ∪ (F₂ ∪ F₃) := by
      intro i _; dsimp only [F₁, F₂, F₃]
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      generalize g i = v; fin_cases v <;> simp
    have h1 : F₁.card ≤ 2 := card_filter_mem_clique_le_two g hcl_012
    have h2 : F₂.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha b hb ↦ g.injective ?_
      dsimp only [F₂] at ha hb
      exact (Finset.mem_singleton.mp (Finset.mem_filter.mp ha).2).trans
        (Finset.mem_singleton.mp (Finset.mem_filter.mp hb).2).symm
    have h3 : F₃.card ≤ 2 := card_filter_mem_clique_le_two g hcl_456
    have hcard := (Finset.card_le_card hcov).trans
      ((Finset.card_union_le F₁ (F₂ ∪ F₃)).trans
        (Nat.add_le_add_left (Finset.card_union_le F₂ F₃) _))
    rw [Finset.card_fin] at hcard; omega
  have hn4 : n = 4 := le_antisymm hn_le hn
  subst hn4
  refine ⟨rfl, ?_⟩
  have not_mem_of_clique_pair {v : Fin 7} {K₁ K₂ : Finset (Fin 7)}
      (hK₁ : figureTwoGraph.IsClique (K₁ : Set (Fin 7)))
      (hK₂ : figureTwoGraph.IsClique (K₂ : Set (Fin 7)))
      (hcov_v : ∀ w : Fin 7, w ≠ v → w ∈ K₁ ∨ w ∈ K₂) : ∃ i : Fin 5, g i = v := by
    by_contra! hno
    let A := Finset.univ.filter (fun i : Fin 5 ↦ g i ∈ K₁)
    let B := Finset.univ.filter (fun i : Fin 5 ↦ g i ∈ K₂)
    have hcov : (Finset.univ : Finset (Fin 5)) ⊆ A ∪ B := by
      intro i _; dsimp only [A, B]
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hcov_v (g i) (hno i)
    have hA : A.card ≤ 2 := card_filter_mem_clique_le_two g hK₁
    have hB : B.card ≤ 2 := card_filter_mem_clique_le_two g hK₂
    have hcard := (Finset.card_le_card hcov).trans (Finset.card_union_le A B)
    rw [Finset.card_fin] at hcard; omega
  obtain ⟨i₀, hi₀⟩ := not_mem_of_clique_pair (v := 0) hcl_123 hcl_456
    (by intro w hw; revert w hw; decide)
  obtain ⟨i₆, hi₆⟩ := not_mem_of_clique_pair (v := 6) hcl_012 hcl_345
    (by intro w hw; revert w hw; decide)
  have end_of_simp {i : Fin 5} (hsimp : figureTwoGraph.IsSimplicial (g i)) :
      i = 0 ∨ i = Fin.last 4 := by
    rw [isSimplicial_iff] at hsimp
    fin_cases i
    · exact .inl rfl
    · exact absurd (g.map_adj_iff.mp (hsimp (g.map_adj_iff.mpr (by decide : (pathGraph 5).Adj 1 0))
        (g.map_adj_iff.mpr (by decide : (pathGraph 5).Adj 1 2)) (g.injective.ne (by decide))))
        (by decide)
    · exact absurd (g.map_adj_iff.mp (hsimp (g.map_adj_iff.mpr (by decide : (pathGraph 5).Adj 2 1))
        (g.map_adj_iff.mpr (by decide : (pathGraph 5).Adj 2 3)) (g.injective.ne (by decide))))
        (by decide)
    · exact absurd (g.map_adj_iff.mp (hsimp (g.map_adj_iff.mpr (by decide : (pathGraph 5).Adj 3 2))
        (g.map_adj_iff.mpr (by decide : (pathGraph 5).Adj 3 4)) (g.injective.ne (by decide))))
        (by decide)
    · exact .inr rfl
  have hi₀_end := end_of_simp (hi₀.symm ▸ (isSimplicial_figureTwoGraph_iff 0).mpr (.inl rfl))
  have hi₆_end := end_of_simp (hi₆.symm ▸ (isSimplicial_figureTwoGraph_iff 6).mpr (.inr rfl))
  rcases hi₀_end with rfl | rfl <;> rcases hi₆_end with rfl | rfl
  · exact absurd (hi₀.symm.trans hi₆) (by decide)
  · exact .inl ⟨hi₀, hi₆⟩
  · exact .inr ⟨hi₆, hi₀⟩
  · exact absurd (hi₀.symm.trans hi₆) (by decide)

/-- Every induced `n`-gem `f : gemGraph n ↪g solvedFourGemGraph` with `4 ≤ n` is solved in
`solvedFourGemGraph` (forcing `n = 4`, spine endpoints `{0, 6}`, apex `7`, and solving `P_4`
`0 - 1 - 4 - 6` or `6 - 4 - 1 - 0`). -/
theorem isSolvedGem_of_four_le_solvedFourGemGraph ⦃n : ℕ⦄ (hn : 4 ≤ n)
    (f : gemGraph n ↪g solvedFourGemGraph) :
    solvedFourGemGraph.IsSolvedGem f := by
  have hlt := val_some_lt_seven_of_gemGraph_embedding hn f
  let g : pathGraph (n + 1) ↪g figureTwoGraph :=
    { toFun := fun i ↦ ⟨(f (some i)).val, hlt i⟩
      inj' := fun i j hij ↦ Option.some.inj <| f.injective <| Fin.ext (Fin.mk.inj hij)
      map_rel_iff' := fun {i j} ↦ by
        change figureTwoGraph.Adj ⟨(f (some i)).val, hlt i⟩ ⟨(f (some j)).val, hlt j⟩ ↔
          (pathGraph (n + 1)).Adj i j
        rw [← gemGraph_adj_some_some n i j, ← f.map_adj_iff, solvedFourGemGraph_adj]
        refine ⟨fun h ↦ .inl ⟨hlt i, hlt j, h⟩, fun h ↦ ?_⟩
        have hi := hlt i; have hj := hlt j
        rcases h with ⟨_, _, hadj⟩ | ⟨hi7, _⟩ | ⟨hj7, _⟩ | ⟨hi8, _⟩ | ⟨_, hj8⟩
        · exact hadj
        · exact absurd (congrArg Fin.val hi7) (by omega)
        · exact absurd (congrArg Fin.val hj7) (by omega)
        · exact absurd (congrArg Fin.val hi8) (by omega)
        · exact absurd (congrArg Fin.val hj8) (by omega) }
  obtain ⟨rfl, hend⟩ := endpoints_of_pathGraph_embedding_figureTwoGraph hn g
  have lift_eq {i : Fin 5} {c : Fin 7} (hgi : g i = c) :
      f (some i) = ⟨c.val, by omega⟩ := by
    have hval : (g i).val = c.val := congrArg Fin.val hgi
    exact Fin.ext hval
  have hadj_a : solvedFourGemGraph.Adj (f none) (f (some 0)) :=
    f.map_adj_iff.mpr (gemGraph_adj_none_some 4 0)
  have hadj_b : solvedFourGemGraph.Adj (f none) (f (some (Fin.last 4))) :=
    f.map_adj_iff.mpr (gemGraph_adj_none_some 4 (Fin.last 4))
  have common06_eq_seven (w : Fin 9) (hw0 : solvedFourGemGraph.Adj w 0)
      (hw6 : solvedFourGemGraph.Adj w 6) : w = 7 := by revert w hw0 hw6; decide
  rw [isSolvedGem_iff]
  rcases hend with ⟨h0, h6⟩ | ⟨h6, h0⟩
  · have hf0 : f (some 0) = 0 := lift_eq h0
    have hf6 : f (some (Fin.last 4)) = 6 := lift_eq h6
    have hfnone : f none = 7 := common06_eq_seven (f none) (hf0 ▸ hadj_a) (hf6 ▸ hadj_b)
    refine ⟨solvingPathZeroSix.copy hf0.symm hf6.symm,
      (Walk.isInducedPath_copy _ _ _).mpr isInducedPath_solvingPathZeroSix,
      by simp [solvingPathZeroSix], ?_⟩
    rw [Walk.support_copy, hfnone]; decide
  · have hf6 : f (some 0) = 6 := lift_eq h6
    have hf0 : f (some (Fin.last 4)) = 0 := lift_eq h0
    have hfnone : f none = 7 := common06_eq_seven (f none) (hf0 ▸ hadj_b) (hf6 ▸ hadj_a)
    refine ⟨solvingPathZeroSix.reverse.copy hf6.symm hf0.symm,
      (Walk.isInducedPath_copy _ _ _).mpr isInducedPath_solvingPathZeroSix.reverse,
      by simp [solvingPathZeroSix], ?_⟩
    rw [Walk.support_copy, Walk.support_reverse, List.mem_reverse, hfnone]; decide

/-- `solvedFourGemGraph` is an $l^3$-convex geometry. -/
theorem isLkConvexGeometry_three_solvedFourGemGraph :
    solvedFourGemGraph.IsLkConvexGeometry 3 :=
  (isLkConvexGeometry_three_iff connected_solvedFourGemGraph).mpr
    ⟨isChordal_solvedFourGemGraph, diam_solvedFourGemGraph.le,
      isSolvedGem_of_four_le_solvedFourGemGraph⟩

/-- Joint intended-domain non-vacuity witness for `SimpleGraph.isLkConvexGeometry_three_iff`:
`solvedFourGemGraph` is a finite connected chordal simple graph of exact diameter `3` that contains
an induced `4`-gem, has every induced `n`-gem (`4 ≤ n`) solved, and is an $l^3$-convex geometry. -/
theorem solvedFourGemGraph_joint_witness :
    solvedFourGemGraph.Connected ∧ solvedFourGemGraph.IsChordal ∧
      solvedFourGemGraph.diam = 3 ∧ Nonempty (gemGraph 4 ↪g solvedFourGemGraph) ∧
      (∀ ⦃n : ℕ⦄, 4 ≤ n →
        ∀ f : gemGraph n ↪g solvedFourGemGraph, solvedFourGemGraph.IsSolvedGem f) ∧
      solvedFourGemGraph.IsLkConvexGeometry 3 :=
  ⟨connected_solvedFourGemGraph, isChordal_solvedFourGemGraph, diam_solvedFourGemGraph,
    ⟨solvedFourGemEmbedding⟩, isSolvedGem_of_four_le_solvedFourGemGraph,
    isLkConvexGeometry_three_solvedFourGemGraph⟩

end SolvedFourGemGraph

end SimpleGraph
