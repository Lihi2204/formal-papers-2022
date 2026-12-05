/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Damnjanović, Marko Milošević, Dragan
   Stevanović, "A note on extremal Sombor indices of trees with a given degree sequence",
   arXiv:2211.11920, https://arxiv.org/abs/2211.11920, DOI:
   https://doi.org/10.46793/match.90-1.197D. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_11920.WangSombor

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete Extremal and Figure 1 Witnesses for Sombor Indices (`arXiv:2211.11920`)

Concrete intended-domain and non-uniqueness witnesses complementing
`Papers.arxiv_2211_11920.WangSombor`:

1. **Strict Sombor sandwich (`wangWitnessTreeEight_sombor_strict_sandwich`)**: explicit evaluation
   on `wangWitnessTreeEight` (`Fin 8`, internal degree sequence `[4, 3, 2]`), proving strict
   separation
   `SO(internalGreedyTree [4, 3, 2]) < SO(wangWitnessTreeEight) < SO(altGreedyTree [4, 3, 2])`.
2. **Equal-index non-isomorphic alternating greedy trees (`altWitness_sombor_nonisomorphic`)**:
   non-isomorphism and equality of `somborIndex` for `altWitnessA` and `altWitnessB`
   (`[4, 3, 3, 3, 2, 2]`).
3. **Figure 1 construction (`[5, 4, 3, 3, 3, 2, 2, 2]`)**: `fig1TreeA` and `fig1TreeB`, obtained by
   grafting `altGreedyStar 1 [5]` onto leaf `fig1LeafT3` of `altWitnessA` and `altWitnessB`, proved
   to be non-isomorphic alternating greedy trees attaining the common maximum Sombor index across
   all trees with internal degree sequence `[5, 4, 3, 3, 3, 2, 2, 2]`.

## Main declarations

- `Papers.arxiv_2211_11920.wangWitnessTreeEight_sombor_strict_sandwich`
- `Papers.arxiv_2211_11920.altWitness_sombor_nonisomorphic`
- `Papers.arxiv_2211_11920.AltWitnessVert`
- `Papers.arxiv_2211_11920.decidableEqAltWitnessVert`,
  `Papers.arxiv_2211_11920.decidableEqAltWitnessVert_def`
- `Papers.arxiv_2211_11920.fig1LeafT3`, `Papers.arxiv_2211_11920.fig1LeafT3_def`
- `Papers.arxiv_2211_11920.fig1TreeA`, `Papers.arxiv_2211_11920.fig1TreeA_def`
- `Papers.arxiv_2211_11920.fig1TreeB`, `Papers.arxiv_2211_11920.fig1TreeB_def`
- `Papers.arxiv_2211_11920.instDecidableRelFig1TreeAAdj`,
  `Papers.arxiv_2211_11920.instDecidableRelFig1TreeBAdj`
- `Papers.arxiv_2211_11920.isAltGreedyTree_fig1TreeA`,
  `Papers.arxiv_2211_11920.isAltGreedyTree_fig1TreeB`
- `Papers.arxiv_2211_11920.isEmpty_iso_fig1TreeA_fig1TreeB`,
  `Papers.arxiv_2211_11920.fig1Tree_sombor_extremal`

## Source correspondence

Corresponds to `arxiv_version.tex`:
- Non-isomorphic alternating greedy trees for `(5, 4, 3, 3, 3, 2, 2, 2)` (lines 112--133)
- Extremal Sombor index Corollary applied to concrete trees (lines 185--188)

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2211_11920

open SimpleGraph

/-! ### 1. Strict Separation Witness (`Fin 8`, `[4, 3, 2]`) -/

section StrictSandwich

private def altWitnessEight : SimpleGraph (Fin 8) where
  Adj a b := (a = 0 ∧ (b = 1 ∨ b = 2)) ∨ (b = 0 ∧ (a = 1 ∨ a = 2)) ∨
    (a = 1 ∧ (b = 3 ∨ b = 4 ∨ b = 5)) ∨ (b = 1 ∧ (a = 3 ∨ a = 4 ∨ a = 5)) ∨
    (a = 2 ∧ (b = 6 ∨ b = 7)) ∨ (b = 2 ∧ (a = 6 ∨ a = 7))
  symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h | h | h <;> tauto⟩
  loopless := ⟨fun x ↦ by fin_cases x <;> decide⟩

private instance instDecidableRelAltWitnessEightAdj : DecidableRel altWitnessEight.Adj :=
  fun _ _ ↦ by dsimp [altWitnessEight]; infer_instance

private theorem isTree_altWitnessEight : altWitnessEight.IsTree := by
  rw [isTree_iff_connected_and_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← edgeFinset_card]
  refine ⟨(connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨0⟩⟩, by decide⟩
  have h0 : ∀ v : Fin 8, altWitnessEight.Reachable 0 v := fun v ↦ by
    fin_cases v <;> try exact Adj.reachable (by decide)
    · exact Reachable.rfl
    · exact (Adj.reachable (v := (1 : Fin 8)) (by decide)).trans (Adj.reachable (by decide))
    · exact (Adj.reachable (v := (1 : Fin 8)) (by decide)).trans (Adj.reachable (by decide))
    · exact (Adj.reachable (v := (1 : Fin 8)) (by decide)).trans (Adj.reachable (by decide))
    · exact (Adj.reachable (v := (2 : Fin 8)) (by decide)).trans (Adj.reachable (by decide))
    · exact (Adj.reachable (v := (2 : Fin 8)) (by decide)).trans (Adj.reachable (by decide))
  exact (h0 a).symm.trans (h0 b)

private theorem isAltGreedyTree_altWitnessEight : IsAltGreedyTree [4, 3, 2] altWitnessEight := by
  refine IsAltGreedyTree.of_star (List.cons_ne_nil 4 [3, 2]) (by decide) (by decide) ⟨?_⟩
  let f : Fin 8 → AltGreedyStarVert 2 [4, 3] := fun
    | 0 => none | 1 => some (.inl 0) | 2 => some (.inl 1)
    | 3 => some (.inr ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩)
    | 4 => some (.inr ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩)
    | 5 => some (.inr ⟨⟨0, by decide⟩, ⟨2, by decide⟩⟩)
    | 6 => some (.inr ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩)
    | 7 => some (.inr ⟨⟨1, by decide⟩, ⟨1, by decide⟩⟩)
  let g : AltGreedyStarVert 2 [4, 3] → Fin 8 := fun
    | none => 0 | some (.inl ⟨0, _⟩) => 1 | some (.inl ⟨1, _⟩) => 2
    | some (.inr ⟨⟨0, _⟩, ⟨0, _⟩⟩) => 3 | some (.inr ⟨⟨0, _⟩, ⟨1, _⟩⟩) => 4
    | some (.inr ⟨⟨0, _⟩, ⟨2, _⟩⟩) => 5 | some (.inr ⟨⟨1, _⟩, ⟨0, _⟩⟩) => 6
    | some (.inr ⟨⟨1, _⟩, ⟨1, _⟩⟩) => 7
  have hfg : Function.LeftInverse g f := fun x ↦ by fin_cases x <;> rfl
  have hgf : Function.RightInverse g f := fun
    | none => rfl | some (.inl ⟨0, _⟩) => rfl | some (.inl ⟨1, _⟩) => rfl
    | some (.inr ⟨⟨0, _⟩, ⟨0, _⟩⟩) => rfl | some (.inr ⟨⟨0, _⟩, ⟨1, _⟩⟩) => rfl
    | some (.inr ⟨⟨0, _⟩, ⟨2, _⟩⟩) => rfl | some (.inr ⟨⟨1, _⟩, ⟨0, _⟩⟩) => rfl
    | some (.inr ⟨⟨1, _⟩, ⟨1, _⟩⟩) => rfl
  have hmap : ∀ a b : Fin 8, altWitnessEight.Adj a b →
      (altGreedyStar ([4, 3, 2].getLast (List.cons_ne_nil 4 [3, 2])) [4, 3, 2].dropLast).Adj
        (f a) (f b) := by
    intro a b hab
    change (altGreedyStar 2 [4, 3]).Adj (f a) (f b)
    rcases hab with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ |
        ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
      dsimp only [f] <;>
      first | exact True.intro | rfl
  exact isTree_altWitnessEight.isoOfMapAdj (isTree_altGreedyStar _ _) ⟨f, g, hfg, hgf⟩ hmap

/-- Concrete strict Sombor sandwich on `Fin 8` for `d = [4, 3, 2]` (jointly witnessing non-vacuity
of `wang_theorem_canonical` and `somborIndex_extremal_canonical` on `wangWitnessTreeEight`):
`SO(internalGreedyTree [4, 3, 2]) < SO(wangWitnessTreeEight) < SO(altGreedyTree [4, 3, 2])`. -/
theorem wangWitnessTreeEight_sombor_strict_sandwich :
    wangWitnessTreeEight.IsTree ∧ wangWitnessTreeEight.HasInternalDegSeq [4, 3, 2] ∧
      let _ := Classical.decRel (altGreedyTree [4, 3, 2]).Adj
      (internalGreedyTree [4, 3, 2]).somborIndex < wangWitnessTreeEight.somborIndex ∧
        wangWitnessTreeEight.somborIndex < (altGreedyTree [4, 3, 2]).somborIndex := by
  classical
  have hd_seq : IsInternalDegSeq [4, 3, 2] := by simp
  have hhasW : wangWitnessTreeEight.HasInternalDegSeq [4, 3, 2] :=
    wang_witness_strict_sandwich.1
  have hdW : wangWitnessTreeEight.degree 0 = 4 ∧ wangWitnessTreeEight.degree 1 = 3 ∧
      wangWitnessTreeEight.degree 2 = 2 ∧ wangWitnessTreeEight.degree 3 = 1 ∧
      wangWitnessTreeEight.degree 4 = 1 ∧ wangWitnessTreeEight.degree 5 = 1 ∧
      wangWitnessTreeEight.degree 6 = 1 ∧ wangWitnessTreeEight.degree 7 = 1 := by decide
  have hsoW : wangWitnessTreeEight.somborIndex = Real.sqrt 25 + 3 * Real.sqrt 17 +
      Real.sqrt 13 + Real.sqrt 10 + Real.sqrt 5 := by
    have hE : wangWitnessTreeEight.edgeFinset =
        {s(0, 1), s(0, 3), s(0, 4), s(0, 5), s(1, 2), s(1, 6), s(2, 7)} := by decide
    rw [somborIndex_def, edgeDegreeSum_def, edgeWeightSum_def, hE,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Sym2.lift_mk, hdW]
    norm_num; ring
  have hG_deg : (internalGreedyTree [4, 3, 2]).degree ⟨0, by decide⟩ = 4 ∧
      (internalGreedyTree [4, 3, 2]).degree ⟨1, by decide⟩ = 3 ∧
      (internalGreedyTree [4, 3, 2]).degree ⟨2, by decide⟩ = 2 ∧
      (internalGreedyTree [4, 3, 2]).degree ⟨3, by decide⟩ = 1 ∧
      (internalGreedyTree [4, 3, 2]).degree ⟨4, by decide⟩ = 1 ∧
      (internalGreedyTree [4, 3, 2]).degree ⟨5, by decide⟩ = 1 ∧
      (internalGreedyTree [4, 3, 2]).degree ⟨6, by decide⟩ = 1 ∧
      (internalGreedyTree [4, 3, 2]).degree ⟨7, by decide⟩ = 1 := by decide
  have hsoG : (internalGreedyTree [4, 3, 2]).somborIndex = Real.sqrt 25 + Real.sqrt 20 +
      2 * Real.sqrt 17 + 2 * Real.sqrt 10 + Real.sqrt 5 := by
    have hE : (internalGreedyTree [4, 3, 2]).edgeFinset =
        {s(⟨0, by decide⟩, ⟨1, by decide⟩), s(⟨0, by decide⟩, ⟨2, by decide⟩),
         s(⟨0, by decide⟩, ⟨3, by decide⟩), s(⟨0, by decide⟩, ⟨4, by decide⟩),
         s(⟨1, by decide⟩, ⟨5, by decide⟩), s(⟨1, by decide⟩, ⟨6, by decide⟩),
         s(⟨2, by decide⟩, ⟨7, by decide⟩)} := by decide
    rw [somborIndex_def, edgeDegreeSum_def, edgeWeightSum_def, hE,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Sym2.lift_mk, hG_deg]
    norm_num; ring
  have hA_deg : altWitnessEight.degree 0 = 2 ∧ altWitnessEight.degree 1 = 4 ∧
      altWitnessEight.degree 2 = 3 ∧ altWitnessEight.degree 3 = 1 ∧
      altWitnessEight.degree 4 = 1 ∧ altWitnessEight.degree 5 = 1 ∧
      altWitnessEight.degree 6 = 1 ∧ altWitnessEight.degree 7 = 1 := by decide
  have hsoStar : altWitnessEight.somborIndex = Real.sqrt 20 + Real.sqrt 13 +
      3 * Real.sqrt 17 + 2 * Real.sqrt 10 := by
    have hE : altWitnessEight.edgeFinset =
        {s(0, 1), s(0, 2), s(1, 3), s(1, 4), s(1, 5), s(2, 6), s(2, 7)} := by decide
    rw [somborIndex_def, edgeDegreeSum_def, edgeWeightSum_def, hE,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Sym2.lift_mk, hA_deg]
    norm_num; ring
  have hsoA : (altGreedyTree [4, 3, 2]).somborIndex = Real.sqrt 20 + Real.sqrt 13 +
      3 * Real.sqrt 17 + 2 * Real.sqrt 10 :=
    (somborIndex_eq_of_isAltGreedyTree (isAltGreedyTree_altGreedyTree hd_seq.2)
      isAltGreedyTree_altWitnessEight).trans hsoStar
  have hlt1 : Real.sqrt 20 + Real.sqrt 10 < Real.sqrt 13 + Real.sqrt 17 := by
    have hsq := (sombor_sqrt_add_lt_iff_sq_prod 4 3 2 1).mpr
      ((sombor_sq_prod_lt_iff 4 3 2 1).mpr (by norm_num))
    norm_num at hsq; linarith
  have hlt2 : Real.sqrt 25 + Real.sqrt 5 < Real.sqrt 10 + Real.sqrt 20 := by
    have hsq := (sombor_sqrt_add_lt_iff_sq_prod 4 1 3 2).mpr
      ((sombor_sq_prod_lt_iff 4 1 3 2).mpr (by norm_num))
    norm_num at hsq; linarith
  refine ⟨isTree_wangWitnessTreeEight, hhasW, ?_, ?_⟩ <;> linarith

end StrictSandwich

/-! ### 2. Non-Isomorphic Alternating Greedy Trees (`altWitness` and Figure 1) -/

section FigOneWitnesses

/-- Non-isomorphic alternating greedy trees `altWitnessA` and `altWitnessB` for
`[4, 3, 3, 3, 2, 2]` achieve identical Sombor indices. -/
theorem altWitness_sombor_nonisomorphic :
    IsAltGreedyTree [4, 3, 3, 3, 2, 2] altWitnessA ∧
      IsAltGreedyTree [4, 3, 3, 3, 2, 2] altWitnessB ∧
      IsEmpty (altWitnessA ≃g altWitnessB) ∧
      altWitnessA.somborIndex = altWitnessB.somborIndex :=
  ⟨isAltGreedyTree_altWitnessA, isAltGreedyTree_altWitnessB, isEmpty_iso_altWitnessA_altWitnessB,
    somborIndex_eq_of_isAltGreedyTree isAltGreedyTree_altWitnessA isAltGreedyTree_altWitnessB⟩

/-- Vertex type of `altWitnessA` and `altWitnessB` for `[4, 3, 3, 3, 2, 2]`. -/
abbrev AltWitnessVert : Type :=
  AltStepTwoVert ⊕ {w : AltGreedyStarVert 1 [4] // w ≠ altGreedyStarRoot 1 [4]}

/-- Explicit decidable equality on `AltWitnessVert` avoiding synthesis size-limit blowup. -/
def decidableEqAltWitnessVert : DecidableEq AltWitnessVert :=
  @instDecidableEqSum _ _ inferInstance inferInstance

/-- Definitional unfolding of `decidableEqAltWitnessVert`. -/
theorem decidableEqAltWitnessVert_def :
    decidableEqAltWitnessVert = @instDecidableEqSum _ _ inferInstance inferInstance :=
  rfl

/-- Leaf vertex of `T_3` in `altWitnessA` and `altWitnessB` onto which `altGreedyStar 1 [5]` is
grafted to form `fig1TreeA` and `fig1TreeB`. -/
def fig1LeafT3 : AltWitnessVert :=
  .inl (.inr ⟨some (.inr ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩), by simp [altGreedyStarRoot_eq_none]⟩)

/-- Definitional unfolding of `fig1LeafT3`. -/
theorem fig1LeafT3_def :
    fig1LeafT3 =
      .inl (.inr ⟨some (.inr ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩),
        by simp [altGreedyStarRoot_eq_none]⟩) :=
  rfl

/-- First 19-vertex alternating greedy tree for `[5, 4, 3, 3, 3, 2, 2, 2]` (Figure 1), obtained
by grafting `altGreedyStar 1 [5]` onto `fig1LeafT3` of `altWitnessA`. -/
def fig1TreeA :
    SimpleGraph (AltWitnessVert ⊕ {w : AltGreedyStarVert 1 [5] // w ≠ altGreedyStarRoot 1 [5]}) :=
  graftAtLeaf altWitnessA fig1LeafT3 (altGreedyStar 1 [5]) (altGreedyStarRoot 1 [5])

/-- Definitional unfolding of `fig1TreeA`. -/
theorem fig1TreeA_def :
    fig1TreeA =
      graftAtLeaf altWitnessA fig1LeafT3 (altGreedyStar 1 [5]) (altGreedyStarRoot 1 [5]) :=
  rfl

/-- Second 19-vertex alternating greedy tree for `[5, 4, 3, 3, 3, 2, 2, 2]` (Figure 1), obtained
by grafting `altGreedyStar 1 [5]` onto `fig1LeafT3` of `altWitnessB`. -/
def fig1TreeB :
    SimpleGraph (AltWitnessVert ⊕ {w : AltGreedyStarVert 1 [5] // w ≠ altGreedyStarRoot 1 [5]}) :=
  graftAtLeaf altWitnessB fig1LeafT3 (altGreedyStar 1 [5]) (altGreedyStarRoot 1 [5])

/-- Definitional unfolding of `fig1TreeB`. -/
theorem fig1TreeB_def :
    fig1TreeB =
      graftAtLeaf altWitnessB fig1LeafT3 (altGreedyStar 1 [5]) (altGreedyStarRoot 1 [5]) :=
  rfl

/-- Decidability of adjacency in `fig1TreeA`. -/
instance instDecidableRelFig1TreeAAdj : DecidableRel fig1TreeA.Adj :=
  @instDecidableRelGraftAtLeafAdj _ _ decidableEqAltWitnessVert
    altWitnessA fig1LeafT3 (altGreedyStar 1 [5]) (altGreedyStarRoot 1 [5]) _ _

/-- Decidability of adjacency in `fig1TreeB`. -/
instance instDecidableRelFig1TreeBAdj : DecidableRel fig1TreeB.Adj :=
  @instDecidableRelGraftAtLeafAdj _ _ decidableEqAltWitnessVert
    altWitnessB fig1LeafT3 (altGreedyStar 1 [5]) (altGreedyStarRoot 1 [5]) _ _

private lemma min_neighbor_deg_of_leaf_sum {G : SimpleGraph AltWitnessVert} [DecidableRel G.Adj]
    (h1 : ∀ l : AltWitnessVert, G.degree l = 1 → 3 ≤ ∑ w ∈ G.neighborFinset l, G.degree w)
    (l w : AltWitnessVert) (hl : G.degree l = 1) (hlw : G.Adj l w) : 3 ≤ G.degree w := by
  obtain ⟨_, _, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hl
  have hnf : G.neighborFinset l = {w} := by
    ext t; rw [mem_neighborFinset, Finset.mem_singleton]
    exact ⟨fun hlt ↦ (huniq t hlt).trans (huniq w hlw).symm, fun htw ↦ htw ▸ hlw⟩
  have hs := h1 l hl
  rwa [hnf, Finset.sum_singleton] at hs

private lemma degree_fig1TreeA_inl_ne {x : AltWitnessVert} (hx : x ≠ fig1LeafT3) :
    fig1TreeA.degree (.inl x) = altWitnessA.degree x := by
  let _ : DecidableEq AltWitnessVert := decidableEqAltWitnessVert
  exact degree_graftAtLeaf_inl_ne altWitnessA fig1LeafT3 (altGreedyStar 1 [5])
    (altGreedyStarRoot 1 [5]) hx

private lemma degree_fig1TreeA_inl_ge {x : AltWitnessVert} (hx : 2 ≤ altWitnessA.degree x) :
    2 ≤ fig1TreeA.degree (.inl x) := by
  let _ : DecidableEq AltWitnessVert := decidableEqAltWitnessVert
  by_cases hxeq : x = fig1LeafT3
  · subst hxeq
    have hself : fig1TreeA.degree (.inl fig1LeafT3) = altWitnessA.degree fig1LeafT3 + 1 := by
      have h := degree_graftAtLeaf_inl_self altWitnessA fig1LeafT3 (altGreedyStar 1 [5])
        (altGreedyStarRoot 1 [5])
      rwa [degree_altGreedyStar_root] at h
    omega
  · rwa [degree_fig1TreeA_inl_ne hxeq]

private lemma degree_fig1TreeB_inl_self :
    fig1TreeB.degree (.inl fig1LeafT3) = altWitnessB.degree fig1LeafT3 + 1 := by
  let _ : DecidableEq AltWitnessVert := decidableEqAltWitnessVert
  have h := degree_graftAtLeaf_inl_self altWitnessB fig1LeafT3 (altGreedyStar 1 [5])
    (altGreedyStarRoot 1 [5])
  rw [degree_altGreedyStar_root] at h
  exact h

private lemma degree_fig1TreeB_inl_ne {x : AltWitnessVert} (hx : x ≠ fig1LeafT3) :
    fig1TreeB.degree (.inl x) = altWitnessB.degree x := by
  let _ : DecidableEq AltWitnessVert := decidableEqAltWitnessVert
  exact degree_graftAtLeaf_inl_ne altWitnessB fig1LeafT3 (altGreedyStar 1 [5])
    (altGreedyStarRoot 1 [5]) hx

private lemma degree_fig1TreeB_inr
    (x : {w : AltGreedyStarVert 1 [5] // w ≠ altGreedyStarRoot 1 [5]}) :
    fig1TreeB.degree (.inr x) = (altGreedyStar 1 [5]).degree x.1 := by
  let _ : DecidableEq AltWitnessVert := decidableEqAltWitnessVert
  exact degree_graftAtLeaf_inr altWitnessB fig1LeafT3 (altGreedyStar 1 [5])
    (altGreedyStarRoot 1 [5]) x

private lemma hex_leaf_altWitnessB (x : AltWitnessVert) (hx : altWitnessB.degree x = 3) :
    ∃ l : AltWitnessVert, l ≠ fig1LeafT3 ∧ altWitnessB.Adj x l ∧ altWitnessB.degree l = 1 := by
  rcases x with (a | ⟨w₀, hw₀⟩) | ⟨z₀, hz₀⟩
  · fin_cases a
    · exact ⟨.inl (.inl 3), (fun h ↦ by cases Sum.inl.inj h), by decide, by decide⟩
    · exact ⟨.inl (.inl 5), (fun h ↦ by cases Sum.inl.inj h), by decide, by decide⟩
    · exfalso; revert hx; decide
    · exfalso; revert hx; decide
    · exfalso; revert hx; decide
    · exfalso; revert hx; decide
  · rcases w₀ with _ | (i | p)
    · exact (hw₀ rfl).elim
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      refine ⟨.inl (.inr ⟨some (.inr ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩),
        by simp [altGreedyStarRoot_eq_none]⟩), ?_, ?_, by decide⟩
      · intro h
        have hval := congrArg
          (fun | .inl (.inr ⟨some (.inr p), _⟩) => p.2.1 | _ => 99) h
        simp [fig1LeafT3_def] at hval
      · change altWitnessB.Adj (.inl (.inr ⟨some (.inl 0), by simp [altGreedyStarRoot_eq_none]⟩))
          (.inl (.inr ⟨some (.inr ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩),
            by simp [altGreedyStarRoot_eq_none]⟩))
        decide
    · rcases p with ⟨i, j⟩
      fin_cases i; fin_cases j
      · change altWitnessB.degree (.inl (.inr ⟨some (.inr ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩),
          by simp [altGreedyStarRoot_eq_none]⟩)) = 3 at hx
        exfalso; revert hx; decide
      · change altWitnessB.degree (.inl (.inr ⟨some (.inr ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩),
          by simp [altGreedyStarRoot_eq_none]⟩)) = 3 at hx
        exfalso; revert hx; decide
  · rcases z₀ with _ | (i | p)
    · exact (hz₀ rfl).elim
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      change altWitnessB.degree (.inr ⟨some (.inl 0), by simp [altGreedyStarRoot_eq_none]⟩) = 3
        at hx
      exfalso; revert hx; decide
    · rcases p with ⟨i, j⟩
      fin_cases i; fin_cases j
      · change altWitnessB.degree (.inr ⟨some (.inr ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩),
          by simp [altGreedyStarRoot_eq_none]⟩) = 3 at hx
        exfalso; revert hx; decide
      · change altWitnessB.degree (.inr ⟨some (.inr ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩),
          by simp [altGreedyStarRoot_eq_none]⟩) = 3 at hx
        exfalso; revert hx; decide
      · change altWitnessB.degree (.inr ⟨some (.inr ⟨⟨0, by decide⟩, ⟨2, by decide⟩⟩),
          by simp [altGreedyStarRoot_eq_none]⟩) = 3 at hx
        exfalso; revert hx; decide

/-- `fig1TreeA` is an alternating greedy tree for `[5, 4, 3, 3, 3, 2, 2, 2]`. -/
theorem isAltGreedyTree_fig1TreeA : IsAltGreedyTree [5, 4, 3, 3, 3, 2, 2, 2] fig1TreeA := by
  have hd : IsInternalDegSeq [5, 4, 3, 3, 3, 2, 2, 2] := by simp
  have hq : ([5, 4, 3, 3, 3, 2, 2, 2] : List ℕ).getLast
      (List.cons_ne_nil 5 [4, 3, 3, 3, 2, 2, 2]) = 2 := by simp
  have hdrop : ([5, 4, 3, 3, 3, 2, 2, 2] : List ℕ).dropLast.drop
      (([5, 4, 3, 3, 3, 2, 2, 2] : List ℕ).getLast
        (List.cons_ne_nil 5 [4, 3, 3, 3, 2, 2, 2]) - 1) = [4, 3, 3, 3, 2, 2] := by simp
  have htake : ([5, 4, 3, 3, 3, 2, 2, 2] : List ℕ).dropLast.take (2 - 1) = [5] := by simp
  have hv : altWitnessA.degree fig1LeafT3 = 1 := by decide
  have hu3 : ∀ u : AltWitnessVert, altWitnessA.Adj fig1LeafT3 u → altWitnessA.degree u = 3 := by
    decide
  have hsum3 : ∀ l : AltWitnessVert, altWitnessA.degree l = 1 →
      3 ≤ ∑ w ∈ altWitnessA.neighborFinset l, altWitnessA.degree w := by decide
  refine IsAltGreedyTree.of_graft (List.cons_ne_nil 5 [4, 3, 3, 3, 2, 2, 2]) hd.2 (by decide)
    (v := fig1LeafT3) (hdrop.symm ▸ isAltGreedyTree_altWitnessA) hv
    (fun l w hl hlw u hu ↦ by
      rw [hu3 u hu]; exact min_neighbor_deg_of_leaf_sum hsum3 l w hl hlw) ?_
  rw [hq, htake]; exact ⟨Iso.refl⟩

/-- `fig1TreeB` is an alternating greedy tree for `[5, 4, 3, 3, 3, 2, 2, 2]`. -/
theorem isAltGreedyTree_fig1TreeB : IsAltGreedyTree [5, 4, 3, 3, 3, 2, 2, 2] fig1TreeB := by
  have hd : IsInternalDegSeq [5, 4, 3, 3, 3, 2, 2, 2] := by simp
  have hq : ([5, 4, 3, 3, 3, 2, 2, 2] : List ℕ).getLast
      (List.cons_ne_nil 5 [4, 3, 3, 3, 2, 2, 2]) = 2 := by simp
  have hdrop : ([5, 4, 3, 3, 3, 2, 2, 2] : List ℕ).dropLast.drop
      (([5, 4, 3, 3, 3, 2, 2, 2] : List ℕ).getLast
        (List.cons_ne_nil 5 [4, 3, 3, 3, 2, 2, 2]) - 1) = [4, 3, 3, 3, 2, 2] := by simp
  have htake : ([5, 4, 3, 3, 3, 2, 2, 2] : List ℕ).dropLast.take (2 - 1) = [5] := by simp
  have hv : altWitnessB.degree fig1LeafT3 = 1 := by decide
  have hu3 : ∀ u : AltWitnessVert, altWitnessB.Adj fig1LeafT3 u → altWitnessB.degree u = 3 := by
    decide
  have hsum3 : ∀ l : AltWitnessVert, altWitnessB.degree l = 1 →
      3 ≤ ∑ w ∈ altWitnessB.neighborFinset l, altWitnessB.degree w := by decide
  refine IsAltGreedyTree.of_graft (List.cons_ne_nil 5 [4, 3, 3, 3, 2, 2, 2]) hd.2 (by decide)
    (v := fig1LeafT3) (hdrop.symm ▸ isAltGreedyTree_altWitnessB) hv
    (fun l w hl hlw u hu ↦ by
      rw [hu3 u hu]; exact min_neighbor_deg_of_leaf_sum hsum3 l w hl hlw) ?_
  rw [hq, htake]; exact ⟨Iso.refl⟩

/-- `fig1TreeA` and `fig1TreeB` are non-isomorphic alternating greedy trees for
`[5, 4, 3, 3, 3, 2, 2, 2]`. -/
theorem isEmpty_iso_fig1TreeA_fig1TreeB : IsEmpty (fig1TreeA ≃g fig1TreeB) := by
  let _ : DecidableEq AltWitnessVert := decidableEqAltWitnessVert
  refine ⟨fun e ↦ ?_⟩
  let v₀ : AltWitnessVert := .inl (.inl 0)
  let a₀ : AltWitnessVert ⊕ {w : AltGreedyStarVert 1 [5] // w ≠ altGreedyStarRoot 1 [5]} :=
    .inl v₀
  have hv₀_ne : v₀ ≠ fig1LeafT3 := by decide
  have hv₀_deg_A : fig1TreeA.degree a₀ = 3 := by
    have h1 : altWitnessA.degree v₀ = 3 := by decide
    rw [degree_fig1TreeA_inl_ne hv₀_ne, h1]
  have ha₀_noLeaf : ∀ y, fig1TreeA.Adj a₀ y → fig1TreeA.degree y ≠ 1 := by
    intro y hy
    rcases y with y₁ | y₂
    · rw [fig1TreeA_def] at hy
      have hy' : altWitnessA.Adj v₀ y₁ := (graftAtLeaf_adj_inl_inl ..).mp hy
      have hy_ge2 : ∀ z : AltWitnessVert, altWitnessA.Adj v₀ z → 2 ≤ altWitnessA.degree z := by
        decide
      have hy_deg : 2 ≤ fig1TreeA.degree (.inl y₁) := degree_fig1TreeA_inl_ge (hy_ge2 y₁ hy')
      omega
    · rw [fig1TreeA_def, graftAtLeaf_adj_inl_inr] at hy
      exact (hv₀_ne hy.1).elim
  have hu_deg : fig1TreeB.degree (e a₀) = 3 := by rw [e.degree_eq, hv₀_deg_A]
  have hu_noLeaf : ∀ y, fig1TreeB.Adj (e a₀) y → fig1TreeB.degree y ≠ 1 := by
    intro y hy
    have hxy := e.symm.map_adj_iff.mpr hy
    rw [e.symm_apply_apply] at hxy
    exact fun h1 ↦ ha₀_noLeaf (e.symm y) hxy (by rwa [e.symm.degree_eq])
  rcases h : e a₀ with z₁ | ⟨z₂, hz₂⟩
  · rw [h] at hu_deg hu_noLeaf
    have hne_leaf : z₁ ≠ fig1LeafT3 := by
      intro heq; subst heq
      have hdeg_f : altWitnessB.degree fig1LeafT3 = 1 := by decide
      rw [degree_fig1TreeB_inl_self, hdeg_f] at hu_deg
      omega
    have hz₁_deg : altWitnessB.degree z₁ = 3 := by
      rwa [degree_fig1TreeB_inl_ne hne_leaf] at hu_deg
    obtain ⟨l, hl_ne, hxl, hl_deg⟩ := hex_leaf_altWitnessB z₁ hz₁_deg
    refine hu_noLeaf (.inl l) ?_ ?_
    · rw [fig1TreeB_def, graftAtLeaf_adj_inl_inl]; exact hxl
    · rwa [degree_fig1TreeB_inl_ne hl_ne]
  · rw [h, degree_fig1TreeB_inr] at hu_deg
    rcases z₂ with _ | (i | p)
    · exact (hz₂ rfl).elim
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      rw [degree_altGreedyStar_inl 1 [5] (by decide) 0] at hu_deg
      exfalso; revert hu_deg; decide
    · rw [degree_altGreedyStar_inr] at hu_deg; omega

/-- `fig1TreeA` and `fig1TreeB` share the exact same Sombor index and maximize `somborIndex` across
all trees realizing the Figure 1 internal degree sequence `[5, 4, 3, 3, 3, 2, 2, 2]`. -/
theorem fig1Tree_sombor_extremal {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V)
    (hdT : T.HasInternalDegSeq [5, 4, 3, 3, 3, 2, 2, 2]) :
    fig1TreeA.somborIndex = fig1TreeB.somborIndex ∧
      T.somborIndex ≤ fig1TreeA.somborIndex ∧ T.somborIndex ≤ fig1TreeB.somborIndex := by
  have hd : IsInternalDegSeq [5, 4, 3, 3, 3, 2, 2, 2] := by simp
  refine ⟨somborIndex_eq_of_isAltGreedyTree isAltGreedyTree_fig1TreeA isAltGreedyTree_fig1TreeB,
    ?_, ?_⟩
  · exact (somborIndex_extremal_of_internalDegSeq hT hcard hd hdT isAltGreedyTree_fig1TreeA
      (isGreedyTree_internalGreedyTree [5, 4, 3, 3, 3, 2, 2, 2])).2
  · exact (somborIndex_extremal_of_internalDegSeq hT hcard hd hdT isAltGreedyTree_fig1TreeB
      (isGreedyTree_internalGreedyTree [5, 4, 3, 3, 3, 2, 2, 2])).2

end FigOneWitnesses

end Papers.arxiv_2211_11920
