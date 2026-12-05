module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hortensia Galeana-Sánchez, Felipe
   Hernández-Lorenzana, Rocío Sánchez-López, "Cycles of length 3 and 4 in edge-colored complete
   graphs with restrictions in the color transitions", arXiv:2207.01699,
   https://arxiv.org/abs/2207.01699. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_01699.Defs

import Mathlib.Tactic.FinCases

/-!
# Hypothesis-Tightness and Properly Colored Separation Witnesses

This module constructs and verifies, under standard Lean axioms, the three explicit
edge-colored complete-graph witnesses from `arXiv:2207.01699` establishing the tightness of the
hypotheses for short transition-compatible cycles and the strict generality of `H`-cycles over
properly colored cycles:

1. **Four-vertex hypothesis-tightness witness on `K_4` (`Fin 4`)**:
   `fourVertexDigraph` and `fourVertexColoring` give a symmetric `Fin 2`-transition coloring of
   `⊤ : SimpleGraph (Fin 4)` (`a = 0, b = 1, c = 2, d = 3`) in which every vertex's Kotzig
   auxiliary graph is complete `2`-partite (`2 < (4 + 1) / 2`), the `4`-cycle `(a, b, c, d, a)` has
   `0` obstructions, `(a, b, d, c, a)` has `2` obstructions `{a, c}`, `(a, d, b, c, a)` has `2`
   obstructions `{b, d}`, no `4`-cycle has `3` obstructions, each of the `3`-cycles `(a, b, c, a)`,
   `(a, c, d, a)`, and `(a, b, d, a)` has its single obstruction at `a`, `c`, and `d` respectively,
   and no `H`-cycle of length `3` contains `a`.
2. **Seven-vertex hypothesis-tightness witness on `K_7` (`Fin 7`)**:
   `sevenVertexDigraph` and `sevenVertexColoring` give a symmetric `Fin 7`-transition coloring of
   `⊤ : SimpleGraph (Fin 7)` (`(r, x, w, v, u, t, s) = (0, 1, 2, 3, 4, 5, 6)`) in which every
   vertex's Kotzig auxiliary graph is complete `4`-partite (`4 ≥ (7 + 1) / 2`), each of the `15`
   triangles through `r` has its exact single obstructed vertex, no `H`-cycle of length `3`
   contains `r`, and `(r, s, x, t, r)` is a `4`-cycle with `3` obstructions `{r, s, t}`.
3. **Five-vertex looped-transition separation witness on `K_5` (`Fin 5`)**:
   `fiveVertexLoopedDigraph` and `fiveVertexLoopedColoring` give a symmetric two-color transition
   coloring of `⊤ : SimpleGraph (Fin 5)` with one looped color and one unlooped color such that
   every vertex has complete `k_x`-partite Kotzig auxiliary graph with `k_x ≥ 3 = (5 + 1) / 2`,
   every simple cycle has at most `1` obstruction (hence no `3`-cycle has `2` obstructions and no
   `4`-cycle has `3` obstructions), every vertex lies in both an `H`-cycle of length `3` and an
   `H`-cycle of length `4`, yet every vertex has color degree at most `2 < (5 + 1) / 2` and `K_5`
   contains zero properly colored cycles of any length.

## Main declarations

- `Papers.«arxiv-2207.01699».TightnessExamples.completeMultipartiteIsoOfPart`,
  `Papers.«arxiv-2207.01699».TightnessExamples.kotzigGraph_adj_iff_part_ne`,
  `Papers.«arxiv-2207.01699».TightnessExamples.obstructionSet`,
  `Papers.«arxiv-2207.01699».TightnessExamples.ncard_obstructionSet_eq_cycleObstructionCount`,
  `Papers.«arxiv-2207.01699».TightnessExamples.exists_eq_walk3`,
  `Papers.«arxiv-2207.01699».TightnessExamples.exists_eq_walk4`
- `Papers.«arxiv-2207.01699».fourVertexDigraph`, `Papers.«arxiv-2207.01699».fourVertexColoring`,
  `Papers.«arxiv-2207.01699».fourVertexEdgePart`,
  `Papers.«arxiv-2207.01699».fourVertexKotzigGraphIso`,
  `Papers.«arxiv-2207.01699».fourVertex_obstructionSet_abcd`,
  `Papers.«arxiv-2207.01699».fourVertex_obstructionSet_abdc`,
  `Papers.«arxiv-2207.01699».fourVertex_obstructionSet_adbc`,
  `Papers.«arxiv-2207.01699».fourVertex_no_four_cycle_three_obstructions`,
  `Papers.«arxiv-2207.01699».fourVertex_three_triangles_obstructions`,
  `Papers.«arxiv-2207.01699».fourVertex_not_exists_three_isHCycle_zero`
- `Papers.«arxiv-2207.01699».sevenVertexDigraph`, `Papers.«arxiv-2207.01699».sevenVertexColoring`,
  `Papers.«arxiv-2207.01699».sevenVertexEdgePart`,
  `Papers.«arxiv-2207.01699».sevenVertexKotzigGraphIso`,
  `Papers.«arxiv-2207.01699».sevenVertex_fifteen_triangles_obstructions`,
  `Papers.«arxiv-2207.01699».sevenVertex_not_exists_three_isHCycle_zero`,
  `Papers.«arxiv-2207.01699».sevenVertex_obstructionSet_rsxt`,
  `Papers.«arxiv-2207.01699».sevenVertex_cycleObstructionCount_rsxt`
- `Papers.«arxiv-2207.01699».fiveVertexLoopedDigraph`,
  `Papers.«arxiv-2207.01699».fiveVertexLoopedColoring`,
  `Papers.«arxiv-2207.01699».fiveVertexEdgePart`,
  `Papers.«arxiv-2207.01699».fiveVertexKotzigGraphIso`,
  `Papers.«arxiv-2207.01699».fiveVertex_cycleObstructionCount_le_one`,
  `Papers.«arxiv-2207.01699».fiveVertex_exists_isHCycle_length_three_and_four`,
  `Papers.«arxiv-2207.01699».fiveVertex_colorDegree_lt_three`,
  `Papers.«arxiv-2207.01699».fiveVertex_not_exists_isProperlyColoredCycle`

## Source correspondence

- `Cycles_of_length_3_and_4_in_edge-colored_complete_graphs.tex`
  (`arXiv:2207.01699`):
  - Section 4, Observation 4.2 and Figure `\ref{fig:ejemplo}` (lines 314–324): `fourVertexDigraph`,
    `fourVertexColoring`, `fourVertexKotzigGraphIso`, `fourVertex_obstructionSet_abcd`,
    `fourVertex_obstructionSet_abdc`, `fourVertex_obstructionSet_adbc`,
    `fourVertex_no_four_cycle_three_obstructions`, `fourVertex_three_triangles_obstructions`,
    `fourVertex_not_exists_three_isHCycle_zero`.
  - Section 4, Observation 4.3 and Figure `\ref{fig:K7}` (lines 326–336; note that `(r,w,u,r)`
    appears twice typographically in the inline prose list of the `15` distinct triangles through
    `r`): `sevenVertexDigraph`, `sevenVertexColoring`, `sevenVertexKotzigGraphIso`,
    `sevenVertex_fifteen_triangles_obstructions`,
    `sevenVertex_not_exists_three_isHCycle_zero`, `sevenVertex_obstructionSet_rsxt`,
    `sevenVertex_cycleObstructionCount_rsxt`.
  - Section 4, Remark 4.1 and Figure `\ref{fig:contraejemplo}` (lines 683–693):
    `fiveVertexLoopedDigraph`, `fiveVertexLoopedColoring`, `fiveVertexKotzigGraphIso`,
    `fiveVertex_cycleObstructionCount_le_one`,
    `fiveVertex_exists_isHCycle_length_three_and_four`,
    `fiveVertex_colorDegree_lt_three`, `fiveVertex_not_exists_isProperlyColoredCycle`.
-/

@[expose] public section

open Finset Function SimpleGraph

namespace Papers.arxiv_2207_01699

/-! ### Partition Helpers, Obstruction Sets, and Short-Walk Decompositions -/

namespace TightnessExamples

section GeneralHelpers

variable {V C : Type*}

/-- Graph isomorphism from any simple graph whose adjacency is distinctness under `ePart` onto the
canonical `completeMultipartiteGraph` over the fibers of `ePart`. -/
def completeMultipartiteIsoOfPart {W : Type*} {K : SimpleGraph W} {k : ℕ} (ePart : W → Fin k)
    (hadj : ∀ a b : W, K.Adj a b ↔ ePart a ≠ ePart b) :
    K ≃g completeMultipartiteGraph (fun i : Fin k ↦ {a : W // ePart a = i}) where
  toFun a := ⟨ePart a, ⟨a, rfl⟩⟩
  invFun x := x.2.1
  left_inv _ := rfl
  right_inv := by rintro ⟨i, ⟨a, rfl⟩⟩; rfl
  map_rel_iff' := by simp [hadj]

/-- Any graph whose adjacency is distinctness under `ePart` is complete multipartite. -/
theorem isCompleteMultipartite_of_part {W : Type*} {K : SimpleGraph W} {k : ℕ}
    (ePart : W → Fin k) (hadj : ∀ a b : W, K.Adj a b ↔ ePart a ≠ ePart b) :
    K.IsCompleteMultipartite := by
  refine ⟨fun a b d hab hbd had ↦ ?_⟩
  rw [hadj, not_ne_iff] at hab hbd
  exact ((hadj a d).mp had) (hab.trans hbd)

/-- Surjectivity of `ePart` yields nonempty fibers for every part index `i : Fin k`. -/
theorem nonempty_fiber_of_surjective {W : Type*} {k : ℕ} {ePart : W → Fin k}
    (hsurj : Surjective ePart) (i : Fin k) : Nonempty {a : W // ePart a = i} :=
  let ⟨a, ha⟩ := hsurj i
  ⟨⟨a, ha⟩⟩

/-- Transporting a neighbor-set partition `nPart : G.neighborSet x → Fin k` across
`G.incidenceSetEquivNeighborSet x` characterizes adjacency in `kotzigGraph H c x`. -/
theorem kotzigGraph_adj_iff_part_ne [DecidableEq V] {G : SimpleGraph V}
    {H : Digraph C} (hH : H.IsSymmetric) {c : G.EdgeLabeling C} {x : V} {k : ℕ}
    (nPart : G.neighborSet x → Fin k)
    (hnPart : ∀ u w : G.neighborSet x, u ≠ w →
      (H.Adj (c.get x u.1 u.2) (c.get x w.1 w.2) ↔ nPart u ≠ nPart w))
    (a b : G.incidenceSet x) :
    (kotzigGraph H c x).Adj a b ↔
      nPart (G.incidenceSetEquivNeighborSet x a) ≠
        nPart (G.incidenceSetEquivNeighborSet x b) := by
  let ua := G.incidenceSetEquivNeighborSet x a
  let ub := G.incidenceSetEquivNeighborSet x b
  have hadj_a : G.Adj x ua.1 := ua.2
  have hadj_b : G.Adj x ub.1 := ub.2
  have ha_eq : (⟨a.1, G.incidenceSet_subset x a.2⟩ : G.edgeSet) =
      ⟨s(x, ua.1), G.mem_edgeSet.mpr hadj_a⟩ := by
    apply Subtype.ext
    exact (congrArg Subtype.val ((G.incidenceSetEquivNeighborSet x).symm_apply_apply a)).symm
  have hb_eq : (⟨b.1, b.2.1⟩ : G.edgeSet) = ⟨s(x, ub.1), G.mem_edgeSet.mpr hadj_b⟩ := by
    apply Subtype.ext
    exact (congrArg Subtype.val ((G.incidenceSetEquivNeighborSet x).symm_apply_apply b)).symm
  by_cases hab : a = b
  · subst hab; simp
  · have huab : ua ≠ ub := (G.incidenceSetEquivNeighborSet x).injective.ne hab
    rw [kotzigGraph_adj hH, and_iff_right hab, ha_eq, hb_eq]
    exact hnPart ua ub huab

/-- The set of obstructed vertices of a closed walk `p : G.Walk u u` under `(H, c)`. -/
def obstructionSet {G : SimpleGraph V} (H : Digraph C) (c : G.EdgeLabeling C) {u : V}
    (p : G.Walk u u) : Set V :=
  {v : V | ∃ i : Fin p.length, p.getVert i.val = v ∧ IsCycleObstructionAt H c p i}

lemma obstructionSet_def {G : SimpleGraph V} (H : Digraph C) (c : G.EdgeLabeling C) {u : V}
    (p : G.Walk u u) :
    obstructionSet H c p =
      {v : V | ∃ i : Fin p.length, p.getVert i.val = v ∧ IsCycleObstructionAt H c p i} := rfl

@[simp, grind =]
theorem mem_obstructionSet_iff {G : SimpleGraph V} {H : Digraph C} {c : G.EdgeLabeling C} {u v : V}
    {p : G.Walk u u} :
    v ∈ obstructionSet H c p ↔
      ∃ i : Fin p.length, p.getVert i.val = v ∧ IsCycleObstructionAt H c p i := .rfl

private lemma injective_getVert_of_isCycle {G : SimpleGraph V} {u : V} {p : G.Walk u u}
    (hp : p.IsCycle) : Injective (fun i : Fin p.length ↦ p.getVert i.val) := by
  cases p with
  | nil => exact (hp.not_nil .nil).elim
  | @cons _ w _ h q =>
    have htail : q.support.Nodup := by simpa using hp.support_nodup
    have hne : q.support ≠ [] := Walk.support_ne_nil q
    have hlast : q.support.getLast hne = u := Walk.getLast_support q
    let mid : List V := q.support.dropLast
    have hsplit : q.support = mid ++ [u] :=
      calc q.support = mid ++ [q.support.getLast hne] := (List.dropLast_append_getLast hne).symm
        _ = mid ++ [u] := by rw [hlast]
    have hperm : List.Perm (u :: mid) q.support := by
      rw [hsplit]; exact (List.perm_append_singleton u mid).symm
    have hnd : (u :: mid).Nodup := hperm.nodup_iff.mpr htail
    have hdrop_eq : (Walk.cons h q).support.dropLast = u :: mid := by
      simp only [Walk.support_cons, hsplit, ← List.cons_append, List.dropLast_concat]
    have hnd' : (Walk.cons h q).support.dropLast.Nodup := hdrop_eq ▸ hnd
    have hlen_dl : (Walk.cons h q).support.dropLast.length = (Walk.cons h q).length := by
      simp [Walk.length_support]
    intro i j hij
    dsimp only at hij
    have hi : (Walk.cons h q).getVert i.val =
        (Walk.cons h q).support.dropLast[i.val]'(by omega) := by
      rw [List.getElem_dropLast, Walk.getVert_eq_support_getElem _ i.isLt.le]
    have hj : (Walk.cons h q).getVert j.val =
        (Walk.cons h q).support.dropLast[j.val]'(by omega) := by
      rw [List.getElem_dropLast, Walk.getVert_eq_support_getElem _ j.isLt.le]
    rw [hi, hj] at hij
    have hidx := List.nodup_iff_injective_getElem.mp hnd'
      (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨j.val, by omega⟩) hij
    exact Fin.ext (Fin.mk.inj hidx)

/-- On any simple cycle `p`, the cardinality of `obstructionSet H c p` equals
`cycleObstructionCount H c p`. -/
theorem ncard_obstructionSet_eq_cycleObstructionCount {G : SimpleGraph V} (H : Digraph C)
    (c : G.EdgeLabeling C) {u : V} {p : G.Walk u u} (hp : p.IsCycle) :
    (obstructionSet H c p).ncard = cycleObstructionCount H c p := by
  classical
  let S : Finset (Fin p.length) :=
    Finset.univ.filter fun i : Fin p.length ↦ IsCycleObstructionAt H c p i
  have himg : obstructionSet H c p =
      (fun i : Fin p.length ↦ p.getVert i.val) '' (S : Set _) := by
    ext v; simp [S, obstructionSet_def, and_comm]
  rw [himg, Set.ncard_image_of_injective _ (injective_getVert_of_isCycle hp),
    Set.ncard_coe_finset, cycleObstructionCount_def]

/-- Explicit characterization of obstructed vertices on `walk3 (G := ⊤) h₀₁ h₁₂ h₂₀`. -/
theorem mem_obstructionSet_walk3_iff (H : Digraph C) (c : TopEdgeLabeling V C)
    {v₀ v₁ v₂ w : V} (h₀₁ : v₀ ≠ v₁) (h₁₂ : v₁ ≠ v₂) (h₂₀ : v₂ ≠ v₀) :
    w ∈ obstructionSet H c (walk3 (G := ⊤) h₀₁ h₁₂ h₂₀) ↔
      (w = v₀ ∧ ¬ H.Adj (c.get v₂ v₀ h₂₀) (c.get v₀ v₁ h₀₁)) ∨
      (w = v₁ ∧ ¬ H.Adj (c.get v₀ v₁ h₀₁) (c.get v₁ v₂ h₁₂)) ∨
      (w = v₂ ∧ ¬ H.Adj (c.get v₁ v₂ h₁₂) (c.get v₂ v₀ h₂₀)) := by
  rw [mem_obstructionSet_iff]
  change (∃ i : Fin 3, (walk3 (G := ⊤) h₀₁ h₁₂ h₂₀).getVert i.val = w ∧
    IsCycleObstructionAt H c (walk3 (G := ⊤) h₀₁ h₁₂ h₂₀) i) ↔ _
  rw [Fin.exists_fin_succ, Fin.exists_fin_succ, Fin.exists_fin_one]
  have h0 : (walk3 (G := ⊤) h₀₁ h₁₂ h₂₀).getVert (0 : Fin 3).val = v₀ := rfl
  have h1 : (walk3 (G := ⊤) h₀₁ h₁₂ h₂₀).getVert (Fin.succ (0 : Fin 2)).val = v₁ := rfl
  have h2 : (walk3 (G := ⊤) h₀₁ h₁₂ h₂₀).getVert
      (Fin.succ (Fin.succ (0 : Fin 1))).val = v₂ := rfl
  have hi1 : Fin.succ (0 : Fin 2) = (1 : Fin 3) := rfl
  have hi2 : Fin.succ (Fin.succ (0 : Fin 1)) = (2 : Fin 3) := rfl
  rw [h0, h1, h2, hi1, hi2, isCycleObstructionAt_walk3_zero, isCycleObstructionAt_walk3_one,
    isCycleObstructionAt_walk3_two, isTwoStepObstruction_def, isTwoStepObstruction_def,
    isTwoStepObstruction_def]
  grind

private lemma cycleObstructionCount_walk3_top (H : Digraph C) [DecidableRel H.Adj]
    (c : TopEdgeLabeling V C) {v₀ v₁ v₂ : V} (h₀₁ : v₀ ≠ v₁) (h₁₂ : v₁ ≠ v₂) (h₂₀ : v₂ ≠ v₀) :
    cycleObstructionCount H c (walk3 (G := ⊤) h₀₁ h₁₂ h₂₀) =
      (if ¬ H.Adj (c.get v₂ v₀ h₂₀) (c.get v₀ v₁ h₀₁) then 1 else 0) +
      (if ¬ H.Adj (c.get v₀ v₁ h₀₁) (c.get v₁ v₂ h₁₂) then 1 else 0) +
      (if ¬ H.Adj (c.get v₁ v₂ h₁₂) (c.get v₂ v₀ h₂₀) then 1 else 0) := by
  let _ : Decidable (IsTwoStepObstruction H c (G := ⊤) h₂₀ h₀₁) := by
    rw [isTwoStepObstruction_def]; infer_instance
  let _ : Decidable (IsTwoStepObstruction H c (G := ⊤) h₀₁ h₁₂) := by
    rw [isTwoStepObstruction_def]; infer_instance
  let _ : Decidable (IsTwoStepObstruction H c (G := ⊤) h₁₂ h₂₀) := by
    rw [isTwoStepObstruction_def]; infer_instance
  rw [cycleObstructionCount_walk3]
  congr

/-- Every closed walk of length `3` in `⊤ : SimpleGraph V` is a `walk3`. -/
theorem exists_eq_walk3 {u : V} {p : (⊤ : SimpleGraph V).Walk u u} (hlen : p.length = 3) :
    ∃ (v₁ v₂ : V) (h₀₁ : u ≠ v₁) (h₁₂ : v₁ ≠ v₂) (h₂₀ : v₂ ≠ u),
      p = walk3 (G := ⊤) h₀₁ h₁₂ h₂₀ := by
  cases p with
  | nil => simp at hlen
  | @cons _ v₁ _ h₀₁ q₁ =>
    cases q₁ with
    | nil => simp at hlen
    | @cons _ v₂ _ h₁₂ q₂ =>
      cases q₂ with
      | nil => simp at hlen
      | @cons _ v₃ _ h₂₀ q₃ =>
        cases q₃ with
        | nil => exact ⟨v₁, v₂, h₀₁, h₁₂, h₂₀, rfl⟩
        | cons _ _ => simp at hlen

/-- Explicit characterization of obstructed vertices on `walk4 (G := ⊤) h₀₁ h₁₂ h₂₃ h₃₀`. -/
theorem mem_obstructionSet_walk4_iff (H : Digraph C) (c : TopEdgeLabeling V C)
    {v₀ v₁ v₂ v₃ w : V} (h₀₁ : v₀ ≠ v₁) (h₁₂ : v₁ ≠ v₂) (h₂₃ : v₂ ≠ v₃) (h₃₀ : v₃ ≠ v₀) :
    w ∈ obstructionSet H c (walk4 (G := ⊤) h₀₁ h₁₂ h₂₃ h₃₀) ↔
      (w = v₀ ∧ ¬ H.Adj (c.get v₃ v₀ h₃₀) (c.get v₀ v₁ h₀₁)) ∨
      (w = v₁ ∧ ¬ H.Adj (c.get v₀ v₁ h₀₁) (c.get v₁ v₂ h₁₂)) ∨
      (w = v₂ ∧ ¬ H.Adj (c.get v₁ v₂ h₁₂) (c.get v₂ v₃ h₂₃)) ∨
      (w = v₃ ∧ ¬ H.Adj (c.get v₂ v₃ h₂₃) (c.get v₃ v₀ h₃₀)) := by
  rw [mem_obstructionSet_iff]
  change (∃ i : Fin 4, (walk4 (G := ⊤) h₀₁ h₁₂ h₂₃ h₃₀).getVert i.val = w ∧
    IsCycleObstructionAt H c (walk4 (G := ⊤) h₀₁ h₁₂ h₂₃ h₃₀) i) ↔ _
  rw [Fin.exists_fin_succ, Fin.exists_fin_succ, Fin.exists_fin_succ, Fin.exists_fin_one]
  have h0 : (walk4 (G := ⊤) h₀₁ h₁₂ h₂₃ h₃₀).getVert (0 : Fin 4).val = v₀ := rfl
  have h1 : (walk4 (G := ⊤) h₀₁ h₁₂ h₂₃ h₃₀).getVert (Fin.succ (0 : Fin 3)).val = v₁ := rfl
  have h2 : (walk4 (G := ⊤) h₀₁ h₁₂ h₂₃ h₃₀).getVert
      (Fin.succ (Fin.succ (0 : Fin 2))).val = v₂ := rfl
  have h3 : (walk4 (G := ⊤) h₀₁ h₁₂ h₂₃ h₃₀).getVert
      (Fin.succ (Fin.succ (Fin.succ (0 : Fin 1)))).val = v₃ := rfl
  have hi1 : Fin.succ (0 : Fin 3) = (1 : Fin 4) := rfl
  have hi2 : Fin.succ (Fin.succ (0 : Fin 2)) = (2 : Fin 4) := rfl
  have hi3 : Fin.succ (Fin.succ (Fin.succ (0 : Fin 1))) = (3 : Fin 4) := rfl
  rw [h0, h1, h2, h3, hi1, hi2, hi3, isCycleObstructionAt_walk4_zero,
    isCycleObstructionAt_walk4_one, isCycleObstructionAt_walk4_two,
    isCycleObstructionAt_walk4_three, isTwoStepObstruction_def, isTwoStepObstruction_def,
    isTwoStepObstruction_def, isTwoStepObstruction_def]
  grind

private lemma cycleObstructionCount_walk4_top (H : Digraph C) [DecidableRel H.Adj]
    (c : TopEdgeLabeling V C) {v₀ v₁ v₂ v₃ : V} (h₀₁ : v₀ ≠ v₁) (h₁₂ : v₁ ≠ v₂)
    (h₂₃ : v₂ ≠ v₃) (h₃₀ : v₃ ≠ v₀) :
    cycleObstructionCount H c (walk4 (G := ⊤) h₀₁ h₁₂ h₂₃ h₃₀) =
      (if ¬ H.Adj (c.get v₃ v₀ h₃₀) (c.get v₀ v₁ h₀₁) then 1 else 0) +
      (if ¬ H.Adj (c.get v₀ v₁ h₀₁) (c.get v₁ v₂ h₁₂) then 1 else 0) +
      (if ¬ H.Adj (c.get v₁ v₂ h₁₂) (c.get v₂ v₃ h₂₃) then 1 else 0) +
      (if ¬ H.Adj (c.get v₂ v₃ h₂₃) (c.get v₃ v₀ h₃₀) then 1 else 0) := by
  let _ : Decidable (IsTwoStepObstruction H c (G := ⊤) h₃₀ h₀₁) := by
    rw [isTwoStepObstruction_def]; infer_instance
  let _ : Decidable (IsTwoStepObstruction H c (G := ⊤) h₀₁ h₁₂) := by
    rw [isTwoStepObstruction_def]; infer_instance
  let _ : Decidable (IsTwoStepObstruction H c (G := ⊤) h₁₂ h₂₃) := by
    rw [isTwoStepObstruction_def]; infer_instance
  let _ : Decidable (IsTwoStepObstruction H c (G := ⊤) h₂₃ h₃₀) := by
    rw [isTwoStepObstruction_def]; infer_instance
  rw [cycleObstructionCount_walk4]
  congr

/-- Every simple cycle of length `4` in `⊤ : SimpleGraph V` is a `walk4` on four pairwise
distinct vertices. -/
theorem exists_eq_walk4 {u : V} {p : (⊤ : SimpleGraph V).Walk u u} (hp : p.IsCycle)
    (hlen : p.length = 4) :
    ∃ (v₁ v₂ v₃ : V) (h₀₁ : u ≠ v₁) (h₁₂ : v₁ ≠ v₂) (h₂₃ : v₂ ≠ v₃) (h₃₀ : v₃ ≠ u),
      u ≠ v₂ ∧ v₁ ≠ v₃ ∧ p = walk4 (G := ⊤) h₀₁ h₁₂ h₂₃ h₃₀ := by
  cases p with
  | nil => simp at hlen
  | @cons _ v₁ _ h₀₁ q₁ =>
    cases q₁ with
    | nil => simp at hlen
    | @cons _ v₂ _ h₁₂ q₂ =>
      cases q₂ with
      | nil => simp at hlen
      | @cons _ v₃ _ h₂₃ q₃ =>
        cases q₃ with
        | nil => simp at hlen
        | @cons _ v₄ _ h₃₀ q₄ =>
          cases q₄ with
          | nil =>
            have hnd : ([v₁, v₂, v₃, u] : List V).Nodup := by simpa using hp.support_nodup
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
              not_or] at hnd
            exact ⟨v₁, v₂, v₃, h₀₁, h₁₂, h₂₃, h₃₀, Ne.symm hnd.2.1.2, hnd.1.2.1, rfl⟩
          | cons _ _ => simp at hlen

end GeneralHelpers

end TightnessExamples

open TightnessExamples

/-! ### Four-Vertex Tightness Witness on `K_4` (`Observation 4.2`, `fig:ejemplo`) -/

section FourVertexWitness

/-- Symmetric loopless transition digraph `(⊤ : SimpleGraph (Fin 2)).toDigraph` for the `4`-vertex
tightness witness on `K_4`. -/
def fourVertexDigraph : Digraph (Fin 2) :=
  (⊤ : SimpleGraph (Fin 2)).toDigraph

lemma fourVertexDigraph_def : fourVertexDigraph = (⊤ : SimpleGraph (Fin 2)).toDigraph := rfl

@[simp, grind =]
theorem fourVertexDigraph_adj (c₁ c₂ : Fin 2) :
    fourVertexDigraph.Adj c₁ c₂ ↔ c₁ ≠ c₂ := .rfl

/-- Decidable adjacency on `fourVertexDigraph`. -/
instance instDecidableRelFourVertexDigraphAdj : DecidableRel fourVertexDigraph.Adj :=
  fun c₁ c₂ ↦ inferInstanceAs <| Decidable (c₁ ≠ c₂)

/-- Symmetry of `fourVertexDigraph`. -/
theorem fourVertexDigraph_isSymmetric : fourVertexDigraph.IsSymmetric :=
  (⊤ : SimpleGraph (Fin 2)).isSymmetric_toDigraph

/-- Looplessness of `fourVertexDigraph`. -/
theorem fourVertexDigraph_isLoopless : fourVertexDigraph.IsLoopless :=
  (⊤ : SimpleGraph (Fin 2)).isLoopless_toDigraph

/-- Symmetric `2`-coloring kernel on `Fin 4` assigning color `0` to `{0, 1}`, `{0, 2}`, and
`{2, 3}`, and color `1` to all other pairs. -/
def fourVertexColorAux : Fin 4 → Fin 4 → Fin 2
  | 0, 1 | 1, 0 | 0, 2 | 2, 0 | 2, 3 | 3, 2 => 0
  | _, _ => 1

/-- Two-color edge labeling of `⊤ : SimpleGraph (Fin 4)` (`a = 0, b = 1, c = 2, d = 3`) assigning
color `0` to the path `{ab, ac, cd}` and color `1` to the complementary path `{ad, bc, bd}`. -/
def fourVertexColoring : TopEdgeLabeling (Fin 4) (Fin 2) :=
  fun e ↦ Sym2.lift ⟨fourVertexColorAux, by intro u v; fin_cases u <;> fin_cases v <;> rfl⟩ e.1

@[simp]
theorem fourVertexColoring_get (u v : Fin 4) (h : (⊤ : SimpleGraph (Fin 4)).Adj u v) :
    fourVertexColoring.get u v h = fourVertexColorAux u v := rfl

/-- Neighbor-indexed `2`-partition at each vertex `x : Fin 4` under `fourVertexColoring`. -/
def fourVertexNeighborPart (x : Fin 4) (u : (⊤ : SimpleGraph (Fin 4)).neighborSet x) : Fin 2 :=
  fourVertexColorAux x u.1

/-- Incident-edge `2`-partition at each vertex `x : Fin 4` under `fourVertexColoring`. -/
def fourVertexEdgePart (x : Fin 4) (e : (⊤ : SimpleGraph (Fin 4)).incidenceSet x) : Fin 2 :=
  fourVertexNeighborPart x ((⊤ : SimpleGraph (Fin 4)).incidenceSetEquivNeighborSet x e)

/-- At every vertex `x : Fin 4`, both parts of `fourVertexNeighborPart x` are inhabited. -/
theorem fourVertexNeighborPart_surjective (x : Fin 4) :
    Surjective (fourVertexNeighborPart x) := by
  fin_cases x <;> decide

/-- At every vertex `x : Fin 4`, both parts of `fourVertexEdgePart x` are inhabited. -/
theorem fourVertexEdgePart_surjective (x : Fin 4) : Surjective (fourVertexEdgePart x) :=
  (fourVertexNeighborPart_surjective x).comp
    ((⊤ : SimpleGraph (Fin 4)).incidenceSetEquivNeighborSet x).surjective

private lemma fourVertexNeighborPart_adj (x : Fin 4)
    (u w : (⊤ : SimpleGraph (Fin 4)).neighborSet x) :
    fourVertexDigraph.Adj (fourVertexColoring.get x u.1 u.2)
      (fourVertexColoring.get x w.1 w.2) ↔
      fourVertexNeighborPart x u ≠ fourVertexNeighborPart x w :=
  .rfl

/-- Adjacency in `kotzigGraph fourVertexDigraph fourVertexColoring x` is distinctness of
`fourVertexEdgePart x`. -/
theorem fourVertexKotzigGraph_adj_iff (x : Fin 4)
    (a b : (⊤ : SimpleGraph (Fin 4)).incidenceSet x) :
    (kotzigGraph fourVertexDigraph fourVertexColoring x).Adj a b ↔
      fourVertexEdgePart x a ≠ fourVertexEdgePart x b :=
  kotzigGraph_adj_iff_part_ne fourVertexDigraph_isSymmetric
    (fourVertexNeighborPart x) (fun u w _ ↦ fourVertexNeighborPart_adj x u w) a b

/-- Every vertex `x : Fin 4` has a complete multipartite Kotzig auxiliary graph. -/
theorem fourVertexKotzigGraph_isCompleteMultipartite (x : Fin 4) :
    (kotzigGraph fourVertexDigraph fourVertexColoring x).IsCompleteMultipartite :=
  isCompleteMultipartite_of_part (fourVertexEdgePart x) (fourVertexKotzigGraph_adj_iff x)

/-- Graph isomorphism identifying `kotzigGraph fourVertexDigraph fourVertexColoring x` at every
`x : Fin 4` with a complete `2`-partite graph whose `2` parts are nonempty, while
`2 < (4 + 1) / 2`. -/
def fourVertexKotzigGraphIso (x : Fin 4) :
    kotzigGraph fourVertexDigraph fourVertexColoring x ≃g
      completeMultipartiteGraph (fun i : Fin 2 ↦ {e // fourVertexEdgePart x e = i}) :=
  completeMultipartiteIsoOfPart (fourVertexEdgePart x) (fourVertexKotzigGraph_adj_iff x)

/-- Every fiber of `fourVertexEdgePart x` is nonempty, and the part count `2` strictly violates
`2 ≥ (|V(K_4)| + 1) / 2`. -/
theorem fourVertex_partCount_lt_threshold (x : Fin 4) :
    (∀ i : Fin 2, Nonempty {e // fourVertexEdgePart x e = i}) ∧
      (2 : ℝ) < ((Fintype.card (Fin 4) : ℝ) + 1) / 2 :=
  ⟨nonempty_fiber_of_surjective (fourVertexEdgePart_surjective x), by norm_num⟩

/-- In the `4`-vertex witness (`a = 0, b = 1, c = 2, d = 3`), the `4`-cycle `(a, b, c, d, a)` has
empty obstruction set (zero obstructions). -/
theorem fourVertex_obstructionSet_abcd :
    obstructionSet fourVertexDigraph fourVertexColoring
      (walk4 (G := ⊤) (x := (0 : Fin 4)) (y := 1) (z := 2) (w := 3)
        (by decide) (by decide) (by decide) (by decide)) = ∅ := by
  ext w
  rw [mem_obstructionSet_walk4_iff]
  simp only [fourVertexColoring_get, Set.mem_empty_iff_false, iff_false]
  fin_cases w <;> decide

/-- In the `4`-vertex witness (`a = 0, b = 1, c = 2, d = 3`), the `4`-cycle `(a, b, d, c, a)` has
exact obstruction set `{a, c} = {0, 2}` (`2` obstructions). -/
theorem fourVertex_obstructionSet_abdc :
    obstructionSet fourVertexDigraph fourVertexColoring
      (walk4 (G := ⊤) (x := (0 : Fin 4)) (y := 1) (z := 3) (w := 2)
        (by decide) (by decide) (by decide) (by decide)) = ({0, 2} : Set (Fin 4)) := by
  ext w
  rw [mem_obstructionSet_walk4_iff]
  simp only [fourVertexColoring_get, Set.mem_insert_iff, Set.mem_singleton_iff]
  fin_cases w <;> decide

/-- In the `4`-vertex witness (`a = 0, b = 1, c = 2, d = 3`), the `4`-cycle `(a, d, b, c, a)` has
exact obstruction set `{b, d} = {1, 3}` (`2` obstructions). -/
theorem fourVertex_obstructionSet_adbc :
    obstructionSet fourVertexDigraph fourVertexColoring
      (walk4 (G := ⊤) (x := (0 : Fin 4)) (y := 3) (z := 1) (w := 2)
        (by decide) (by decide) (by decide) (by decide)) = ({1, 3} : Set (Fin 4)) := by
  ext w
  rw [mem_obstructionSet_walk4_iff]
  simp only [fourVertexColoring_get, Set.mem_insert_iff, Set.mem_singleton_iff]
  fin_cases w <;> decide

/-- No simple `4`-cycle in `⊤ : SimpleGraph (Fin 4)` under `(fourVertexDigraph, fourVertexColoring)`
has `3` obstructions. -/
theorem fourVertex_no_four_cycle_three_obstructions (u : Fin 4)
    (p : (⊤ : SimpleGraph (Fin 4)).Walk u u) (hp : p.IsCycle) (hlen : p.length = 4) :
    cycleObstructionCount fourVertexDigraph fourVertexColoring p ≠ 3 := by
  obtain ⟨v₁, v₂, v₃, h₀₁, h₁₂, h₂₃, h₃₀, h₀₂, h₁₃, rfl⟩ := exists_eq_walk4 hp hlen
  rw [cycleObstructionCount_walk4_top]
  simp only [fourVertexColoring_get]
  clear hp hlen
  revert v₁ v₂ v₃ h₀₁ h₁₂ h₂₃ h₃₀ h₀₂ h₁₃
  fin_cases u <;> decide

/-- Exact obstruction sets of the three triangles through `a = 0` in `K_4`: `(a, b, c, a)` has
obstruction `{a}`, `(a, c, d, a)` has obstruction `{c}`, and `(a, b, d, a)` has obstruction
`{d}`. -/
theorem fourVertex_three_triangles_obstructions :
    obstructionSet fourVertexDigraph fourVertexColoring
        (walk3 (G := ⊤) (x := (0 : Fin 4)) (y := 1) (z := 2)
          (by decide) (by decide) (by decide)) = ({0} : Set (Fin 4)) ∧
      obstructionSet fourVertexDigraph fourVertexColoring
        (walk3 (G := ⊤) (x := (0 : Fin 4)) (y := 2) (z := 3)
          (by decide) (by decide) (by decide)) = ({2} : Set (Fin 4)) ∧
      obstructionSet fourVertexDigraph fourVertexColoring
        (walk3 (G := ⊤) (x := (0 : Fin 4)) (y := 1) (z := 3)
          (by decide) (by decide) (by decide)) = ({3} : Set (Fin 4)) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (ext w; rw [mem_obstructionSet_walk3_iff];
      simp only [fourVertexColoring_get, Set.mem_singleton_iff]; fin_cases w <;> decide)

/-- Vertex `a = 0` in `K_4` (and in fact every vertex) is not contained in any `H`-cycle of length
`3` under `(fourVertexDigraph, fourVertexColoring)`. -/
theorem fourVertex_not_exists_three_isHCycle_zero :
    ¬ ∃ (u : Fin 4) (p : (⊤ : SimpleGraph (Fin 4)).Walk u u),
      (0 : Fin 4) ∈ p.support ∧ p.length = 3 ∧
        IsHCycle fourVertexDigraph fourVertexColoring p := by
  rintro ⟨u, p, _, hlen, htr⟩
  rw [fourVertexDigraph_def, isHCycle_toDigraph_top_iff] at htr
  have heven : Even p.length := htr.even_length_fin_two
  rw [hlen] at heven
  exact absurd heven (by decide)

end FourVertexWitness

/-! ### Seven-Vertex Tightness Witness on `K_7` (`Observation 4.3`, `fig:K7`) -/

section SevenVertexWitness

/-- Symmetric `7`-color transition digraph for the `7`-vertex tightness witness on `K_7`: colors
`0, 1, 2, 3` are unlooped, colors `4, 5, 6` carry self-loops, and distinct colors are adjacent
unless both lie in `{3, 4, 5}`. -/
def sevenVertexDigraph : Digraph (Fin 7) where
  Adj c₁ c₂ :=
    if c₁ = c₂ then 4 ≤ c₁.val
    else ¬ (3 ≤ c₁.val ∧ c₁.val ≤ 5 ∧ 3 ≤ c₂.val ∧ c₂.val ≤ 5)

/-- Definitional expansion of `sevenVertexDigraph`. -/
lemma sevenVertexDigraph_def :
    sevenVertexDigraph =
      ⟨fun c₁ c₂ ↦
        if c₁ = c₂ then 4 ≤ c₁.val
        else ¬ (3 ≤ c₁.val ∧ c₁.val ≤ 5 ∧ 3 ≤ c₂.val ∧ c₂.val ≤ 5)⟩ := rfl

@[simp, grind =]
theorem sevenVertexDigraph_adj (c₁ c₂ : Fin 7) :
    sevenVertexDigraph.Adj c₁ c₂ ↔
      if c₁ = c₂ then 4 ≤ c₁.val
      else ¬ (3 ≤ c₁.val ∧ c₁.val ≤ 5 ∧ 3 ≤ c₂.val ∧ c₂.val ≤ 5) := .rfl

/-- Decidable adjacency on `sevenVertexDigraph`. -/
instance instDecidableRelSevenVertexDigraphAdj : DecidableRel sevenVertexDigraph.Adj :=
  fun c₁ c₂ ↦ by rw [sevenVertexDigraph_adj]; infer_instance

/-- Symmetry of `sevenVertexDigraph`. -/
theorem sevenVertexDigraph_isSymmetric : sevenVertexDigraph.IsSymmetric := by
  rw [Digraph.isSymmetric_iff]
  decide

/-- Symmetric `7`-coloring kernel on `Fin 7` with vertex indexing
`(r, x, w, v, u, t, s) = (0, 1, 2, 3, 4, 5, 6)`. -/
def sevenVertexColorAux : Fin 7 → Fin 7 → Fin 7
  | 0, 1 | 1, 0 => 0
  | 0, 2 | 2, 0 => 1
  | 0, 3 | 3, 0 => 2
  | 0, 4 | 4, 0 => 3
  | 0, 5 | 5, 0 => 3
  | 0, 6 | 6, 0 => 3
  | 1, 2 | 2, 1 => 1
  | 1, 3 | 3, 1 => 0
  | 1, 4 | 4, 1 => 0
  | 1, 5 | 5, 1 => 4
  | 1, 6 | 6, 1 => 4
  | 2, 3 | 3, 2 => 1
  | 2, 4 | 4, 2 => 5
  | 2, 5 | 5, 2 => 5
  | 2, 6 | 6, 2 => 5
  | 3, 4 | 4, 3 => 3
  | 3, 5 | 5, 3 => 2
  | 3, 6 | 6, 3 => 2
  | 4, 5 | 5, 4 => 1
  | 4, 6 | 6, 4 => 6
  | 5, 6 | 6, 5 => 0
  | _, _ => 0

/-- Seven-color edge labeling of `⊤ : SimpleGraph (Fin 7)` with vertex indexing
`(r, x, w, v, u, t, s) = (0, 1, 2, 3, 4, 5, 6)`. -/
def sevenVertexColoring : TopEdgeLabeling (Fin 7) (Fin 7) :=
  fun e ↦ Sym2.lift ⟨sevenVertexColorAux, by intro a b; fin_cases a <;> fin_cases b <;> rfl⟩ e.1

/-- Evaluation of `sevenVertexColoring.get` on adjacent vertices. -/
@[simp]
theorem sevenVertexColoring_get (a b : Fin 7) (h : (⊤ : SimpleGraph (Fin 7)).Adj a b) :
    sevenVertexColoring.get a b h = sevenVertexColorAux a b := rfl

/-- Neighbor-indexed `4`-partition kernel on `Fin 7` under `sevenVertexColoring`. -/
def sevenVertexNeighborPartAux : Fin 7 → Fin 7 → Fin 4
  | 0, 1 => 0 | 0, 2 => 1 | 0, 3 => 2 | 0, _ => 3
  | 1, 2 => 1 | 1, 5 => 2 | 1, 6 => 3 | 1, _ => 0
  | 2, 4 => 1 | 2, 5 => 2 | 2, 6 => 3 | 2, _ => 0
  | 3, 1 => 1 | 3, 2 => 2 | 3, 4 => 3 | 3, _ => 0
  | 4, 1 => 1 | 4, 5 => 2 | 4, 6 => 3 | 4, _ => 0
  | 5, 3 => 1 | 5, 4 => 2 | 5, 6 => 3 | 5, _ => 0
  | 6, 3 => 1 | 6, 4 => 2 | 6, 5 => 3 | 6, _ => 0

/-- Neighbor-indexed `4`-partition at each vertex `a : Fin 7` under `sevenVertexColoring`. -/
def sevenVertexNeighborPart (a : Fin 7) (b : (⊤ : SimpleGraph (Fin 7)).neighborSet a) : Fin 4 :=
  sevenVertexNeighborPartAux a b.1

/-- Incident-edge `4`-partition at each vertex `a : Fin 7` under `sevenVertexColoring`. -/
def sevenVertexEdgePart (a : Fin 7) (e : (⊤ : SimpleGraph (Fin 7)).incidenceSet a) : Fin 4 :=
  sevenVertexNeighborPart a ((⊤ : SimpleGraph (Fin 7)).incidenceSetEquivNeighborSet a e)

/-- At every vertex `a : Fin 7`, all `4` parts of `sevenVertexNeighborPart a` are inhabited. -/
theorem sevenVertexNeighborPart_surjective (a : Fin 7) :
    Surjective (sevenVertexNeighborPart a) := by
  fin_cases a <;> decide

/-- At every vertex `a : Fin 7`, all `4` parts of `sevenVertexEdgePart a` are inhabited. -/
theorem sevenVertexEdgePart_surjective (a : Fin 7) : Surjective (sevenVertexEdgePart a) :=
  (sevenVertexNeighborPart_surjective a).comp
    ((⊤ : SimpleGraph (Fin 7)).incidenceSetEquivNeighborSet a).surjective

private lemma sevenVertexNeighborPart_adj (a : Fin 7)
    (u w : (⊤ : SimpleGraph (Fin 7)).neighborSet a) (huw : u ≠ w) :
    sevenVertexDigraph.Adj (sevenVertexColoring.get a u.1 u.2)
      (sevenVertexColoring.get a w.1 w.2) ↔
      sevenVertexNeighborPart a u ≠ sevenVertexNeighborPart a w := by
  change sevenVertexDigraph.Adj (sevenVertexColorAux a u.1) (sevenVertexColorAux a w.1) ↔ _
  revert u w huw
  fin_cases a <;> decide

/-- Adjacency in `kotzigGraph sevenVertexDigraph sevenVertexColoring a` is distinctness of
`sevenVertexEdgePart a`. -/
theorem sevenVertexKotzigGraph_adj_iff (a : Fin 7)
    (e₁ e₂ : (⊤ : SimpleGraph (Fin 7)).incidenceSet a) :
    (kotzigGraph sevenVertexDigraph sevenVertexColoring a).Adj e₁ e₂ ↔
      sevenVertexEdgePart a e₁ ≠ sevenVertexEdgePart a e₂ :=
  kotzigGraph_adj_iff_part_ne sevenVertexDigraph_isSymmetric
    (sevenVertexNeighborPart a) (sevenVertexNeighborPart_adj a) e₁ e₂

/-- Every vertex `a : Fin 7` has a complete multipartite Kotzig auxiliary graph. -/
theorem sevenVertexKotzigGraph_isCompleteMultipartite (a : Fin 7) :
    (kotzigGraph sevenVertexDigraph sevenVertexColoring a).IsCompleteMultipartite :=
  isCompleteMultipartite_of_part (sevenVertexEdgePart a) (sevenVertexKotzigGraph_adj_iff a)

/-- Graph isomorphism identifying `kotzigGraph sevenVertexDigraph sevenVertexColoring a` at every
`a : Fin 7` with a complete `4`-partite graph (`K_{3,1,1,1}`). -/
def sevenVertexKotzigGraphIso (a : Fin 7) :
    kotzigGraph sevenVertexDigraph sevenVertexColoring a ≃g
      completeMultipartiteGraph (fun i : Fin 4 ↦ {e // sevenVertexEdgePart a e = i}) :=
  completeMultipartiteIsoOfPart (sevenVertexEdgePart a) (sevenVertexKotzigGraph_adj_iff a)

/-- Every fiber of `sevenVertexEdgePart a` is nonempty and `4 ≥ (|V(K_7)| + 1) / 2`. -/
theorem sevenVertex_partCount_ge_threshold (a : Fin 7) :
    (∀ i : Fin 4, Nonempty {e // sevenVertexEdgePart a e = i}) ∧
      ((Fintype.card (Fin 7) : ℝ) + 1) / 2 ≤ (4 : ℝ) :=
  ⟨nonempty_fiber_of_surjective (sevenVertexEdgePart_surjective a), by norm_num⟩

/-- Expected unique obstructed vertex `sevenVertexTriangleObstruction i j` on each of the `15`
triangles `(r, i, j, r)` (`r = 0`, `1 ≤ i < j ≤ 6`) with
`(r, x, w, v, u, t, s) = (0, 1, 2, 3, 4, 5, 6)`. -/
def sevenVertexTriangleObstruction : Fin 7 → Fin 7 → Fin 7
  | 1, 2 => 2 | 1, 3 => 1 | 1, 4 => 1 | 1, 5 => 5 | 1, 6 => 6
  | 2, 3 => 2 | 2, 4 => 4 | 2, 5 => 5 | 2, 6 => 6
  | 3, 4 => 4 | 3, 5 => 3 | 3, 6 => 3
  | 4, 5 => 0 | 4, 6 => 0
  | 5, 6 => 0
  | _, _ => 0

/-- Exact obstruction set of every one of the `15` triangles `(0, a, b, 0)` (`0 < a < b`) through
`r = 0` in `K_7`: each has `obstructionSet = {sevenVertexTriangleObstruction a b}`. -/
theorem sevenVertex_fifteen_triangles_obstructions (a b : Fin 7) (ha : 0 < a) (hab : a < b) :
    obstructionSet sevenVertexDigraph sevenVertexColoring
      (walk3 (G := ⊤) (x := (0 : Fin 7)) (y := a) (z := b)
        (Ne.symm (Fin.ne_of_gt ha)) (Fin.ne_of_lt hab)
        (Fin.ne_of_gt (lt_trans ha hab))) =
      ({sevenVertexTriangleObstruction a b} : Set (Fin 7)) := by
  ext z
  rw [mem_obstructionSet_walk3_iff, Set.mem_singleton_iff]
  simp only [sevenVertexColoring_get]
  revert b ha hab z
  fin_cases a <;> intro b ha hab z <;> fin_cases b <;> dsimp at ha hab ⊢ <;>
    first | (exfalso; revert ha hab; decide) | (clear ha hab; fin_cases z <;> decide)

/-- Vertex `r = 0` in `K_7` is not contained in any `H`-cycle of length `3` under
`(sevenVertexDigraph, sevenVertexColoring)`. -/
theorem sevenVertex_not_exists_three_isHCycle_zero :
    ¬ ∃ (u : Fin 7) (p : (⊤ : SimpleGraph (Fin 7)).Walk u u),
      (0 : Fin 7) ∈ p.support ∧ p.length = 3 ∧
        IsHCycle sevenVertexDigraph sevenVertexColoring p := by
  rintro ⟨u, p, hmem, hlen, htr⟩
  obtain ⟨v₁, v₂, h₀₁, h₁₂, h₂₀, rfl⟩ := exists_eq_walk3 hlen
  have h0 : cycleObstructionCount sevenVertexDigraph sevenVertexColoring
      (walk3 (G := ⊤) h₀₁ h₁₂ h₂₀) = 0 :=
    (cycleObstructionCount_eq_zero_iff_isHCycle (walk3_isCycle h₀₁ h₁₂ h₂₀)).mpr htr
  rw [cycleObstructionCount_walk3_top] at h0
  simp only [sevenVertexColoring_get] at h0
  have hmem' : (0 : Fin 7) = u ∨ (0 : Fin 7) = v₁ ∨ (0 : Fin 7) = v₂ := by
    simp only [walk3_support, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    exacts [.inl rfl, .inr (.inl rfl), .inr (.inr rfl), .inl rfl]
  clear hmem hlen htr
  rcases hmem' with rfl | rfl | rfl
  · revert v₁ v₂ h₀₁ h₁₂ h₂₀ h0; decide
  · revert u v₂ h₀₁ h₁₂ h₂₀ h0; decide
  · revert u v₁ h₀₁ h₁₂ h₂₀ h0; decide

/-- In `K_7` (`(r, x, w, v, u, t, s) = (0, 1, 2, 3, 4, 5, 6)`), the `4`-cycle `(r, s, x, t, r)` has
exact obstruction set `{r, s, t} = {0, 6, 5}`. -/
theorem sevenVertex_obstructionSet_rsxt :
    obstructionSet sevenVertexDigraph sevenVertexColoring
      (walk4 (G := ⊤) (x := (0 : Fin 7)) (y := 6) (z := 1) (w := 5)
        (by decide) (by decide) (by decide) (by decide)) =
      ({0, 6, 5} : Set (Fin 7)) := by
  ext z
  rw [mem_obstructionSet_walk4_iff]
  simp only [sevenVertexColoring_get, Set.mem_insert_iff, Set.mem_singleton_iff]
  fin_cases z <;> decide

/-- The `4`-cycle `(r, s, x, t, r)` in `K_7` is a simple cycle of length `4` with `3`
obstructions. -/
theorem sevenVertex_cycleObstructionCount_rsxt :
    (walk4 (G := ⊤) (x := (0 : Fin 7)) (y := 6) (z := 1) (w := 5)
        (by decide) (by decide) (by decide) (by decide)).IsCycle ∧
      cycleObstructionCount sevenVertexDigraph sevenVertexColoring
        (walk4 (G := ⊤) (x := (0 : Fin 7)) (y := 6) (z := 1) (w := 5)
          (by decide) (by decide) (by decide) (by decide)) = 3 := by
  refine ⟨walk4_isCycle _ _ _ _ (by decide) (by decide), ?_⟩
  rw [cycleObstructionCount_walk4_top]
  simp only [sevenVertexColoring_get]
  decide

end SevenVertexWitness

/-! ### Five-Vertex Looped-Transition Separation Witness on `K_5` (`Remark 4.1`) -/

section FiveVertexSeparationWitness

/-- Symmetric `2`-color transition digraph with a self-loop at `0`, an edge between `0` and `1`,
and no self-loop at `1`. -/
def fiveVertexLoopedDigraph : Digraph (Fin 2) where
  Adj c₁ c₂ := c₁ = 0 ∨ c₂ = 0

lemma fiveVertexLoopedDigraph_def :
    fiveVertexLoopedDigraph = ⟨fun c₁ c₂ ↦ c₁ = 0 ∨ c₂ = 0⟩ := rfl

@[simp, grind =]
theorem fiveVertexLoopedDigraph_adj (c₁ c₂ : Fin 2) :
    fiveVertexLoopedDigraph.Adj c₁ c₂ ↔ c₁ = 0 ∨ c₂ = 0 := .rfl

/-- Decidable adjacency on `fiveVertexLoopedDigraph`. -/
instance instDecidableRelFiveVertexLoopedDigraphAdj :
    DecidableRel fiveVertexLoopedDigraph.Adj :=
  fun c₁ c₂ ↦ inferInstanceAs <| Decidable (c₁ = 0 ∨ c₂ = 0)

/-- Symmetry of `fiveVertexLoopedDigraph`. -/
theorem fiveVertexLoopedDigraph_isSymmetric : fiveVertexLoopedDigraph.IsSymmetric :=
  fun _ _ h ↦ h.symm

/-- `fiveVertexLoopedDigraph` is not loopless (`0` is looped while `1` is unlooped). -/
theorem fiveVertexLoopedDigraph_not_isLoopless :
    ¬ fiveVertexLoopedDigraph.IsLoopless ∧ ¬ fiveVertexLoopedDigraph.Adj 1 1 :=
  ⟨fun h ↦ h 0 (.inl rfl), by decide⟩

/-- Symmetric `2`-coloring kernel on `Fin 5` assigning color `1` to `{0, 1}` and `{0, 2}` and color
`0` to all other pairs. -/
def fiveVertexColorAux : Fin 5 → Fin 5 → Fin 2
  | 0, 1 | 1, 0 | 0, 2 | 2, 0 => 1
  | _, _ => 0

/-- Two-color edge labeling of `⊤ : SimpleGraph (Fin 5)` assigning unlooped color `1` to the two
incident edges `{0, 1}` and `{0, 2}` and looped color `0` to the remaining `8` edges. -/
def fiveVertexLoopedColoring : TopEdgeLabeling (Fin 5) (Fin 2) :=
  fun e ↦ Sym2.lift ⟨fiveVertexColorAux, by intro u v; fin_cases u <;> fin_cases v <;> rfl⟩ e.1

@[simp]
theorem fiveVertexLoopedColoring_get (u v : Fin 5) (h : (⊤ : SimpleGraph (Fin 5)).Adj u v) :
    fiveVertexLoopedColoring.get u v h = fiveVertexColorAux u v := rfl

/-- Characterization of edges receiving color `1` under `fiveVertexColorAux`. -/
theorem fiveVertexColorAux_eq_one_iff (u v : Fin 5) (h : u ≠ v) :
    fiveVertexColorAux u v = 1 ↔
      (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (v = 0 ∧ (u = 1 ∨ u = 2)) := by
  fin_cases u <;> fin_cases v <;> first | exact (h rfl).elim | decide

/-- Number of complete-multipartite parts `k_x` of `kotzigGraph` at `x : Fin 5` (`3` at `x = 0`
and `4` at `x ≠ 0`). -/
def fiveVertexPartCount (x : Fin 5) : ℕ :=
  if x = 0 then 3 else 4

/-- Neighbor-indexed complete-multipartite part assignment at `x : Fin 5`. -/
def fiveVertexNeighborPart (x : Fin 5) :
    (⊤ : SimpleGraph (Fin 5)).neighborSet x → Fin (fiveVertexPartCount x) :=
  if hx : x = 0 then
    fun u ↦ Fin.cast (by simp [fiveVertexPartCount, hx])
      (if u.1 = 3 then (1 : Fin 3) else if u.1 = 4 then 2 else 0)
  else
    fun u ↦ Fin.cast (by simp [fiveVertexPartCount, hx])
      ((if hlt : u.1.val < x.val then ⟨u.1.val, by have := x.isLt; omega⟩
        else ⟨u.1.val - 1, by
          have hu := u.1.isLt
          have hne : u.1.val ≠ x.val := fun he ↦ u.2 (Fin.ext he.symm)
          omega⟩) : Fin 4)

/-- Incident-edge complete-multipartite part assignment at `x : Fin 5`. -/
def fiveVertexEdgePart (x : Fin 5) (e : (⊤ : SimpleGraph (Fin 5)).incidenceSet x) :
    Fin (fiveVertexPartCount x) :=
  fiveVertexNeighborPart x ((⊤ : SimpleGraph (Fin 5)).incidenceSetEquivNeighborSet x e)

/-- Surjectivity of `fiveVertexNeighborPart x` for every `x : Fin 5`. -/
theorem fiveVertexNeighborPart_surjective (x : Fin 5) :
    Surjective (fiveVertexNeighborPart x) := by
  fin_cases x <;> decide

/-- Surjectivity of `fiveVertexEdgePart x` for every `x : Fin 5`. -/
theorem fiveVertexEdgePart_surjective (x : Fin 5) : Surjective (fiveVertexEdgePart x) :=
  (fiveVertexNeighborPart_surjective x).comp
    ((⊤ : SimpleGraph (Fin 5)).incidenceSetEquivNeighborSet x).surjective

private lemma fiveVertexNeighborPart_adj (x : Fin 5)
    (u w : (⊤ : SimpleGraph (Fin 5)).neighborSet x) (huw : u ≠ w) :
    fiveVertexLoopedDigraph.Adj (fiveVertexLoopedColoring.get x u.1 u.2)
      (fiveVertexLoopedColoring.get x w.1 w.2) ↔
      fiveVertexNeighborPart x u ≠ fiveVertexNeighborPart x w := by
  change fiveVertexLoopedDigraph.Adj (fiveVertexColorAux x u.1) (fiveVertexColorAux x w.1) ↔ _
  revert u w huw
  fin_cases x <;> decide

/-- Adjacency in `kotzigGraph fiveVertexLoopedDigraph fiveVertexLoopedColoring x` is distinctness of
`fiveVertexEdgePart x`. -/
theorem fiveVertexKotzigGraph_adj_iff (x : Fin 5)
    (a b : (⊤ : SimpleGraph (Fin 5)).incidenceSet x) :
    (kotzigGraph fiveVertexLoopedDigraph fiveVertexLoopedColoring x).Adj a b ↔
      fiveVertexEdgePart x a ≠ fiveVertexEdgePart x b :=
  kotzigGraph_adj_iff_part_ne fiveVertexLoopedDigraph_isSymmetric
    (fiveVertexNeighborPart x) (fiveVertexNeighborPart_adj x) a b

/-- Every vertex `x : Fin 5` has a complete multipartite Kotzig auxiliary graph. -/
theorem fiveVertexKotzigGraph_isCompleteMultipartite (x : Fin 5) :
    (kotzigGraph fiveVertexLoopedDigraph fiveVertexLoopedColoring x).IsCompleteMultipartite :=
  isCompleteMultipartite_of_part (fiveVertexEdgePart x) (fiveVertexKotzigGraph_adj_iff x)

/-- Graph isomorphism identifying `kotzigGraph fiveVertexLoopedDigraph fiveVertexLoopedColoring x`
at every `x : Fin 5` with a complete `fiveVertexPartCount x`-partite graph. -/
def fiveVertexKotzigGraphIso (x : Fin 5) :
    kotzigGraph fiveVertexLoopedDigraph fiveVertexLoopedColoring x ≃g
      completeMultipartiteGraph
        (fun i : Fin (fiveVertexPartCount x) ↦ {e // fiveVertexEdgePart x e = i}) :=
  completeMultipartiteIsoOfPart (fiveVertexEdgePart x) (fiveVertexKotzigGraph_adj_iff x)

/-- Every vertex `x : Fin 5` has nonempty multipartite fibers and satisfies
`fiveVertexPartCount x ≥ (|V(K_5)| + 1) / 2 = 3`. -/
theorem fiveVertex_partCount_ge_threshold (x : Fin 5) :
    (∀ i : Fin (fiveVertexPartCount x), Nonempty {e // fiveVertexEdgePart x e = i}) ∧
      ((Fintype.card (Fin 5) : ℝ) + 1) / 2 ≤ (fiveVertexPartCount x : ℝ) := by
  refine ⟨nonempty_fiber_of_surjective (fiveVertexEdgePart_surjective x), ?_⟩
  by_cases hx : x = 0 <;> simp [fiveVertexPartCount, hx] <;> norm_num

private lemma fiveVertex_getVert_mod_pred {u : Fin 5} (p : (⊤ : SimpleGraph (Fin 5)).Walk u u)
    (i : Fin p.length) :
    s(p.getVert ((i.val + p.length - 1) % p.length),
        p.getVert (((i.val + p.length - 1) % p.length) + 1)) =
      s(p.getVert ((i.val + p.length - 1) % p.length), p.getVert i.val) := by
  congr 1
  by_cases hi0 : i.val = 0
  · have hmod : (i.val + p.length - 1) % p.length = p.length - 1 := by
      rw [hi0, zero_add, Nat.mod_eq_of_lt (Nat.sub_lt i.pos zero_lt_one)]
    rw [hmod, show p.length - 1 + 1 = p.length by have := i.pos; omega,
      Walk.getVert_length, hi0, Walk.getVert_zero]
  · have hmod : (i.val + p.length - 1) % p.length = i.val - 1 := by
      rw [show i.val + p.length - 1 = (i.val - 1) + p.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [hmod, show i.val - 1 + 1 = i.val by omega]

/-- Only vertex `0` can ever be an obstructed vertex of any simple cycle in `K_5` under
`(fiveVertexLoopedDigraph, fiveVertexLoopedColoring)`. -/
theorem fiveVertex_obstructionSet_subset_zero {u : Fin 5}
    {p : (⊤ : SimpleGraph (Fin 5)).Walk u u} (hp : p.IsCycle) :
    obstructionSet fiveVertexLoopedDigraph fiveVertexLoopedColoring p ⊆ ({0} : Set (Fin 5)) := by
  rintro v ⟨i, rfl, hobs⟩
  rw [Set.mem_singleton_iff]
  rw [isCycleObstructionAt_def, fiveVertexLoopedDigraph_adj, not_or] at hobs
  rcases hobs with ⟨hc_in, hc_out⟩
  have h1 : p.edgeList[(i.val + p.length - 1) % p.length]'(by
      rw [Walk.length_edgeList]; exact Nat.mod_lt _ i.pos) =
      ⟨s(p.getVert ((i.val + p.length - 1) % p.length),
        p.getVert (((i.val + p.length - 1) % p.length) + 1)),
        p.adj_getVert_succ (Nat.mod_lt _ i.pos)⟩ :=
    Walk.edgeList_getElem p _
  have h2 : p.edgeList[i.val]'(by rw [Walk.length_edgeList]; exact i.isLt) =
      ⟨s(p.getVert i.val, p.getVert (i.val + 1)), p.adj_getVert_succ i.isLt⟩ :=
    Walk.edgeList_getElem p _
  rw [h1] at hc_in
  rw [h2] at hc_out
  have hin1 : fiveVertexLoopedColoring
      ⟨s(p.getVert ((i.val + p.length - 1) % p.length),
        p.getVert (((i.val + p.length - 1) % p.length) + 1)),
        p.adj_getVert_succ (Nat.mod_lt _ i.pos)⟩ = 1 := by omega
  have hout1 : fiveVertexLoopedColoring
      ⟨s(p.getVert i.val, p.getVert (i.val + 1)), p.adj_getVert_succ i.isLt⟩ = 1 := by omega
  have hadj_in : (⊤ : SimpleGraph (Fin 5)).Adj
      (p.getVert ((i.val + p.length - 1) % p.length)) (p.getVert i.val) := by
    have hs := fiveVertex_getVert_mod_pred p i
    have hne : p.getVert ((i.val + p.length - 1) % p.length) ≠
        p.getVert (((i.val + p.length - 1) % p.length) + 1) :=
      p.adj_getVert_succ (Nat.mod_lt _ i.pos)
    intro heq
    rw [heq, Sym2.eq_iff] at hs
    rcases hs with ⟨_, h⟩ | ⟨_, h⟩ <;> exact hne (heq.trans h.symm)
  have hin_eq : (⟨s(p.getVert ((i.val + p.length - 1) % p.length),
      p.getVert (((i.val + p.length - 1) % p.length) + 1)),
      p.adj_getVert_succ (Nat.mod_lt _ i.pos)⟩ : (⊤ : SimpleGraph (Fin 5)).edgeSet) =
      ⟨s(p.getVert ((i.val + p.length - 1) % p.length), p.getVert i.val), hadj_in⟩ :=
    Subtype.ext (fiveVertex_getVert_mod_pred p i)
  have hout_adj : (⊤ : SimpleGraph (Fin 5)).Adj (p.getVert i.val) (p.getVert (i.val + 1)) :=
    p.adj_getVert_succ i.isLt
  rw [hin_eq] at hin1
  change fiveVertexLoopedColoring.get _ _ hadj_in = 1 at hin1
  change fiveVertexLoopedColoring.get _ _ hout_adj = 1 at hout1
  rw [fiveVertexLoopedColoring_get, fiveVertexColorAux_eq_one_iff _ _ hadj_in] at hin1
  rw [fiveVertexLoopedColoring_get, fiveVertexColorAux_eq_one_iff _ _ hout_adj] at hout1
  by_contra hv0
  let j_in : Fin p.length := ⟨(i.val + p.length - 1) % p.length, Nat.mod_lt _ i.pos⟩
  let j_out : Fin p.length := ⟨(i.val + 1) % p.length, Nat.mod_lt _ i.pos⟩
  have hp_zero : p.getVert j_in.val = 0 := by
    rcases hin1 with ⟨h0, _⟩ | ⟨h0, _⟩
    · exact h0
    · exact absurd h0 hv0
  have hn_zero : p.getVert (i.val + 1) = 0 := by
    rcases hout1 with ⟨h0, _⟩ | ⟨h0, _⟩
    · exact absurd h0 hv0
    · exact h0
  have hout_eq : p.getVert j_out.val = 0 := by
    dsimp [j_out]
    by_cases hlt : i.val + 1 < p.length
    · rwa [Nat.mod_eq_of_lt hlt]
    · have heq : i.val + 1 = p.length := by have := i.isLt; omega
      rw [heq] at hn_zero ⊢
      rwa [Nat.mod_self, Walk.getVert_zero, ← Walk.getVert_length p]
  have hinj : j_in = j_out := injective_getVert_of_isCycle hp (hp_zero.trans hout_eq.symm)
  have hlen3 : 3 ≤ p.length := hp.three_le_length
  have hval_eq : (i.val + p.length - 1) % p.length = (i.val + 1) % p.length :=
    congrArg Fin.val hinj
  have hlt := i.isLt
  by_cases hi0 : i.val = 0
  · rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval_eq
    omega
  · have hm1 : (i.val + p.length - 1) % p.length = i.val - 1 := by
      rw [show i.val + p.length - 1 = (i.val - 1) + p.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [hm1] at hval_eq
    by_cases hlast : i.val + 1 < p.length
    · rw [Nat.mod_eq_of_lt hlast] at hval_eq; omega
    · have heq : i.val + 1 = p.length := by omega
      rw [heq, Nat.mod_self] at hval_eq; omega

/-- Every simple cycle of any length in `K_5` has `cycleObstructionCount ≤ 1` under
`(fiveVertexLoopedDigraph, fiveVertexLoopedColoring)`, so no `3`-cycle has `2` obstructions and no
`4`-cycle has `3` obstructions. -/
theorem fiveVertex_cycleObstructionCount_le_one {u : Fin 5}
    {p : (⊤ : SimpleGraph (Fin 5)).Walk u u} (hp : p.IsCycle) :
    cycleObstructionCount fiveVertexLoopedDigraph fiveVertexLoopedColoring p ≤ 1 := by
  rw [← ncard_obstructionSet_eq_cycleObstructionCount _ _ hp]
  exact (Set.ncard_le_ncard (fiveVertex_obstructionSet_subset_zero hp)
    (Set.finite_singleton 0)).trans (by simp)

private lemma fiveVertex_walk3_isHCycle {v₀ v₁ v₂ : Fin 5} (h₀₁ : v₀ ≠ v₁)
    (h₁₂ : v₁ ≠ v₂) (h₂₀ : v₂ ≠ v₀)
    (hadj : fiveVertexLoopedDigraph.Adj (fiveVertexColorAux v₀ v₁) (fiveVertexColorAux v₁ v₂) ∧
      fiveVertexLoopedDigraph.Adj (fiveVertexColorAux v₁ v₂) (fiveVertexColorAux v₂ v₀) ∧
      fiveVertexLoopedDigraph.Adj (fiveVertexColorAux v₂ v₀) (fiveVertexColorAux v₀ v₁)) :
    IsHCycle fiveVertexLoopedDigraph fiveVertexLoopedColoring
      (walk3 (G := ⊤) h₀₁ h₁₂ h₂₀) := by
  rw [isHCycle_walk3_iff]
  simpa only [fiveVertexLoopedColoring_get] using hadj

private lemma fiveVertex_walk4_isHCycle {v₀ v₁ v₂ v₃ : Fin 5} (h₀₁ : v₀ ≠ v₁)
    (h₁₂ : v₁ ≠ v₂) (h₂₃ : v₂ ≠ v₃) (h₃₀ : v₃ ≠ v₀) (h₀₂ : v₀ ≠ v₂) (h₁₃ : v₁ ≠ v₃)
    (hadj : fiveVertexLoopedDigraph.Adj (fiveVertexColorAux v₀ v₁) (fiveVertexColorAux v₁ v₂) ∧
      fiveVertexLoopedDigraph.Adj (fiveVertexColorAux v₁ v₂) (fiveVertexColorAux v₂ v₃) ∧
      fiveVertexLoopedDigraph.Adj (fiveVertexColorAux v₂ v₃) (fiveVertexColorAux v₃ v₀) ∧
      fiveVertexLoopedDigraph.Adj (fiveVertexColorAux v₃ v₀) (fiveVertexColorAux v₀ v₁)) :
    IsHCycle fiveVertexLoopedDigraph fiveVertexLoopedColoring
      (walk4 (G := ⊤) h₀₁ h₁₂ h₂₃ h₃₀) := by
  rw [isHCycle_walk4_iff _ _ h₀₁ h₁₂ h₂₃ h₃₀ h₀₂ h₁₃]
  simpa only [fiveVertexLoopedColoring_get] using hadj

/-- Every vertex `x : Fin 5` lies in both an `H`-cycle of length `3` and an `H`-cycle of length `4`
under `(fiveVertexLoopedDigraph, fiveVertexLoopedColoring)`. -/
theorem fiveVertex_exists_isHCycle_length_three_and_four (x : Fin 5) :
    (∃ p : (⊤ : SimpleGraph (Fin 5)).Walk x x,
        IsHCycle fiveVertexLoopedDigraph fiveVertexLoopedColoring p ∧ p.length = 3) ∧
      (∃ q : (⊤ : SimpleGraph (Fin 5)).Walk x x,
        IsHCycle fiveVertexLoopedDigraph fiveVertexLoopedColoring q ∧ q.length = 4) := by
  fin_cases x
  · exact ⟨⟨walk3 (G := ⊤) (x := 0) (y := 1) (z := 3) (by decide) (by decide) (by decide),
        fiveVertex_walk3_isHCycle _ _ _ (by decide), rfl⟩,
      ⟨walk4 (G := ⊤) (x := 0) (y := 1) (z := 3) (w := 4)
        (by decide) (by decide) (by decide) (by decide),
        fiveVertex_walk4_isHCycle _ _ _ _ (by decide) (by decide) (by decide), rfl⟩⟩
  · exact ⟨⟨walk3 (G := ⊤) (x := 1) (y := 2) (z := 3) (by decide) (by decide) (by decide),
        fiveVertex_walk3_isHCycle _ _ _ (by decide), rfl⟩,
      ⟨walk4 (G := ⊤) (x := 1) (y := 2) (z := 3) (w := 4)
        (by decide) (by decide) (by decide) (by decide),
        fiveVertex_walk4_isHCycle _ _ _ _ (by decide) (by decide) (by decide), rfl⟩⟩
  · exact ⟨⟨walk3 (G := ⊤) (x := 2) (y := 3) (z := 4) (by decide) (by decide) (by decide),
        fiveVertex_walk3_isHCycle _ _ _ (by decide), rfl⟩,
      ⟨walk4 (G := ⊤) (x := 2) (y := 1) (z := 3) (w := 4)
        (by decide) (by decide) (by decide) (by decide),
        fiveVertex_walk4_isHCycle _ _ _ _ (by decide) (by decide) (by decide), rfl⟩⟩
  · exact ⟨⟨walk3 (G := ⊤) (x := 3) (y := 1) (z := 2) (by decide) (by decide) (by decide),
        fiveVertex_walk3_isHCycle _ _ _ (by decide), rfl⟩,
      ⟨walk4 (G := ⊤) (x := 3) (y := 1) (z := 2) (w := 4)
        (by decide) (by decide) (by decide) (by decide),
        fiveVertex_walk4_isHCycle _ _ _ _ (by decide) (by decide) (by decide), rfl⟩⟩
  · exact ⟨⟨walk3 (G := ⊤) (x := 4) (y := 1) (z := 2) (by decide) (by decide) (by decide),
        fiveVertex_walk3_isHCycle _ _ _ (by decide), rfl⟩,
      ⟨walk4 (G := ⊤) (x := 4) (y := 1) (z := 2) (w := 3)
        (by decide) (by decide) (by decide) (by decide),
        fiveVertex_walk4_isHCycle _ _ _ _ (by decide) (by decide) (by decide), rfl⟩⟩

/-- Both colors `0` and `1` appear on edges of `fiveVertexLoopedColoring`, yet every vertex
`x : Fin 5` has color degree at most `2 < (5 + 1) / 2 = 3`. -/
theorem fiveVertex_colorDegree_lt_three :
    Surjective fiveVertexLoopedColoring ∧
      ∀ x : Fin 5, fiveVertexLoopedColoring.colorDegree x ≤ 2 ∧
        (fiveVertexLoopedColoring.colorDegree x : ℝ) <
          ((Fintype.card (Fin 5) : ℝ) + 1) / 2 := by
  refine ⟨?_, fun x ↦ ?_⟩
  · intro c
    fin_cases c <;> dsimp
    · exact ⟨⟨s(1, 2), by decide⟩, rfl⟩
    · exact ⟨⟨s(0, 1), by decide⟩, rfl⟩
  · have hle : fiveVertexLoopedColoring.colorDegree x ≤ 2 := by
      simpa using fiveVertexLoopedColoring.colorDegree_le_card x
    refine ⟨hle, ?_⟩
    have hle' : (fiveVertexLoopedColoring.colorDegree x : ℝ) ≤ 2 := by exact_mod_cast hle
    have hlt : (2 : ℝ) < ((Fintype.card (Fin 5) : ℝ) + 1) / 2 := by norm_num
    linarith

/-- No vertex in `⊤ : SimpleGraph (Fin 5)` lies on any properly edge-colored cycle of any length
under `fiveVertexLoopedColoring`. -/
theorem fiveVertex_not_exists_isProperlyColoredCycle :
    ¬ ∃ (u : Fin 5) (p : (⊤ : SimpleGraph (Fin 5)).Walk u u),
      p.IsProperlyColoredCycle fiveVertexLoopedColoring := by
  rintro ⟨u, p, hp⟩
  have h3 : 3 ≤ p.length := hp.isCycle.three_le_length
  have h5 : p.length ≤ 5 := by
    have hnd := hp.isCycle.support_nodup
    have hcard := hnd.length_le_card
    simpa [Walk.length_support] using hcard
  have heven : Even p.length := hp.even_length_fin_two
  have hlen4 : p.length = 4 := by
    rcases heven with ⟨m, hm⟩
    omega
  obtain ⟨v₁, v₂, v₃, h₀₁, h₁₂, h₂₃, h₃₀, h₀₂, h₁₃, rfl⟩ := exists_eq_walk4 hp.isCycle hlen4
  have hne01 : fiveVertexColorAux u v₁ ≠ fiveVertexColorAux v₁ v₂ :=
    hp.adj_edge_colors_ne ⟨0, by simp⟩
  have hne12 : fiveVertexColorAux v₁ v₂ ≠ fiveVertexColorAux v₂ v₃ :=
    hp.adj_edge_colors_ne ⟨1, by simp⟩
  have hne23 : fiveVertexColorAux v₂ v₃ ≠ fiveVertexColorAux v₃ u :=
    hp.adj_edge_colors_ne ⟨2, by simp⟩
  clear hp h3 h5 heven hlen4
  revert v₁ v₂ v₃ h₀₁ h₁₂ h₂₃ h₃₀ h₀₂ h₁₃ hne01 hne12 hne23
  fin_cases u <;> decide

end FiveVertexSeparationWitness

end Papers.arxiv_2207_01699
