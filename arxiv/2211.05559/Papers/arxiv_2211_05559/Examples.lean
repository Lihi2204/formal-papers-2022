module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Damnjanović and Dragan Stevanović,
   "Greedy trees have minimum Sombor indices", arXiv:2211.05559v1,
   https://arxiv.org/abs/2211.05559v1 (Publ. Inst. Math. 113 (2023) 57-65;
   DOI: 10.2298/PIM2327057D). Original paper copyright (c) 2022 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.EdgeSwitch
public import Papers.arxiv_2211_05559.PseudoSombor

/-!
# Concrete Realizations, Joint Non-Vacuity Witnesses, and Switching Sharpness

This module formalizes the 10-vertex greedy tree of Ivan Damnjanović and Dragan Stevanović,
*"Greedy trees have minimum Sombor indices"* (`arXiv:2211.05559`), establishes intended-domain
joint non-vacuity of the monotonicity, switching, and main optimality hypotheses on that 10-vertex
degree sequence, and constructs an 8-vertex path witness certifying the ancestor-reversal subtlety
in the non-parent level-inversion switching argument:

1. **Ten-vertex greedy tree realization (`Papers.«arxiv-2211.05559».fig1DegreeSeq`,
   `Papers.«arxiv-2211.05559».fig1EdgeFinset`)**: for `D = (4, 3, 3, 2, 1, 1, 1, 1, 1, 1)` on
   `Fin 10`, antitonicity, nonemptiness of `treesWithDegreeSeq fig1DegreeSeq`, exact edge-set
   identity `(greedyTree fig1DegreeSeq).edgeFinset = fig1EdgeFinset`, breadth-first traversal
   `(greedyTree fig1DegreeSeq).bfsOrder 0 = List.finRange 10`, and exact Sombor index
   `10 + √20 + √17 + 4 √10 + √5`.
2. **Intended-domain non-vacuity on `fig1DegreeSeq`**:
   - `fig1LevelSwitchTree = (greedyTree fig1DegreeSeq).edgeSwitch 0 2 5 1` lies in
     `treesWithDegreeSeq fig1DegreeSeq` with strictly larger Sombor index than
     `greedyTree fig1DegreeSeq`, certifying `2 ≤ #(somborValues fig1DegreeSeq)`, two-sided
     pseudo-Sombor approximation, a level-score inversion between `α = 2` and `β = 4`, and joint
     non-vacuity witnesses for Lemma 2 (`fig1_monotonicity_witness`), Lemma 5
     (`fig1_switching_witness`), and Theorem 1 (`fig1_main_theorem_witness`).
   - `fig1ChildSwapTree = (greedyTree fig1DegreeSeq).edgeSwitch 1 5 9 3` lies in
     `treesWithDegreeSeq fig1DegreeSeq` and exhibits a same-level child-score inversion between
     level-`1` vertices `α = 1`, `β = 3` and their respective children `γ = 9`, `δ = 5`.
3. **Eight-vertex switching witness (`Papers.«arxiv-2211.05559».pathEightDegreeSeq`,
   `Papers.«arxiv-2211.05559».pathEightParent`, `Papers.«arxiv-2211.05559».pathEightTree`)**: on
   `Fin 8` with `D = (2, 2, 2, 2, 2, 2, 1, 1)`, the rooted path `7 — 1 — 0 — 3 — 4 — 5 — 2 — 6`
   satisfies all hypotheses of the minimal-level `j = 1` non-parent subcase (`γ = 0`, `β = 3`,
   `δ = 5`, `α = 2`); the unreversed switch `pathEightTree.edgeSwitch 2 5 0 3` creates the
   triangle `3 — 4 — 5 — 3` and fails `IsTree`, whereas the path-reversing switch
   `pathEightTree.edgeSwitch 2 6 0 3` using child `ε = 6` of `α = 2` remains in
   `treesWithDegreeSeq pathEightDegreeSeq` and strictly lowers `pseudoSomborIndex`.

## Main declarations

- `Papers.«arxiv-2211.05559».fig1DegreeSeq`, `Papers.«arxiv-2211.05559».fig1EdgeFinset`,
  `Papers.«arxiv-2211.05559».antitone_fig1DegreeSeq`,
  `Papers.«arxiv-2211.05559».treesWithDegreeSeq_fig1DegreeSeq_nonempty`,
  `Papers.«arxiv-2211.05559».greedyTree_fig1DegreeSeq_mem`,
  `Papers.«arxiv-2211.05559».edgeFinset_greedyTree_fig1DegreeSeq`,
  `Papers.«arxiv-2211.05559».bfsOrder_greedyTree_fig1DegreeSeq`,
  `Papers.«arxiv-2211.05559».somborIndex_greedyTree_fig1DegreeSeq`
- `Papers.«arxiv-2211.05559».fig1LevelSwitchTree`,
  `Papers.«arxiv-2211.05559».fig1LevelSwitchTree_mem_treesWithDegreeSeq`,
  `Papers.«arxiv-2211.05559».somborIndex_greedyTree_lt_fig1LevelSwitchTree`,
  `Papers.«arxiv-2211.05559».two_le_card_somborValues_fig1DegreeSeq`,
  `Papers.«arxiv-2211.05559».somborIndex_approx_pseudoSomborIndex_fig1DegreeSeq`,
  `Papers.«arxiv-2211.05559».fig1_monotonicity_witness`,
  `Papers.«arxiv-2211.05559».fig1_switching_witness`,
  `Papers.«arxiv-2211.05559».fig1_main_theorem_witness`,
  `Papers.«arxiv-2211.05559».fig1_level_inversion_witness`
- `Papers.«arxiv-2211.05559».fig1ChildSwapTree`,
  `Papers.«arxiv-2211.05559».fig1ChildSwapTree_mem_treesWithDegreeSeq`,
  `Papers.«arxiv-2211.05559».fig1_same_level_child_inversion_witness`
- `Papers.«arxiv-2211.05559».pathEightDegreeSeq`, `Papers.«arxiv-2211.05559».pathEightParent`,
  `Papers.«arxiv-2211.05559».pathEightTree`,
  `Papers.«arxiv-2211.05559».antitone_pathEightDegreeSeq`,
  `Papers.«arxiv-2211.05559».pathEightTree_mem_treesWithDegreeSeq`,
  `Papers.«arxiv-2211.05559».pathEightTree_subcase_not_isTree`

## Source correspondence

Corresponds to `arXiv:2211.05559`:
- `\label{greedy_example}` (Figure 1, lines 123–160): `fig1DegreeSeq`, `fig1EdgeFinset`,
  `antitone_fig1DegreeSeq`, `treesWithDegreeSeq_fig1DegreeSeq_nonempty`,
  `greedyTree_fig1DegreeSeq_mem`, `edgeFinset_greedyTree_fig1DegreeSeq`,
  `bfsOrder_greedyTree_fig1DegreeSeq`, `somborIndex_greedyTree_fig1DegreeSeq`,
  `fig1_main_theorem_witness`.
- `\label{monotonicity}` (Lemma 2, lines 211–232): `fig1_monotonicity_witness`.
- `\label{approx_lemma}` (Lemma 3, lines 240–286): `somborIndex_greedyTree_lt_fig1LevelSwitchTree`,
  `two_le_card_somborValues_fig1DegreeSeq`, `somborIndex_approx_pseudoSomborIndex_fig1DegreeSeq`.
- `\label{switching}` (Lemma 5, lines 328–367): `fig1_switching_witness`.
- `\label{main_lemma_1}` (Lemma 6, lines 373–444): `fig1LevelSwitchTree`,
  `fig1LevelSwitchTree_mem_treesWithDegreeSeq`, `fig1_level_inversion_witness`,
  `pathEightDegreeSeq`, `pathEightParent`, `pathEightTree`, `antitone_pathEightDegreeSeq`,
  `pathEightTree_mem_treesWithDegreeSeq`, `pathEightTree_subcase_not_isTree`.
- `\label{main_lemma_2}` (Lemma 7, lines 451–473): `fig1ChildSwapTree`,
  `fig1ChildSwapTree_mem_treesWithDegreeSeq`, `fig1_same_level_child_inversion_witness`.
-/

public section

open SimpleGraph
open scoped Finset

namespace Papers.arxiv_2211_05559

private lemma rootParent_eq_of_isTree_graphOfParentMap {V : Type*} {r : V} {p : V → V}
    (hp0 : p r = r) (hp : ∀ v : V, ∃ k, p^[k] v = r) :
    (isTree_graphOfParentMap hp0 hp).rootParent r = p := by
  let P : {f : V → V // f r = r ∧ ∀ v, ∃ k, f^[k] v = r} := ⟨p, hp0, hp⟩
  let Tsub : {T : SimpleGraph V // T.IsTree} := ⟨graphOfParentMap p, isTree_graphOfParentMap hp0 hp⟩
  have hsymm : (rootedTreeEquivParentMap r).symm P = Tsub :=
    Subtype.ext (rootedTreeEquivParentMap_symm_apply r P)
  have h := congrArg (fun X ↦ (rootedTreeEquivParentMap r X).1) hsymm
  simpa only [rootedTreeEquivParentMap_apply, Equiv.apply_symm_apply] using h.symm

private lemma sqrt_sum_sq_lt_sqrt_sum_sq_of_pos {u v w t : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (ht : 0 < t)
    (hut : t < u) (hwv : v < w) :
    Real.sqrt (u ^ 2 + w ^ 2) + Real.sqrt (v ^ 2 + t ^ 2) <
      Real.sqrt (u ^ 2 + v ^ 2) + Real.sqrt (w ^ 2 + t ^ 2) := by
  let A : ℝ := Real.sqrt (u ^ 2 + w ^ 2)
  let B : ℝ := Real.sqrt (v ^ 2 + t ^ 2)
  let C : ℝ := Real.sqrt (u ^ 2 + v ^ 2)
  let D : ℝ := Real.sqrt (w ^ 2 + t ^ 2)
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hC0 : 0 ≤ C := Real.sqrt_nonneg _
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  have hA2 : A ^ 2 = u ^ 2 + w ^ 2 := Real.sq_sqrt (by positivity)
  have hB2 : B ^ 2 = v ^ 2 + t ^ 2 := Real.sq_sqrt (by positivity)
  have hC2 : C ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt (by positivity)
  have hD2 : D ^ 2 = w ^ 2 + t ^ 2 := Real.sq_sqrt (by positivity)
  have hprod_lt : (u ^ 2 + w ^ 2) * (v ^ 2 + t ^ 2) < (u ^ 2 + v ^ 2) * (w ^ 2 + t ^ 2) := by
    have hdiff : (u ^ 2 + v ^ 2) * (w ^ 2 + t ^ 2) - (u ^ 2 + w ^ 2) * (v ^ 2 + t ^ 2) =
        (u - t) * (u + t) * ((w - v) * (w + v)) := by ring
    have hpos : 0 < (u - t) * (u + t) * ((w - v) * (w + v)) :=
      mul_pos (mul_pos (sub_pos.mpr hut) (by linarith))
        (mul_pos (sub_pos.mpr hwv) (by linarith))
    linarith
  have hAB_lt_CD : A * B < C * D := by
    have hsq_AB : (A * B) ^ 2 = (u ^ 2 + w ^ 2) * (v ^ 2 + t ^ 2) := by rw [mul_pow, hA2, hB2]
    have hsq_CD : (C * D) ^ 2 = (u ^ 2 + v ^ 2) * (w ^ 2 + t ^ 2) := by rw [mul_pow, hC2, hD2]
    nlinarith [mul_nonneg hA0 hB0, mul_nonneg hC0 hD0]
  have hsum_sq : (A + B) ^ 2 < (C + D) ^ 2 := by
    have h1 : (A + B) ^ 2 = A ^ 2 + B ^ 2 + 2 * (A * B) := by ring
    have h2 : (C + D) ^ 2 = C ^ 2 + D ^ 2 + 2 * (C * D) := by ring
    rw [h1, h2, hA2, hB2, hC2, hD2]
    linarith
  nlinarith

/-! ### 1. Ten-Vertex Greedy Tree Realization (`Fin 10`) -/

section Fig1GreedyTree

/-- The 10-vertex nonincreasing degree sequence `D = (4, 3, 3, 2, 1, 1, 1, 1, 1, 1)` on `Fin 10`. -/
def fig1DegreeSeq : Fin 10 → ℕ := ![4, 3, 3, 2, 1, 1, 1, 1, 1, 1]

/-- Definitional unfolding of `Papers.«arxiv-2211.05559».fig1DegreeSeq`. -/
theorem fig1DegreeSeq_def : fig1DegreeSeq = ![4, 3, 3, 2, 1, 1, 1, 1, 1, 1] := by
  unfold fig1DegreeSeq; rfl

/-- The nine unordered edges of the 10-vertex greedy tree on `Fin 10`. -/
def fig1EdgeFinset : Finset (Sym2 (Fin 10)) :=
  {s(0, 1), s(0, 2), s(0, 3), s(0, 4), s(1, 5), s(1, 6), s(2, 7), s(2, 8), s(3, 9)}

/-- Definitional unfolding of `Papers.«arxiv-2211.05559».fig1EdgeFinset`. -/
theorem fig1EdgeFinset_def :
    fig1EdgeFinset =
      {s(0, 1), s(0, 2), s(0, 3), s(0, 4), s(1, 5), s(1, 6), s(2, 7), s(2, 8), s(3, 9)} := by
  unfold fig1EdgeFinset; rfl

/-- `fig1DegreeSeq` is antitone on `Fin 10`. -/
theorem antitone_fig1DegreeSeq : Antitone fig1DegreeSeq := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [fig1DegreeSeq]

/-- The family `treesWithDegreeSeq fig1DegreeSeq` is nonempty. -/
theorem treesWithDegreeSeq_fig1DegreeSeq_nonempty :
    (treesWithDegreeSeq fig1DegreeSeq).Nonempty := by
  rw [treesWithDegreeSeq_nonempty_iff_of_two_le (by decide)]
  refine ⟨fun u ↦ by fin_cases u <;> decide, ?_⟩
  decide

/-- The greedy tree `greedyTree fig1DegreeSeq` belongs to `treesWithDegreeSeq fig1DegreeSeq`. -/
theorem greedyTree_fig1DegreeSeq_mem :
    greedyTree fig1DegreeSeq ∈ treesWithDegreeSeq fig1DegreeSeq :=
  greedyTree_mem_treesWithDegreeSeq antitone_fig1DegreeSeq
    treesWithDegreeSeq_fig1DegreeSeq_nonempty

/-- The edge finset of `greedyTree fig1DegreeSeq` equals `fig1EdgeFinset`. -/
theorem edgeFinset_greedyTree_fig1DegreeSeq :
    (greedyTree fig1DegreeSeq).edgeFinset = fig1EdgeFinset := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_edgeFinset, mem_edgeSet]
    revert u v
    decide

/-- Ordered breadth-first traversal of `greedyTree fig1DegreeSeq` from `0` is `List.finRange 10`. -/
theorem bfsOrder_greedyTree_fig1DegreeSeq :
    (greedyTree fig1DegreeSeq).bfsOrder 0 = List.finRange 10 :=
  bfsOrder_greedyTree (by decide) antitone_fig1DegreeSeq
    treesWithDegreeSeq_fig1DegreeSeq_nonempty

/-- Exact Sombor index of `greedyTree fig1DegreeSeq`: `10 + √20 + √17 + 4 √10 + √5`. -/
theorem somborIndex_greedyTree_fig1DegreeSeq :
    (greedyTree fig1DegreeSeq).somborIndex =
      10 + Real.sqrt 20 + Real.sqrt 17 + 4 * Real.sqrt 10 + Real.sqrt 5 := by
  have hdeg : ∀ u : Fin 10, (greedyTree fig1DegreeSeq).degree u = fig1DegreeSeq u :=
    degree_greedyTree antitone_fig1DegreeSeq treesWithDegreeSeq_fig1DegreeSeq_nonempty
  rw [somborIndex_def, edgeDegreeSum_def, edgeWeightSum_def, edgeFinset_greedyTree_fig1DegreeSeq,
    fig1EdgeFinset_def]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [Sym2.lift_mk]
  rw [hdeg 0, hdeg 1, hdeg 2, hdeg 3, hdeg 4, hdeg 5, hdeg 6, hdeg 7, hdeg 8, hdeg 9]
  have hd : fig1DegreeSeq 0 = 4 ∧ fig1DegreeSeq 1 = 3 ∧ fig1DegreeSeq 2 = 3 ∧
      fig1DegreeSeq 3 = 2 ∧ fig1DegreeSeq 4 = 1 ∧ fig1DegreeSeq 5 = 1 ∧
      fig1DegreeSeq 6 = 1 ∧ fig1DegreeSeq 7 = 1 ∧ fig1DegreeSeq 8 = 1 ∧
      fig1DegreeSeq 9 = 1 := by decide
  rw [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2.1, hd.2.2.2.2.2.2.1,
    hd.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2]
  push_cast
  have h25 : Real.sqrt ((4 : ℝ) ^ 2 + (3 : ℝ) ^ 2) = 5 := by
    have h : (4 : ℝ) ^ 2 + (3 : ℝ) ^ 2 = 5 ^ 2 := by norm_num
    rw [h, Real.sqrt_sq (by norm_num)]
  have h20 : (4 : ℝ) ^ 2 + (2 : ℝ) ^ 2 = 20 := by norm_num
  have h17 : (4 : ℝ) ^ 2 + (1 : ℝ) ^ 2 = 17 := by norm_num
  have h10 : (3 : ℝ) ^ 2 + (1 : ℝ) ^ 2 = 10 := by norm_num
  have h5 : (2 : ℝ) ^ 2 + (1 : ℝ) ^ 2 = 5 := by norm_num
  rw [h25, h20, h17, h10, h5]
  ring

end Fig1GreedyTree

/-! ### 2. Intended-Domain Non-Vacuity on `fig1DegreeSeq` (`Fin 10`) -/

section Fig1NonVacuity

/-- Tree in `treesWithDegreeSeq fig1DegreeSeq` obtained from `greedyTree fig1DegreeSeq` by
switching edges `{0, 2}` and `{5, 1}` to `{0, 5}` and `{2, 1}`. -/
def fig1LevelSwitchTree : SimpleGraph (Fin 10) :=
  (greedyTree fig1DegreeSeq).edgeSwitch 0 2 5 1

/-- Definitional unfolding of `Papers.«arxiv-2211.05559».fig1LevelSwitchTree`. -/
theorem fig1LevelSwitchTree_def :
    fig1LevelSwitchTree = (greedyTree fig1DegreeSeq).edgeSwitch 0 2 5 1 := by
  unfold fig1LevelSwitchTree; rfl

/-- Scoped computable decidability of adjacency in `fig1LevelSwitchTree`. -/
scoped instance instDecidableRelFig1LevelSwitchTreeAdj : DecidableRel fig1LevelSwitchTree.Adj :=
  inferInstanceAs (DecidableRel ((greedyTree fig1DegreeSeq).edgeSwitch 0 2 5 1).Adj)

private lemma fig1LevelSwitchTree_eq_graphOfParentMap :
    fig1LevelSwitchTree = graphOfParentMap ![0, 0, 1, 0, 0, 0, 1, 2, 2, 3] := by
  ext u v
  rw [fig1LevelSwitchTree_def, graphOfParentMap_adj]
  revert u v
  decide

/-- `fig1LevelSwitchTree` belongs to `treesWithDegreeSeq fig1DegreeSeq`. -/
theorem fig1LevelSwitchTree_mem_treesWithDegreeSeq :
    fig1LevelSwitchTree ∈ treesWithDegreeSeq fig1DegreeSeq := by
  have htree : fig1LevelSwitchTree.IsTree := by
    rw [fig1LevelSwitchTree_eq_graphOfParentMap]
    refine isTree_graphOfParentMap (r := (0 : Fin 10)) rfl fun v ↦ ?_
    exact ⟨3, by fin_cases v <;> decide⟩
  have hdeg : ∀ u : Fin 10, fig1LevelSwitchTree.degree u = fig1DegreeSeq u := by
    intro u
    exact ((greedyTree fig1DegreeSeq).degree_edgeSwitch
      (u := 0) (v := 2) (w := 5) (t := 1)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) u).trans
      (degree_greedyTree antitone_fig1DegreeSeq treesWithDegreeSeq_fig1DegreeSeq_nonempty u)
  exact mem_treesWithDegreeSeq_iff_degree.mpr ⟨htree, hdeg⟩

/-- `greedyTree fig1DegreeSeq` has strictly smaller Sombor index than `fig1LevelSwitchTree`. -/
theorem somborIndex_greedyTree_lt_fig1LevelSwitchTree :
    (greedyTree fig1DegreeSeq).somborIndex < fig1LevelSwitchTree.somborIndex := by
  have hdeg : ∀ u : Fin 10, (greedyTree fig1DegreeSeq).degree u = fig1DegreeSeq u :=
    degree_greedyTree antitone_fig1DegreeSeq treesWithDegreeSeq_fig1DegreeSeq_nonempty
  have hdiff := (greedyTree fig1DegreeSeq).edgeDegreeSum_sub_edgeDegreeSum_edgeSwitch
    (u := 0) (v := 2) (w := 5) (t := 1)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (fun x y ↦ Real.sqrt ((x : ℝ) ^ 2 + (y : ℝ) ^ 2))
    (fun _ _ ↦ by rw [add_comm ((_ : ℝ) ^ 2)])
  change (greedyTree fig1DegreeSeq).somborIndex - fig1LevelSwitchTree.somborIndex = _ at hdiff
  rw [hdeg 0, hdeg 2, hdeg 5, hdeg 1] at hdiff
  have hd : fig1DegreeSeq 0 = 4 ∧ fig1DegreeSeq 1 = 3 ∧
      fig1DegreeSeq 2 = 3 ∧ fig1DegreeSeq 5 = 1 := by decide
  rw [hd.1, hd.2.2.1, hd.2.2.2, hd.2.1] at hdiff
  push_cast at hdiff
  have h43 : Real.sqrt ((4 : ℝ) ^ 2 + (3 : ℝ) ^ 2) = 5 := by
    have h : (4 : ℝ) ^ 2 + (3 : ℝ) ^ 2 = 5 ^ 2 := by norm_num
    rw [h, Real.sqrt_sq (by norm_num)]
  have h13 : (1 : ℝ) ^ 2 + (3 : ℝ) ^ 2 = 10 := by norm_num
  have h41 : (4 : ℝ) ^ 2 + (1 : ℝ) ^ 2 = 17 := by norm_num
  have h33 : (3 : ℝ) ^ 2 + (3 : ℝ) ^ 2 = 18 := by norm_num
  rw [h43, h13, h41, h33] at hdiff
  have hs10 : Real.sqrt 10 < 317 / 100 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hs17 : (412 / 100 : ℝ) < Real.sqrt 17 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs18 : (424 / 100 : ℝ) < Real.sqrt 18 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  linarith

/-- Intended-domain non-vacuity of `2 ≤ #(somborValues d)` on `fig1DegreeSeq`. -/
theorem two_le_card_somborValues_fig1DegreeSeq :
    2 ≤ #(somborValues fig1DegreeSeq) :=
  Finset.one_lt_card.mpr ⟨(greedyTree fig1DegreeSeq).somborIndex,
    somborIndex_mem_somborValues greedyTree_fig1DegreeSeq_mem,
    fig1LevelSwitchTree.somborIndex,
    somborIndex_mem_somborValues fig1LevelSwitchTree_mem_treesWithDegreeSeq,
    somborIndex_greedyTree_lt_fig1LevelSwitchTree.ne⟩

/-- Joint non-vacuity of the two-sided pseudo-Sombor approximation on `fig1DegreeSeq`. -/
theorem somborIndex_approx_pseudoSomborIndex_fig1DegreeSeq
    {T : SimpleGraph (Fin 10)} [DecidableRel T.Adj] (hT : T ∈ treesWithDegreeSeq fig1DegreeSeq) :
    T.somborIndex - (secondMinSomborValue fig1DegreeSeq - minSomborValue fig1DegreeSeq) / 2 <
        pseudoSomborIndex fig1DegreeSeq T ∧
      pseudoSomborIndex fig1DegreeSeq T < T.somborIndex :=
  somborIndex_approx_pseudoSomborIndex two_le_card_somborValues_fig1DegreeSeq hT

/-- Joint non-vacuity witness for Lemma 2 (`strictAnti_and_pos_vertexScore`) on
`greedyTree fig1DegreeSeq`. -/
theorem fig1_monotonicity_witness :
    2 ≤ 10 ∧ Antitone fig1DegreeSeq ∧
      greedyTree fig1DegreeSeq ∈ treesWithDegreeSeq fig1DegreeSeq ∧
      StrictAnti (vertexScore fig1DegreeSeq (greedyTree fig1DegreeSeq)) ∧
      0 < vertexScore fig1DegreeSeq (greedyTree fig1DegreeSeq) 9 :=
  ⟨by decide, antitone_fig1DegreeSeq, greedyTree_fig1DegreeSeq_mem,
    strictAnti_vertexScore antitone_fig1DegreeSeq greedyTree_fig1DegreeSeq_mem,
    vertexScore_pos (by decide) greedyTree_fig1DegreeSeq_mem 9⟩

/-- Joint non-vacuity witness for Lemma 5 (`edgeSwitch_mem_and_pseudoSomborIndex_lt_iff`) on
`fig1LevelSwitchTree` with switch `(0, 5, 2, 1)`. -/
theorem fig1_switching_witness :
    fig1LevelSwitchTree ∈ treesWithDegreeSeq fig1DegreeSeq ∧
      [0, 5, 2, 1].Nodup ∧
      fig1LevelSwitchTree.Adj 0 5 ∧
      fig1LevelSwitchTree.Adj 2 1 ∧
      ¬ fig1LevelSwitchTree.Adj 0 2 ∧
      ¬ fig1LevelSwitchTree.Adj 5 1 ∧
      (fig1LevelSwitchTree.edgeSwitch 0 5 2 1).IsTree ∧
      0 < (vertexScore fig1DegreeSeq fig1LevelSwitchTree 0 -
            vertexScore fig1DegreeSeq fig1LevelSwitchTree 1) *
          (vertexScore fig1DegreeSeq fig1LevelSwitchTree 2 -
            vertexScore fig1DegreeSeq fig1LevelSwitchTree 5) := by
  have hmem := fig1LevelSwitchTree_mem_treesWithDegreeSeq
  have heq : fig1LevelSwitchTree.edgeSwitch 0 5 2 1 = greedyTree fig1DegreeSeq := by
    ext u v
    rw [fig1LevelSwitchTree_def]
    revert u v
    decide
  have h01 : vertexScore fig1DegreeSeq fig1LevelSwitchTree 1 <
      vertexScore fig1DegreeSeq fig1LevelSwitchTree 0 :=
    (vertexScore_lt_vertexScore_iff antitone_fig1DegreeSeq hmem).mpr (by decide)
  have h25 : vertexScore fig1DegreeSeq fig1LevelSwitchTree 5 <
      vertexScore fig1DegreeSeq fig1LevelSwitchTree 2 :=
    (vertexScore_lt_vertexScore_iff antitone_fig1DegreeSeq hmem).mpr (by decide)
  exact ⟨hmem, by decide, by decide, by decide, by decide, by decide,
    heq.symm ▸ greedyTree_fig1DegreeSeq_mem.1,
    mul_pos (sub_pos.mpr h01) (sub_pos.mpr h25)⟩

/-- Joint non-vacuity witness for Theorem 1 (`somborIndex_greedyTree_le`) on `fig1DegreeSeq`. -/
theorem fig1_main_theorem_witness :
    Antitone fig1DegreeSeq ∧
      greedyTree fig1DegreeSeq ∈ treesWithDegreeSeq fig1DegreeSeq ∧
      fig1LevelSwitchTree ∈ treesWithDegreeSeq fig1DegreeSeq ∧
      fig1LevelSwitchTree ≠ greedyTree fig1DegreeSeq ∧
      (greedyTree fig1DegreeSeq).somborIndex < fig1LevelSwitchTree.somborIndex :=
  ⟨antitone_fig1DegreeSeq, greedyTree_fig1DegreeSeq_mem,
    fig1LevelSwitchTree_mem_treesWithDegreeSeq,
    fun h ↦ by
      have h1 : @SimpleGraph.somborIndex _ _ fig1LevelSwitchTree (Classical.decRel _) =
          @SimpleGraph.somborIndex _ _ (greedyTree fig1DegreeSeq) (Classical.decRel _) :=
        congrArg (fun G : SimpleGraph (Fin 10) ↦
          @SimpleGraph.somborIndex _ _ G (Classical.decRel G.Adj)) h
      rw [somborIndex_congr_decidable fig1LevelSwitchTree _ instDecidableRelFig1LevelSwitchTreeAdj,
        somborIndex_congr_decidable (greedyTree fig1DegreeSeq) _ inferInstance] at h1
      linarith [somborIndex_greedyTree_lt_fig1LevelSwitchTree],
    somborIndex_greedyTree_lt_fig1LevelSwitchTree⟩

/-- Joint non-vacuity witness for the level-score inversion hypothesis on `fig1DegreeSeq`: in
`fig1LevelSwitchTree`, `dist 0 4 < dist 0 2` while `vertexScore 4 < vertexScore 2`. -/
theorem fig1_level_inversion_witness :
    fig1LevelSwitchTree ∈ treesWithDegreeSeq fig1DegreeSeq ∧
      fig1LevelSwitchTree.dist 0 4 < fig1LevelSwitchTree.dist 0 2 ∧
      vertexScore fig1DegreeSeq fig1LevelSwitchTree 4 <
        vertexScore fig1DegreeSeq fig1LevelSwitchTree 2 := by
  have hmem := fig1LevelSwitchTree_mem_treesWithDegreeSeq
  have hd04 : fig1LevelSwitchTree.dist 0 4 = 1 :=
    dist_eq_one_iff_adj.mpr (by rw [fig1LevelSwitchTree_def]; decide)
  have hd02 : 2 ≤ fig1LevelSwitchTree.dist 0 2 := by
    have hpos : 0 < fig1LevelSwitchTree.dist 0 2 :=
      hmem.1.connected.pos_dist_of_ne (by decide)
    have hnadj : ¬ fig1LevelSwitchTree.Adj 0 2 := by rw [fig1LevelSwitchTree_def]; decide
    have hne1 : fig1LevelSwitchTree.dist 0 2 ≠ 1 := mt dist_eq_one_iff_adj.mp hnadj
    omega
  have hscr : vertexScore fig1DegreeSeq fig1LevelSwitchTree 4 <
      vertexScore fig1DegreeSeq fig1LevelSwitchTree 2 :=
    (vertexScore_lt_vertexScore_iff antitone_fig1DegreeSeq hmem).mpr (by decide)
  exact ⟨hmem, by omega, hscr⟩

/-- Tree in `treesWithDegreeSeq fig1DegreeSeq` obtained from `greedyTree fig1DegreeSeq` by
swapping leaf `5` (child of `1`) with leaf `9` (child of `3`). -/
def fig1ChildSwapTree : SimpleGraph (Fin 10) :=
  (greedyTree fig1DegreeSeq).edgeSwitch 1 5 9 3

/-- Definitional unfolding of `Papers.«arxiv-2211.05559».fig1ChildSwapTree`. -/
theorem fig1ChildSwapTree_def :
    fig1ChildSwapTree = (greedyTree fig1DegreeSeq).edgeSwitch 1 5 9 3 := by
  unfold fig1ChildSwapTree; rfl

/-- Scoped computable decidability of adjacency in `fig1ChildSwapTree`. -/
scoped instance instDecidableRelFig1ChildSwapTreeAdj : DecidableRel fig1ChildSwapTree.Adj :=
  inferInstanceAs (DecidableRel ((greedyTree fig1DegreeSeq).edgeSwitch 1 5 9 3).Adj)

private lemma fig1ChildSwapTree_eq_graphOfParentMap :
    fig1ChildSwapTree = graphOfParentMap ![0, 0, 0, 0, 0, 3, 1, 2, 2, 1] := by
  ext u v
  rw [fig1ChildSwapTree_def, graphOfParentMap_adj]
  revert u v
  decide

/-- `fig1ChildSwapTree` belongs to `treesWithDegreeSeq fig1DegreeSeq`. -/
theorem fig1ChildSwapTree_mem_treesWithDegreeSeq :
    fig1ChildSwapTree ∈ treesWithDegreeSeq fig1DegreeSeq := by
  have htree : fig1ChildSwapTree.IsTree := by
    rw [fig1ChildSwapTree_eq_graphOfParentMap]
    refine isTree_graphOfParentMap (r := (0 : Fin 10)) rfl fun v ↦ ?_
    exact ⟨2, by fin_cases v <;> decide⟩
  have hdeg : ∀ u : Fin 10, fig1ChildSwapTree.degree u = fig1DegreeSeq u := by
    intro u
    exact ((greedyTree fig1DegreeSeq).degree_edgeSwitch
      (u := 1) (v := 5) (w := 9) (t := 3)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) u).trans
      (degree_greedyTree antitone_fig1DegreeSeq treesWithDegreeSeq_fig1DegreeSeq_nonempty u)
  exact mem_treesWithDegreeSeq_iff_degree.mpr ⟨htree, hdeg⟩

/-- Joint non-vacuity witness for the same-level child-score inversion hypothesis on
`fig1DegreeSeq`: in `fig1ChildSwapTree`, vertices `1` and `3` lie at distance `1` from `0` with
`vertexScore 3 < vertexScore 1`, while children `9` of `1` and `5` of `3` satisfy
`vertexScore 9 < vertexScore 5`. -/
theorem fig1_same_level_child_inversion_witness :
    let hT := fig1ChildSwapTree_mem_treesWithDegreeSeq
    fig1ChildSwapTree.dist 0 1 = fig1ChildSwapTree.dist 0 3 ∧
      vertexScore fig1DegreeSeq fig1ChildSwapTree 3 <
        vertexScore fig1DegreeSeq fig1ChildSwapTree 1 ∧
      hT.1.IsChild 0 1 9 ∧
      hT.1.IsChild 0 3 5 ∧
      vertexScore fig1DegreeSeq fig1ChildSwapTree 9 <
        vertexScore fig1DegreeSeq fig1ChildSwapTree 5 := by
  intro hT
  have hd01 : fig1ChildSwapTree.dist 0 1 = 1 :=
    dist_eq_one_iff_adj.mpr (by rw [fig1ChildSwapTree_def]; decide)
  have hd03 : fig1ChildSwapTree.dist 0 3 = 1 :=
    dist_eq_one_iff_adj.mpr (by rw [fig1ChildSwapTree_def]; decide)
  have hadj19 : fig1ChildSwapTree.Adj 1 9 := by rw [fig1ChildSwapTree_def]; decide
  have hadj35 : fig1ChildSwapTree.Adj 3 5 := by rw [fig1ChildSwapTree_def]; decide
  have hd09 : fig1ChildSwapTree.dist 0 9 = 2 := by
    have htri := hadj19.reachable.dist_triangle_right 0
    rw [hd01, dist_eq_one_iff_adj.mpr hadj19] at htri
    have hpos : 0 < fig1ChildSwapTree.dist 0 9 := hT.1.connected.pos_dist_of_ne (by decide)
    have hnadj : ¬ fig1ChildSwapTree.Adj 0 9 := by rw [fig1ChildSwapTree_def]; decide
    have hne1 : fig1ChildSwapTree.dist 0 9 ≠ 1 := mt dist_eq_one_iff_adj.mp hnadj
    omega
  have hd05 : fig1ChildSwapTree.dist 0 5 = 2 := by
    have htri := hadj35.reachable.dist_triangle_right 0
    rw [hd03, dist_eq_one_iff_adj.mpr hadj35] at htri
    have hpos : 0 < fig1ChildSwapTree.dist 0 5 := hT.1.connected.pos_dist_of_ne (by decide)
    have hnadj : ¬ fig1ChildSwapTree.Adj 0 5 := by rw [fig1ChildSwapTree_def]; decide
    have hne1 : fig1ChildSwapTree.dist 0 5 ≠ 1 := mt dist_eq_one_iff_adj.mp hnadj
    omega
  exact ⟨hd01.trans hd03.symm,
    (vertexScore_lt_vertexScore_iff antitone_fig1DegreeSeq hT).mpr (by decide),
    hT.1.isChild_iff_adj_and_dist_eq.mpr ⟨hadj19, by omega⟩,
    hT.1.isChild_iff_adj_and_dist_eq.mpr ⟨hadj35, by omega⟩,
    (vertexScore_lt_vertexScore_iff antitone_fig1DegreeSeq hT).mpr (by decide)⟩

end Fig1NonVacuity

/-! ### 3. Eight-Vertex Proof-Step Witness (`Fin 8`) -/

section PathEightWitness

/-- Nonincreasing realizable path degree sequence `(2, 2, 2, 2, 2, 2, 1, 1)` on `Fin 8`. -/
def pathEightDegreeSeq : Fin 8 → ℕ := ![2, 2, 2, 2, 2, 2, 1, 1]

/-- Definitional unfolding of `Papers.«arxiv-2211.05559».pathEightDegreeSeq`. -/
theorem pathEightDegreeSeq_def : pathEightDegreeSeq = ![2, 2, 2, 2, 2, 2, 1, 1] := by
  unfold pathEightDegreeSeq; rfl

/-- Parent map `![0, 0, 5, 0, 3, 4, 2, 1]` on `Fin 8` generating `7 — 1 — 0 — 3 — 4 — 5 — 2 — 6`. -/
def pathEightParent : Fin 8 → Fin 8 := ![0, 0, 5, 0, 3, 4, 2, 1]

/-- Definitional unfolding of `Papers.«arxiv-2211.05559».pathEightParent`. -/
theorem pathEightParent_def : pathEightParent = ![0, 0, 5, 0, 3, 4, 2, 1] := by
  unfold pathEightParent; rfl

/-- The 8-vertex path `7 — 1 — 0 — 3 — 4 — 5 — 2 — 6` on `Fin 8` induced by `pathEightParent`. -/
def pathEightTree : SimpleGraph (Fin 8) :=
  graphOfParentMap pathEightParent

/-- Definitional unfolding of `Papers.«arxiv-2211.05559».pathEightTree`. -/
theorem pathEightTree_def : pathEightTree = graphOfParentMap pathEightParent := by
  unfold pathEightTree; rfl

/-- Scoped computable decidability of adjacency in `pathEightTree`. -/
scoped instance instDecidableRelPathEightTreeAdj : DecidableRel pathEightTree.Adj :=
  fun u v ↦ decidable_of_iff (u ≠ v ∧ (pathEightParent u = v ∨ pathEightParent v = u))
    (by rw [pathEightTree_def, graphOfParentMap_adj])

/-- `pathEightDegreeSeq` is antitone on `Fin 8`. -/
theorem antitone_pathEightDegreeSeq : Antitone pathEightDegreeSeq := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [pathEightDegreeSeq]

private lemma pathEightParent_zero : pathEightParent 0 = 0 := by
  rw [pathEightParent_def]; rfl

private lemma pathEightParent_iter (v : Fin 8) : ∃ k, pathEightParent^[k] v = 0 :=
  ⟨5, by rw [pathEightParent_def]; fin_cases v <;> decide⟩

/-- `pathEightTree` belongs to `treesWithDegreeSeq pathEightDegreeSeq`. -/
theorem pathEightTree_mem_treesWithDegreeSeq :
    pathEightTree ∈ treesWithDegreeSeq pathEightDegreeSeq := by
  have htree : pathEightTree.IsTree :=
    isTree_graphOfParentMap pathEightParent_zero pathEightParent_iter
  have hdeg : ∀ u : Fin 8, pathEightTree.degree u = pathEightDegreeSeq u := by
    intro u
    rw [pathEightDegreeSeq_def]
    fin_cases u <;> decide
  exact mem_treesWithDegreeSeq_iff_degree.mpr ⟨htree, hdeg⟩

private lemma rootParent_pathEightTree :
    pathEightTree_mem_treesWithDegreeSeq.1.rootParent 0 = pathEightParent :=
  rootParent_eq_of_isTree_graphOfParentMap pathEightParent_zero pathEightParent_iter

/-- Explicit 8-vertex witness for the ancestor-reversal subtlety in the non-parent subcase of the
level-inversion lemma on `pathEightTree` (`j = 1`, `γ = 0`, `β = 3`, `δ = 5`, `α = 2`, `ε = 6`). -/
theorem pathEightTree_subcase_not_isTree :
    let hT := pathEightTree_mem_treesWithDegreeSeq.1
    (∀ u w : Fin 8, pathEightTree.dist 0 u = 0 → 0 < pathEightTree.dist 0 w →
      vertexScore pathEightDegreeSeq pathEightTree w <
        vertexScore pathEightDegreeSeq pathEightTree u) ∧
      pathEightTree.dist 0 3 = 1 ∧
      pathEightTree.dist 0 2 = 4 ∧
      vertexScore pathEightDegreeSeq pathEightTree 3 <
        vertexScore pathEightDegreeSeq pathEightTree 2 ∧
      hT.IsChild 0 0 3 ∧
      hT.IsChild 0 5 2 ∧
      ¬ hT.IsChild 0 3 2 ∧
      ¬ hT.IsChild 0 3 5 ∧
      (pathEightTree.Adj 2 5 ∧ pathEightTree.Adj 3 0 ∧
        ¬ pathEightTree.Adj 0 2 ∧ ¬ pathEightTree.Adj 3 5) ∧
      ¬ (pathEightTree.edgeSwitch 2 5 0 3).IsTree ∧
      hT.IsChild 0 2 6 ∧
      pathEightTree.edgeSwitch 2 6 0 3 ∈ treesWithDegreeSeq pathEightDegreeSeq ∧
      pseudoSomborIndex pathEightDegreeSeq (pathEightTree.edgeSwitch 2 6 0 3) <
        pseudoSomborIndex pathEightDegreeSeq pathEightTree := by
  intro hT
  have hmem := pathEightTree_mem_treesWithDegreeSeq
  have hc03 : hT.IsChild 0 0 3 := by
    rw [hT.isChild_iff_rootParent_eq, rootParent_pathEightTree, pathEightParent_def]; decide
  have hc34 : hT.IsChild 0 3 4 := by
    rw [hT.isChild_iff_rootParent_eq, rootParent_pathEightTree, pathEightParent_def]; decide
  have hc45 : hT.IsChild 0 4 5 := by
    rw [hT.isChild_iff_rootParent_eq, rootParent_pathEightTree, pathEightParent_def]; decide
  have hc52 : hT.IsChild 0 5 2 := by
    rw [hT.isChild_iff_rootParent_eq, rootParent_pathEightTree, pathEightParent_def]; decide
  have hc26 : hT.IsChild 0 2 6 := by
    rw [hT.isChild_iff_rootParent_eq, rootParent_pathEightTree, pathEightParent_def]; decide
  have hd3 : pathEightTree.dist 0 3 = 1 := by
    have := (hT.isChild_iff_adj_and_dist_eq.mp hc03).2; rw [dist_self] at this; exact this
  have hd4 : pathEightTree.dist 0 4 = 2 := by
    have := (hT.isChild_iff_adj_and_dist_eq.mp hc34).2; rw [hd3] at this; exact this
  have hd5 : pathEightTree.dist 0 5 = 3 := by
    have := (hT.isChild_iff_adj_and_dist_eq.mp hc45).2; rw [hd4] at this; exact this
  have hd2 : pathEightTree.dist 0 2 = 4 := by
    have := (hT.isChild_iff_adj_and_dist_eq.mp hc52).2; rw [hd5] at this; exact this
  have hlevel0 : ∀ u w : Fin 8, pathEightTree.dist 0 u = 0 → 0 < pathEightTree.dist 0 w →
      vertexScore pathEightDegreeSeq pathEightTree w <
        vertexScore pathEightDegreeSeq pathEightTree u := by
    intro u w hu0 hw_pos
    have hu_eq : u = 0 := (hT.connected.dist_eq_zero_iff.mp hu0).symm
    subst hu_eq
    have hw_ne : w ≠ 0 := fun h ↦ by subst h; rw [dist_self] at hw_pos; omega
    exact (vertexScore_lt_vertexScore_iff antitone_pathEightDegreeSeq hmem).mpr
      (Nat.pos_of_ne_zero fun h0 ↦ hw_ne (Fin.ext h0))
  have hnc32 : ¬ hT.IsChild 0 3 2 := by
    rw [hT.isChild_iff_rootParent_eq, rootParent_pathEightTree, pathEightParent_def]; decide
  have hnc35 : ¬ hT.IsChild 0 3 5 := by
    rw [hT.isChild_iff_rootParent_eq, rootParent_pathEightTree, pathEightParent_def]; decide
  have hadj_tuple : pathEightTree.Adj 2 5 ∧ pathEightTree.Adj 3 0 ∧
      ¬ pathEightTree.Adj 0 2 ∧ ¬ pathEightTree.Adj 3 5 := by
    rw [pathEightTree_def, graphOfParentMap_adj, graphOfParentMap_adj,
      graphOfParentMap_adj, graphOfParentMap_adj, pathEightParent_def]
    decide
  have hnot_tree : ¬ (pathEightTree.edgeSwitch 2 5 0 3).IsTree := by
    intro htree
    let C : Fin 8 → Prop := fun v ↦ v = 3 ∨ v = 4 ∨ v = 5
    have hclosed : ∀ a b : Fin 8, (pathEightTree.edgeSwitch 2 5 0 3).Adj a b → C a → C b := by
      intro a b hab ha
      rw [pathEightTree.edgeSwitch_adj (by decide) (by decide), pathEightTree_def,
        graphOfParentMap_adj, pathEightParent_def] at hab
      revert hab ha
      fin_cases a <;> fin_cases b <;> decide
    have hwalk : ∀ {a b : Fin 8} (w : (pathEightTree.edgeSwitch 2 5 0 3).Walk a b),
        C a → C b := by
      intro a b w ha
      induction w with
      | nil => exact ha
      | @cons x y z hxy _ ih => exact ih (hclosed x y hxy ha)
    obtain ⟨w⟩ := htree.connected (3 : Fin 8) 0
    have h0mem : C 0 := hwalk w (Or.inl rfl)
    rcases h0mem with h | h | h <;> exact absurd h (by decide)
  have hanc32 : hT.IsAncestor 0 3 2 :=
    hT.isAncestor_trans hc34.isAncestor (hT.isAncestor_trans hc45.isAncestor hc52.isAncestor)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, htree_rev⟩ :=
    hT.edgeSwitch_of_isAncestor_of_isChild hanc32 (by decide) hc03 hc26
  let T₁ := pathEightTree.edgeSwitch 2 6 0 3
  have hT₁_mem : T₁ ∈ treesWithDegreeSeq pathEightDegreeSeq := by
    refine mem_treesWithDegreeSeq_iff_degree.mpr ⟨htree_rev, fun u ↦ ?_⟩
    rw [pathEightTree.degree_edgeSwitch h1 h2 h3 h4 h5 h6 h7 h8 u]
    exact (mem_treesWithDegreeSeq_iff_degree.mp hmem).2 u
  have hpSO_lt : pseudoSomborIndex pathEightDegreeSeq T₁ <
      pseudoSomborIndex pathEightDegreeSeq pathEightTree := by
    let scr := vertexScore pathEightDegreeSeq pathEightTree
    have hscr_eq : ∀ u : Fin 8, vertexScore pathEightDegreeSeq T₁ u = scr u :=
      vertexScore_eq_vertexScore_of_mem hT₁_mem hmem
    have hcongr : pseudoSomborIndex pathEightDegreeSeq T₁ =
        T₁.edgeWeightSum (fun a b ↦ Real.sqrt (scr a ^ 2 + scr b ^ 2))
          (fun a b ↦ by rw [add_comm]) := by
      rw [pseudoSomborIndex_def]
      exact T₁.edgeWeightSum_congr _ _ fun a b _ ↦ by rw [hscr_eq a, hscr_eq b]
    have hdiff := pathEightTree.edgeWeightSum_sub_edgeWeightSum_edgeSwitch
      h1 h2 h3 h4 h5 h6 h7 h8
      (fun a b ↦ Real.sqrt (scr a ^ 2 + scr b ^ 2))
      (fun a b ↦ by rw [add_comm])
    rw [← pseudoSomborIndex_def, ← hcongr] at hdiff
    have hineq := sqrt_sum_sq_lt_sqrt_sum_sq_of_pos
      (vertexScore_pos (by decide) hmem 2)
      (vertexScore_pos (by decide) hmem 6)
      (vertexScore_pos (by decide) hmem 0)
      (vertexScore_pos (by decide) hmem 3)
      ((vertexScore_lt_vertexScore_iff antitone_pathEightDegreeSeq hmem).mpr (by decide))
      ((vertexScore_lt_vertexScore_iff antitone_pathEightDegreeSeq hmem).mpr (by decide))
    linarith
  exact ⟨hlevel0, hd3, hd2,
    (vertexScore_lt_vertexScore_iff antitone_pathEightDegreeSeq hmem).mpr (by decide),
    hc03, hc52, hnc32, hnc35, hadj_tuple, hnot_tree, hc26, hT₁_mem, hpSO_lt⟩

end PathEightWitness

end Papers.arxiv_2211_05559
