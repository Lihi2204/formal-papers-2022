module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nitya Mani, Edward Yu, "Turán problems for
   mixed graphs", arXiv:2210.12888, https://arxiv.org/abs/2210.12888, DOI:
   https://doi.org/10.1016/j.jctb.2024.02.004. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MixedGraph.Morphisms
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Edge Densities and Weighted Degrees of Mixed Graphs

This module formalizes the finite edge-density and `ρ`-weighted degree invariants of mixed graphs
from Section 1, Section 4.1, and Appendix A.1–A.2 of Mani and Yu, *Turán Problems for Mixed Graphs*
(`arXiv:2210.12888`), under standard Lean axioms:

1. **Edge densities and `ρ`-weighted counts**:
   undirected edge density `undirDensity` ($\alpha(G)$), directed edge density `dirDensity`
   ($\beta(G)$), `ρ`-weighted edge count `weightedEdgeCount` ($w_\rho(G)$), and `ρ`-weighted
   density `weightedDensity`, together with normalization bounds, arc-reversal invariance, and
   mixed-graph isomorphism invariance.
2. **Vertex and relative `ρ`-weighted degrees**:
   vertex `ρ`-weighted degree `weightedDegree` ($\deg_\rho v$) with the weighted handshaking
   identity, and relative degrees `undirDegreeOn`, `dirDegreeOn`, and `weightedDegreeOn`
   ($\deg_\rho(v, S)$) with disjoint-union additivity, bipartite sum symmetry, and cardinality
   upper bounds.

## Main declarations

- `Papers.arxiv_2210_12888.undirDensity`, `Papers.arxiv_2210_12888.dirDensity`,
  `Papers.arxiv_2210_12888.weightedEdgeCount`, `Papers.arxiv_2210_12888.weightedDensity`
- `Papers.arxiv_2210_12888.weightedDegree`, `Papers.arxiv_2210_12888.sum_weightedDegree`
- `Papers.arxiv_2210_12888.undirDegreeOn`, `Papers.arxiv_2210_12888.dirDegreeOn`,
  `Papers.arxiv_2210_12888.weightedDegreeOn`,
  `Papers.arxiv_2210_12888.sum_weightedDegreeOn_comm`

## Source correspondence

- `arxiv_submission.tex`:
  - `\label{d:mixedgraph}`: `undirDensity`, `dirDensity`.
  - Section 4.1 (`w_\rho(G)`): `weightedEdgeCount`, `weightedDensity`.
  - Appendix A.1–A.2 (`\deg_\rho v`, `\deg_\rho(v, S)`): `weightedDegree`, `undirDegreeOn`,
    `dirDegreeOn`, `weightedDegreeOn`, `sum_weightedDegreeOn_comm`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_12888

open Combinatorics Combinatorics.MixedGraph Finset Function
open scoped Combinatorics.MixedGraph

section ChooseTwoHelper

private lemma choose_two_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) : (0 : ℝ) < (n.choose 2 : ℝ) :=
  Nat.cast_pos.mpr (Nat.choose_pos hn)

end ChooseTwoHelper

section DensitiesAndWeightedDegrees
variable {V W : Type*} [Fintype V]

/-- The undirected edge density `α(G) = e_u(G) / (|V|.choose 2)` of a finite mixed graph `G`
(evaluating to `0` when `|V| < 2`, where `e_u(G) = 0` as well). -/
noncomputable def undirDensity (G : MixedGraph V) : ℝ :=
  (G.undirEdgeCount : ℝ) / ((Fintype.card V).choose 2 : ℝ)

lemma undirDensity_def (G : MixedGraph V) :
    undirDensity G = (G.undirEdgeCount : ℝ) / ((Fintype.card V).choose 2 : ℝ) := rfl

/-- The directed edge density `β(G) = e_d(G) / (|V|.choose 2)` of a finite mixed graph `G`
(evaluating to `0` when `|V| < 2`, where `e_d(G) = 0` as well). -/
noncomputable def dirDensity (G : MixedGraph V) : ℝ :=
  (G.dirEdgeCount : ℝ) / ((Fintype.card V).choose 2 : ℝ)

lemma dirDensity_def (G : MixedGraph V) :
    dirDensity G = (G.dirEdgeCount : ℝ) / ((Fintype.card V).choose 2 : ℝ) := rfl

/-- The `ρ`-weighted edge count `w_ρ(G) = e_u(G) + ρ * e_d(G)` of a finite mixed graph `G`. -/
noncomputable def weightedEdgeCount (ρ : ℝ) (G : MixedGraph V) : ℝ :=
  (G.undirEdgeCount : ℝ) + ρ * (G.dirEdgeCount : ℝ)

lemma weightedEdgeCount_def (ρ : ℝ) (G : MixedGraph V) :
    weightedEdgeCount ρ G = (G.undirEdgeCount : ℝ) + ρ * (G.dirEdgeCount : ℝ) := rfl

/-- The `ρ`-weighted edge density `w_ρ(G) / (|V|.choose 2)` of a finite mixed graph `G`. -/
noncomputable def weightedDensity (ρ : ℝ) (G : MixedGraph V) : ℝ :=
  weightedEdgeCount ρ G / ((Fintype.card V).choose 2 : ℝ)

lemma weightedDensity_def (ρ : ℝ) (G : MixedGraph V) :
    weightedDensity ρ G = weightedEdgeCount ρ G / ((Fintype.card V).choose 2 : ℝ) := rfl

/-- `weightedDensity ρ G` decomposes linearly as `undirDensity G + ρ * dirDensity G`. -/
@[simp, grind =] theorem weightedDensity_eq (ρ : ℝ) (G : MixedGraph V) :
    weightedDensity ρ G = undirDensity G + ρ * dirDensity G := by
  rw [weightedDensity_def, weightedEdgeCount_def, undirDensity_def, dirDensity_def, add_div,
    mul_div_assoc]

/-- Undirected edge density is nonnegative. -/
theorem undirDensity_nonneg (G : MixedGraph V) : 0 ≤ undirDensity G := by
  rw [undirDensity_def]; positivity

/-- Directed edge density is nonnegative. -/
theorem dirDensity_nonneg (G : MixedGraph V) : 0 ≤ dirDensity G := by
  rw [dirDensity_def]; positivity

/-- When `Fintype.card V < 2`, `undirDensity G = 0`. -/
theorem undirDensity_eq_zero_of_card_lt_two (G : MixedGraph V) (h : Fintype.card V < 2) :
    undirDensity G = 0 := by
  rw [undirDensity_def, Nat.choose_eq_zero_of_lt h, Nat.cast_zero, div_zero]

/-- When `Fintype.card V < 2`, `dirDensity G = 0`. -/
theorem dirDensity_eq_zero_of_card_lt_two (G : MixedGraph V) (h : Fintype.card V < 2) :
    dirDensity G = 0 := by
  rw [dirDensity_def, Nat.choose_eq_zero_of_lt h, Nat.cast_zero, div_zero]

/-- On `2 ≤ Fintype.card V`, `undirDensity G * (|V|.choose 2) = G.undirEdgeCount`. -/
theorem undirDensity_mul_choose_two (G : MixedGraph V) (h : 2 ≤ Fintype.card V) :
    undirDensity G * ((Fintype.card V).choose 2 : ℝ) = G.undirEdgeCount :=
  div_mul_cancel₀ _ (choose_two_pos_of_two_le h).ne'

/-- On `2 ≤ Fintype.card V`, `dirDensity G * (|V|.choose 2) = G.dirEdgeCount`. -/
theorem dirDensity_mul_choose_two (G : MixedGraph V) (h : 2 ≤ Fintype.card V) :
    dirDensity G * ((Fintype.card V).choose 2 : ℝ) = G.dirEdgeCount :=
  div_mul_cancel₀ _ (choose_two_pos_of_two_le h).ne'

/-- On `2 ≤ Fintype.card V`, `weightedDensity ρ G * (|V|.choose 2) = weightedEdgeCount ρ G`. -/
theorem weightedDensity_mul_choose_two (ρ : ℝ) (G : MixedGraph V) (h : 2 ≤ Fintype.card V) :
    weightedDensity ρ G * ((Fintype.card V).choose 2 : ℝ) = weightedEdgeCount ρ G :=
  div_mul_cancel₀ _ (choose_two_pos_of_two_le h).ne'

/-- For every finite mixed graph `G`, `undirDensity G + dirDensity G ≤ 1`. -/
theorem undirDensity_add_dirDensity_le_one (G : MixedGraph V) :
    undirDensity G + dirDensity G ≤ 1 := by
  by_cases h : Fintype.card V < 2
  · rw [undirDensity_eq_zero_of_card_lt_two G h, dirDensity_eq_zero_of_card_lt_two G h]; norm_num
  · have hpos : (0 : ℝ) < ((Fintype.card V).choose 2 : ℝ) :=
      choose_two_pos_of_two_le (Nat.le_of_not_lt h)
    rw [undirDensity_def, dirDensity_def, ← add_div, div_le_one hpos]
    exact_mod_cast G.undirEdgeCount_add_dirEdgeCount_le_choose_two

/-- Undirected edge density is at most `1`. -/
theorem undirDensity_le_one (G : MixedGraph V) : undirDensity G ≤ 1 :=
  le_trans (le_add_of_nonneg_right (dirDensity_nonneg G)) (undirDensity_add_dirDensity_le_one G)

/-- Directed edge density is at most `1`. -/
theorem dirDensity_le_one (G : MixedGraph V) : dirDensity G ≤ 1 :=
  le_trans (le_add_of_nonneg_left (undirDensity_nonneg G)) (undirDensity_add_dirDensity_le_one G)

@[simp] theorem weightedEdgeCount_one (G : MixedGraph V) :
    weightedEdgeCount 1 G = G.edgeCount := by
  simp [weightedEdgeCount_def, edgeCount_def]

/-- For `1 ≤ ρ`, `weightedEdgeCount ρ G ≤ ρ * (|V|.choose 2)`. -/
theorem weightedEdgeCount_le_mul_choose_two {ρ : ℝ} (hρ : 1 ≤ ρ) (G : MixedGraph V) :
    weightedEdgeCount ρ G ≤ ρ * ((Fintype.card V).choose 2 : ℝ) := by
  have hsum : (G.undirEdgeCount : ℝ) + (G.dirEdgeCount : ℝ) ≤ ((Fintype.card V).choose 2 : ℝ) := by
    exact_mod_cast G.undirEdgeCount_add_dirEdgeCount_le_choose_two
  have hu : (0 : ℝ) ≤ G.undirEdgeCount := Nat.cast_nonneg _
  rw [weightedEdgeCount_def]
  nlinarith

@[simp] theorem undirDensity_empty : undirDensity (empty V) = 0 := by simp [undirDensity_def]
@[simp] theorem dirDensity_empty : dirDensity (empty V) = 0 := by simp [dirDensity_def]
@[simp] theorem weightedEdgeCount_empty (ρ : ℝ) : weightedEdgeCount ρ (empty V) = 0 := by
  simp [weightedEdgeCount_def]

@[simp] theorem undirDensity_reverse (G : MixedGraph V) :
    undirDensity G.reverse = undirDensity G := by simp [undirDensity_def]
@[simp] theorem dirDensity_reverse (G : MixedGraph V) :
    dirDensity G.reverse = dirDensity G := by simp [dirDensity_def]
@[simp] theorem weightedEdgeCount_reverse (ρ : ℝ) (G : MixedGraph V) :
    weightedEdgeCount ρ G.reverse = weightedEdgeCount ρ G := by simp [weightedEdgeCount_def]
/-- Reversing all arcs preserves `ρ`-weighted edge density. -/
theorem weightedDensity_reverse (ρ : ℝ) (G : MixedGraph V) :
    weightedDensity ρ G.reverse = weightedDensity ρ G := by simp

/-- Mixed-graph isomorphisms preserve undirected edge density. -/
theorem Iso.undirDensity_eq [Fintype W] {G : MixedGraph V} {H : MixedGraph W} (e : G ≃ₘ H) :
    undirDensity G = undirDensity H := by
  rw [undirDensity_def, undirDensity_def, e.undirEdgeCount_eq, Fintype.card_congr e.toEquiv]

/-- Mixed-graph isomorphisms preserve directed edge density. -/
theorem Iso.dirDensity_eq [Fintype W] {G : MixedGraph V} {H : MixedGraph W} (e : G ≃ₘ H) :
    dirDensity G = dirDensity H := by
  rw [dirDensity_def, dirDensity_def, e.dirEdgeCount_eq, Fintype.card_congr e.toEquiv]

/-- Mixed-graph isomorphisms preserve `ρ`-weighted edge count. -/
theorem Iso.weightedEdgeCount_eq [Fintype W] {G : MixedGraph V} {H : MixedGraph W} (e : G ≃ₘ H)
    (ρ : ℝ) : weightedEdgeCount ρ G = weightedEdgeCount ρ H := by
  rw [weightedEdgeCount_def, weightedEdgeCount_def, e.undirEdgeCount_eq, e.dirEdgeCount_eq]

/-- Mixed-graph isomorphisms preserve `ρ`-weighted edge density. -/
theorem Iso.weightedDensity_eq [Fintype W] {G : MixedGraph V} {H : MixedGraph W} (e : G ≃ₘ H)
    (ρ : ℝ) : weightedDensity ρ G = weightedDensity ρ H := by
  simp [Iso.undirDensity_eq e, Iso.dirDensity_eq e]

/-- The `ρ`-weighted degree `deg_ρ(v) = deg_u(v) + ρ * deg_d(v)` of a vertex `v` in a finite mixed
graph `G`. -/
noncomputable def weightedDegree (ρ : ℝ) (G : MixedGraph V) (v : V) : ℝ :=
  (G.undirDegree v : ℝ) + ρ * (G.dirDegree v : ℝ)

lemma weightedDegree_def (ρ : ℝ) (G : MixedGraph V) (v : V) :
    weightedDegree ρ G v = (G.undirDegree v : ℝ) + ρ * (G.dirDegree v : ℝ) := rfl

/-- **Weighted handshaking identity**: summing `deg_ρ(v)` over all vertices of `G` yields
`2 * w_ρ(G)`. -/
theorem sum_weightedDegree (ρ : ℝ) (G : MixedGraph V) :
    ∑ v, weightedDegree ρ G v = 2 * weightedEdgeCount ρ G := by
  simp_rw [weightedDegree_def]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Nat.cast_sum, ← Nat.cast_sum,
    G.sum_undirDegree, G.sum_dirDegree, weightedEdgeCount_def]
  push_cast
  ring

/-- Mixed-graph isomorphisms preserve vertex `ρ`-weighted degrees. -/
theorem Iso.weightedDegree_eq [Fintype W] {G : MixedGraph V} {H : MixedGraph W} (e : G ≃ₘ H)
    (ρ : ℝ) (v : V) : weightedDegree ρ H (e v) = weightedDegree ρ G v := by
  rw [weightedDegree_def, weightedDegree_def, e.undirDegree_eq, e.dirDegree_eq]

end DensitiesAndWeightedDegrees

section RelativeDegrees
variable {V : Type*}

/-- Number of undirected neighbors of `v` lying in a vertex subset `S : Finset V`. -/
noncomputable def undirDegreeOn (G : MixedGraph V) (v : V) (S : Finset V) : ℕ := by
  classical exact #{w ∈ S | G.undir.Adj v w}

lemma undirDegreeOn_def (G : MixedGraph V) (v : V) (S : Finset V) :
    undirDegreeOn G v S = {w : V | w ∈ S ∧ G.undir.Adj v w}.ncard := by
  classical
  rw [undirDegreeOn, ← Set.ncard_coe_finset]
  congr 1; ext w; simp

/-- Explicit `Finset.filter` cardinality formula for `undirDegreeOn G v S`. -/
theorem undirDegreeOn_eq_card_filter (G : MixedGraph V) [DecidableRel G.undir.Adj] (v : V)
    (S : Finset V) : undirDegreeOn G v S = #{w ∈ S | G.undir.Adj v w} := by
  rw [undirDegreeOn]; congr!

/-- Number of directed neighbors (outgoing or incoming) of `v` lying in `S : Finset V`. -/
noncomputable def dirDegreeOn (G : MixedGraph V) (v : V) (S : Finset V) : ℕ := by
  classical exact #{w ∈ S | G.dir.Adj v w ∨ G.dir.Adj w v}

lemma dirDegreeOn_def (G : MixedGraph V) (v : V) (S : Finset V) :
    dirDegreeOn G v S = {w : V | w ∈ S ∧ (G.dir.Adj v w ∨ G.dir.Adj w v)}.ncard := by
  classical
  rw [dirDegreeOn, ← Set.ncard_coe_finset]
  congr 1; ext w; simp

/-- Explicit `Finset.filter` cardinality formula for `dirDegreeOn G v S`. -/
theorem dirDegreeOn_eq_card_filter (G : MixedGraph V) [DecidableRel G.dir.Adj] (v : V)
    (S : Finset V) : dirDegreeOn G v S = #{w ∈ S | G.dir.Adj v w ∨ G.dir.Adj w v} := by
  rw [dirDegreeOn]; congr!

/-- The relative `ρ`-weighted degree `deg_ρ(v, S)` of `v` with respect to `S : Finset V`. -/
noncomputable def weightedDegreeOn (ρ : ℝ) (G : MixedGraph V) (v : V) (S : Finset V) : ℝ :=
  (undirDegreeOn G v S : ℝ) + ρ * (dirDegreeOn G v S : ℝ)

lemma weightedDegreeOn_def (ρ : ℝ) (G : MixedGraph V) (v : V) (S : Finset V) :
    weightedDegreeOn ρ G v S = (undirDegreeOn G v S : ℝ) + ρ * (dirDegreeOn G v S : ℝ) := rfl

@[simp] theorem undirDegreeOn_empty (G : MixedGraph V) (v : V) : undirDegreeOn G v ∅ = 0 := by
  simp [undirDegreeOn_def]
@[simp] theorem dirDegreeOn_empty (G : MixedGraph V) (v : V) : dirDegreeOn G v ∅ = 0 := by
  simp [dirDegreeOn_def]
@[simp] theorem weightedDegreeOn_empty (ρ : ℝ) (G : MixedGraph V) (v : V) :
    weightedDegreeOn ρ G v ∅ = 0 := by simp [weightedDegreeOn_def]

/-- `undirDegreeOn G v univ` agrees with `G.undirDegree v`. -/
@[simp] theorem undirDegreeOn_univ [Fintype V] (G : MixedGraph V) (v : V) :
    undirDegreeOn G v univ = G.undirDegree v := by
  classical
  rw [undirDegreeOn_eq_card_filter, undirDegree_eq_degree,
    ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1; ext w; simp

/-- `dirDegreeOn G v univ` agrees with `G.dirDegree v`. -/
@[simp] theorem dirDegreeOn_univ [Fintype V] (G : MixedGraph V) (v : V) :
    dirDegreeOn G v univ = G.dirDegree v := by
  classical
  rw [dirDegreeOn_eq_card_filter, dirDegree_def, outDegree_eq_card_filter, inDegree_eq_card_filter]
  have hdisj :
      Disjoint ({w : V | G.dir.Adj v w} : Finset V) ({w : V | G.dir.Adj w v} : Finset V) := by
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    simp only [mem_filter, mem_univ, true_and] at hw₁ hw₂
    exact G.dir_asymm hw₁ hw₂
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1; ext w; simp

/-- `weightedDegreeOn ρ G v univ` agrees with `weightedDegree ρ G v`. -/
@[simp] theorem weightedDegreeOn_univ [Fintype V] (ρ : ℝ) (G : MixedGraph V) (v : V) :
    weightedDegreeOn ρ G v univ = weightedDegree ρ G v := by
  simp [weightedDegreeOn_def, weightedDegree_def]

/-- Relative `ρ`-weighted degree is additive across disjoint vertex subsets. -/
theorem weightedDegreeOn_union_disjoint [DecidableEq V] (ρ : ℝ) (G : MixedGraph V) (v : V)
    {S₁ S₂ : Finset V} (hdisj : Disjoint S₁ S₂) :
    weightedDegreeOn ρ G v (S₁ ∪ S₂) =
      weightedDegreeOn ρ G v S₁ + weightedDegreeOn ρ G v S₂ := by
  classical
  have hu : undirDegreeOn G v (S₁ ∪ S₂) = undirDegreeOn G v S₁ + undirDegreeOn G v S₂ := by
    simp only [undirDegreeOn_eq_card_filter, filter_union]
    exact card_union_of_disjoint (hdisj.mono (filter_subset _ _) (filter_subset _ _))
  have hd : dirDegreeOn G v (S₁ ∪ S₂) = dirDegreeOn G v S₁ + dirDegreeOn G v S₂ := by
    simp only [dirDegreeOn_eq_card_filter, filter_union]
    exact card_union_of_disjoint (hdisj.mono (filter_subset _ _) (filter_subset _ _))
  simp only [weightedDegreeOn_def, hu, hd]
  push_cast
  ring

/-- Relative `ρ`-weighted degree is additive across pairwise disjoint `biUnion`s. -/
theorem weightedDegreeOn_biUnion_disjoint [DecidableEq V] {ι : Type*} (ρ : ℝ) (G : MixedGraph V)
    (v : V) (I : Finset ι) (S : ι → Finset V)
    (hdisj : (I : Set ι).PairwiseDisjoint S) :
    weightedDegreeOn ρ G v (I.biUnion S) = ∑ i ∈ I, weightedDegreeOn ρ G v (S i) := by
  classical
  induction I using Finset.induction with
  | empty => simp
  | insert a I ha ih =>
    have hdisj_a : Disjoint (S a) (I.biUnion S) := by
      rw [Finset.disjoint_biUnion_right]
      exact fun b hb ↦ hdisj (mem_insert_self a I) (mem_insert_of_mem hb) (fun h ↦ ha (h ▸ hb))
    rw [Finset.biUnion_insert, weightedDegreeOn_union_disjoint ρ G v hdisj_a,
      ih (hdisj.subset (subset_insert a I)), Finset.sum_insert ha]

/-- **Bipartite sum symmetry of relative weighted degrees**: summing `deg_ρ(v, S₁)` over `v ∈ S₂`
equals summing `deg_ρ(u, S₂)` over `u ∈ S₁`. -/
theorem sum_weightedDegreeOn_comm (ρ : ℝ) (G : MixedGraph V) (S₁ S₂ : Finset V) :
    ∑ v ∈ S₂, weightedDegreeOn ρ G v S₁ = ∑ u ∈ S₁, weightedDegreeOn ρ G u S₂ := by
  classical
  have hu : ∑ v ∈ S₂, undirDegreeOn G v S₁ = ∑ u ∈ S₁, undirDegreeOn G u S₂ := by
    have h₁ : ∀ v, undirDegreeOn G v S₁ = ∑ u ∈ S₁, if G.undir.Adj v u then 1 else 0 := fun v ↦ by
      rw [undirDegreeOn_eq_card_filter, card_filter]
    have h₂ : ∀ u, undirDegreeOn G u S₂ = ∑ v ∈ S₂, if G.undir.Adj u v then 1 else 0 := fun u ↦ by
      rw [undirDegreeOn_eq_card_filter, card_filter]
    simp_rw [h₁, h₂]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    simp [SimpleGraph.adj_comm]
  have hd : ∑ v ∈ S₂, dirDegreeOn G v S₁ = ∑ u ∈ S₁, dirDegreeOn G u S₂ := by
    have h₁ : ∀ v, dirDegreeOn G v S₁ =
        ∑ u ∈ S₁, if G.dir.Adj v u ∨ G.dir.Adj u v then 1 else 0 := fun v ↦ by
      rw [dirDegreeOn_eq_card_filter, card_filter]
    have h₂ : ∀ u, dirDegreeOn G u S₂ =
        ∑ v ∈ S₂, if G.dir.Adj u v ∨ G.dir.Adj v u then 1 else 0 := fun u ↦ by
      rw [dirDegreeOn_eq_card_filter, card_filter]
    simp_rw [h₁, h₂]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    simp [or_comm]
  simp only [weightedDegreeOn_def, sum_add_distrib, ← mul_sum, ← Nat.cast_sum, hu, hd]

private lemma disjoint_undir_dir_filter (G : MixedGraph V) (v : V) (S : Finset V)
    [DecidableRel G.undir.Adj] [DecidableRel G.dir.Adj] :
    Disjoint ({w ∈ S | G.undir.Adj v w}) ({w ∈ S | G.dir.Adj v w ∨ G.dir.Adj w v}) := by
  rw [Finset.disjoint_left]
  rintro w hw₁ hw₂
  rw [mem_filter] at hw₁ hw₂
  exact hw₂.2.elim (G.not_dir_adj_of_undir_adj hw₁.2) (G.not_dir_adj_symm_of_undir_adj hw₁.2)

/-- The sum `undirDegreeOn G v S + dirDegreeOn G v S` is at most `#S` (and at most `#S - 1` when
`v ∈ S`). -/
theorem undirDegreeOn_add_dirDegreeOn_le_card (G : MixedGraph V) (v : V) (S : Finset V) :
    undirDegreeOn G v S + dirDegreeOn G v S ≤ #S := by
  classical
  rw [undirDegreeOn_eq_card_filter, dirDegreeOn_eq_card_filter,
    ← card_union_of_disjoint (disjoint_undir_dir_filter G v S)]
  exact card_le_card (union_subset (filter_subset _ S) (filter_subset _ S))

/-- When `v ∈ S`, `undirDegreeOn G v S + dirDegreeOn G v S ≤ #S - 1`. -/
theorem undirDegreeOn_add_dirDegreeOn_le_card_sub_one (G : MixedGraph V) {v : V} {S : Finset V}
    (hv : v ∈ S) : undirDegreeOn G v S + dirDegreeOn G v S ≤ #S - 1 := by
  classical
  rw [undirDegreeOn_eq_card_filter, dirDegreeOn_eq_card_filter,
    ← card_union_of_disjoint (disjoint_undir_dir_filter G v S), ← card_erase_of_mem hv]
  refine card_le_card fun w hw ↦ ?_
  rw [mem_union, mem_filter, mem_filter] at hw
  rcases hw with ⟨hwS, hadj⟩ | ⟨hwS, hadj | hadj⟩
  · exact mem_erase.mpr ⟨(G.ne_of_undir_adj hadj).symm, hwS⟩
  · exact mem_erase.mpr ⟨(G.ne_of_dir_adj hadj).symm, hwS⟩
  · exact mem_erase.mpr ⟨G.ne_of_dir_adj hadj, hwS⟩

/-- For `1 ≤ ρ`, `weightedDegreeOn ρ G v S ≤ ρ * #S`. -/
theorem weightedDegreeOn_le_mul_card {ρ : ℝ} (hρ : 1 ≤ ρ) (G : MixedGraph V) (v : V)
    (S : Finset V) : weightedDegreeOn ρ G v S ≤ ρ * (#S : ℝ) := by
  have hsum : (undirDegreeOn G v S : ℝ) + (dirDegreeOn G v S : ℝ) ≤ (#S : ℝ) := by
    exact_mod_cast undirDegreeOn_add_dirDegreeOn_le_card G v S
  have hu : (0 : ℝ) ≤ undirDegreeOn G v S := Nat.cast_nonneg _
  rw [weightedDegreeOn_def]
  nlinarith

/-- For `1 ≤ ρ` and `v ∈ S`, `weightedDegreeOn ρ G v S ≤ ρ * (#S - 1)` (hence `≤ ρ * #S - ρ`). -/
theorem weightedDegreeOn_le_mul_card_sub_one {ρ : ℝ} (hρ : 1 ≤ ρ) (G : MixedGraph V) {v : V}
    {S : Finset V} (hv : v ∈ S) : weightedDegreeOn ρ G v S ≤ ρ * ((#S : ℝ) - 1) := by
  have hpos : 1 ≤ #S := Finset.card_pos.mpr ⟨v, hv⟩
  have hsum : (undirDegreeOn G v S : ℝ) + (dirDegreeOn G v S : ℝ) ≤ (#S : ℝ) - 1 := by
    have hnat := undirDegreeOn_add_dirDegreeOn_le_card_sub_one G hv
    have hcast : ((undirDegreeOn G v S + dirDegreeOn G v S : ℕ) : ℝ) ≤ ((#S - 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rwa [Nat.cast_add, Nat.cast_sub hpos, Nat.cast_one] at hcast
  have hu : (0 : ℝ) ≤ undirDegreeOn G v S := Nat.cast_nonneg _
  rw [weightedDegreeOn_def]
  nlinarith

end RelativeDegrees

end Papers.arxiv_2210_12888
