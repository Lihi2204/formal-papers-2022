module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zikai Tang and Hanyuan Deng,
"Molecular trees with extremal values of the second Sombor index",
arXiv:2208.09154 (v1), https://arxiv.org/abs/2208.09154.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_09154.Defs
public import Papers.arxiv_2208_09154.OctaneIsomers

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extremal Values of the Second Sombor Index on Trees and Molecular Trees

Complete formalization (under standard Lean axioms) of Section 3 of Zikai Tang and Hanyuan Deng,
*Molecular trees with extremal values of the second Sombor index* (`arXiv:2208.09154v1`), on
canonical `SimpleGraph V` carriers:

1. **Squared-degree ratio identities**: reformulations of `SimpleGraph.secondSomborIndex` over
   `G.edgeFinset` in terms of $\max(d_u^2, d_v^2) / \min(d_u^2, d_v^2)$.
2. **General graph bounds**:
   $0 \le SO_2(G) \le |E(G)| (\Delta^2 - \delta^2) / (\Delta^2 + \delta^2)$ with componentwise
   regularity characterization of $SO_2(G) = 0$ and both cleared-denominator and $\delta > 0$
   ratio characterizations of the upper bound.
3. **General tree bounds**: sharp lower bound $6 / 5 \le SO_2(T)$ (attained iff $T \simeqg P_n$)
   and sharp upper bound $(n^2 - 2 n)(n - 1) / (n^2 - 2 n + 2)$ (attained iff $T \simeqg S_n$) for
   all trees of order $n \ge 3$, together with the $n = 2$ boundary counterexample $SO_2(P_2) = 0$.
4. **Molecular-tree elimination system and penalty expansion**: linear expansion of $SO_2(T)$ in
   the edge-degree counts $m_{ij}$, rational solutions for $m_{14}, m_{24}, n_1, n_2, n_3, n_4$,
   and the exact deficit expansion relative to $(126 n - 30) / 170$.
5. **Degree-`3` case analysis and sharp molecular-tree bounds for $n \ge 5$**: exclusion of
   $(n_3, m_{13}) = (1, 3)$ by connectivity for $n \ge 5$, exact minimization over $n_3 = 0$,
   $n_3 = 1$, and $n_3 \ge 2$ across all four congruence classes of $n$ modulo `4`, unified upper
   bound `molecularTreeUpperBound` with equality iff
   `IsExtremalMolecularTree`, and constructive attainability witnesses for $n \ge 5$.

## Main declarations

- `secondSomborIndex_eq_sum_max_sq_div_min_sq`,
  `secondSomborIndex_eq_card_edgeFinset_sub_sum`,
  `secondSomborIndex_bounds_and_eq_iff_mul`,
  `secondSomborIndex_bounds_and_eq_iff`,
  `not_six_fifths_le_secondSomborIndex_pathGraph_two`,
  `secondSomborIndex_tree_bounds`.
- `IsMolecularTree.secondSomborIndex_eq_edgeDegreeCount_linear`,
  `IsMolecularTree.edgeDegreeCount_one_four_cast_eq`,
  `IsMolecularTree.edgeDegreeCount_two_four_cast_eq`,
  `IsMolecularTree.degreeCount_one_cast_eq`..`four_cast_eq`,
  `IsMolecularTree.secondSomborIndex_eq_penalty_sub`,
  `IsMolecularTree.secondSomborIndex_eq_of_degreeCount_three_eq_zero`.
- `IsMolecularTree.isExtremalMolecularTree1_iff_penalty_edges_eq_zero`,
  `IsMolecularTree.not_edgeDegreeCount_one_three_eq_three_of_degreeCount_three_eq_one`,
  `IsMolecularTree.penalty_three_ge_of_degreeCount_three_eq_one`,
  `IsMolecularTree.penalty_gt_of_two_le_degreeCount_three`.
- `molecularTreeUpperBound`, `molecularTreeUpperBound_def`,
  `IsMolecularTree.secondSomborIndex_le_of_mod_four_eq_zero`..`three`,
  `IsMolecularTree.secondSomborIndex_eq_of_mod_four_eq_zero_iff`..`three_iff`,
  `IsMolecularTree.secondSomborIndex_le_molecularTreeUpperBound`,
  `IsMolecularTree.secondSomborIndex_eq_molecularTreeUpperBound_iff`,
  `IsMolecularTree.secondSomborIndex_bounds`,
  `exists_molecularTree_attaining_bounds`,
  `not_secondSomborIndex_le_molecularTreeUpperBound_starGraph_four`.
- `degreeCount_two_ne_printed_eqt5_twoMethylHeptaneGraph`,
  `secondSomborIndex_ne_printed_eqt3_pathGraph_five`,
  `not_secondSomborIndex_starGraph_five_le_printed_bound`,
  `exists_molecularTree_mod_two_adj_four_four_not_extremal`,
  `exists_molecularTree_mod_three_adj_four_four_not_extremal`,
  `exists_molecularTree_table_four_omitted`,
  `exists_molecularTree_table_four_omitted_m23`.

## Source correspondence

Corresponds to `the_second_Sombor_index.tex`
(`arXiv:2208.09154v1`, Section 3, `lines 185–362`):
- `\label{eqt-1}` (`lines 188–192`): `secondSomborIndex_eq_sum_max_sq_div_min_sq`,
  `secondSomborIndex_eq_card_edgeFinset_sub_sum`.
- Unlabelled graph-bounds theorem (`lines 195–198`): `secondSomborIndex_bounds_and_eq_iff_mul`,
  `secondSomborIndex_bounds_and_eq_iff`.
- `\label{thm-2}` (`lines 200–222`): `secondSomborIndex_tree_bounds`,
  `not_six_fifths_le_secondSomborIndex_pathGraph_two`.
- `\label{thm-3}` (`lines 241–255`): `molecularTreeUpperBound`,
  `IsMolecularTree.secondSomborIndex_le_of_mod_four_eq_zero`..`three`,
  `IsMolecularTree.secondSomborIndex_eq_of_mod_four_eq_zero_iff`..`three_iff`,
  `IsMolecularTree.secondSomborIndex_bounds`, `exists_molecularTree_attaining_bounds`.
- `\label{eqt-2}` (`lines 258–260`): `IsMolecularTree.secondSomborIndex_eq_edgeDegreeCount_linear`.
- `\label{eqt-5}` (`lines 274–285`): `IsMolecularTree.edgeDegreeCount_one_four_cast_eq`,
  `IsMolecularTree.edgeDegreeCount_two_four_cast_eq`,
  `IsMolecularTree.degreeCount_one_cast_eq`..`four_cast_eq`.
- `\label{eqt-3}`, `\label{eqt-4}`, `\label{eqt-6}` (`lines 287–328`):
  `IsMolecularTree.secondSomborIndex_eq_penalty_sub`,
  `IsMolecularTree.isExtremalMolecularTree1_iff_penalty_edges_eq_zero`,
  `IsMolecularTree.secondSomborIndex_eq_of_degreeCount_three_eq_zero`.
- `\label{tb-4}` & `\label{eqt-9}` (`lines 309, 329–362`):
  `IsMolecularTree.not_edgeDegreeCount_one_three_eq_three_of_degreeCount_three_eq_one`,
  `IsMolecularTree.penalty_three_ge_of_degreeCount_three_eq_one`,
  `IsMolecularTree.penalty_gt_of_two_le_degreeCount_three`.

-/

@[expose] public section

namespace Papers.arxiv_2208_09154

open SimpleGraph
open scoped Finset

/-! ### 1. Squared-Degree Ratio Identities for `secondSomborIndex` -/

section RatioIdentities
variable {V : Type*} [Fintype V]

private lemma secondSomborWeight_eq_max_sq_div_min_sq {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    secondSomborWeight x y =
      (max (x ^ 2) (y ^ 2) / min (x ^ 2) (y ^ 2) - 1) /
        (max (x ^ 2) (y ^ 2) / min (x ^ 2) (y ^ 2) + 1) := by
  have hm1 : 1 ≤ min (x ^ 2) (y ^ 2) := le_min (by nlinarith) (by nlinarith)
  have hm0 : min (x ^ 2) (y ^ 2) ≠ 0 := by linarith
  rw [div_sub_one hm0, div_add_one hm0, div_div_div_cancel_right₀ hm0]
  rcases le_total (x ^ 2) (y ^ 2) with hle | hle
  · rw [secondSomborWeight_eq_of_le hle, max_eq_right hle, min_eq_left hle]
  · rw [secondSomborWeight_comm, secondSomborWeight_eq_of_le hle, max_eq_left hle, min_eq_right hle]

private lemma one_le_degree_cast_of_mem_edgeFinset {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} (he : s(u, v) ∈ G.edgeFinset) : (1 : ℝ) ≤ G.degree u ∧ (1 : ℝ) ≤ G.degree v := by
  have huv := G.mem_edgeFinset.mp he
  have hu : 1 ≤ G.degree u := G.card_neighborFinset_eq_degree u ▸
    Finset.one_le_card.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv⟩
  have hv : 1 ≤ G.degree v := G.card_neighborFinset_eq_degree v ▸
    Finset.one_le_card.mpr ⟨u, (G.mem_neighborFinset v u).mpr huv.symm⟩
  exact ⟨Nat.one_le_cast.mpr hu, Nat.one_le_cast.mpr hv⟩

/-- Squared-degree ratio expansion of the second Sombor index over all edges of a finite simple
graph:
$$SO_2(G) = \sum_{uv \in E(G)} \frac{\max(d_u^2, d_v^2) / \min(d_u^2, d_v^2) - 1}
  {\max(d_u^2, d_v^2) / \min(d_u^2, d_v^2) + 1}.$$ -/
theorem secondSomborIndex_eq_sum_max_sq_div_min_sq (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.secondSomborIndex = ∑ e ∈ G.edgeFinset,
      Sym2.lift ⟨fun u v ↦
        ((max (G.degree u ^ 2) (G.degree v ^ 2) : ℝ) /
            (min (G.degree u ^ 2) (G.degree v ^ 2) : ℝ) - 1) /
          ((max (G.degree u ^ 2) (G.degree v ^ 2) : ℝ) /
            (min (G.degree u ^ 2) (G.degree v ^ 2) : ℝ) + 1),
        fun _ _ ↦ by simp only [max_comm, min_comm]⟩ e := by
  rw [G.secondSomborIndex_def, G.edgeDegreeSum_def, G.edgeWeightSum_def]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with | _ u v =>
  obtain ⟨hu, hv⟩ := one_le_degree_cast_of_mem_edgeFinset he
  exact secondSomborWeight_eq_max_sq_div_min_sq hu hv

/-- Edge-count subtraction identity for the second Sombor index of a finite simple graph:
$$SO_2(G) = |E(G)| - \sum_{uv \in E(G)} \frac{2}{\max(d_u^2, d_v^2) / \min(d_u^2, d_v^2) + 1}.$$ -/
theorem secondSomborIndex_eq_card_edgeFinset_sub_sum (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.secondSomborIndex = (#G.edgeFinset : ℝ) - ∑ e ∈ G.edgeFinset,
      Sym2.lift ⟨fun u v ↦ 2 / ((max (G.degree u ^ 2) (G.degree v ^ 2) : ℝ) /
          (min (G.degree u ^ 2) (G.degree v ^ 2) : ℝ) + 1),
        fun _ _ ↦ by simp only [max_comm, min_comm]⟩ e := by
  rw [secondSomborIndex_eq_sum_max_sq_div_min_sq G]
  rw [show (#G.edgeFinset : ℝ) = ∑ _e ∈ G.edgeFinset, (1 : ℝ) by simp, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with | _ u v =>
  simp only [Sym2.lift_mk]
  obtain ⟨hu, hv⟩ := one_le_degree_cast_of_mem_edgeFinset he
  have hmin : (1 : ℝ) ≤ min ((G.degree u : ℝ) ^ 2) ((G.degree v : ℝ) ^ 2) :=
    le_min (by nlinarith) (by nlinarith)
  have hr0 : 0 ≤ (max (G.degree u ^ 2) (G.degree v ^ 2) : ℝ) /
      (min (G.degree u ^ 2) (G.degree v ^ 2) : ℝ) :=
    div_nonneg (le_trans (sq_nonneg _) (le_max_left _ _)) (by linarith)
  rw [one_sub_div (by linarith)]; congr 1; ring

end RatioIdentities

/-! ### 2. General Graph Bounds -/

section GeneralGraphBounds
variable {V : Type*} [Fintype V]

/-- Sharp lower and upper bounds on `SimpleGraph.secondSomborIndex` in terms of edge count, maximum
degree $\Delta$, and minimum degree $\delta$, with unconditional equality characterizations:
$0 \le SO_2(G) \le |E(G)| (\Delta^2 - \delta^2) / (\Delta^2 + \delta^2)$, where $SO_2(G) = 0$ holds
iff every connected component of `G` is regular and the upper bound holds iff
$\max(d_u, d_v) \cdot \delta = \Delta \cdot \min(d_u, d_v)$ for every edge $uv \in E(G)$. -/
theorem secondSomborIndex_bounds_and_eq_iff_mul (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 ≤ G.secondSomborIndex ∧
      G.secondSomborIndex ≤ (#G.edgeFinset : ℝ) *
        (((G.maxDegree : ℝ) ^ 2 - (G.minDegree : ℝ) ^ 2) /
          ((G.maxDegree : ℝ) ^ 2 + (G.minDegree : ℝ) ^ 2)) ∧
      (G.secondSomborIndex = 0 ↔
        ∀ (c : G.ConnectedComponent) [Fintype c] [DecidableRel c.toSimpleGraph.Adj],
          c.toSimpleGraph.IsRegular) ∧
      (G.secondSomborIndex = (#G.edgeFinset : ℝ) *
          (((G.maxDegree : ℝ) ^ 2 - (G.minDegree : ℝ) ^ 2) /
            ((G.maxDegree : ℝ) ^ 2 + (G.minDegree : ℝ) ^ 2)) ↔
        ∀ u v, G.Adj u v → max (G.degree u) (G.degree v) * G.minDegree =
          G.maxDegree * min (G.degree u) (G.degree v)) :=
  ⟨G.secondSomborIndex_nonneg, G.secondSomborIndex_le_card_mul_maxDegree_minDegree,
    G.secondSomborIndex_eq_zero_iff_connectedComponent_isRegular,
    G.secondSomborIndex_eq_upper_iff_mul⟩

/-- Sharp lower and upper bounds on `SimpleGraph.secondSomborIndex` for finite graphs with positive
minimum degree $\delta > 0$ (including all nontrivial connected graphs), with equality on the right
iff $\max(d_u, d_v) / \min(d_u, d_v) = \Delta / \delta$ for every edge $uv \in E(G)$. -/
theorem secondSomborIndex_bounds_and_eq_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (hδ : 0 < G.minDegree) :
    0 ≤ G.secondSomborIndex ∧
      G.secondSomborIndex ≤ (#G.edgeFinset : ℝ) *
        (((G.maxDegree : ℝ) ^ 2 - (G.minDegree : ℝ) ^ 2) /
          ((G.maxDegree : ℝ) ^ 2 + (G.minDegree : ℝ) ^ 2)) ∧
      (G.secondSomborIndex = 0 ↔
        ∀ (c : G.ConnectedComponent) [Fintype c] [DecidableRel c.toSimpleGraph.Adj],
          c.toSimpleGraph.IsRegular) ∧
      (G.secondSomborIndex = (#G.edgeFinset : ℝ) *
          (((G.maxDegree : ℝ) ^ 2 - (G.minDegree : ℝ) ^ 2) /
            ((G.maxDegree : ℝ) ^ 2 + (G.minDegree : ℝ) ^ 2)) ↔
        ∀ u v, G.Adj u v →
          (max (G.degree u) (G.degree v) : ℝ) / (min (G.degree u) (G.degree v) : ℝ) =
            (G.maxDegree : ℝ) / (G.minDegree : ℝ)) :=
  ⟨G.secondSomborIndex_nonneg, G.secondSomborIndex_le_card_mul_maxDegree_minDegree,
    G.secondSomborIndex_eq_zero_iff_connectedComponent_isRegular,
    G.secondSomborIndex_eq_upper_iff hδ⟩

end GeneralGraphBounds

/-! ### 3. General Tree Bounds and the `n = 2` Boundary Witness -/

section GeneralTreeBounds
variable {V : Type*} [Fintype V]

/-- On $n = 2 > 1$ vertices, `pathGraph 2` is a tree with `secondSomborIndex = 0`, showing that the
tree lower bound $6 / 5 \le SO_2(T)$ requires $n \ge 3$ rather than $n > 1$. -/
theorem not_six_fifths_le_secondSomborIndex_pathGraph_two :
    (pathGraph 2).IsTree ∧ 1 < Fintype.card (Fin 2) ∧ (pathGraph 2).secondSomborIndex = 0 ∧
      ¬((6 / 5 : ℝ) ≤ (pathGraph 2).secondSomborIndex) :=
  ⟨(isMolecularTree_pathGraph (by omega)).isTree, by simp, secondSomborIndex_pathGraph_two,
    by rw [secondSomborIndex_pathGraph_two]; norm_num⟩

/-- Sharp lower and upper bounds on the second Sombor index of any tree `T` on $n \ge 3$ vertices:
$$\frac{6}{5} \le SO_2(T) \le \frac{(n^2 - 2 n)(n - 1)}{n^2 - 2 n + 2},$$
with equality on the left iff `T` is isomorphic to `pathGraph n` and equality on the right iff `T`
is isomorphic to `starGraph 0`. -/
theorem secondSomborIndex_tree_bounds {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hn : 3 ≤ Fintype.card V) :
    (6 / 5 : ℝ) ≤ T.secondSomborIndex ∧
      T.secondSomborIndex ≤ (((Fintype.card V : ℝ) ^ 2 - 2 * (Fintype.card V : ℝ)) *
        ((Fintype.card V : ℝ) - 1)) / ((Fintype.card V : ℝ) ^ 2 - 2 * (Fintype.card V : ℝ) + 2) ∧
      (T.secondSomborIndex = 6 / 5 ↔ Nonempty (T ≃g pathGraph (Fintype.card V))) ∧
      (T.secondSomborIndex = (((Fintype.card V : ℝ) ^ 2 - 2 * (Fintype.card V : ℝ)) *
          ((Fintype.card V : ℝ) - 1)) / ((Fintype.card V : ℝ) ^ 2 - 2 * (Fintype.card V : ℝ) + 2) ↔
        Nonempty (T ≃g starGraph (⟨0, by omega⟩ : Fin (Fintype.card V)))) :=
  ⟨six_fifths_le_secondSomborIndex_of_isTree hT hn,
    secondSomborIndex_le_star_bound_of_isTree hT (by omega),
    secondSomborIndex_eq_six_fifths_iff_iso_pathGraph hT hn,
    secondSomborIndex_eq_star_bound_iff_iso_starGraph hT (by omega)⟩

end GeneralTreeBounds

/-! ### 4. Molecular-Tree Linear Expansion, Elimination System, and Deficit Identities -/

section MolecularTreeElimination
variable {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]

/-- Linear expansion of `secondSomborIndex` in terms of edge-degree counts on any molecular tree:
$$SO_2(T) = \frac{3}{5} m_{12} + \frac{4}{5} m_{13} + \frac{15}{17} m_{14} + \frac{5}{13} m_{23} +
  \frac{3}{5} m_{24} + \frac{7}{25} m_{34}.$$ -/
theorem IsMolecularTree.secondSomborIndex_eq_edgeDegreeCount_linear (hT : IsMolecularTree T) :
    T.secondSomborIndex =
      (3 / 5 : ℝ) * edgeDegreeCount T 1 2 + (4 / 5 : ℝ) * edgeDegreeCount T 1 3 +
        (15 / 17 : ℝ) * edgeDegreeCount T 1 4 + (5 / 13 : ℝ) * edgeDegreeCount T 2 3 +
        (3 / 5 : ℝ) * edgeDegreeCount T 2 4 + (7 / 25 : ℝ) * edgeDegreeCount T 3 4 :=
  secondSomborIndex_eq_edgeDegreeCount_linear_of_degree_le_four T hT.degree_le_four

/-- Elimination formula for $m_{14}$ over `ℝ` on a molecular tree of order $n \ge 3$:
$m_{14} = \frac{n + 3}{2} - \frac{3 m_{12}}{2} - \frac{7 m_{13}}{6} - \frac{m_{22}}{2} -
  \frac{m_{23}}{6} + \frac{m_{33}}{6} + \frac{m_{34}}{3} + \frac{m_{44}}{2}$. -/
theorem IsMolecularTree.edgeDegreeCount_one_four_cast_eq (hT : IsMolecularTree T)
    (hn : 3 ≤ Fintype.card V) :
    (edgeDegreeCount T 1 4 : ℝ) =
      ((Fintype.card V : ℝ) + 3) / 2 - 3 * (edgeDegreeCount T 1 2 : ℝ) / 2 -
        7 * (edgeDegreeCount T 1 3 : ℝ) / 6 - (edgeDegreeCount T 2 2 : ℝ) / 2 -
        (edgeDegreeCount T 2 3 : ℝ) / 6 + (edgeDegreeCount T 3 3 : ℝ) / 6 +
        (edgeDegreeCount T 3 4 : ℝ) / 3 + (edgeDegreeCount T 4 4 : ℝ) / 2 := by
  have h : (6 * edgeDegreeCount T 1 4 + 9 * edgeDegreeCount T 1 2 +
      7 * edgeDegreeCount T 1 3 + 3 * edgeDegreeCount T 2 2 + edgeDegreeCount T 2 3 : ℝ) =
      (3 * Fintype.card V + 9 + edgeDegreeCount T 3 3 + 2 * edgeDegreeCount T 3 4 +
        3 * edgeDegreeCount T 4 4 : ℝ) := by
    exact_mod_cast hT.six_mul_edgeDegreeCount_one_four_eq hn
  linarith

/-- Elimination formula for $m_{24}$ over `ℝ` on a molecular tree of order $n \ge 3$:
$m_{24} = \frac{n - 5}{2} + \frac{m_{12}}{2} + \frac{m_{13}}{6} - \frac{m_{22}}{2} -
  \frac{5 m_{23}}{6} - \frac{7 m_{33}}{6} - \frac{4 m_{34}}{3} - \frac{3 m_{44}}{2}$. -/
theorem IsMolecularTree.edgeDegreeCount_two_four_cast_eq (hT : IsMolecularTree T)
    (hn : 3 ≤ Fintype.card V) :
    (edgeDegreeCount T 2 4 : ℝ) = ((Fintype.card V : ℝ) - 5) / 2 +
      (edgeDegreeCount T 1 2 : ℝ) / 2 + (edgeDegreeCount T 1 3 : ℝ) / 6 -
      (edgeDegreeCount T 2 2 : ℝ) / 2 - 5 * (edgeDegreeCount T 2 3 : ℝ) / 6 -
      7 * (edgeDegreeCount T 3 3 : ℝ) / 6 - 4 * (edgeDegreeCount T 3 4 : ℝ) / 3 -
      3 * (edgeDegreeCount T 4 4 : ℝ) / 2 := by
  have h : (6 * edgeDegreeCount T 2 4 + 15 + 3 * edgeDegreeCount T 2 2 +
      5 * edgeDegreeCount T 2 3 + 7 * edgeDegreeCount T 3 3 + 8 * edgeDegreeCount T 3 4 +
      9 * edgeDegreeCount T 4 4 : ℝ) =
      (3 * Fintype.card V + 3 * edgeDegreeCount T 1 2 + edgeDegreeCount T 1 3 : ℝ) := by
    exact_mod_cast hT.six_mul_edgeDegreeCount_two_four_eq hn
  linarith

/-- Elimination formula for $n_1$ over `ℝ` on a molecular tree of order $n \ge 3$:
$n_1 = \frac{n + 3}{2} - \frac{m_{12}}{2} - \frac{m_{13}}{6} - \frac{m_{22}}{2} -
  \frac{m_{23}}{6} + \frac{m_{33}}{6} + \frac{m_{34}}{3} + \frac{m_{44}}{2}$. -/
theorem IsMolecularTree.degreeCount_one_cast_eq (hT : IsMolecularTree T) (hn : 3 ≤ Fintype.card V) :
    (degreeCount T 1 : ℝ) = ((Fintype.card V : ℝ) + 3) / 2 -
      (edgeDegreeCount T 1 2 : ℝ) / 2 - (edgeDegreeCount T 1 3 : ℝ) / 6 -
      (edgeDegreeCount T 2 2 : ℝ) / 2 - (edgeDegreeCount T 2 3 : ℝ) / 6 +
      (edgeDegreeCount T 3 3 : ℝ) / 6 + (edgeDegreeCount T 3 4 : ℝ) / 3 +
      (edgeDegreeCount T 4 4 : ℝ) / 2 := by
  have h1 : (edgeDegreeCount T 1 2 + edgeDegreeCount T 1 3 + edgeDegreeCount T 1 4 : ℝ) =
      degreeCount T 1 := by exact_mod_cast hT.edgeDegreeCount_sum_one hn
  linarith [hT.edgeDegreeCount_one_four_cast_eq hn]

/-- Elimination formula for $n_2$ over `ℝ` on a molecular tree of order $n \ge 3$:
$n_2 = \frac{n - 5}{4} + \frac{3 m_{12}}{4} + \frac{m_{13}}{12} + \frac{3 m_{22}}{4} +
  \frac{m_{23}}{12} - \frac{7 m_{33}}{12} - \frac{2 m_{34}}{3} - \frac{3 m_{44}}{4}$. -/
theorem IsMolecularTree.degreeCount_two_cast_eq (hT : IsMolecularTree T) (hn : 3 ≤ Fintype.card V) :
    (degreeCount T 2 : ℝ) = ((Fintype.card V : ℝ) - 5) / 4 +
      3 * (edgeDegreeCount T 1 2 : ℝ) / 4 + (edgeDegreeCount T 1 3 : ℝ) / 12 +
      3 * (edgeDegreeCount T 2 2 : ℝ) / 4 + (edgeDegreeCount T 2 3 : ℝ) / 12 -
      7 * (edgeDegreeCount T 3 3 : ℝ) / 12 - 2 * (edgeDegreeCount T 3 4 : ℝ) / 3 -
      3 * (edgeDegreeCount T 4 4 : ℝ) / 4 := by
  have h2 : (edgeDegreeCount T 1 2 + 2 * edgeDegreeCount T 2 2 + edgeDegreeCount T 2 3 +
      edgeDegreeCount T 2 4 : ℝ) = (2 * degreeCount T 2 : ℝ) := by
    exact_mod_cast hT.edgeDegreeCount_sum_two
  linarith [hT.edgeDegreeCount_two_four_cast_eq hn]

/-- Elimination formula for $n_3$ over `ℝ` on any molecular tree:
$n_3 = \frac{m_{13}}{3} + \frac{m_{23}}{3} + \frac{2 m_{33}}{3} + \frac{m_{34}}{3}$. -/
theorem IsMolecularTree.degreeCount_three_cast_eq (hT : IsMolecularTree T) :
    (degreeCount T 3 : ℝ) = (edgeDegreeCount T 1 3 : ℝ) / 3 + (edgeDegreeCount T 2 3 : ℝ) / 3 +
      2 * (edgeDegreeCount T 3 3 : ℝ) / 3 + (edgeDegreeCount T 3 4 : ℝ) / 3 := by
  have h3 : (edgeDegreeCount T 1 3 + edgeDegreeCount T 2 3 + 2 * edgeDegreeCount T 3 3 +
      edgeDegreeCount T 3 4 : ℝ) = (3 * degreeCount T 3 : ℝ) := by
    exact_mod_cast hT.edgeDegreeCount_sum_three
  linarith

/-- Elimination formula for $n_4$ over `ℝ` on a molecular tree of order $n \ge 3$:
$n_4 = \frac{n - 1}{4} - \frac{m_{12}}{4} - \frac{m_{13}}{4} - \frac{m_{22}}{4} -
  \frac{m_{23}}{4} - \frac{m_{33}}{4} + \frac{m_{44}}{4}$. -/
theorem IsMolecularTree.degreeCount_four_cast_eq (hT : IsMolecularTree T)
    (hn : 3 ≤ Fintype.card V) :
    (degreeCount T 4 : ℝ) = ((Fintype.card V : ℝ) - 1) / 4 -
      (edgeDegreeCount T 1 2 : ℝ) / 4 - (edgeDegreeCount T 1 3 : ℝ) / 4 -
      (edgeDegreeCount T 2 2 : ℝ) / 4 - (edgeDegreeCount T 2 3 : ℝ) / 4 -
      (edgeDegreeCount T 3 3 : ℝ) / 4 + (edgeDegreeCount T 4 4 : ℝ) / 4 := by
  have h4 : (4 * degreeCount T 4 + 1 + edgeDegreeCount T 1 2 + edgeDegreeCount T 1 3 +
      edgeDegreeCount T 2 2 + edgeDegreeCount T 2 3 + edgeDegreeCount T 3 3 : ℝ) =
      (Fintype.card V + edgeDegreeCount T 4 4 : ℝ) := by
    exact_mod_cast hT.four_mul_degreeCount_four_eq hn
  linarith

/-- Exact deficit identity for `secondSomborIndex` on any molecular tree of order $n \ge 3$:
$$SO_2(T) = \frac{126 n - 30}{170} - \frac{36 m_{12}}{85} - \frac{11 m_{13}}{85} -
  \frac{63 m_{22}}{85} - \frac{58 m_{23}}{221} - \frac{47 m_{33}}{85} - \frac{96 m_{34}}{425} -
  \frac{39 m_{44}}{85}.$$ -/
theorem IsMolecularTree.secondSomborIndex_eq_penalty_sub (hT : IsMolecularTree T)
    (hn : 3 ≤ Fintype.card V) :
    T.secondSomborIndex =
      (126 * (Fintype.card V : ℝ) - 30) / 170 - 36 * (edgeDegreeCount T 1 2 : ℝ) / 85 -
        11 * (edgeDegreeCount T 1 3 : ℝ) / 85 - 63 * (edgeDegreeCount T 2 2 : ℝ) / 85 -
        58 * (edgeDegreeCount T 2 3 : ℝ) / 221 - 47 * (edgeDegreeCount T 3 3 : ℝ) / 85 -
        96 * (edgeDegreeCount T 3 4 : ℝ) / 425 - 39 * (edgeDegreeCount T 4 4 : ℝ) / 85 := by
  rw [hT.secondSomborIndex_eq_edgeDegreeCount_linear,
    hT.edgeDegreeCount_one_four_cast_eq hn, hT.edgeDegreeCount_two_four_cast_eq hn]; ring

/-- Specialization of the deficit identity to molecular trees of order $n \ge 3$ with no vertices of
degree `3` ($n_3 = 0$):
$$SO_2(T) = \frac{126 n - 30}{170} - \frac{36 m_{12}}{85} - \frac{63 m_{22}}{85} -
  \frac{39 m_{44}}{85}.$$ -/
theorem IsMolecularTree.secondSomborIndex_eq_of_degreeCount_three_eq_zero (hT : IsMolecularTree T)
    (hn : 3 ≤ Fintype.card V) (hn3 : degreeCount T 3 = 0) :
    T.secondSomborIndex =
      (126 * (Fintype.card V : ℝ) - 30) / 170 - 36 * (edgeDegreeCount T 1 2 : ℝ) / 85 -
        63 * (edgeDegreeCount T 2 2 : ℝ) / 85 - 39 * (edgeDegreeCount T 4 4 : ℝ) / 85 := by
  have hsum3 := hT.edgeDegreeCount_sum_three
  obtain ⟨hm13, hm23, hm33, hm34⟩ : edgeDegreeCount T 1 3 = 0 ∧ edgeDegreeCount T 2 3 = 0 ∧
      edgeDegreeCount T 3 3 = 0 ∧ edgeDegreeCount T 3 4 = 0 :=
    ⟨by omega, by omega, by omega, by omega⟩
  rw [hT.secondSomborIndex_eq_penalty_sub hn, hm13, hm23, hm33, hm34]; ring

end MolecularTreeElimination

/-! ### 5. Degree-`3` Case Analysis and Sharp Molecular-Tree Bounds for $n \ge 5$ -/

section MolecularTreeBounds
variable {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]

/-- A molecular tree of order $n \ge 3$ belongs to $\mathcal{T}_1$ (hence satisfies
$n \equiv 1 \pmod 4$) if and only if all seven deficit edge-degree counts
$m_{12}, m_{13}, m_{22}, m_{23}, m_{33}, m_{34}, m_{44}$ vanish simultaneously. -/
theorem IsMolecularTree.isExtremalMolecularTree1_iff_penalty_edges_eq_zero (hT : IsMolecularTree T)
    (hn : 3 ≤ Fintype.card V) :
    IsExtremalMolecularTree1 T ↔
      edgeDegreeCount T 1 2 = 0 ∧ edgeDegreeCount T 1 3 = 0 ∧
        edgeDegreeCount T 2 2 = 0 ∧ edgeDegreeCount T 2 3 = 0 ∧
        edgeDegreeCount T 3 3 = 0 ∧ edgeDegreeCount T 3 4 = 0 ∧
        edgeDegreeCount T 4 4 = 0 := by
  rw [isExtremalMolecularTree1_def T]
  refine ⟨fun ⟨_, _, _, _, h⟩ ↦ h, fun ⟨hm12, hm13, hm22, hm23, hm33, hm34, hm44⟩ ↦ ?_⟩
  have h4 := hT.four_mul_degreeCount_four_eq hn
  have h14 := hT.six_mul_edgeDegreeCount_one_four_eq hn
  have h24 := hT.six_mul_edgeDegreeCount_two_four_eq hn
  exact ⟨hT, by omega, by omega, by omega, hm12, hm13, hm22, hm23, hm33, hm34, hm44⟩

/-- On a molecular tree of order $n \ge 5$, a unique vertex of degree `3` cannot have all three of
its incident edges end at leaves ($n_3 = 1$ and $m_{13} = 3$ would isolate a $4$-vertex star
component, contradicting connectivity for $n \ge 5$). -/
theorem IsMolecularTree.not_edgeDegreeCount_one_three_eq_three_of_degreeCount_three_eq_one
    (hT : IsMolecularTree T) (hn : 5 ≤ Fintype.card V) :
    ¬(degreeCount T 3 = 1 ∧ edgeDegreeCount T 1 3 = 3) := by
  classical
  rintro ⟨hn3, hm13⟩
  obtain ⟨v₀, hv₀_deg, hv₀_uniq⟩ := (degreeCount_eq_one_iff T 3).mp hn3
  have hsub : T.edgeFinset.filter (fun e ↦ Sym2.map (fun v ↦ T.degree v) e = s(1, 3)) ⊆
      ({u ∈ T.neighborFinset v₀ | T.degree u = 1}).image (fun u ↦ s(u, v₀)) := by
    intro e he
    obtain ⟨heE, hed⟩ := Finset.mem_filter.mp he
    induction e using Sym2.ind with | _ a b =>
    have hab := T.mem_edgeFinset.mp heE
    rcases Sym2.eq_iff.mp (Sym2.map_mk (fun w ↦ T.degree w) a b ▸ hed) with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · obtain rfl := hv₀_uniq b hb
      exact Finset.mem_image.mpr
        ⟨a, Finset.mem_filter.mpr ⟨(T.mem_neighborFinset b a).mpr hab.symm, ha⟩, rfl⟩
    · obtain rfl := hv₀_uniq a ha
      exact Finset.mem_image.mpr
        ⟨b, Finset.mem_filter.mpr ⟨(T.mem_neighborFinset a b).mpr hab, hb⟩, Sym2.eq_swap⟩
  have hcard_ge : 3 ≤ #{u ∈ T.neighborFinset v₀ | T.degree u = 1} :=
    hm13 ▸ (Finset.card_le_card hsub).trans Finset.card_image_le
  have hcard_nbr : #(T.neighborFinset v₀) = 3 :=
    (T.card_neighborFinset_eq_degree v₀).trans hv₀_deg
  have hfilter_eq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
    (hcard_nbr.trans_le hcard_ge)
  have hall_leaf : ∀ u ∈ T.neighborFinset v₀, T.degree u = 1 := fun u hu ↦ by
    rw [← hfilter_eq] at hu; exact (Finset.mem_filter.mp hu).2
  have hlt : (insert v₀ (T.neighborFinset v₀)).card < (Finset.univ : Finset V).card :=
    (Finset.card_insert_le v₀ _).trans_lt (by rw [hcard_nbr, Finset.card_univ]; omega)
  obtain ⟨w, -, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨hw₀, hwnbr⟩ := not_or.mp (Finset.mem_insert.not.mp hw)
  obtain ⟨p, hp⟩ := hT.isTree.connected.exists_isPath v₀ w
  have hpne : ¬p.Nil := Walk.not_nil_of_ne (Ne.symm hw₀)
  have hsnd : T.Adj v₀ p.snd := p.adj_snd hpne
  have hu1 : T.degree p.snd = 1 := hall_leaf p.snd ((T.mem_neighborFinset v₀ p.snd).mpr hsnd)
  have hsnd_ne_w : p.snd ≠ w :=
    fun h ↦ hwnbr ((T.mem_neighborFinset v₀ w).mpr (h ▸ hsnd))
  have htne : ¬p.tail.Nil := Walk.not_nil_of_ne hsnd_ne_w
  have htsnd : T.Adj p.snd p.tail.snd := p.tail.adj_snd htne
  obtain ⟨_, -, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hu1
  have heq_v₀ : p.tail.snd = v₀ := (huniq p.tail.snd htsnd).trans (huniq v₀ hsnd.symm).symm
  have hnodup := hp.support_nodup
  rw [← Walk.cons_tail_eq p hpne, Walk.support_cons, List.nodup_cons] at hnodup
  have hmem : p.tail.snd ∈ p.tail.support := p.tail.getVert_mem_support 1
  rw [heq_v₀] at hmem
  exact hnodup.1 hmem

private def penaltyInt (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  2340 * edgeDegreeCount G 1 2 + 715 * edgeDegreeCount G 1 3 + 4095 * edgeDegreeCount G 2 2 +
    1450 * edgeDegreeCount G 2 3 + 3055 * edgeDegreeCount G 3 3 + 1248 * edgeDegreeCount G 3 4 +
    2535 * edgeDegreeCount G 4 4

private lemma penaltyInt_cast_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    (penaltyInt G : ℝ) =
      2340 * (edgeDegreeCount G 1 2 : ℝ) + 715 * (edgeDegreeCount G 1 3 : ℝ) +
        4095 * (edgeDegreeCount G 2 2 : ℝ) + 1450 * (edgeDegreeCount G 2 3 : ℝ) +
        3055 * (edgeDegreeCount G 3 3 : ℝ) + 1248 * (edgeDegreeCount G 3 4 : ℝ) +
        2535 * (edgeDegreeCount G 4 4 : ℝ) := by
  dsimp [penaltyInt]; push_cast; ring

private lemma mul_secondSomborIndex_eq_sub_penaltyInt (hT : IsMolecularTree T)
    (hn : 3 ≤ Fintype.card V) :
    5525 * T.secondSomborIndex =
      (4095 * (Fintype.card V : ℝ) - 975) - (penaltyInt T : ℝ) := by
  rw [hT.secondSomborIndex_eq_penalty_sub hn, penaltyInt_cast_eq]; ring

private lemma secondSomborIndex_le_and_eq_iff_penaltyInt (hT : IsMolecularTree T)
    (hn : 3 ≤ Fintype.card V) {B : ℝ} {K : ℕ}
    (hBK : 5525 * B = (4095 * (Fintype.card V : ℝ) - 975) - (K : ℝ))
    (hle : K ≤ penaltyInt T) :
    T.secondSomborIndex ≤ B ∧ (T.secondSomborIndex = B ↔ penaltyInt T = K) := by
  have hmul := mul_secondSomborIndex_eq_sub_penaltyInt hT hn
  have hKle : (K : ℝ) ≤ penaltyInt T := Nat.cast_le.mpr hle
  refine ⟨by linarith, ⟨fun _ ↦ by exact_mod_cast (by linarith : (penaltyInt T : ℝ) = K),
    fun heq ↦ by linarith [show (penaltyInt T : ℝ) = K by exact_mod_cast heq]⟩⟩

/-- Minimum of the degree-`3` edge-deficit combination
$\frac{11}{85} m_{13} + \frac{58}{221} m_{23} + \frac{47}{85} m_{33} + \frac{96}{425} m_{34}$ on
any molecular tree of order $n \ge 5$ with $n_3 = 1$: the combination is at least $206 / 425$, with
equality iff $(m_{13}, m_{23}, m_{33}, m_{34}) = (2, 0, 0, 1)$. -/
theorem IsMolecularTree.penalty_three_ge_of_degreeCount_three_eq_one (hT : IsMolecularTree T)
    (hn : 5 ≤ Fintype.card V) (hn3 : degreeCount T 3 = 1) :
    ((206 / 425 : ℝ) ≤ (11 / 85 : ℝ) * edgeDegreeCount T 1 3 +
      (58 / 221 : ℝ) * edgeDegreeCount T 2 3 + (47 / 85 : ℝ) * edgeDegreeCount T 3 3 +
      (96 / 425 : ℝ) * edgeDegreeCount T 3 4) ∧
    ((11 / 85 : ℝ) * edgeDegreeCount T 1 3 + (58 / 221 : ℝ) * edgeDegreeCount T 2 3 +
      (47 / 85 : ℝ) * edgeDegreeCount T 3 3 + (96 / 425 : ℝ) * edgeDegreeCount T 3 4 =
      206 / 425 ↔ edgeDegreeCount T 1 3 = 2 ∧ edgeDegreeCount T 2 3 = 0 ∧
        edgeDegreeCount T 3 3 = 0 ∧ edgeDegreeCount T 3 4 = 1) := by
  have hsum3 : edgeDegreeCount T 1 3 + edgeDegreeCount T 2 3 + 2 * edgeDegreeCount T 3 3 +
      edgeDegreeCount T 3 4 = 3 := by have := hT.edgeDegreeCount_sum_three; omega
  have hne3 : edgeDegreeCount T 1 3 ≠ 3 :=
    fun h ↦ hT.not_edgeDegreeCount_one_three_eq_three_of_degreeCount_three_eq_one hn ⟨hn3, h⟩
  have hcases : ∀ {a b c d : ℕ}, a + b + 2 * c + d = 3 → a ≠ 3 →
      2678 ≤ 715 * a + 1450 * b + 3055 * c + 1248 * d ∧
        (715 * a + 1450 * b + 3055 * c + 1248 * d = 2678 ↔ a = 2 ∧ b = 0 ∧ c = 0 ∧ d = 1) :=
    fun _ _ ↦ ⟨by omega, by omega⟩
  obtain ⟨hle_nat, hiff_nat⟩ := hcases hsum3 hne3
  have hle_R : (2678 : ℝ) ≤ (715 * edgeDegreeCount T 1 3 + 1450 * edgeDegreeCount T 2 3 +
      3055 * edgeDegreeCount T 3 3 + 1248 * edgeDegreeCount T 3 4 : ℕ) := by exact_mod_cast hle_nat
  push_cast at hle_R
  refine ⟨by linarith, ⟨fun _ ↦ hiff_nat.mp ?_,
    fun ⟨h1, h2, h3, h4⟩ ↦ by rw [h1, h2, h3, h4]; norm_num⟩⟩
  exact_mod_cast (show ((715 * edgeDegreeCount T 1 3 + 1450 * edgeDegreeCount T 2 3 +
    3055 * edgeDegreeCount T 3 3 + 1248 * edgeDegreeCount T 3 4 : ℕ) : ℝ) = 2678 by
      push_cast; linarith)

/-- Whenever a molecular tree has at least two vertices of degree `3` ($n_3 \ge 2$), the total
edge-deficit penalty is at least $66 / 85 > 206 / 425$, strictly exceeding the deficit of every
extremal class $\mathcal{T}_0, \mathcal{T}_1, \mathcal{T}_2, \mathcal{T}_3$. -/
theorem IsMolecularTree.penalty_gt_of_two_le_degreeCount_three (hT : IsMolecularTree T)
    (hn3 : 2 ≤ degreeCount T 3) :
    (66 / 85 : ℝ) ≤ (36 / 85 : ℝ) * edgeDegreeCount T 1 2 +
      (11 / 85 : ℝ) * edgeDegreeCount T 1 3 + (63 / 85 : ℝ) * edgeDegreeCount T 2 2 +
      (58 / 221 : ℝ) * edgeDegreeCount T 2 3 + (47 / 85 : ℝ) * edgeDegreeCount T 3 3 +
      (96 / 425 : ℝ) * edgeDegreeCount T 3 4 + (39 / 85 : ℝ) * edgeDegreeCount T 4 4 ∧
      (206 / 425 : ℝ) < (66 / 85 : ℝ) := by
  have hge : ∀ {n3 a12 a13 a22 a23 a33 a34 a44 : ℕ}, 2 ≤ n3 →
      a13 + a23 + 2 * a33 + a34 = 3 * n3 →
      4290 ≤ 2340 * a12 + 715 * a13 + 4095 * a22 + 1450 * a23 + 3055 * a33 +
        1248 * a34 + 2535 * a44 := fun _ _ ↦ by omega
  have hle_R : (4290 : ℝ) ≤ penaltyInt T :=
    Nat.cast_le.mpr (hge hn3 hT.edgeDegreeCount_sum_three)
  rw [penaltyInt_cast_eq] at hle_R
  exact ⟨by linarith, by norm_num⟩

/-- Piecewise upper bound on the second Sombor index of a molecular tree on `n` vertices:
$(126 n - 108) / 170$ for $n \equiv 0 \pmod 4$, $(126 n - 30) / 170$ for $n \equiv 1 \pmod 4$,
$(126 n - 102) / 170$ for $n \equiv 2 \pmod 4$, and $(315 n - 281) / 425$ for
$n \equiv 3 \pmod 4$. -/
noncomputable def molecularTreeUpperBound (n : ℕ) : ℝ :=
  if n % 4 = 0 then (126 * (n : ℝ) - 108) / 170
  else if n % 4 = 1 then (126 * (n : ℝ) - 30) / 170
  else if n % 4 = 2 then (126 * (n : ℝ) - 102) / 170 else (315 * (n : ℝ) - 281) / 425

theorem molecularTreeUpperBound_def (n : ℕ) :
    molecularTreeUpperBound n = if n % 4 = 0 then (126 * (n : ℝ) - 108) / 170
      else if n % 4 = 1 then (126 * (n : ℝ) - 30) / 170
      else if n % 4 = 2 then (126 * (n : ℝ) - 102) / 170 else (315 * (n : ℝ) - 281) / 425 := rfl

@[simp] theorem molecularTreeUpperBound_of_mod_four_eq_zero {n : ℕ} (h : n % 4 = 0) :
    molecularTreeUpperBound n = (126 * (n : ℝ) - 108) / 170 := by
  simp [molecularTreeUpperBound_def, h]
@[simp] theorem molecularTreeUpperBound_of_mod_four_eq_one {n : ℕ} (h : n % 4 = 1) :
    molecularTreeUpperBound n = (126 * (n : ℝ) - 30) / 170 := by
  simp [molecularTreeUpperBound_def, h]
@[simp] theorem molecularTreeUpperBound_of_mod_four_eq_two {n : ℕ} (h : n % 4 = 2) :
    molecularTreeUpperBound n = (126 * (n : ℝ) - 102) / 170 := by
  simp [molecularTreeUpperBound_def, h]
@[simp] theorem molecularTreeUpperBound_of_mod_four_eq_three {n : ℕ} (h : n % 4 = 3) :
    molecularTreeUpperBound n = (315 * (n : ℝ) - 281) / 425 := by
  simp [molecularTreeUpperBound_def, h]

private lemma penalty_nat_cases {n n3 n4 m12 m13 m22 m23 m33 m34 m44 : ℕ}
    (h3 : m13 + m23 + 2 * m33 + m34 = 3 * n3)
    (h4 : 4 * n4 + 1 + m12 + m13 + m22 + m23 + m33 = n + m44) (hno : ¬(n3 = 1 ∧ m13 = 3)) :
    let P := 2340 * m12 + 715 * m13 + 4095 * m22 + 1450 * m23 +
      3055 * m33 + 1248 * m34 + 2535 * m44
    (P = 0 ∧ n % 4 = 1) ∨
      (P = 2340 ∧ n % 4 = 2 ∧ m12 = 1 ∧ m13 = 0 ∧ m22 = 0 ∧ m23 = 0 ∧
        m33 = 0 ∧ m34 = 0 ∧ m44 = 0) ∨
      (P = 2535 ∧ n % 4 = 0 ∧ m12 = 0 ∧ m13 = 0 ∧ m22 = 0 ∧ m23 = 0 ∧
        m33 = 0 ∧ m34 = 0 ∧ m44 = 1) ∨
      (P = 2678 ∧ n % 4 = 3 ∧ m12 = 0 ∧ m13 = 2 ∧ m22 = 0 ∧ m23 = 0 ∧
        m33 = 0 ∧ m34 = 1 ∧ m44 = 0) ∨ 2679 ≤ P := by
  dsimp only; by_cases hn30 : n3 = 0
  · obtain ⟨rfl, rfl, rfl, rfl⟩ : m13 = 0 ∧ m23 = 0 ∧ m33 = 0 ∧ m34 = 0 := by omega
    rcases (by omega : (m12 = 0 ∧ m22 = 0 ∧ m44 = 0) ∨ (m12 = 1 ∧ m22 = 0 ∧ m44 = 0) ∨
        (m12 = 0 ∧ m22 = 0 ∧ m44 = 1) ∨ 2679 ≤ 2340 * m12 + 4095 * m22 + 2535 * m44) with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | _
    · exact Or.inl ⟨rfl, by omega⟩
    · exact Or.inr (Or.inl ⟨rfl, by omega, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, by omega, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))
  · by_cases hn31 : n3 = 1
    · rcases (by omega : (m12 = 0 ∧ m13 = 2 ∧ m22 = 0 ∧ m23 = 0 ∧ m33 = 0 ∧ m34 = 1 ∧ m44 = 0) ∨
          2679 ≤ 2340 * m12 + 715 * m13 + 4095 * m22 + 1450 * m23 +
            3055 * m33 + 1248 * m34 + 2535 * m44) with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | hbig
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr hbig)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))

private lemma solve_one_four_two_four {n m14 m24 : ℕ} :
    (6 * m14 = 3 * n + 9 + 3 → 6 * m24 + 15 + 9 = 3 * n → n % 4 = 0 →
        m14 = (n + 4) / 2 ∧ m24 = (n - 8) / 2) ∧
      (6 * m14 + 9 = 3 * n + 9 → 6 * m24 + 15 = 3 * n + 3 → n % 4 = 2 →
        m14 = n / 2 ∧ m24 = (n - 4) / 2) ∧
      (6 * m14 + 14 = 3 * n + 9 + 2 → 6 * m24 + 15 + 8 = 3 * n + 2 → n % 4 = 3 →
        m14 = (n - 1) / 2 ∧ m24 = (n - 7) / 2) :=
  ⟨fun _ _ _ ↦ ⟨by omega, by omega⟩, fun _ _ _ ↦ ⟨by omega, by omega⟩,
   fun _ _ _ ↦ ⟨by omega, by omega⟩⟩

private lemma penaltyInt_eq_of_counts {a12 a13 a22 a23 a33 a34 a44 : ℕ}
    (h12 : edgeDegreeCount T 1 2 = a12) (h13 : edgeDegreeCount T 1 3 = a13)
    (h22 : edgeDegreeCount T 2 2 = a22) (h23 : edgeDegreeCount T 2 3 = a23)
    (h33 : edgeDegreeCount T 3 3 = a33) (h34 : edgeDegreeCount T 3 4 = a34)
    (h44 : edgeDegreeCount T 4 4 = a44) : penaltyInt T = 2340 * a12 + 715 * a13 +
      4095 * a22 + 1450 * a23 + 3055 * a33 + 1248 * a34 + 2535 * a44 := by
  dsimp [penaltyInt]; rw [h12, h13, h22, h23, h33, h34, h44]

private lemma penaltyInt_mod_zero (hT : IsMolecularTree T) (hn : 5 ≤ Fintype.card V)
    (hmod : Fintype.card V % 4 = 0) :
    2535 ≤ penaltyInt T ∧ (penaltyInt T = 2535 ↔ IsExtremalMolecularTree0 T) := by
  rw [isExtremalMolecularTree0_def T]
  rcases penalty_nat_cases hT.edgeDegreeCount_sum_three (hT.four_mul_degreeCount_four_eq (by omega))
      (hT.not_edgeDegreeCount_one_three_eq_three_of_degreeCount_three_eq_one hn) with
    ⟨_, hm⟩ | ⟨_, hm, _⟩ | ⟨hP, _, h12, h13, h22, h23, h33, h34, h44⟩ | ⟨_, hm, _⟩ | hbig <;>
    try omega
  · have hP' : penaltyInt T = 2535 := hP
    have h14 := hT.six_mul_edgeDegreeCount_one_four_eq (by omega)
    have h24 := hT.six_mul_edgeDegreeCount_two_four_eq (by omega)
    rw [h12, h13, h22, h23, h33, h34, h44] at h14 h24
    obtain ⟨hm14, hm24⟩ := solve_one_four_two_four.1 h14 h24 hmod
    exact ⟨le_of_eq hP'.symm, ⟨fun _ ↦ ⟨hT, hmod, hm14, hm24, h44, h12, h13, h22, h23, h33, h34⟩,
      fun _ ↦ hP'⟩⟩
  · have hbig' : 2679 ≤ penaltyInt T := hbig
    refine ⟨le_trans (by decide) hbig', ⟨fun hP ↦ by omega,
      fun ⟨_, _, _, _, h44, h12, h13, h22, h23, h33, h34⟩ ↦ ?_⟩⟩
    rw [penaltyInt_eq_of_counts h12 h13 h22 h23 h33 h34 h44] at hbig'; omega

private lemma penaltyInt_mod_one (hT : IsMolecularTree T) (hn : 3 ≤ Fintype.card V) :
    0 ≤ penaltyInt T ∧ (penaltyInt T = 0 ↔ IsExtremalMolecularTree1 T) := by
  rw [hT.isExtremalMolecularTree1_iff_penalty_edges_eq_zero hn]
  have hzero : ∀ {a b c d e f g : ℕ},
      2340 * a + 715 * b + 4095 * c + 1450 * d + 3055 * e + 1248 * f + 2535 * g = 0 ↔
        a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 ∧ g = 0 := by omega
  exact ⟨Nat.zero_le _, hzero⟩

private lemma penaltyInt_mod_two (hT : IsMolecularTree T) (hn : 5 ≤ Fintype.card V)
    (hmod : Fintype.card V % 4 = 2) :
    2340 ≤ penaltyInt T ∧ (penaltyInt T = 2340 ↔ IsExtremalMolecularTree2 T) := by
  rw [isExtremalMolecularTree2_def T]
  rcases penalty_nat_cases hT.edgeDegreeCount_sum_three (hT.four_mul_degreeCount_four_eq (by omega))
      (hT.not_edgeDegreeCount_one_three_eq_three_of_degreeCount_three_eq_one hn) with
    ⟨_, hm⟩ | ⟨hP, _, h12, h13, h22, h23, h33, h34, h44⟩ | ⟨_, hm, _⟩ | ⟨_, hm, _⟩ | hbig <;>
    try omega
  · have hP' : penaltyInt T = 2340 := hP
    have h14 := hT.six_mul_edgeDegreeCount_one_four_eq (by omega)
    have h24 := hT.six_mul_edgeDegreeCount_two_four_eq (by omega)
    rw [h12, h13, h22, h23, h33, h34, h44] at h14 h24
    obtain ⟨hm14, hm24⟩ := solve_one_four_two_four.2.1 h14 h24 hmod
    exact ⟨le_of_eq hP'.symm, ⟨fun _ ↦ ⟨hT, hmod, hm14, hm24, h12, h13, h22, h23, h33, h34, h44⟩,
      fun _ ↦ hP'⟩⟩
  · have hbig' : 2679 ≤ penaltyInt T := hbig
    refine ⟨le_trans (by decide) hbig', ⟨fun hP ↦ by omega,
      fun ⟨_, _, _, _, h12, h13, h22, h23, h33, h34, h44⟩ ↦ ?_⟩⟩
    rw [penaltyInt_eq_of_counts h12 h13 h22 h23 h33 h34 h44] at hbig'; omega

private lemma penaltyInt_mod_three (hT : IsMolecularTree T) (hn : 5 ≤ Fintype.card V)
    (hmod : Fintype.card V % 4 = 3) :
    2678 ≤ penaltyInt T ∧ (penaltyInt T = 2678 ↔ IsExtremalMolecularTree3 T) := by
  rw [isExtremalMolecularTree3_def T]
  rcases penalty_nat_cases hT.edgeDegreeCount_sum_three (hT.four_mul_degreeCount_four_eq (by omega))
      (hT.not_edgeDegreeCount_one_three_eq_three_of_degreeCount_three_eq_one hn) with
    ⟨_, hm⟩ | ⟨_, hm, _⟩ | ⟨_, hm, _⟩ | ⟨hP, _, h12, h13, h22, h23, h33, h34, h44⟩ | hbig <;>
    try omega
  · have hP' : penaltyInt T = 2678 := hP
    have h14 := hT.six_mul_edgeDegreeCount_one_four_eq (by omega)
    have h24 := hT.six_mul_edgeDegreeCount_two_four_eq (by omega)
    rw [h12, h13, h22, h23, h33, h34, h44] at h14 h24
    obtain ⟨hm14, hm24⟩ := solve_one_four_two_four.2.2 h14 h24 hmod
    exact ⟨le_of_eq hP'.symm, ⟨fun _ ↦ ⟨hT, hmod, hm14, hm24, h13, h34, h12, h22, h23, h33, h44⟩,
      fun _ ↦ hP'⟩⟩
  · have hbig' : 2679 ≤ penaltyInt T := hbig
    refine ⟨le_trans (by decide) hbig', ⟨fun hP ↦ by omega,
      fun ⟨_, _, _, _, h13, h34, h12, h22, h23, h33, h44⟩ ↦ ?_⟩⟩
    rw [penaltyInt_eq_of_counts h12 h13 h22 h23 h33 h34 h44] at hbig'; omega

/-- Upper bound on `secondSomborIndex` for molecular trees of order $n \ge 5$ with
$n \equiv 0 \pmod 4$: $SO_2(T) \le (126 n - 108) / 170$. -/
theorem IsMolecularTree.secondSomborIndex_le_of_mod_four_eq_zero (hT : IsMolecularTree T)
    (hn : 5 ≤ Fintype.card V) (hmod : Fintype.card V % 4 = 0) :
    T.secondSomborIndex ≤ (126 * (Fintype.card V : ℝ) - 108) / 170 :=
  (secondSomborIndex_le_and_eq_iff_penaltyInt hT (by omega) (by norm_num; ring)
    (penaltyInt_mod_zero hT hn hmod).1).1

/-- Equality characterization for molecular trees of order $n \ge 5$ with $n \equiv 0 \pmod 4$:
$SO_2(T) = (126 n - 108) / 170$ iff $T \in \mathcal{T}_0$. -/
theorem IsMolecularTree.secondSomborIndex_eq_of_mod_four_eq_zero_iff (hT : IsMolecularTree T)
    (hn : 5 ≤ Fintype.card V) (hmod : Fintype.card V % 4 = 0) :
    T.secondSomborIndex = (126 * (Fintype.card V : ℝ) - 108) / 170 ↔ IsExtremalMolecularTree0 T :=
  (secondSomborIndex_le_and_eq_iff_penaltyInt hT (by omega) (by norm_num; ring)
    (penaltyInt_mod_zero hT hn hmod).1).2.trans (penaltyInt_mod_zero hT hn hmod).2

/-- Global deficit upper bound $SO_2(T) \le (126 n - 30) / 170$ for any molecular tree of order
$n \ge 3$ (the sharp $n \equiv 1 \pmod 4$ branch). -/
theorem IsMolecularTree.secondSomborIndex_le_of_mod_four_eq_one (hT : IsMolecularTree T)
    (hn : 3 ≤ Fintype.card V) :
    T.secondSomborIndex ≤ (126 * (Fintype.card V : ℝ) - 30) / 170 :=
  (secondSomborIndex_le_and_eq_iff_penaltyInt hT hn (by norm_num; ring)
    (penaltyInt_mod_one hT hn).1).1

/-- Equality characterization for the $(126 n - 30) / 170$ upper bound on molecular trees of order
$n \ge 3$: $SO_2(T) = (126 n - 30) / 170$ iff $T \in \mathcal{T}_1$ (which entails
$n \equiv 1 \pmod 4$ and $n \ge 5$). -/
theorem IsMolecularTree.secondSomborIndex_eq_of_mod_four_eq_one_iff (hT : IsMolecularTree T)
    (hn : 3 ≤ Fintype.card V) :
    T.secondSomborIndex = (126 * (Fintype.card V : ℝ) - 30) / 170 ↔ IsExtremalMolecularTree1 T :=
  (secondSomborIndex_le_and_eq_iff_penaltyInt hT hn (by norm_num; ring)
    (penaltyInt_mod_one hT hn).1).2.trans (penaltyInt_mod_one hT hn).2

/-- Upper bound on `secondSomborIndex` for molecular trees of order $n \ge 5$ with
$n \equiv 2 \pmod 4$: $SO_2(T) \le (126 n - 102) / 170$. -/
theorem IsMolecularTree.secondSomborIndex_le_of_mod_four_eq_two (hT : IsMolecularTree T)
    (hn : 5 ≤ Fintype.card V) (hmod : Fintype.card V % 4 = 2) :
    T.secondSomborIndex ≤ (126 * (Fintype.card V : ℝ) - 102) / 170 :=
  (secondSomborIndex_le_and_eq_iff_penaltyInt hT (by omega) (by norm_num; ring)
    (penaltyInt_mod_two hT hn hmod).1).1

/-- Equality characterization for molecular trees of order $n \ge 5$ with $n \equiv 2 \pmod 4$:
$SO_2(T) = (126 n - 102) / 170$ iff $T \in \mathcal{T}_2$. -/
theorem IsMolecularTree.secondSomborIndex_eq_of_mod_four_eq_two_iff (hT : IsMolecularTree T)
    (hn : 5 ≤ Fintype.card V) (hmod : Fintype.card V % 4 = 2) :
    T.secondSomborIndex = (126 * (Fintype.card V : ℝ) - 102) / 170 ↔ IsExtremalMolecularTree2 T :=
  (secondSomborIndex_le_and_eq_iff_penaltyInt hT (by omega) (by norm_num; ring)
    (penaltyInt_mod_two hT hn hmod).1).2.trans (penaltyInt_mod_two hT hn hmod).2

/-- Upper bound on `secondSomborIndex` for molecular trees of order $n \ge 5$ with
$n \equiv 3 \pmod 4$: $SO_2(T) \le (315 n - 281) / 425$. -/
theorem IsMolecularTree.secondSomborIndex_le_of_mod_four_eq_three (hT : IsMolecularTree T)
    (hn : 5 ≤ Fintype.card V) (hmod : Fintype.card V % 4 = 3) :
    T.secondSomborIndex ≤ (315 * (Fintype.card V : ℝ) - 281) / 425 :=
  (secondSomborIndex_le_and_eq_iff_penaltyInt hT (by omega) (by norm_num; ring)
    (penaltyInt_mod_three hT hn hmod).1).1

/-- Equality characterization for molecular trees of order $n \ge 5$ with $n \equiv 3 \pmod 4$:
$SO_2(T) = (315 n - 281) / 425$ iff $T \in \mathcal{T}_3$. -/
theorem IsMolecularTree.secondSomborIndex_eq_of_mod_four_eq_three_iff (hT : IsMolecularTree T)
    (hn : 5 ≤ Fintype.card V) (hmod : Fintype.card V % 4 = 3) :
    T.secondSomborIndex = (315 * (Fintype.card V : ℝ) - 281) / 425 ↔ IsExtremalMolecularTree3 T :=
  (secondSomborIndex_le_and_eq_iff_penaltyInt hT (by omega) (by norm_num; ring)
    (penaltyInt_mod_three hT hn hmod).1).2.trans (penaltyInt_mod_three hT hn hmod).2

/-- Unified sharp upper bound $SO_2(T) \le \text{molecularTreeUpperBound}(n)$ for every molecular
tree `T` on $n \ge 5$ vertices. -/
theorem IsMolecularTree.secondSomborIndex_le_molecularTreeUpperBound (hT : IsMolecularTree T)
    (hn : 5 ≤ Fintype.card V) :
    T.secondSomborIndex ≤ molecularTreeUpperBound (Fintype.card V) := by
  rcases (by omega : Fintype.card V % 4 = 0 ∨ Fintype.card V % 4 = 1 ∨
      Fintype.card V % 4 = 2 ∨ Fintype.card V % 4 = 3) with h0 | h1 | h2 | h3
  · simpa [h0] using hT.secondSomborIndex_le_of_mod_four_eq_zero hn h0
  · simpa [h1] using hT.secondSomborIndex_le_of_mod_four_eq_one (by omega)
  · simpa [h2] using hT.secondSomborIndex_le_of_mod_four_eq_two hn h2
  · simpa [h3] using hT.secondSomborIndex_le_of_mod_four_eq_three hn h3

/-- Unified upper equality characterization for molecular trees of order $n \ge 5$:
$SO_2(T) = \text{molecularTreeUpperBound}(n)$ iff `IsExtremalMolecularTree T` (i.e.,
$T \in \mathcal{T}_i$ for $n \equiv i \pmod 4$). -/
theorem IsMolecularTree.secondSomborIndex_eq_molecularTreeUpperBound_iff (hT : IsMolecularTree T)
    (hn : 5 ≤ Fintype.card V) :
    T.secondSomborIndex = molecularTreeUpperBound (Fintype.card V) ↔ IsExtremalMolecularTree T := by
  rcases (by omega : Fintype.card V % 4 = 0 ∨ Fintype.card V % 4 = 1 ∨
      Fintype.card V % 4 = 2 ∨ Fintype.card V % 4 = 3) with h0 | h1 | h2 | h3
  · simpa [h0, isExtremalMolecularTree_iff_of_mod_eq_zero h0] using
      hT.secondSomborIndex_eq_of_mod_four_eq_zero_iff hn h0
  · simpa [h1, isExtremalMolecularTree_iff_of_mod_eq_one h1] using
      hT.secondSomborIndex_eq_of_mod_four_eq_one_iff (by omega)
  · simpa [h2, isExtremalMolecularTree_iff_of_mod_eq_two h2] using
      hT.secondSomborIndex_eq_of_mod_four_eq_two_iff hn h2
  · simpa [h3, isExtremalMolecularTree_iff_of_mod_eq_three h3] using
      hT.secondSomborIndex_eq_of_mod_four_eq_three_iff hn h3

/-- Complete sharp lower and upper bounds on the second Sombor index of any molecular tree `T` on
$n \ge 5$ vertices, together with full equality characterizations:
$6 / 5 \le SO_2(T) \le \text{molecularTreeUpperBound}(n)$, with left equality iff
$T \simeqg P_n$ and right equality iff `IsExtremalMolecularTree T`. -/
theorem IsMolecularTree.secondSomborIndex_bounds (hT : IsMolecularTree T)
    (hn : 5 ≤ Fintype.card V) :
    (6 / 5 : ℝ) ≤ T.secondSomborIndex ∧
      T.secondSomborIndex ≤ molecularTreeUpperBound (Fintype.card V) ∧
      (T.secondSomborIndex = 6 / 5 ↔ Nonempty (T ≃g pathGraph (Fintype.card V))) ∧
      (T.secondSomborIndex = molecularTreeUpperBound (Fintype.card V) ↔
        IsExtremalMolecularTree T) :=
  ⟨six_fifths_le_secondSomborIndex_of_isTree hT.isTree (by omega),
    hT.secondSomborIndex_le_molecularTreeUpperBound hn,
    secondSomborIndex_eq_six_fifths_iff_iso_pathGraph hT.isTree (by omega),
    hT.secondSomborIndex_eq_molecularTreeUpperBound_iff hn⟩

/-- Attainability of both bounds for every order $n \ge 5$: `pathGraph n` is a molecular tree on
`Fin n` attaining $6 / 5$, and there exists a molecular tree `T` on `Fin n` belonging to
`IsExtremalMolecularTree` that attains `molecularTreeUpperBound n`. -/
theorem exists_molecularTree_attaining_bounds {n : ℕ} (hn : 5 ≤ n) :
    (IsMolecularTree (pathGraph n) ∧ (pathGraph n).secondSomborIndex = 6 / 5) ∧
      ∃ (T : SimpleGraph (Fin n)) (_ : DecidableRel T.Adj),
        IsMolecularTree T ∧ IsExtremalMolecularTree T ∧
          T.secondSomborIndex = molecularTreeUpperBound n := by
  refine ⟨⟨isMolecularTree_pathGraph (by omega), secondSomborIndex_pathGraph (by omega)⟩, ?_⟩
  obtain ⟨T, inst, hextr⟩ := exists_isExtremalMolecularTree hn
  have hn' : 5 ≤ Fintype.card (Fin n) := by rwa [Fintype.card_fin]
  have heq := (hextr.isMolecularTree.secondSomborIndex_eq_molecularTreeUpperBound_iff hn').mpr hextr
  rw [Fintype.card_fin] at heq
  exact ⟨T, inst, hextr.isMolecularTree, hextr, heq⟩

/-- Sharpness of the order hypothesis $n \ge 5$: at $n = 4$, `starGraph (0 : Fin 4)` is a molecular
tree with $SO_2 = 12 / 5 > 198 / 85 = \text{molecularTreeUpperBound}(4)$. -/
theorem not_secondSomborIndex_le_molecularTreeUpperBound_starGraph_four :
    IsMolecularTree (starGraph (0 : Fin 4)) ∧
      ¬((starGraph (0 : Fin 4)).secondSomborIndex ≤ molecularTreeUpperBound 4) := by
  refine ⟨isMolecularTree_starGraph_of_card_le_five (0 : Fin 4) (by simp), ?_⟩
  rw [secondSomborIndex_starGraph_four, molecularTreeUpperBound_of_mod_four_eq_zero (by decide)]
  norm_num

end MolecularTreeBounds

/-! ### 6. Concrete Witnesses for Printed Arithmetic and Prose Discrepancies -/

section ErrataWitnesses

/-- Concrete 8-vertex molecular-tree witness (`twoMethylHeptaneGraph`) showing that the printed
coefficient $+ 7 m_{13} / 12$ in the $n_2$ formula evaluates to $5 \ne 4 = n_2$ (whereas the true
coefficient $+ m_{13} / 12$ evaluates to $4$). -/
theorem degreeCount_two_ne_printed_eqt5_twoMethylHeptaneGraph :
    IsMolecularTree twoMethylHeptaneGraph ∧ 5 ≤ Fintype.card (Fin 8) ∧
      degreeCount twoMethylHeptaneGraph 2 = 4 ∧
      (degreeCount twoMethylHeptaneGraph 2 : ℝ) ≠ ((Fintype.card (Fin 8) : ℝ) - 5) / 4 +
        3 * (edgeDegreeCount twoMethylHeptaneGraph 1 2 : ℝ) / 4 +
        7 * (edgeDegreeCount twoMethylHeptaneGraph 1 3 : ℝ) / 12 +
        3 * (edgeDegreeCount twoMethylHeptaneGraph 2 2 : ℝ) / 4 +
        (edgeDegreeCount twoMethylHeptaneGraph 2 3 : ℝ) / 12 -
        7 * (edgeDegreeCount twoMethylHeptaneGraph 3 3 : ℝ) / 12 -
        2 * (edgeDegreeCount twoMethylHeptaneGraph 3 4 : ℝ) / 3 -
        3 * (edgeDegreeCount twoMethylHeptaneGraph 4 4 : ℝ) / 4 := by
  let G := twoMethylHeptaneGraph
  have hd2 : degreeCount G 2 = 4 := by decide
  obtain ⟨h12, h13, h22, h23, h33, h34, h44⟩ : edgeDegreeCount G 1 2 = 1 ∧
      edgeDegreeCount G 1 3 = 2 ∧ edgeDegreeCount G 2 2 = 3 ∧ edgeDegreeCount G 2 3 = 1 ∧
      edgeDegreeCount G 3 3 = 0 ∧ edgeDegreeCount G 3 4 = 0 ∧ edgeDegreeCount G 4 4 = 0 := by
    decide
  refine ⟨(isMolecularTree_def G).mpr ⟨isTree_twoMethylHeptaneGraph,
    degree_twoMethylHeptaneGraph_le_four⟩, by simp, hd2, ?_⟩
  rw [hd2, Fintype.card_fin, h12, h13, h22, h23, h33, h34, h44]; norm_num

/-- Concrete 5-vertex molecular-tree witness (`pathGraph 5`, with $n_3 = 0$ and $m_{22} = 2$)
showing that the printed coefficient $- 64 m_{22} / 85$ yields $20 / 17 \ne 6 / 5 = SO_2(P_5)$. -/
theorem secondSomborIndex_ne_printed_eqt3_pathGraph_five :
    IsMolecularTree (pathGraph 5) ∧ 5 ≤ Fintype.card (Fin 5) ∧
      degreeCount (pathGraph 5) 3 = 0 ∧ (pathGraph 5).secondSomborIndex = 6 / 5 ∧
      (pathGraph 5).secondSomborIndex ≠ (126 * (Fintype.card (Fin 5) : ℝ) - 30) / 170 -
        36 * (edgeDegreeCount (pathGraph 5) 1 2 : ℝ) / 85 -
        11 * (edgeDegreeCount (pathGraph 5) 1 3 : ℝ) / 85 -
        64 * (edgeDegreeCount (pathGraph 5) 2 2 : ℝ) / 85 -
        58 * (edgeDegreeCount (pathGraph 5) 2 3 : ℝ) / 221 -
        47 * (edgeDegreeCount (pathGraph 5) 3 3 : ℝ) / 85 -
        96 * (edgeDegreeCount (pathGraph 5) 3 4 : ℝ) / 425 -
        39 * (edgeDegreeCount (pathGraph 5) 4 4 : ℝ) / 85 ∧
      (pathGraph 5).secondSomborIndex ≠ (126 * (Fintype.card (Fin 5) : ℝ) - 30) / 170 -
        36 * (edgeDegreeCount (pathGraph 5) 1 2 : ℝ) / 85 -
        64 * (edgeDegreeCount (pathGraph 5) 2 2 : ℝ) / 85 -
        39 * (edgeDegreeCount (pathGraph 5) 4 4 : ℝ) / 85 := by
  have hso : (pathGraph 5).secondSomborIndex = 6 / 5 := secondSomborIndex_pathGraph (by omega)
  obtain ⟨h12, h13, h22, h23, h33, h34, h44⟩ :
      edgeDegreeCount (pathGraph 5) 1 2 = 2 ∧ edgeDegreeCount (pathGraph 5) 1 3 = 0 ∧
        edgeDegreeCount (pathGraph 5) 2 2 = 2 ∧ edgeDegreeCount (pathGraph 5) 2 3 = 0 ∧
        edgeDegreeCount (pathGraph 5) 3 3 = 0 ∧ edgeDegreeCount (pathGraph 5) 3 4 = 0 ∧
        edgeDegreeCount (pathGraph 5) 4 4 = 0 := by decide
  refine ⟨isMolecularTree_pathGraph (by omega), by simp, by decide, hso, ?_, ?_⟩ <;>
  · rw [hso, Fintype.card_fin, h12, h22, h44]; try rw [h13, h23, h33, h34]
    norm_num

/-- Concrete 5-vertex molecular-tree witness (`starGraph (0 : Fin 5)` in $\mathcal{T}_1$, $n = 5$)
attaining $SO_2(S_5) = 60 / 17 = (126 \cdot 5 - 30) / 170$, strictly exceeding both
$(126 \cdot 5 - 35) / 170$ and $(126 \cdot 5 - 102) / 170$. -/
theorem not_secondSomborIndex_starGraph_five_le_printed_bound :
    IsMolecularTree (starGraph (0 : Fin 5)) ∧ Fintype.card (Fin 5) % 4 = 1 ∧
      (starGraph (0 : Fin 5)).secondSomborIndex = 60 / 17 ∧
      ¬((starGraph (0 : Fin 5)).secondSomborIndex ≤
        (126 * (Fintype.card (Fin 5) : ℝ) - 35) / 170) ∧
      ¬((starGraph (0 : Fin 5)).secondSomborIndex ≤
        (126 * (Fintype.card (Fin 5) : ℝ) - 102) / 170) := by
  have hso : (starGraph (0 : Fin 5)).secondSomborIndex = 60 / 17 := by
    rw [secondSomborIndex_starGraph (0 : Fin 5) (by simp), Fintype.card_fin]; norm_num
  refine ⟨isMolecularTree_starGraph_of_card_le_five (0 : Fin 5) (by simp), by decide, hso,
    ?_, ?_⟩ <;> (rw [hso, Fintype.card_fin]; norm_num)

private def witnessTree18 : SimpleGraph (Fin 18) :=
  finParentTree ![0, 0, 1, 2, 3, 0, 5, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 4] (by decide)
private instance : DecidableRel witnessTree18.Adj := instDecidableRelFinParentTreeAdj _ _
private lemma degree_witnessTree18 (v : Fin 18) :
    witnessTree18.degree v =
      ![4, 4, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] v := by revert v; decide

/-- Concrete 18-vertex molecular tree ($18 \equiv 2 \pmod 4$) with no degree-`3` vertices and a
unique degree-`2` vertex (adjacent to a vertex of degree `4` and a leaf), yet having four $(4, 4)$
edges ($m_{44} = 4 > 0$) and $SO_2 = 927 / 85 < 1083 / 85 = \text{molecularTreeUpperBound}(18)$,
showing that $m_{44} = 0$ cannot be omitted from the structural description of $\mathcal{T}_2$. -/
theorem exists_molecularTree_mod_two_adj_four_four_not_extremal :
    ∃ (T : SimpleGraph (Fin 18)) (_ : DecidableRel T.Adj),
      IsMolecularTree T ∧ Fintype.card (Fin 18) % 4 = 2 ∧ (∀ v, T.degree v ≠ 3) ∧
      (∃! v, T.degree v = 2 ∧ (∃ u, T.Adj v u ∧ T.degree u = 4) ∧
        (∃ w, T.Adj v w ∧ T.degree w = 1)) ∧
      (∀ v, T.degree v = 2 → (∀ u, T.Adj v u → T.degree u = 4) ∨
        ((∃ u, T.Adj v u ∧ T.degree u = 4) ∧ (∃ w, T.Adj v w ∧ T.degree w = 1))) ∧
      edgeDegreeCount T 4 4 = 4 ∧ ¬IsExtremalMolecularTree2 T ∧
      T.secondSomborIndex < molecularTreeUpperBound 18 := by
  let G := witnessTree18
  have hmol : IsMolecularTree G := (isMolecularTree_def G).mpr
    ⟨isTree_finParentTree _ _, fun v ↦ by rw [degree_witnessTree18]; revert v; decide⟩
  have hdeg2_eq : ∀ v : Fin 18, G.degree v = 2 ↔ v = 5 := fun v ↦ by
    rw [degree_witnessTree18]; revert v; decide
  have h5_14 : (∃ u, G.Adj 5 u ∧ G.degree u = 4) ∧ (∃ w, G.Adj 5 w ∧ G.degree w = 1) :=
    ⟨⟨0, by decide, by rw [degree_witnessTree18]; rfl⟩,
     ⟨6, by decide, by rw [degree_witnessTree18]; rfl⟩⟩
  obtain ⟨h12, h13, h14, h23, h24, h34, h44⟩ :
      edgeDegreeCount G 1 2 = 1 ∧ edgeDegreeCount G 1 3 = 0 ∧ edgeDegreeCount G 1 4 = 11 ∧
        edgeDegreeCount G 2 3 = 0 ∧ edgeDegreeCount G 2 4 = 1 ∧ edgeDegreeCount G 3 4 = 0 ∧
        edgeDegreeCount G 4 4 = 4 := by decide
  refine ⟨G, inferInstance, hmol, by decide,
    fun v ↦ by rw [degree_witnessTree18]; revert v; decide,
    ⟨5, ⟨(hdeg2_eq 5).mpr rfl, h5_14⟩, fun v hv ↦ (hdeg2_eq v).mp hv.1⟩,
    fun v hv ↦ by obtain rfl := (hdeg2_eq v).mp hv; exact Or.inr h5_14, h44, fun hextr ↦ ?_, ?_⟩
  · have := ((isExtremalMolecularTree2_def G).mp hextr).2.2.2.2.2.2.2.2.2.2; omega
  · rw [hmol.secondSomborIndex_eq_edgeDegreeCount_linear, h12, h13, h14, h23, h24, h34,
      molecularTreeUpperBound_of_mod_four_eq_two (by decide)]; norm_num

private def witnessTree19 : SimpleGraph (Fin 19) :=
  finParentTree ![0, 0, 1, 2, 3, 0, 5, 5, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 4] (by decide)
private instance : DecidableRel witnessTree19.Adj := instDecidableRelFinParentTreeAdj _ _
private lemma degree_witnessTree19 (v : Fin 19) :
    witnessTree19.degree v =
      ![4, 4, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] v := by revert v; decide

/-- Concrete 19-vertex molecular tree ($19 \equiv 3 \pmod 4$) with a unique degree-`3` vertex
(adjacent to two leaves and one vertex of degree `4`) and no degree-`2` vertices, yet having four
$(4, 4)$ edges ($m_{44} = 4 > 0$) and
$SO_2 = 4924 / 425 < 5704 / 425 = \text{molecularTreeUpperBound}(19)$, showing that $m_{44} = 0$
cannot be omitted from the structural description of $\mathcal{T}_3$. -/
theorem exists_molecularTree_mod_three_adj_four_four_not_extremal :
    ∃ (T : SimpleGraph (Fin 19)) (_ : DecidableRel T.Adj),
      IsMolecularTree T ∧ Fintype.card (Fin 19) % 4 = 3 ∧ (∃! v, T.degree v = 3) ∧
      (∀ v, T.degree v = 3 → #{u ∈ T.neighborFinset v | T.degree u = 1} = 2 ∧
        #{u ∈ T.neighborFinset v | T.degree u = 4} = 1) ∧
      (∀ v, T.degree v = 2 → ∀ u, T.Adj v u → T.degree u = 4) ∧
      edgeDegreeCount T 4 4 = 4 ∧ ¬IsExtremalMolecularTree3 T ∧
      T.secondSomborIndex < molecularTreeUpperBound 19 := by
  let G := witnessTree19
  have hmol : IsMolecularTree G := (isMolecularTree_def G).mpr
    ⟨isTree_finParentTree _ _, fun v ↦ by rw [degree_witnessTree19]; revert v; decide⟩
  have hdeg3_eq : ∀ v : Fin 19, G.degree v = 3 ↔ v = 5 := fun v ↦ by
    rw [degree_witnessTree19]; revert v; decide
  have hno2 : ∀ v : Fin 19, G.degree v ≠ 2 := fun v ↦ by rw [degree_witnessTree19]; revert v; decide
  obtain ⟨h12, h13, h14, h23, h24, h34, h44⟩ :
      edgeDegreeCount G 1 2 = 0 ∧ edgeDegreeCount G 1 3 = 2 ∧ edgeDegreeCount G 1 4 = 11 ∧
        edgeDegreeCount G 2 3 = 0 ∧ edgeDegreeCount G 2 4 = 0 ∧ edgeDegreeCount G 3 4 = 1 ∧
        edgeDegreeCount G 4 4 = 4 := by decide
  refine ⟨G, inferInstance, hmol, by decide,
    ⟨5, (hdeg3_eq 5).mpr rfl, fun v hv ↦ (hdeg3_eq v).mp hv⟩,
    fun v hv ↦ by obtain rfl := (hdeg3_eq v).mp hv; decide,
    fun v hv ↦ (hno2 v hv).elim, h44, fun hextr ↦ ?_, ?_⟩
  · have := ((isExtremalMolecularTree3_def G).mp hextr).2.2.2.2.2.2.2.2.2.2; omega
  · rw [hmol.secondSomborIndex_eq_edgeDegreeCount_linear, h12, h13, h14, h23, h24, h34,
      molecularTreeUpperBound_of_mod_four_eq_three (by decide)]; norm_num

private def witnessTree13 : SimpleGraph (Fin 13) :=
  finParentTree ![0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3] (by decide)
private instance : DecidableRel witnessTree13.Adj := instDecidableRelFinParentTreeAdj _ _

/-- Concrete 13-vertex molecular tree with $n_3 = 1$ realizing the solution
$(m_{13}, m_{23}, m_{33}, m_{34}) = (0, 0, 0, 3)$ of $m_{13} + m_{23} + 2 m_{33} + m_{34} = 3$. -/
theorem exists_molecularTree_table_four_omitted :
    ∃ (T : SimpleGraph (Fin 13)) (_ : DecidableRel T.Adj),
      IsMolecularTree T ∧ degreeCount T 3 = 1 ∧ edgeDegreeCount T 1 3 = 0 ∧
      edgeDegreeCount T 2 3 = 0 ∧ edgeDegreeCount T 3 3 = 0 ∧ edgeDegreeCount T 3 4 = 3 ∧
      edgeDegreeCount T 1 3 + edgeDegreeCount T 2 3 + 2 * edgeDegreeCount T 3 3 +
        edgeDegreeCount T 3 4 = 3 :=
  ⟨witnessTree13, inferInstance,
    (isMolecularTree_def witnessTree13).mpr ⟨isTree_finParentTree _ _, by decide⟩, by decide⟩

private def witnessTree7 : SimpleGraph (Fin 7) :=
  finParentTree ![0, 0, 0, 0, 1, 2, 3] (by decide)
private instance : DecidableRel witnessTree7.Adj := instDecidableRelFinParentTreeAdj _ _

/-- Concrete 7-vertex molecular tree with $n_3 = 1$ realizing the solution
$(m_{13}, m_{23}, m_{33}, m_{34}) = (0, 3, 0, 0)$ of $m_{13} + m_{23} + 2 m_{33} + m_{34} = 3$. -/
theorem exists_molecularTree_table_four_omitted_m23 :
    ∃ (T : SimpleGraph (Fin 7)) (_ : DecidableRel T.Adj),
      IsMolecularTree T ∧ degreeCount T 3 = 1 ∧ edgeDegreeCount T 1 3 = 0 ∧
      edgeDegreeCount T 2 3 = 3 ∧ edgeDegreeCount T 3 3 = 0 ∧ edgeDegreeCount T 3 4 = 0 ∧
      edgeDegreeCount T 1 3 + edgeDegreeCount T 2 3 + 2 * edgeDegreeCount T 3 3 +
        edgeDegreeCount T 3 4 = 3 :=
  ⟨witnessTree7, inferInstance,
    (isMolecularTree_def witnessTree7).mpr ⟨isTree_finParentTree _ _, by decide⟩, by decide⟩

end ErrataWitnesses

end Papers.arxiv_2208_09154
