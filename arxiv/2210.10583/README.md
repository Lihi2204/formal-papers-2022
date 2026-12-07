# Dense subgraphs induced by edge labels (`arXiv:2210.10583`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Iiro Kumpulainen and Nikolaj Tatti, *"Dense subgraphs induced by edge labels"* (`arXiv:2210.10583`, 2022). Every definition, theorem, lemma, proposition, corollary, algorithm complexity bound, and counterexample figure in `main.tex` is formalized and proved with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero megatheorem axioms.

## Source & Attribution

- **Title**: *Dense subgraphs induced by edge labels*
- **Author(s)**: Iiro Kumpulainen, Nikolaj Tatti
- **Copyright**: Copyright © 2022 Iiro Kumpulainen, Nikolaj Tatti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.10583 (`arXiv:2210.10583v2`); arXiv:2210.10583
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Reuse

This formalization builds directly on `Mathlib`, `Cslib`, and `CslibFrontier`:

- **`Mathlib.Combinatorics.SimpleGraph.Basic` / `Finite`**: `SimpleGraph`, `Sym2`, `edgeFinset`, `Finset`.
- **`Cslib.Logic.Propositional.Basic`**: `Cslib.Logic.PL.Proposition` for general Boolean formula induction (Section 5, Proposition 1).
- **`CslibFrontier.DataStructure.AVLTree.Basic` & `Erase`**: `Cslib.DataStructure.AVLTree` (`insert`, `erase`, `minimum`, `Valid`, `cachedHeight_le_two_mul_log`) as the balanced search tree backing Algorithms 1 and 3 (`GreedyAnd`, `GreedyAnd-α`, `GreedyOr-α`).
- **`CslibFrontier.Computability.Complexity.*`**: `NPHard`, `ComputableInPolyTime`, `PolyTimeReducible`, and `Clique` NP-hardness for the polynomial-time reductions establishing Theorems 1 and 3 and Corollary 1.

## Module Structure

All declarations live under `namespace Papers.arxiv_2210_10583` and are exported by `Papers/arxiv_2210_10583.lean`:

- `Papers/arxiv_2210_10583/Defs.lean`: `EdgeLabeledGraph`, `incidentVertices`, `edgeDensity`, `edgeAlphaDensity`, `InducingFn`, `indAnd`, `indOr`, `inducedEdges`, `inducedVertices`, `inducedSubgraph`, `inducedDensity`, `inducedAlphaDensity`, `IsOptimalLD`, `IsOptimalLDAlpha`, and Boolean-formula induction over `Cslib.Logic.PL.Proposition`.
- `Papers/arxiv_2210_10583/AlphaDensity.lean`: Theorem 6 (`thr:alphamax`, with counterexample and exact feasibility repair), Proposition 1 (nestedness under arbitrary Boolean formulas), Figure 1 (`fig:example`), and Figure 2 (`fig:counter`).
- `Papers/arxiv_2210_10583/HardnessCommon.lean`: Shared decision-problem encodings (`LDandDecision`, `LDorDecision`, `LDAlphaAndDecision`, `LDAlphaOrDecision`, `LDAlphaAndPos`, `LDAlphaOrPos`) and polynomial-time Exact Cover by 3-Sets (`X3C`) hardness reduction from `Clique`.
- `Papers/arxiv_2210_10583/HardnessAnd.lean`: Theorem 1 (`thr:npand`) and conjunctive Corollary 1 (`cor:npalpha`: NP-hardness and inapproximability).
- `Papers/arxiv_2210_10583/HardnessOr.lean`: Theorem 3 (`thr:npor`) and disjunctive Corollary 1 (`cor:npalpha`: NP-hardness and inapproximability).
- `Papers/arxiv_2210_10583/ConvexHull.lean`: Definition 1 (`IsLowerRightConvexHull`), canonical construction `lowerRightHull`, Theorem 4 (`thr:optimal_on_convex_hull`), Definition 2 (`invSlope`, `hullBias`), Lemma 1 (`bound_decreasing`), and Lemma 2 (`optimal_hull_point_bounds`, `isOptimal_of_hull_bounds`).
- `Papers/arxiv_2210_10583/HullBST.lean`: Threaded AVL tree `HullBST` storing lower-right convex hull chains with `O(log n)` split/join and `O(log n)` fractional-objective binary search (`binarySearchHull`).
- `Papers/arxiv_2210_10583/HullGeometry.lean`, `HullBridge.lean`, `HullMerge.lean`: Overmars–van Leeuwen lower-right hull bridge finding, merging, and undoable unmerging in `O(log n)` node visits.
- `Papers/arxiv_2210_10583/DynamicHull.lean`: Complete Overmars–van Leeuwen dynamic lower-right convex hull (`DynamicHull`) with `O(log² n)` `insert`/`erase`/`update` and `O(log n)` `queryBest`.
- `Papers/arxiv_2210_10583/GreedyAnd.lean`: Algorithm 1 (`greedyAnd`, Theorem 2 `thr:contime`) and conjunctive Algorithm 3 (`greedyAndAlpha`, Theorem 7 `thr:alphatime`).
- `Papers/arxiv_2210_10583/GreedyOrAlpha.lean`: Disjunctive Algorithm 3 (`greedyOrAlpha`, Theorem 7 `thr:alphatime`).
- `Papers/arxiv_2210_10583/GreedyOr.lean`: Algorithm 2 (`greedyOr`, Theorem 5) wired end-to-end on `DynamicHull`.

## 1:1 Correspondence with Source Paper (`main.tex`)

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2210_10583.*`) | Summary |
| :--- | :--- | :--- |
| Figure 1 (`fig:example`, `main.tex:141-254`) | `fig1_left_optimal_conjunctive` | Optimal conjunctive subgraph on the left example graph |
| Section 2 (`sec:prel`, `main.tex:277-314`) | `EdgeLabeledGraph`, `edgeDensity`, `edgeAlphaDensity`, `indAnd`, `indOr`, `EdgeLabeledGraph.inducedEdges`, `EdgeLabeledGraph.inducedDensity`, `EdgeLabeledGraph.inducedAlphaDensity`, `EdgeLabeledGraph.IsOptimalLD`, `EdgeLabeledGraph.IsOptimalLDAlpha` | Edge-labeled graphs, density, `α`-density, `LD`, and `LD-α` |
| Theorem 1 (`thr:npand`, `main.tex:320-324`) | `LDand_npHard` | `LD-and` is NP-hard (reduction from `X3C`) |
| Algorithm 1 (`alg:greedy_conjunctive`, `main.tex:341-366`) & Theorem 2 (`thr:contime`, `main.tex:370-393`) | `greedyAnd`, `greedyAnd_spec`, `greedyAnd_time_of_activeLabels` | `GreedyAnd` runs in `O(p log \|L\| + \|V\| + \|E\|)` time (see Formalization Notes) |
| Theorem 3 (`thr:npor`, `main.tex:399-403`) | `LDor_npHard` | `LD-or` is NP-hard (reduction from `X3C`) |
| Algorithm 2 (`alg:greedy_disjunctive`, `main.tex:415-452`) | `DynamicHull`, `greedyOr` | Dynamic convex-hull greedy algorithm for `LD-or` |
| Definition 1 (`main.tex:458-462`) | `IsLowerRightConvexHull`, `lowerRightHull`, `isLowerRightConvexHull_lowerRightHull` | Lower-right convex hull of a finite 2D point set |
| Theorem 4 (`thr:optimal_on_convex_hull`, `main.tex:475-479`) | `optimal_on_convex_hull`, `optimal_on_convex_hull_general` | Fractional objective `(m + m_i)/(n + n_i)` attains its maximum on the lower-right convex hull |
| Definition 2 (`main.tex:518-522`) | `invSlope`, `hullBias` | Inverse slope `s(p, q)` and bias term `b(p, q)` |
| Lemma 1 (`bound_decreasing`, `main.tex:524-527`) | `bound_decreasing`, `bound_decreasing_of_consecutive` | Monotonicity of `s(p, q) * n + b(p, q)` along the lower-right convex hull |
| Lemma 2 (`main.tex:548-555`) | `optimal_hull_point_bounds`, `isOptimal_of_hull_bounds` | Local characterization of the optimal hull vertex enabling `O(log n)` binary search |
| Theorem 5 (`main.tex:564-573`) | `greedyOr_spec`, `greedyOr_time_of_activeLabels` | `GreedyOr` runs in `O(p log² \|L\| + \|V\| + \|E\|)` time using `DynamicHull` (see Formalization Notes) |
| Theorem 6 (`thr:alphamax`, `main.tex:583-599`) | `EdgeLabeledGraph.exists_tau_isOptimalLD_of_isOptimalLDAlpha`, `alphamax_part2_counterexample`, `EdgeLabeledGraph.exists_tau_alphamax`, `EdgeLabeledGraph.exists_tau_alphamax_or`, `EdgeLabeledGraph.exists_tau_alphamax_and_of_not_forall_mem` | Equivalence of `LD-α` and `LD` at the optimal density `α = d*`, plus sharp empty-subgraph feasibility condition for `α > d*` (see Formalization Notes) |
| Corollary 1 (`cor:npalpha`, `main.tex:601-609`) | `LDAlphaAndPos_npHard`, `LDAlphaAnd_npHard`, `LDAlphaAnd_inapprox_solution`, `LDAlphaAnd_inapprox_value`, `LDAlphaOrPos_npHard`, `LDAlphaOr_npHard`, `LDAlphaOr_inapprox_solution`, `LDAlphaOr_inapprox_value` | NP-hardness and non-approximability of `LD-α` for both `indAnd` and `indOr` |
| Algorithm 3 (`alg:greedy_disjunctive_alpha`, `main.tex:615-654`) & Theorem 7 (`thr:alphatime`, `main.tex:658-666`) | `greedyAndAlpha`, `greedyAndAlpha_spec`, `greedyAndAlpha_time_of_activeLabels`, `greedyOrAlpha`, `greedyOrAlpha_spec`, `greedyOrAlpha_time_of_activeLabels` | `GreedyAnd-α` and `GreedyOr-α` run in `O(p log \|L\| + \|V\| + \|E\|)` time (see Formalization Notes) |
| Figure 2 (`fig:counter`, `main.tex:673-778`) | `alphaDensity_not_nested_or`, `alphaDensity_not_nested_and` | Non-nestedness of `LD-α` solutions under both `indOr` and `indAnd` |
| Proposition 1 (`main.tex:783-799`) | `EdgeLabeledGraph.booleanFormula_alphaDensity_nested` | Nestedness of optimal `LD-α` solutions when arbitrary Boolean formulas over labels are permitted |

## Formalization Notes

1. **Theorem 6 (`thr:alphamax`, `main.tex:583-599`, `arXiv:2210.10583`), second part**:
   The paper states that there exists `τ` such that `LD-α` solutions match `LD` solutions at `α = τ` and yield an empty graph for all `α > τ`. The first part holds unconditionally (`Papers.arxiv_2210_10583.EdgeLabeledGraph.exists_tau_isOptimalLD_of_isOptimalLDAlpha`). For the second part (`α > τ`), obtaining an empty induced graph requires that some label subset `B₀` actually induces the empty edge set (`∃ B₀, G.inducedEdges f B₀ = ∅`). Under conjunctive induction `indAnd`, if an edge carries every label in `L` then no label subset induces the empty graph, and for every `τ : ℝ` there exists `α > τ` with an `LD-α`-optimal label set whose induced subgraph is nonempty and not `LD`-optimal. This is verified under standard Lean axioms on a 5-vertex, 4-edge, 2-label graph (where every edge has a nonempty label set) in `Papers.arxiv_2210_10583.alphamax_part2_counterexample`. Adding the exact feasibility condition `∃ B₀, G.inducedEdges f B₀ = ∅` restores the full statement (`Papers.arxiv_2210_10583.EdgeLabeledGraph.exists_tau_alphamax`), which holds automatically for disjunctive induction (`Papers.arxiv_2210_10583.EdgeLabeledGraph.exists_tau_alphamax_or`, taking `B₀ = ∅`) and for conjunctive induction whenever no edge carries all labels (`Papers.arxiv_2210_10583.EdgeLabeledGraph.exists_tau_alphamax_and_of_not_forall_mem`, taking `B₀ = Finset.univ`).

2. **Active-label convention in Theorems 2, 5, and 7 (`thr:contime`, `main.tex:370-393`; `main.tex:564-573`; `thr:alphatime`, `main.tex:658-666`, `arXiv:2210.10583`)**:
   In the runtime bounds `O(p log |L| + |V| + |E|)` (Theorems 2 and 7) and `O(p log² |L| + |V| + |E|)` (Theorem 5), the paper simplifies `|L| log |L|` (respectively `|L| log² |L|`) into `p log |L|` (respectively `p log² |L|`), implicitly assuming `|L| ≤ p` (every label in `L` appears on at least one edge; otherwise an instance with `E = ∅` and large `L` has `p = 0` while the algorithm must still iterate over `L`). For each algorithm we prove both the unconditional bound in terms of `p + |L|` (`greedyAnd_spec`, `greedyOr_spec`, `greedyAndAlpha_spec`, `greedyOrAlpha_spec`) and the paper's exact `p`-based bound under `∀ ℓ : L, (G.edgesOfLabel ℓ).Nonempty` (`greedyAnd_time_of_activeLabels`, `greedyOr_time_of_activeLabels`, `greedyAndAlpha_time_of_activeLabels`, `greedyOrAlpha_time_of_activeLabels`).
