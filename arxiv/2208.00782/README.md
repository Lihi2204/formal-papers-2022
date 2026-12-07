# Tree Edit Distance for Hierarchical Data Compatible with HMIL Paradigm

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of **Břetislav Šopík and Tomáš Strenáčik**, *Tree edit distance for hierarchical data compatible with HMIL paradigm* (`arXiv:2208.00782`, 2022). Every definition, structural invariant, lemma, recursive formula, metric space theorem, and worked example in the paper is formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, `admit`, `native_decide`, or extra axioms.

## Source & Attribution

- **Title**: *Tree edit distance for hierarchical data compatible with HMIL paradigm*
- **Author(s)**: Břetislav Šopík, Tomáš Strenáčik
- **Copyright**: Copyright © 2022 Břetislav Šopík, Tomáš Strenáčik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.00782 (`arXiv:2208.00782v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2208_00782` and are re-exported by `Papers/arxiv_2208_00782.lean`.

| Module | Summary |
| :--- | :--- |
| `Papers.arxiv_2208_00782.Defs` | Elementary/node types, node cost functions (eqs. 1–4), Rooted Labeled Trees (`RawRLT`, `RLT`), Section 3.1 structural invariants, and HMIL-equivalence quotients (`HMILTree`, `OptHMILTree`). |
| `Papers.arxiv_2208_00782.JsonHmil` | Concrete JSON and HMIL samples, explicit isomorphisms `φ` and `ψ`, HMIL-compatible quotients (`HMILCompatJson`, `HMILSampleQuot`), and composite isomorphism `ψ ∘ φ`. |
| `Papers.arxiv_2208_00782.Mapping` | Tree deletion/insertion costs, edit distance mappings (`EditMapping`, §3.4 conditions 1–5 and eqs. 6–7), symmetry, and composition subadditivity. |
| `Papers.arxiv_2208_00782.MappingDecomp` | Restriction and reconstruction of edit distance mappings at Value, Object, and Bag roots, plus zero-cost equivalence mappings. |
| `Papers.arxiv_2208_00782.EditSeq` | Schema-preserving leaf edit operations (`TreeStep`, `EditStep`), edit sequences (`EditSeq`), sequence-based edit distance `editDist` (eq. 5), and Lemma 1 part 1 (`lemma_1_mapping_le_seq`). |
| `Papers.arxiv_2208_00782.Lemma1` | Exact-cost deletion/insertion sequences, Lemma 1 part 2 (`lemma_1_exists_editSeq`), combined `lemma_1`, attainment of sequence/mapping minima, and eq. (8). |
| `Papers.arxiv_2208_00782.Algorithm` | Recursive algorithm equations (9)–(17) and Section 4.1 proof of minimum cost, linking Bag-to-Bag matching to `Cslib.Algorithms.Lean.MaxFlow.IsMinCostPerfectMatching`. |
| `Papers.arxiv_2208_00782.HungarianBridge` | Computable recursive algorithm `hungarianEditDist` instantiating the Bag step with `Cslib.Algorithms.Lean.MaxFlow.hungarian` and exactness proof `hungarianEditDist_eq_editDist`. |
| `Papers.arxiv_2208_00782.Metric` | Metric axioms for `editDist` and `jsonEditDist`, yielding `PseudoMetricSpace` and `MetricSpace` structures on `HMILTree`, `OptHMILTree`, and `HMILCompatJson`. |
| `Papers.arxiv_2208_00782.Examples` | Appendix A worked example (`d(T₁, T₂) = 9` via both `editDist` and `hungarianEditDist`), heterogeneous real-valued Bag-to-Bag witness, and JSON HMIL-compatibility/separation witnesses. |

## Correspondence with the Paper

All Lean identifiers below are in `namespace Papers.arxiv_2208_00782`.

| Paper item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| §2.1 JSON & HMIL samples, isomorphism `φ : J → H` (`main.tex:205–231`) | `JsonSample`, `HmilSample`, `phi`, `phiConcreteEquiv`, `HMILCompatJson`, `HMILSampleQuot`, `phiEquiv` |
| §3 / §3.1 RLT structure, node/edge functions `ν, l, χ, κ, τ`, isomorphism `ψ : H → T` (`main.tex:249–323`) | `DataType`, `NodeType`, `JsonValue`, `NodeLabel`, `RawRLT`, `RLT`, `psi`, `psiConcreteEquiv`, `psiEquiv`, `psiCompPhiEquiv` |
| §3.1 Four RLT invariants (`main.tex:315–321`) | `RLT.card_childrenAt_eq_card_childEdgeLabelsAt`, `RLT.childEdgeLabelsAt_eq_empty_of_bag`, `RLT.jsonLabelAt_eq_null_of_inner`, `RLT.childrenAt_eq_empty_of_value`, `psi_object_card_eq`, `psi_bag_edgeLabels_empty`, `psi_inner_label_null`, `psi_value_children_empty` |
| §3.2 Schema-preserving leaf edit operations & sequences (`main.tex:366–378`) | `TreeStep`, `EditStep`, `TreeSeq`, `EditSeq` |
| §3.3 Cost function `γ` axioms & non-negativity, eqs. (1)–(4) (`main.tex:381–388`) | `CostFunction`, `CostFunction.cost_nonneg`, `CostFunction.IsStrict`, `unitCost`, `IntCostFunction` |
| §3.3 Sequence-based edit distance `d(T₁, T₂)`, eq. (5) (`main.tex:390–392`) | `editDist`, `editDist_eq_sInf_seqCost`, `isLeast_editDist_seq` |
| §3.3 Metric property of `d` & JSON distance `d_J = d ∘ (ψ ∘ φ)` (`main.tex:249, 393, 489`) | `editDist_self`, `editDist_symm`, `editDist_triangle`, `editDist_eq_zero_iff_optRLTEquiv`, `hmilTreeMetricSpace`, `optHMILTreeMetricSpace`, `jsonEditDist`, `hmilCompatJsonMetricSpace` |
| §3.4 Edit distance mapping `(M, T₁, T₂)`, conditions 1–5 & cost `γ(M)`, eqs. (6)–(7) (`main.tex:397–412`) | `EditMapping`, `EditMapping.no_descendant_pair_of_not_mem`, `EditMapping.cost` |
| §3.4 **Lemma 1** (`\label{lemma_1}`, `main.tex:414–416`) | `lemma_1_mapping_le_seq`, `lemma_1_exists_editSeq`, `lemma_1` |
| §3.4 Equivalence of sequence and mapping edit distances, eq. (8) (`main.tex:418–420`) | `isLeast_editDist_mapping`, `editDist_eq_sInf_mappingCost` |
| §4 Empty, removal, and insertion rules, eqs. (9)–(11) (`main.tex:428–430`) | `editDist_none_none`, `editDist_removal_value`, `editDist_removal_object`, `editDist_removal_bag`, `editDist_insertion_value`, `editDist_insertion_object`, `editDist_insertion_bag` |
| §4 Mismatched root types, eq. (12) (`main.tex:436–438`) | `editDist_nodes_neq` |
| §4 Value-to-Value distance, eq. (13) (`main.tex:440–446`) | `editDist_nodes_value` |
| §4 Object-to-Object Kronecker-delta formula, eqs. (14)–(15) (`main.tex:448–460`) | `kroneckerDelta`, `editDist_nodes_object_pairs`, `editDist_nodes_object` |
| §4 Bag-to-Bag minimum-cost matching formula, eqs. (16)–(17) (`main.tex:463–476`) | `bagCostMatrix`, `matchingIndicatorCost`, `exists_minCostPerfectMatching_real`, `editDist_nodes_bag`, `editDist_nodes_bag_matchingCost` |
| §4 Hungarian algorithm instantiation (`main.tex:476`) | `hungarianEditDist`, `hungarianEditDist_eq_editDist` |
| Appendix A Worked example `d(T₁, T₂) = 9` (`\label{app:example}`, Fig. `fig:edit_op`, `main.tex:499–564`) | `exampleT1`, `exampleT2`, `example_edit_distance_eq_nine`, `example_hungarian_eq_nine` |

## Upstream Library Reuse

- **`Mathlib.Topology.MetricSpace.Defs`**: `PseudoMetricSpace`, `MetricSpace` (instantiated for `HMILTree`, `OptHMILTree`, and `HMILCompatJson`).
- **`CslibFrontier.Algorithms.Lean.MaxFlow.WeightedMatching`**: `IsPerfectMatching`, `matchingCost`, `IsFeasiblePotential`, `IsMinCostPerfectMatching`, `IsPerfectMatching.isMinCostPerfectMatching_of_tight`, `permMatching`, `isPerfectMatching_permMatching`, `matchingCost_permMatching`, `exists_eq_permMatching`.
- **`CslibFrontier.Algorithms.Lean.MaxFlow.Hungarian`**: `hungarian`, `hungarian_correct`.

## Design & Modeling Remarks

- **Numeric universe generality**: `JsonValue Num`, `RawRLT Num`, `RLT Num`, and `CostFunction Num` are universe-polymorphic over any numeric type `Num : Type u` (supporting both exact integer costs such as `unitCost ℤ` / `intUnitCost ℤ` and continuous real-valued metrics such as `realMetricCost : CostFunction ℝ`).
- **Schema preservation**: Schema-preserving edit operations (`TreeStep`, `EditStep`) act exclusively on leaves (Value relabeling preserving `DataType`, leaf deletion, and leaf insertion preserving unique Object edge labels), matching Section 3.2 verbatim without deleting or inserting non-leaf inner nodes.
- **HMIL equivalence**: Because Object child order and Bag element order carry no semantic distinction in HMIL-compatible JSON samples, `HMILTree` and `HMILCompatJson` quotient concrete trees/samples by recursive permutation of Object key-value pairs and Bag elements (`RLTEquiv`, `JsonHmilEquiv`). Any `CostFunction` yields a `PseudoMetricSpace`, and any strict cost function (`CostFunction.IsStrict`, matching the paper's "identity of indiscernibles") yields a `MetricSpace`.
