# Efficient Algorithms for Sorting in Trees (`arXiv:2205.15912`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This package contains a complete, `sorry`-free Lean 4 formalization of *Efficient Algorithms for
Sorting in Trees* by Jishnu Roychoudhury and Jatin Yadav (`arXiv:2205.15912`), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no
megatheorem or conjecture axioms.

## Source & Attribution

- **Title**: *Efficient Algorithms for Sorting in Trees*
- **Author(s)**: Jishnu Roychoudhury, Jatin Yadav
- **Copyright**: Copyright © 2022 Jishnu Roychoudhury, Jatin Yadav (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.15912 (`arXiv:2205.15912v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Axioms

All external analytical tools cited in the proof—including the Kaas–Buhrman (1980) binomial median
lower bound, the multiplicative Chernoff upper-tail bound, ternary Kraft's inequality, and the
Appendix A randomized divide-and-conquer recurrence—are proved unconditionally under standard Lean
axioms (reusing `Mathlib`, `Cslib`, and `CslibFrontier`).

## Formalization Notes

- **Self-comparison boundary in `COMPARISON-QUERY` (Section 2, `main.tex:151`; Appendix B,
  `main.tex:672–677`, `arXiv:2205.15912`)**: Section 2 defines the tree comparison oracle
  irreflexively (`O(u, u) = ∥`, `main.tex:121–134`), whereas the DFS interval test printed at
  `main.tex:151` and in Algorithm `COMPARISON-QUERY` (`main.tex:672–677`) tests the non-strict
  inequality `s_u ≤ s_v ∧ e_v ≤ e_u` to return `≻`. When `u = v`, this literal test returns `≻`
  rather than `∥`.
  - **Counterexample witness (standard Lean axioms):**
    `Papers.arxiv_2205_15912.comparisonQueryLiteral_self_ne_oracle` (proved on any single-rooted
    tree element `u ∈ H`, with `comparisonQueryLiteral_eq_of_ne` confirming agreement for all
    distinct `u ≠ v`).
  - **Repair and downstream verification:** Replacing the non-strict interval test with the strict
    interval test `s_u < s_v ∧ e_v < e_u` (`Papers.arxiv_2205_15912.comparisonQueryRepaired`)
    restores exact agreement with `compOracleFn` for all pairs `(u, v) ∈ H × H`, including `u = v`
    (`Papers.arxiv_2205_15912.comparisonQueryRepaired_valid`), and is wired directly into both
    Theorem 1 (`theorem_randomized_tree_sorting`) and Theorem 2
    (`theorem_deterministic_tree_sorting`).

## Module Overview

All declarations live in `namespace Papers.arxiv_2205_15912` and are re-exported by
[`Papers/arxiv_2205_15912.lean`](Papers/arxiv_2205_15912/):

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | Tree posets (`IsTreePoset`), `SingleRooted`, `maxTreeDeg`, `posetWidth`, `CompResult`, `CompQuery`, `TimedCompQuery`, `RandProg`, `CompDataStructure`, `LasVegasQueryAlg` |
| `Representation.lean` | DFS interval representation (`constructRepresentation`), `bucketAdj`, `comparisonQueryRepaired`, and `comparisonQueryLiteral` boundary note (Section 2 & Appendix B) |
| `RandDNC.lean` | Operational expected-time calculus for `RandProg` (Wald's identity for Las Vegas loops) and Appendix A Theorem `Randomised DNC` |
| `ProbBounds.lean` | Unconditional Kaas–Buhrman binomial median bound, Chernoff subtree-sample tail bound, asymptotic thresholds, and expected chain-gap length bound |
| `Subroutines.lean` | Centroid existence/uniqueness (Section 4), `GET-ROOT`, `GET-MINIMAL`, linear partitioners, `CslibFrontier` chain merge sort & binary search, `GET-SUBTREES-OF-CHILDREN`, centroid/pseudo-centroid testers |
| `SeparatorDNC.lean` | Generic balanced-separator divide-and-conquer edge-finding framework shared by `GET-EDGES` and `GET-EDGES-OPTIMIZED` |
| `NaiveAlgorithm.lean` | Section 4 `GET-CENTROID` (`O(dn + n log n)`) and `GET-EDGES` (`O(dn log n + n log² n)`) |
| `PseudoCentroidStep.lean` | Product sampling helpers, marginal projection, interval filter, and deterministic step analysis for `GET-PSEUDO-CENTROID` |
| `PseudoCentroid.lean` | Section 5 `GET-PSEUDO-CENTROID` and Lemma `pseudo-centroid-thm` (`O(dn)` expected time, using explicit threshold `pseudoCentroidThreshold = 10^8` with `GET-CENTROID` fallback per `main.tex:344`) |
| `OptimizedAlgorithm.lean` | Section 5 `GET-EDGES-OPTIMIZED` (`O(dn log n)`) and Section 3 **Theorem 1** (`theorem_randomized_tree_sorting`) |
| `DeterministicAlgorithm.lean` | Section 6 & Appendix B `GET-EDGES-DET` and **Theorem 2** (`theorem_deterministic_tree_sorting`, `O(wn + n log n)`) |
| `LowerBounds.lean` | Section 7 **Theorem 3 / `lb1`** (`theorem_tree_sorting_lower_bound`, `Ω(dn + n log n)`), **Theorem 4** (`theorem_tree_recognition_lower_bound`, `Ω(n²)`), and concrete non-vacuity witnesses |

## Paper-to-Lean Mapping

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2205_15912.*`) |
| :--- | :--- |
| §2 Definitions: Tree poset, maximum degree `d`, width `w`, oracle, sorting data structure (L74–L148) | `IsTreePoset`, `SingleRooted`, `maxTreeDeg`, `posetWidth`, `compOracleFn`, `CompDataStructure`, `CompDataStructure.ValidOn` |
| §2 & Appendix B `CONSTRUCT-REPRESENTATION`, `DFS`, `COMPARISON-QUERY` (L149–L153, L618–L681) | `constructRepresentation`, `constructRepresentation_spec`, `bucketAdj`, `comparisonQueryRepaired`, `comparisonQueryRepaired_valid`, `comparisonQueryLiteral_self_ne_oracle` |
| §3 **Theorem 1** (`O(dn log n)` randomized tree sorting, L157–L159) | `randSortTreeProg`, `theorem_randomized_tree_sorting` |
| §4 Centroid definition & existence/uniqueness Lemma (L167–L176) | `IsCentroid`, `existsUnique_centroid` |
| §4 `GET-ROOT` (L203–L219) | `getRootProg`, `eval_getRootProg_spec`, `timedTimeCost_getRootProg_le` |
| §4 `GET-SUBTREES-OF-CHILDREN` & Lemma (L231–L255) | `getSubtreesOfChildrenProg`, `getSubtreesOfChildrenProg_spec` |
| §4 `GET-CENTROID` & Lemma (`O(dn + n log n)`, L260–L290) | `getCentroidProg`, `getCentroidProg_spec` |
| §4 `GET-EDGES` & Lemma (`O(dn log n + n log² n)`, L293–L334) | `getEdgesProg`, `getEdgesProg_spec` |
| §5 Pseudo-centroid definition (L340–L342) | `IsPseudoCentroid`, `IsCentroid.isPseudoCentroid` |
| §5 `GET-PSEUDO-CENTROID` & Lemma `pseudo-centroid-thm` (`O(dn)`, L362–L482) | `getPseudoCentroidProg`, `getPseudoCentroidProg_spec` |
| §5 `GET-EDGES-OPTIMIZED` & Lemma (`O(dn log n)`, L484–L519) | `getEdgesOptimizedProg`, `getEdgesOptimizedProg_spec` |
| §6 **Theorem 2** (`O(wn + n log n)` deterministic tree sorting, L523–L525) | `detSortTreeProg`, `theorem_deterministic_tree_sorting` |
| §6 & Appendix B `GET-EDGES-DET` & Lemma (L537–L555, L683–L734) | `getEdgesDetProg`, `getEdgesDetProg_spec` |
| §7 **Theorem 3 / `lb1`** (`Ω(dn + n log n)` sorting lower bound, L560–L573) | `theorem_tree_sorting_lower_bound`, `theorem_tree_sorting_lower_bound_det` |
| §7 **Theorem 4** (`Ω(n²)` tree recognition lower bound, L577–L588) | `theorem_tree_recognition_lower_bound`, `theorem_tree_recognition_lower_bound_det` |
| Appendix A Theorem `Randomised DNC` (L609–L614) | `randomised_dnc_ennreal`, `randomised_dnc_family_ennreal`, `randomised_dnc` |
| Concrete non-degenerate joint non-vacuity witnesses | `witness_theorems_1_and_2_nontrivial`, `witness_tree_vs_nontree_n7` |

## Upstream Reuse

This formalization directly reuses upstream declarations from `Mathlib`, `Cslib`, and
`CslibFrontier`, including:

- `Cslib.FreeM`, `Cslib.TimeM` (`Cslib.Foundations.Complexity.TimeM`, `Cslib.Query.FreeM`)
- `List.mergeSortM`, `Cslib.Query.eval_mergeSortM`, `Cslib.Query.mergeSortM_countQueries_le`
  (`CslibFrontier.Algorithms.Lean.Query.Sort.Merge.CountBound`)
- `Cslib.Query.lowerBoundBy`, `Cslib.Query.eval_lowerBoundBy`, `Cslib.Query.cost_lowerBoundBy_le`,
  `Cslib.Algorithms.Lean.lowerBound_spec` (`CslibFrontier.Algorithms.Lean.Query.BinarySearch`)
- `Cslib.Probability.PMF.coin`, `Cslib.Probability.PMF.pi`, `Cslib.Probability.PMF.pi_sum_ge_one_add_mul`,
  `Cslib.Probability.tsum_option_eq` (`CslibFrontier.Probability.*`)
