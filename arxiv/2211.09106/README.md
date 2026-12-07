# The Exact Bipartite Matching Polytope Has Exponential Extension Complexity

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete unconditional Lean 4 (`v4.36.0`) formalization of all definitions, lemmas, claims,
corollaries, theorems, and remarks from Xinrui Jia, Ola Svensson, and Weiqiang Yuan,
*"The Exact Bipartite Matching Polytope Has Exponential Extension Complexity"*
(`arXiv:2211.09106`), proved strictly under standard Lean axioms.

## Source & Attribution

- **Title**: *The Exact Bipartite Matching Polytope Has Exponential Extension Complexity*
- **Author(s)**: Xinrui Jia, Ola Svensson, Weiqiang Yuan
- **Copyright**: Copyright © 2022 Xinrui Jia, Ola Svensson, Weiqiang Yuan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.09106 (`arXiv:2211.09106v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live inside `namespace Papers.arxiv_2211_09106` across the modules in
[`Papers/arxiv_2211_09106/`](Papers/arxiv_2211_09106/). Upstream foundations
are reused directly from `Mathlib` (including Birkhoff–von Neumann via
`exists_eq_sum_perm_of_mem_doublyStochastic`), `Cslib` (`Cslib.Probability.PMF`), and
`CslibFrontier` (`ExtendedFormulation`, `ExtendedFormulation.Reduction`, `NonnegRank`,
`Probability.Chernoff`, `Probability.Entropy`, `Probability.Divergence`,
`Probability.StatisticalDistance.Event`).

| Module | Contents |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2211_09106/Defs.lean) | Colored complete bipartite multigraph `G_n`, `PerfectMatching`, `Labeling`, `exactMatchingPolytope`, `oddParityMatchingPolytope`, `evenParityMatchingPolytope`, relaxation `C_G`, `relaxationSlackMatrix`, `labelingSlackMatrix`, Claim `clm:parity`, Remark `rmk:even-matching`, and 1:1 recalls of Yannakakis's theorem and Corollary `coro:nrlbxc`. |
| [`Tools.lean`](Papers/arxiv_2211_09106/Tools.lean) | Rothvoss's hyperplane separation lemma (`lem:hyperplane`), Balas's disjunctive programming union bound (`Balas1998`), and the Razborov–Rothvoss entropy biased-coordinates lemma (`lem:biased`). |
| [`GoodPermutations.lean`](Papers/arxiv_2211_09106/GoodPermutations.lean) | Probabilistic existence of a good family of permutations on triples (`lem:goodpermutations`, Section 4.5.1). |
| [`Partitions.lean`](Papers/arxiv_2211_09106/Partitions.lean) | `(k, m)`-partitions, hard distributions `μ₃` and `μ_{4k+3}`, product-expectation formulas, triple classification (`IsGood`, `IsSmall`, `IsBad`, `IsLBad`, `IsMBad`), and the small-triples bound (`eqn:small`, Sections 4.2–4.4). |
| [`PolytopeFeasibility.lean`](Papers/arxiv_2211_09106/PolytopeFeasibility.lean) | Exact LP feasibility characterization (`thm:feasible-poly`), strong connectivity (`clm:strong-con`), and even-cycle parity (`clm:vio-cycle`, Section 5). |
| [`GoodTriples.lean`](Papers/arxiv_2211_09106/GoodTriples.lean) | Mutual exclusion of separated good triples (`lem:not_both_good`) and the good-triples contribution bound (`eqn:prob_good`, `eqn:good`, Section 4.5). |
| [`BadTriplesSetup.lean`](Papers/arxiv_2211_09106/BadTriplesSetup.lean) | Balanced matchings/labelings (`Bal_M`, `Bal_L`), Chernoff tail bound (`unbalanced_prob_le`), block-swap involutions (`swapSlotAD`, `swapSlotBD`), local parameterizations, and coordinate-slice bijections (Section 4.6). |
| [`BadTriples.lean`](Papers/arxiv_2211_09106/BadTriples.lean) | Lemmas `lem:Lbad` and `lem:Mbad`, and the bad-triples contribution bound (`eqn:bad`, Section 4.6). |
| [`SimpleGadget.lean`](Papers/arxiv_2211_09106/SimpleGadget.lean) | Simple bipartite 3-path subdivision gadget (`SimpleGadgetEdge`, `SimpleGadgetEdge.endpoints`, `SimpleGadgetEdge.color`), all odd-red perfect matchings (`IsSimpleGadgetPM`, `SimpleGadgetOddRedMatching`), and 1-to-1 characterization against `OddRedMatching` (Remark 2). |
| [`MainBounds.lean`](Papers/arxiv_2211_09106/MainBounds.lean) | Over-covering lemma (`lem:over_cover`), weight matrix `W` and rectangle bound (`lem:rec`), Theorems `thm:nr_relax`, `thm:xc_odd`, `thm:xc_exact`, Remarks 1 and 2 (balanced exact matching, even-parity matching, simple-graph 3-path gadget), and joint non-vacuity witnesses. |

## Formalization Map

| Paper item (`arXiv:2211.09106`) | Lean declaration (`Papers.arxiv_2211_09106.*`) |
| :--- | :--- |
| Theorem `thm:xc_exact` (`parts/introduction.tex:27-29`) | `theorem_xc_exact` |
| Remark 1 (`parts/introduction.tex:30-32`) | `extensionComplexity_exactMatchingPolytope_mono`, `remark_xc_exact_balanced` |
| Theorem `thm:xc_odd` (`parts/introduction.tex:37-39`) | `theorem_xc_odd` |
| Fact (`Balas1998`, `parts/introduction.tex:42-44`) | `balas_union_bound`, `balas_union_bound_general` |
| Remark 2 (`parts/introduction.tex:46-57`) | `extensionComplexity_evenParityMatchingPolytope_eq`, `theorem_xc_even`, `SimpleGadgetEdge.endpoints_injective`, `IsSimpleGadgetPM`, `SimpleGadgetOddRedMatching`, `simpleGadgetOddPolytope`, `simpleGadgetOddPolytope_eq_convexHull_gadgetCharVec`, `extensionComplexity_simpleGadget_eq` |
| Theorem (Yannakakis, `parts/preliminaries.tex:13-15`) | `yannakakis_factorization` |
| Corollary `coro:nrlbxc` (`parts/preliminaries.tex:19-21`) | `nonnegRank_slackMatrix_le_xc`, `nonnegRank_relaxationSlackMatrix_le_xc` |
| Lemma `lem:hyperplane` (`parts/preliminaries.tex:26-32`) | `lemma_hyperplane_mul`, `lemma_hyperplane`, `natCast_le_nonnegRank_of_hyperplane` |
| Claim `clm:parity` (`parts/relaxation.tex:66-68`) | `claim_parity` |
| Remark `rmk:even-matching` (`parts/relaxation.tex:88-90`) | `even_parity_violation_ge_one` |
| Theorem `thm:nr_relax` (`parts/relaxation.tex:95-97`) | `theorem_nr_relax` |
| Equation `equ:wt_func` (`parts/proof.tex:32-34`) | `frobInner_hardWeight_slack` |
| Lemma `lem:rec` (`parts/proof.tex:37-39`) | `lemma_rec` |
| Lemma `lem:over_cover` (`parts/proof.tex:47-49`) | `lemma_over_cover` |
| Equation `eqn:small` (`parts/proof.tex:394, 405`) | `small_triples_bound` |
| Equation `eqn:good` & `eqn:prob_good` (`parts/proof.tex:393, 451`) | `prob_good_le`, `good_triples_bound` |
| Lemma `lem:not_both_good` (`parts/proof.tex:457-761`) | `lemma_not_both_good` |
| Lemma `lem:goodpermutations` (`parts/proof.tex:769-771`) | `lemma_goodpermutations` |
| Lemma `lem:biased` (`parts/proof.tex:920-926`) | `lemma_biased` |
| Chernoff unbalanced tail (`parts/proof.tex:946-950`) | `unbalanced_prob_le` |
| Lemma `lem:Lbad` (`parts/proof.tex:987-992`) | `lemma_Lbad` |
| Lemma `lem:Mbad` (`parts/proof.tex:993-998`) | `lemma_Mbad` |
| Equation `eqn:bad` (`parts/proof.tex:396, 916`) | `bad_triples_bound` |
| Theorem `thm:feasible-poly` (`parts/polytope_feasibility.tex:19-21`) | `theorem_feasible_poly` |
| Claim `clm:strong-con` (`parts/polytope_feasibility.tex:32-34`) | `claim_strong_con` |
| Claim `clm:vio-cycle` (`parts/polytope_feasibility.tex:75-77`) | `claim_vio_cycle` |

## Formalization Notes

- **Triple-intersection count in `lem:goodpermutations` (`parts/proof.tex:894`)**: In the proof of Lemma `lem:goodpermutations`, the manuscript states that at most $3k$ triples $t' \in \binom{[2k+3]}{3}$ satisfy $|t \cap t'| \ge 2$, leaving $|S'| \ge 7k$. The exact count is $3 \cdot (2k) + 1 = 6k + 1$ (including $t' = t$), leaving $|S'| \ge 10k - (6k + 1) = 4k - 1$. In `GoodPermutations.lean`, `card_triples_inter_ge_two_le` proves the exact upper bound $6k + 1$ and `lemma_goodpermutations` establishes the separation property unconditionally for all $k \ge 400000$.
- **Simple-graph 3-path subdivision gadget (`parts/introduction.tex:48-56`)**: In `SimpleGadget.lean` and `MainBounds.lean`, `simpleGadgetOddPolytope n` is defined directly as the convex hull of characteristic vectors of all odd-red perfect matchings of the subdivided simple bipartite graph (using `SimpleGadgetEdge.endpoints` and `SimpleGadgetEdge.color`), and `exists_perfectMatching_of_isSimpleGadgetPM` and `simpleGadgetOddPolytope_eq_convexHull_gadgetCharVec` prove that these matchings coincide 1-to-1 with `OddRedMatching n` via `gadgetEdgeSet` and `gadgetCharVec`.
