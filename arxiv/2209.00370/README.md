# Diameter Minimization by Shortcutting with Degree Constraints (`arXiv:2209.00370`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Florian Adriaens and Aristides Gionis,
*Diameter Minimization by Shortcutting with Degree Constraints* (`arXiv:2209.00370`,
DOI `10.1109/ICDM54844.2022.00095`).

## Source & Attribution

- **Title**: *Diameter Minimization by Shortcutting with Degree Constraints*
- **Author(s)**: Florian Adriaens, Aristides Gionis
- **Copyright**: Copyright © 2022 Florian Adriaens, Aristides Gionis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.00370 (`arXiv:2209.00370`); DOI: https://doi.org/10.1109/ICDM54844.2022.00095
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

| Module | Contents |
| --- | --- |
| `Papers.arxiv_2209_00370.Defs` | Problem 1 (`BCMD-δ`, `BCMD-M`), set distances, Definition 1 (Moore `d`-trees), Definition 2 (`β`-segments) |
| `Papers.arxiv_2209_00370.PathBounds` | Theorems 1 and 2 (lower and upper diameter bounds for matching shortcuts on path graphs $P_n$) |
| `Papers.arxiv_2209_00370.SegmentApprox` | Propositions 1–2, Algorithm 1, Lemma 1, sharp repaired Corollary 1 and Theorem 3, Corollary 2 |
| `Papers.arxiv_2209_00370.SegmentCounterexamples` | Compiling counterexamples for the literal constants in Corollary 1 and Theorem 3 |
| `Papers.arxiv_2209_00370.SmallKAndVariants` | Algorithm 2, Lemma 2 (small-$k$ constant approximation), Algorithm 3 (Greedy 2-Sweep), Lemmas 3–4 |
| `Papers.arxiv_2209_00370.Reduction` | Set Cover reduction graph $H$ and Proposition 3 (`prop:red`) |
| `Papers.arxiv_2209_00370.Inapproximability` | Lemma 5 (`(4/3 - ε)`-inapproximability under `P ≠ NP`), `bcmdMProblem`/`bcmdDProblem`, non-vacuity witnesses |
| `Papers.arxiv_2209_00370` | Top-level export module re-exporting all seven submodules |

## Formalized Results

All declarations live in `namespace Papers.arxiv_2209_00370`.

| Paper item (`main.tex`) | Lean declaration(s) | Status |
| --- | --- | --- |
| Problem 1 (`defi:prob`, L195–200) | `IsValidShortcut`, `IsValidMatchingShortcut`, `optEdiamDeg`, `optDiamDeg`, `optEdiam`, `optDiam` | Formalized |
| Theorem 1 (`thm:lbpath`, L264–267) | `pathMatchingOpt_lower_bound` | Proved |
| Theorem 2 (`thm:ubpath`, L374–377) | `pathMatchingOpt_upper_bound` | Proved |
| Definition 1 (`defi:mooretree`, L394–397) | `IsFullDTree`, `mooreTree`, `mooreTree_isFullDTree`, `mooreLevel_three_le_logb`, `mooreLevel_le_logb_add_one` | Formalized |
| Definition 2 (`defi:betaseg`, L505–507) | `IsBetaSegment`, `IsDisjointSegmentFamily`, `IsMaximalSegmentFamily` | Formalized |
| Proposition 1 (`prop:maxfam`, L511–514) | `edistToSet_le_of_isMaximalSegmentFamily`, `exists_isMaximalSegmentFamily` | Proved |
| Algorithm 1 (`algo:segmentcenter`, L532–548) | `IsGreedySegmentCenter`, `exists_isGreedySegmentCenter`, `IsSegmentTreeShortcut`, `exists_segmentTreeShortcut` | Formalized |
| Lemma 1 (`lem:dkopt`, L558–561) | `edistBetweenSets_le_optEdiam`, `edistBetweenSets_le_optEdiamDeg` | Proved |
| Proposition 2 (`propFrati`, L575–583) | `exists_subset_edist_gt_of_add_edge`, `lt_ediam_sup_of_separated_set`, `lt_optEdiam_of_separated_set` | Proved |
| Corollary 1 (`cor:dtotal`, L602–605) | `edistToSet_selected_le` (repaired), `cor_dtotal_literal_false` (counterexample) | Repaired (see below) |
| Theorem 3 (`thm:appratio`, L639–643) | `algo1_diam_le`, `exists_algo1_diam_le` (repaired), `thm_appratio_literal_false` (counterexample) | Repaired (see below) |
| Corollary 2 (`cor:appratio`, L657–661) | `algo1_log_approx`, `algo1_log_approx_large_k` | Proved |
| Algorithm 2 (`algo:constalgo`, L689–698) | `IsKCenterSelection`, `IsClusterAssignment`, `IsAlgo2Shortcut`, `exists_algo2_shortcut` | Formalized |
| Lemma 2 (`lem:approxsmallk`, L727–731) | `kCenter_edist_le_optEdiam`, `algo2_ediam_le`, `algo2_approx_ratio` | Proved |
| Algorithm 3 (`algo:g2s`, L805–819) | `IsGreedy2SweepStep`, `IsGreedy2SweepExecution`, `exists_isGreedy2SweepExecution`, `isGreedy2SweepExecution_isValidShortcut` | Formalized |
| Lemma 3 (`lem:ss`, L834–837) | `optSingleSourceEdiamDeg`, `singleSource_two_approx_ediam`, `singleSource_two_approx` | Proved |
| Lemma 4 (`lem:col`, L854–857) | `coloredEdiam`, `optColoredEdiamDeg`, `colored_two_approx_ediam`, `colored_two_approx` | Proved |
| Proposition 3 (`prop:red`, L906–911) | `ReductionVert`, `reductionSimpleGraph`, `reductionSimpleGraph_ediam_eq_four`, `exists_matching_shortcut_ediam_le_three_iff_setCover` | Proved |
| Lemma 5 (`lem:inapprox`, L1005–1010) | `bcmdMProblem`, `bcmdDProblem`, `reductionGraph`, `diamLe3Bool`, `no_polyTime_four_thirds_approx_bcmdM`, `no_polyTime_four_thirds_approx_bcmdD` | Proved |

## Upstream Reuse

- **Mathlib**: `SimpleGraph`, `SimpleGraph.edist`, `SimpleGraph.ediam`, `SimpleGraph.diam`, `SimpleGraph.eccent`, `SimpleGraph.pathGraph`, `SimpleGraph.IsTree`, `Real.logb`.
- **CslibFrontier**: `Cslib.Complexity.Graph`, `Cslib.Complexity.SetSystem`, `Cslib.Complexity.MinOptProblem`, `Cslib.Complexity.GapSetCover`, `Cslib.Complexity.GapSetCover_notMem_PromiseP`, and multi-tape polynomial-time computability combinators (`Turing.MultiTapeTM.ComputableInPolyTime`).

## Formalization Notes

During formal verification of `arXiv:2209.00370`, two additive-constant tightenings in Section 4.1 were identified as slightly too strong as literally stated, while the asymptotic approximation guarantee of Corollary 2 remains unaffected and holds in full:

1. **Corollary 1 (`cor:dtotal`, `main.tex:602–605`, `arXiv:2209.00370`)**:
   - *Statement in source*: $d_G(v, \mathcal{X}) \le \beta - 1 + D^*_{k, \delta}$ for every $v \in V$.
   - *Analysis*: When the nearest segment $C \in \mathcal{C}$ to $v$ is not selected ($C \notin \mathcal{X}$), the vertex $u \in C$ minimizing $d_G(v, u)$ need not coincide with the vertex $w \in C$ minimizing $d_G(w, \mathcal{X})$. Traversing the connected $\beta$-segment $C$ from $u$ to $w$ can contribute an additional $\beta - 1$ edges.
   - *Counterexample & sharp repair*: `cor_dtotal_literal_false` (in `SegmentCounterexamples.lean`) constructs a 12-vertex connected graph (`cor1CounterGraph`, $\beta = 3, k = 1, \delta = 1$) with a maximal 3-segment family $\mathcal{C}$ and valid greedy selection $\mathcal{X}$ satisfying $d_G(\mathrm{tail}_1, \mathcal{X}) = 6 > 5 \ge (\beta - 1) + D^*_{1, 1}$. The sharp repaired bound $d_G(v, \mathcal{X}) \le 2(\beta - 1) + D^*_{k, \delta}$ is proved unconditionally in `edistToSet_selected_le`.

2. **Theorem 3 (`thm:appratio`, `main.tex:639–643`, `arXiv:2209.00370`)**:
   - *Statement in source*: $\mathrm{diam}(G \cup M) \le 2\bigl(\beta - 1 + D^*_{k, \delta} + \beta \log_{\beta\delta - 1}(k + 1)\bigr)$ for Algorithm 1.
   - *Analysis*: The bound inherits the missing $\beta - 1$ term from Corollary 1 (doubled to $2(\beta - 1)$ across the two endpoints); in addition, traversing the root segment contributes up to $\beta - 1$, and for $\beta\delta > 3$ the height of a full $(\beta\delta)$-tree on $k + 1$ nodes can exceed $\log_{\beta\delta - 1}(k + 1)$ by up to $1$.
   - *Counterexample & sharp repair*: `thm_appratio_literal_false` (in `SegmentCounterexamples.lean`) exhibits a 40-vertex connected graph (`thm3CounterGraph`, $\beta = 3, k = 8, \delta = 500$) with a valid Algorithm 1 execution whose output has diameter at least $10$, strictly exceeding $2(2 + D^*_{8, 500} + 3 \log_{1499} 9) < 10$. The sharp repaired bound $\mathrm{diam}(G \cup M) \le 2\bigl(2(\beta - 1) + D^*_{k, \delta} + \beta(\log_{\beta\delta - 1}(k + 1) + 1)\bigr) + (\beta - 1)$ is proved in `algo1_diam_le` (and `exists_algo1_diam_le`), from which Corollary 2 (`algo1_log_approx` and `algo1_log_approx_large_k`, achieving an $O(\log_{\delta + 1} k)$-approximation) follows directly.
