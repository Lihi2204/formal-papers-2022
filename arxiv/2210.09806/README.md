# Capacitated Vehicle Routing in Graphic Metrics (`arXiv:2210.09806`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 (`v4.36.0`) formalization of **Capacitated Vehicle Routing in
Graphic Metrics** by Tobias Mömke and Hang Zhou (`arXiv:2210.09806`).

All declarations live in `namespace Papers.arxiv_2210_09806` and are exported through
`Papers/arxiv_2210_09806.lean`.

## Source & Attribution

- **Title**: *Capacitated Vehicle Routing in Graphic Metrics*
- **Author(s)**: Tobias Mömke, Hang Zhou
- **Copyright**: Copyright © 2022 Tobias Mömke, Hang Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.09806 (`arXiv:2210.09806v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

| Module | Contents |
| --- | --- |
| `Papers.arxiv_2210_09806.Defs` | Graphic CVRP instances on finite connected `SimpleGraph`s, terminal set (`terminals`), radius cost (`radiusCost`), served tours (`ServedTour`), feasible solutions (`FeasibleSolution`), optimal CVRP cost (`opt`), and graphic TSP tours (`IsTSPTour`, `optTSP`). |
| `Papers.arxiv_2210_09806.Structure` | Fact 9, Lemma 8, the Structure Lemma (Lemma 7), the Structure Theorem (Theorem 2), and exact tightness on the Figure 1 bouquet graphs (`bouquetGraph`, `tight_instance_structure_theorem`). |
| `Papers.arxiv_2210_09806.ITP` | Constructive Iterated Tour Partitioning algorithm (`itpSolution`, `itpCost`), first-principles proof of the Altinkemer–Gavish upper bound (Lemma 10), Theorem 3, and the shorter-tour combinator (`betterTour`). |
| `Papers.arxiv_2210_09806.Christofides` | Bridge from upstream `Cslib.Algorithms.Lean.TSP.christofides` to graphic walks, proving Lemma 11 and Corollary 4, Part 1 ($2$-approximation). |
| `Papers.arxiv_2210_09806.Section5` | Cut-vertex decomposition, exact TSP additivity across cut vertices, the algebraic combination and cut-vertex induction of Lemma 12, Equations (3) and (4), Corollary 4, Parts 2 and 3, and the Figure 1 joint non-vacuity witness (`bouquet_joint_nonvacuity`). |

## Formalization Map

Every definition, fact, lemma, theorem, corollary, and tightness construction in
`main.tex` (`arXiv:2210.09806`) corresponds to the following
declarations in `namespace Papers.arxiv_2210_09806`:

| Source Item (`main.tex`) | Lean Declaration | Module |
| --- | --- | --- |
| Definition 1 (Radius cost, `main.tex:130-134`) | `radiusCost`, `radiusCost_eq` | `Defs` |
| Definition 6 (Graphic CVRP & optimal cost, `main.tex:272-291`) | `terminals`, `ServedTour`, `FeasibleSolution`, `opt`, `IsTSPTour`, `optTSP` | `Defs` |
| Fact 9 (`main.tex:408-420`) | `fact_delta` | `Structure` |
| Lemma 8 (`main.tex:375-399`) | `card_uA_le_sqrt` | `Structure` |
| Lemma 7 (Structure Lemma, `main.tex:301-312, 344-425`) | `structure_lemma` | `Structure` |
| Theorem 2 (Structure Theorem, `main.tex:144-151, 316-340`) | `structure_theorem` | `Structure` |
| Figure 1 (Tightness construction, `main.tex:167-179`) | `bouquetGraph`, `bouquetGraph_connected`, `bouquetGraph_dist_depot`, `tight_instance_structure_theorem` | `Structure` |
| Lemma 10 (Altinkemer–Gavish ITP upper bound, `main.tex:447-450`) | `itpSolution`, `itpCost`, `opt_le_itpCost`, `itp_upper_bound` | `ITP` |
| Theorem 3 (`main.tex:157-162, 439-463`) | `itp_approx_of_tsp_bound` | `ITP` |
| Lemma 11 (Christofides bound, `main.tex:470-480`) | `christofidesGraphicTour`, `isTSPTour_christofidesGraphicTour`, `christofides_cost_le` | `Christofides` |
| Corollary 4, Part 1 (`main.tex:186-187, 482`) | `corollary_christofides_two_approx` | `Christofides` |
| Cut-vertex split & TSP additivity (`main.tex:502-510`) | `exists_cutVertex_decomposition`, `optTSP_cutVertex_eq_add` | `Section5` |
| Lemma 12 (Mömke–Svensson / Mucha bound, `main.tex:484-514`) | `momke_svensson_two_vc_algebra`, `momke_svensson_cutVertex_induction` | `Section5` |
| Equation (3) (`main.tex:519`) | `betterTour_christofides_ms_cost_le` | `Section5` |
| Corollary 4, Part 2 (`main.tex:188-189, 516-522`) | `corollary_momke_svensson_approx` | `Section5` |
| Lemma 13 (Sebő–Vygen $\frac{7}{5}$-approximation, `main.tex:525-528`) | *(external cited theorem intentionally omitted as a standalone Lean declaration; parameterized via `hSV` in `betterTour_christofides_sv_cost_le` and `corollary_sebo_vygen_approx`)* | `Section5` |
| Equation (4) (`main.tex:534`) | `betterTour_christofides_sv_cost_le` | `Section5` |
| Corollary 4, Part 3 (`main.tex:190-191, 531-537`) | `corollary_sebo_vygen_approx` | `Section5` |
| Joint non-vacuity witness (Figure 1, $k = 13, n = 52$) | `bouquet_joint_nonvacuity` | `Section5` |

## Upstream Declarations Reused

- **`CslibFrontier`** (`CslibFrontier.Algorithms.Lean.TSP.Christofides`, `MSTTour`,
  `PerfectMatching`, `Shortcut`, `Kruskal.Basic`):
  `Cslib.Algorithms.Lean.TSP.christofides`, `cycleCost`, `cycleCost_shortcutTour_le`,
  `two_mul_sum_le_cycleCost`, `isMinSpanningTree_kruskalEdges`,
  `IsSpanningTree.length_add_one`, `christofides_isPermutation`.
- **`TauCeti`** (`TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity`,
  `CutVertex`):
  `SimpleGraph.IsVertexConnected`, `SimpleGraph.IsCutVertex`,
  `SimpleGraph.isVertexConnected_two_iff`,
  `SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support`.
- **`Mathlib`**: `SimpleGraph`, `SimpleGraph.Walk`, `SimpleGraph.dist`,
  `SimpleGraph.Connected`, `SimpleGraph.induce`, `SimpleGraph.Embedding.induce`, `Real.sqrt`,
  and finite cardinality/summation lemmas.

## Scope & External Graphic-TSP Hypotheses

- All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- The definitions, Structure Theorem (Theorem 2), Structure Lemma (Lemma 7), Figure 1
  tightness construction, Iterated Tour Partitioning algorithm and Altinkemer–Gavish analysis
  (Lemma 10), Theorem 3, the Christofides bridge (Lemma 11), and Corollary 4, Part 1
  ($2$-approximation) are proved directly from `Mathlib` and `CslibFrontier` with zero external
  theorem hypotheses.
- In Section 5, the paper invokes two deep published graphic-TSP algorithms from external
  literature as black boxes:
  1. The $2$-vertex-connected base case of Lemma 12 (Lemma 4.2 of Mömke–Svensson [JACM 2016]
     combined with Corollary 1 of Mucha [ToC 2014]), and
  2. The $\frac{7}{5}$-approximation graphic-TSP algorithm of Sebő–Vygen [Combinatorica 2014]
     (Lemma 13, intentionally omitted as a standalone declaration and parameterized via `hSV`).
  All proofs carried out in Section 5 of `arXiv:2210.09806` itself — the cut-vertex
  decomposition (`exists_cutVertex_decomposition`), exact TSP additivity across cut vertices
  (`optTSP_cutVertex_eq_add`), the algebraic combination (`momke_svensson_two_vc_algebra`), the
  cut-vertex induction (`momke_svensson_cutVertex_induction`), Equations (3) and (4), and
  Corollary 4, Parts 2 and 3 — are formalized in full, parameterized explicitly by the
  $2$-vertex-connected base-case guarantee `h2vc` (for `momke_svensson_cutVertex_induction`) or
  by a graphic TSP tour satisfying the cited Mömke–Svensson/Mucha or Sebő–Vygen cost bound (for
  `corollary_momke_svensson_approx` and `corollary_sebo_vygen_approx`). Unconditional joint
  non-vacuity of all hypotheses is verified on the paper's Figure 1 instance (`bouquetGraph 4 13`,
  $k = 13$, $n = 52$) in `bouquet_joint_nonvacuity`.
