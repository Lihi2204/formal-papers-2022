# Weighted Domination Models and Randomized Heuristics (`arXiv:2203.00799v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, integer linear programming reduction,
probabilistic weighted domination upper bounds, randomized algorithms, and random graph parameter
models from Lukas Dijkstra, Andrei Gagarin, and Vadim Zverovich, *Weighted domination models and
randomized heuristics* (`arXiv:2203.00799v2`).

## Formalization Notes

The notes below record mathematical statement clarifications and discrepancies found when
formalizing the compiled LaTeX source `DGZ_weighted_dom_arxiv_v2.tex` (`arXiv:2203.00799v2`).

### 1. Zero-Weight Vertex and Closed-Neighborhood Removal

- **Source location (`arXiv:2203.00799v2`)**:
  - Section 1.1 (*Basic notions, notation, and motivation*), line 224: *"Notice that, in the classic
    single-objective minimum weight dominating set problem, vertices of weight zero and their
    neighbours can be removed from the graph."*
  - Section 2 (*ILP formulation and reduction to the minimum weight problem*), line 330: *"On the
    other hand, for the general minimum weight dominating set problem, we can always assume that
    the vertex weights belong to the interval $(0, 1)$; for example, we can remove zero-weight
    vertices and their neighbours from the graph and divide the remaining weights by
    $w_{\max} + 1$."*
- **Nature of the discrepancy**: Let $Z = \{v \in V(G) \mid w(v) = 0\}$ denote the set of
  zero-weight vertices. Including all vertices of $Z$ in a dominating set incurs zero cost and
  dominates $N[Z] = Z \cup N(Z)$, so the remaining vertices $V(G) \setminus N[Z]$ still need to be
  dominated. However, deleting $N[Z]$ from $G$ (passing to the induced subgraph $G[V \setminus N[Z]]$)
  forbids vertices in $N(Z)$ from being selected to dominate vertices in $V(G) \setminus N[Z]$ at
  lower cost. Consequently, one always has the inequality
  $\gamma_w(G) \le \gamma_w(G[V \setminus N[Z]])$, and strict inequality can hold even on connected
  graphs with nonnegative weights and $\delta(G) \ge 1$.
- **Lean counterexample**: `Papers.arxiv_2203_00799.zeroWeightRemoval_counterexample` in
  [`Preliminaries.lean`](Papers/arxiv_2203_00799/Preliminaries.lean) exhibits the connected $3$-vertex path $P_3$
  (`SimpleGraph.pathGraph 3`, $\delta(P_3) = 1$) with nonnegative weights $w = (0, 1, 10)$. Here
  $Z = \{0\}$ and $N[Z] = \{0, 1\}$, leaving $V \setminus N[Z] = \{2\}$ with induced weighted
  domination number $\gamma_w(P_3[V \setminus N[Z]]) = 10$, whereas $\{0, 1\}$ dominates $P_3$ with
  weight $\gamma_w(P_3) = 1 < 10$.
- **Formalization**: Under arbitrary weights $w : V \to \mathbb{R}$, $\gamma_w(G)$ equals the minimum
  of $w(S)$ over subsets $S \subseteq V \setminus Z$ whose closed neighborhood $N_G[S]$ in the
  original graph $G$ covers $V \setminus N_G[Z]$ (allowing vertices in $N_G(Z)$ to serve as
  dominators). Formalized in `Papers.arxiv_2203_00799.zeroWeightReduction_eq`,
  `Papers.arxiv_2203_00799.zeroWeightReduction_isLeast`, and
  `Papers.arxiv_2203_00799.weightedDominationNumber_le_induce_sdiff_closedNeighborFinset` in
  [`Preliminaries.lean`](Papers/arxiv_2203_00799/Preliminaries.lean).

### 2. Standing Non-Empty Graph Assumption for the LP Floor Bound

- **Source location (`arXiv:2203.00799v2`)**:
  - Section 2 (*ILP formulation and reduction to the minimum weight problem*), line 310 (standing
    assumption that $G$ is non-trivial and non-empty, i.e., $E(G) \neq \emptyset$) and line 331
    (LP relaxation floor bound $\lfloor z' \rfloor \le \gamma(G)$).
- **Clarification**: The bound $\lfloor z' \rfloor \le \gamma(G)$ relies on the standing Section 2
  assumption that $G$ has at least one edge ($E(G) \neq \emptyset$), which ensures
  $\gamma(G) < |V(G)|$ and hence
  $z' \le \gamma_{w'}(G) = \gamma(G) + \gamma_w^*(G)/W(V) < \gamma(G) + 1$. On edgeless graphs,
  the full vertex set $V(G)$ is the unique dominating set and $z' = |V(G)| + 1 = \gamma(G) + 1$,
  so $\lfloor z' \rfloor = \gamma(G) + 1 > \gamma(G)$.
- **Formalization**: `Papers.arxiv_2203_00799.floor_lpRelaxationOpt_le_dominationNumber` in
  [`ILPReduction.lean`](Papers/arxiv_2203_00799/ILPReduction.lean) states the explicit edge-existence hypothesis
  `∃ u v : V, G.Adj u v`, and
  `Papers.arxiv_2203_00799.not_floor_lpRelaxationOpt_le_dominationNumber_bot_fin_two` certifies
  sharpness on $\overline{K_2}$ with unit weights
  ($\lfloor z' \rfloor = 3 > 2 = \gamma(\overline{K_2})$).

## Source & Attribution

- **Title**: *Weighted domination models and randomized heuristics*
- **Author(s)**: Lukas Dijkstra, Andrei Gagarin, Vadim Zverovich
- **Copyright**: Copyright © 2022 Lukas Dijkstra, Andrei Gagarin, Vadim Zverovich (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.00799 (`arXiv:2203.00799v2`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions and theorems in this formalization are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no unproven conjectures and no additional
axioms.

- **Covered (`Sections 1–4` mathematical content)**:
  - Section 1 (*Introduction*): ordering inequalities ($\gamma_w(G) \le \gamma_w^*(G)$ and
    $w_{\min} \le w_{\mathrm{ave}} \le w_{\max}$), unit-weight specializations, maximization-to-minimization
    rescaling $\psi_v = 1 - w_v / w_{\max}$ and minimum-cardinality duality, classic unweighted
    Alon–Spencer and Caro–Roditty bounds, and the sharp zero-weight vertex reduction.
  - Section 2 (*ILP formulation and reduction to the minimum weight problem*): binary ILP models
    `(ILP1)` and `(ILP2)` via the closed-neighborhood incidence matrix and reduced weights
    $w'(v) = 1 + w(v)/W(V) \in (1, 2)$, strict $(0, 1)$ normalized sums on non-trivial feasible
    solutions, exact two-objective reduction $\gamma_{w'}(G) = \gamma(G) + \gamma_w^*(G)/W(V)$,
    weight scaling into $(0, 1)$, and LP relaxation lower bounds
    $\gamma_f(G) \le z' \le \gamma_{w'}(G)$, $\lfloor z' \rfloor \le \gamma(G)$ (for graphs
    containing at least one edge),
    and $W(V)(z' - \sum_{v} \lceil x'_v \rceil) \le \gamma_w^*(G)$.
  - Section 3 (*Probabilistic constructions, upper bounds, and randomized heuristics*): uniform
    Caro–Roditty and weighted Alon–Spencer bounds (both nonnegative and signed), reciprocal-weight
    and affine-inverse probabilistic upper bounds (`weightedDominationNumber_nonUniform` and
    `weightedDominationNumber_inverse`), inhomogeneous Bernoulli alteration expectations, mutual
    independence witnesses for the two probability regimes, and the greedy extension and minimal
    dominating subset completion of Algorithm 1 (*Randomized small-weight dominating set*).
  - Section 4 (*Experimental evaluation*): Algorithm 2 (*Minimal Dominating Subset*) pruning
    ordered by outer-neighbor count $|N(v) \setminus D|$, exact reduced-weight parameters and
    unconditional heuristic admissibility of $w'$, the Erdős–Rényi random graph model
    `G(Fin n, p)` (`ER(n, p)`, binomial degree law, expected degrees and edge counts,
    isolated-vertex vanishing, and experimental weights in `{101, ..., 200}`), and the random sun
    graph model `SG(δ)` (clique size $\lfloor \delta \ln \delta \rfloor$, split-graph
    decomposition, minimum degree $\delta$, exact edge counts, probability measure, and
    experimental graph orders).
- **Outside theorem scope**: Section 5 narrative conclusions and the empirical C++/Gurobi CPU
  run-times, iteration counts, and random-seed sample averages reported in Tables 1–8 and
  Figures 1–4 are computational benchmarks rather than formal theorem statements and are not
  modeled as software-execution claims.
- **Reusable graph domination theory**: general definitions and theorems for vertex-weighted
  domination, inhomogeneous Bernoulli subset measures, domination alteration, weighted
  Caro–Roditty and Alon–Spencer bounds, fractional domination, and split graphs are formalized in
  `PaperLib.Combinatorics.Domination.Weighted`,
  `PaperLib.Combinatorics.Domination.Fractional`,
  `PaperLib.Combinatorics.StructuralDecomposition.Split`,
  `PaperLib.Optimization.LinearProgramming.StrongDuality`, and
  `PaperLib.Probability.Combinatorics.BinomialRandomGraph.DegreeExtremum`.

## Module Map

| Source section (`arXiv:2203.00799v2`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Umbrella export | `Papers.arxiv_2203_00799` | Re-exports all four paper modules |
| Section 1 (*Introduction*) | `Papers.arxiv_2203_00799.Preliminaries` ([`Preliminaries.lean`](Papers/arxiv_2203_00799/Preliminaries.lean)) | `rescaledMaxToMinWeight`, `maxCardWeightedDominationNumber_eq_rescaled`, `zeroWeightReduction_eq`, `zeroWeightRemoval_counterexample`, `alonSpencer_unweighted`, `caroRoditty_unweighted` |
| Section 2 (*ILP formulation and reduction to the minimum weight problem*) | `Papers.arxiv_2203_00799.ILPReduction` ([`ILPReduction.lean`](Papers/arxiv_2203_00799/ILPReduction.lean)) | `closedAdjMatrix`, `reducedWeight`, `IsDomILPFeasible.sum_div_univWeight_mul_mem_Ioo`, `IsDomILPOptimal`, `weightedDominationNumber_reducedWeight`, `minCardWeightedDominationNumber_eq_univWeight_mul`, `lpRelaxationOpt`, `floor_lpRelaxationOpt_le_dominationNumber`, `exists_lpRelaxationOpt_ceil_lower_bound` |
| Section 3 (*Probabilistic constructions, upper bounds, and randomized heuristics*; Algorithm 1) | `Papers.arxiv_2203_00799.ProbabilisticBounds` ([`ProbabilisticBounds.lean`](Papers/arxiv_2203_00799/ProbabilisticBounds.lean)) | `weightedDominationNumber_uniform`, `weightedDominationNumber_uniform_signed`, `weightedDominationNumber_alonSpencer_cor`, `weightedDominationNumber_alonSpencer_cor_signed`, `alg1ProbNonUniform`, `alg1ProbInverse`, `weightedDominationNumber_nonUniform`, `weightedDominationNumber_inverse`, `IsMinimalDominatingSet`, `greedyExtendToDom`, `minimalDomSubset`, `alg1Complete` |
| Section 4 (*Experimental evaluation*; Algorithm 2, `ER(n, p)`, `SG(δ)`) | `Papers.arxiv_2203_00799.RandomModels` ([`RandomModels.lean`](Papers/arxiv_2203_00799/RandomModels.lean)) | `alg2Order`, `alg2MinimalDomSubset`, `alg2Complete`, `aveWeight_reducedWeight`, `nonUniform_admissible_reducedWeight`, `hasLaw_degree_erdosRenyi`, `integral_edgeSet_ncard_erdosRenyi`, `IsExpWeight`, `sunGraph`, `sunGraphMeasure`, `sunGraph_experimental_orders` |
