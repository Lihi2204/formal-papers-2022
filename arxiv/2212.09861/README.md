# Extending Grundy Domination to $k$-Grundy Domination (`arXiv:2212.09861`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Extending Grundy domination to $k$-Grundy domination* by Rebekah Herrman
and Stephen G. Z. Smith (`arXiv:2212.09861v1`). All declarations in `Papers/arxiv_2212_09861/` are
isolated inside `namespace Papers.arxiv_2212_09861`, exported via `Papers/arxiv_2212_09861.lean`,
and verified with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

During formalization of Rebekah Herrman and Stephen G. Z. Smith, *Extending Grundy domination
to $k$-Grundy domination* (`arXiv:2212.09861v1`), two
compiled statements were found to require adjustments to hold as stated, together with one minor
cross-reference typo in Section 5. All counterexamples are verified under standard Lean axioms in
[`Errata.lean`](Papers/arxiv_2212_09861/Errata.lean).

### 1. Theorem 4.10 at $n = 1$

- **Source statement**: Subsection 4.5 states that *"For finite $m$ and $n$, the smallest degree of
  a vertex in $P_m \Box P_n$ is two, so we consider only cases when $k = 2$"*,
  and Theorem 4.10 states:
  > Let $m, n$ be finite and $m \ge 2, n \ge 1$. Then $\gamma_{\mathrm{gr}}^2(P_m \Box P_n) = mn - 1$.
- **Note**: When $n = 1$ and $m \ge 2$, the graph $P_m \Box P_1$ is isomorphic to the path
  $P_m$, whose two endpoints have degree $1$, so $\delta(P_m \Box P_1) = 1 < 2$ (violating the
  standing Section 1 requirement $\delta(G) \ge k = 2$). Moreover, ordering all $m$ vertices along
  the path $[(0, 0), (1, 0), \dots, (m - 1, 0)]$ yields a valid $2$-Grundy dominating sequence
  of length $m$: each $(i, 0)$ with $i < m - 1$ $1$-footprints $(i + 1, 0)$, and $(m - 1, 0)$
  $2$-footprints itself because only $(m - 2, 0)$ precedes it in $N[(m - 1, 0)]$. Hence
  $\gamma_{\mathrm{gr}}^2(P_m \Box P_1) = m \ne m \cdot 1 - 1$ for every $m \ge 2$.
- **Counterexample and formalization**:
  - Minimal counterexample at $m = 2, n = 1$: `Papers.arxiv_2212_09861.grid_two_one_counterexample`
    and `Papers.arxiv_2212_09861.not_claimedThmGridStatement` in [`Errata.lean`](Papers/arxiv_2212_09861/Errata.lean)
    prove $\delta(P_2 \Box P_1) = 1$ and $\gamma_{\mathrm{gr}}^2(P_2 \Box P_1) = 2 \ne 1$.
  - General $n = 1$ formula: `Papers.arxiv_2212_09861.kGrundyDominationNumber_two_grid_n_eq_one`
    proves $\gamma_{\mathrm{gr}}^2(P_m \Box P_1) = m$.
  - Amended theorem: `Papers.arxiv_2212_09861.thm_grid` in [`Grid.lean`](Papers/arxiv_2212_09861/Grid.lean) strengthens
    the hypothesis to $m \ge 2$ and $n \ge 2$, where $\delta(P_m \Box P_n) = 2$ and
    $\gamma_{\mathrm{gr}}^2(P_m \Box P_n) = mn - 1$ hold. (Corollary 4.11,
    $\gamma_{\mathrm{gr}}^{L, 2}(P_m \Box P_n) = mn$, remains true for all $m, n \in \mathbb{N}$
    and is proved in full generality as `cor_lgrid_all`.)

### 2. Conjecture 3.2 ($k$-Forcing Equality Conjecture)

- **Source statement**: In Section 3, after proving $\gamma_{\mathrm{gr}}^{Z, k}(G) \ge n - F_k(G)$
  (Theorem 3.1), Conjecture 3.2 states:
  > Let $G = (V, E)$ with $|V(G)| = n$. Then, $\gamma_{\mathrm{gr}}^{Z, k}(G) = n - F_k(G)$.
- **Note**: While equality holds at $k = 1$ for every finite graph
  ($\gamma_{\mathrm{gr}}^Z(G) + Z(G) = |V(G)|$; Brešar et al., 2017), it fails for $k \ge 2$ even
  for finite connected graphs satisfying the standing minimum-degree assumption
  $1 \le k \le \delta(G)$.
- **Counterexamples**:
  - **Connected counterexample satisfying $\delta(G) = 2 \ge k$**: let $G_6$ (`errataSec3Graph` on
    `Fin 6`) be the $6$-vertex graph obtained from $K_{2, 4}$ (parts $\{0, 1\}$ and $\{2, 3, 4, 5\}$)
    by adding the single edge $\{2, 3\}$. Then $G_6$ is connected with $\delta(G_6) = 2$ (attained
    at vertices $4$ and $5$). At $k = 2$, no singleton $2$-forces any new vertices beyond its
    component while $\{4, 5\}$ $2$-forces $\{0, 1\}$ via $4$ and then $\{2, 3\}$ via $0$, so
    $F_2(G_6) = 2$. Meanwhile, $(2, 4, 3, 0, 1)$ is a valid $2$-$Z$-Grundy dominating sequence
    (footprinted by $(0, 1, 2, 5, 5)$), so $\gamma_{\mathrm{gr}}^{Z, 2}(G_6) = 5 > 4 = 6 - 2$.
    Verified in `Papers.arxiv_2212_09861.errataSec3Graph_strict_ineq` and
    `Papers.arxiv_2212_09861.not_sec3KForcingEqualityStandingConjecture` in
    [`Errata.lean`](Papers/arxiv_2212_09861/Errata.lean).
  - **Smaller unrestricted counterexample ($\delta(P_3) = 1 < 2$)**: on the path $P_3$ with vertices
    $0, 1, 2$, $\{1\}$ $2$-forces $\{0, 2\}$ so $F_2(P_3) = 1$, whereas $(0, 2, 1)$ is a
    $2$-$Z$-sequence of length $3 > 2 = 3 - 1$ (`pathGraph_three_sec3_counterexample` and
    `not_sec3KForcingEqualityUnrestricted`).

### 3. Section 5 Cross-Reference Note

- In Section 5, the text remarks in passing that Corollary 4.11 states
  $\gamma_{\mathrm{gr}}^{L, 2}(P_m \Box P_n) = mn - 1$; Corollary 4.11 itself
  actually states $\gamma_{\mathrm{gr}}^{L, 2}(P_m \Box P_n) = mn$ (whereas Theorem 4.10
  gives $\gamma_{\mathrm{gr}}^2(P_m \Box P_n) = mn - 1$).

## Source & Attribution

- **Title**: *Extending Grundy domination to $k$-Grundy domination*
- **Author(s)**: Rebekah Herrman, Stephen G. Z. Smith
- **Copyright**: Copyright © 2022 Rebekah Herrman, Stephen G. Z. Smith (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.09861 (`arXiv:2212.09861v1`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Formalized scope**: Every definition, construction, lemma, proposition, theorem, corollary,
  conjecture, and open problem in the compiled LaTeX source (`arXiv:2212.09861v1`,
  including the inline TikZ graph in Figure 1) is formalized under standard Lean
  axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms.
- **Canonical shared carriers**: Graph invariants and constructions are stated directly on shared
  `SimpleGraph` carriers (`SimpleGraph.kGrundyDominationNumber`,
  `SimpleGraph.kLGrundyDominationNumber`, `SimpleGraph.kZGrundyDominationNumber`,
  `SimpleGraph.kTGrundyDominationNumber`, `SimpleGraph.kForcingNumber`, `SimpleGraph.boxProd`,
  `SimpleGraph.pathGraph`, `SimpleGraph.cycleGraph`, `SimpleGraph.completeBipartiteGraph`,
  `SimpleGraph.hypercubeGraph`, `Combinatorics.Grid.rectGridGraph`,
  `Combinatorics.Grid.triangulatedGridGraph`, and `Combinatorics.Grid.gridGraphZ2`).
- **Statement discrepancies**: Two compiled statements in the manuscript require side-condition
  refinements (Theorem 4.10 at $n = 1$, and Conjecture 3.2 for $k \ge 2$). Both are documented
  with machine-checked counterexamples in `## Formalization Notes` and [`Errata.lean`](Papers/arxiv_2212_09861/Errata.lean).

## Module Overview

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| [`DegreeBounds.lean`](Papers/arxiv_2212_09861/DegreeBounds.lean) | Section 2 | `thm_degreeL`, `prop_mono_k`, `prop_comparison`, `cor_degreebound`, tightness & sharpness witnesses |
| [`TightExamples.lean`](Papers/arxiv_2212_09861/TightExamples.lean) | Section 2 (tightness & $\delta = k$) | `tightExampleFig1`, `tightTreePairGraph`, `tightTreePairGraph_three_iso_tightExampleFig1`, `thm_degreeL_necessary_delta_eq_k`, `minDegree_eq_k_not_sufficient` |
| [`KForcing.lean`](Papers/arxiv_2212_09861/KForcing.lean) | Section 3 | `isKForcingSeq_of_perm_batches`, `isKZGrundySeq_reverse_flatMap_snd_of_perm`, `thm_relation_to_kforcing`, $K_4$/$C_4$ equality & $P_3$ strictness witnesses |
| [`CyclesComplete.lean`](Papers/arxiv_2212_09861/CyclesComplete.lean) | Subsections 4.1–4.2 | `thm_cycles_two` ($C_n$ at $k = 2$, $n \ge 3$), `thm_complete_graphs` ($K_n$, $1 \le k \le n - 1$), boundary sharpness |
| [`Bipartite.lean`](Papers/arxiv_2212_09861/Bipartite.lean) | Subsection 4.3 | `minDegree_completeBipartiteGraph`, `thm_complete_bipartite` ($K_{m, n}$, $1 \le k \le n \le m$), comparison-tightness witnesses |
| [`Hypercube.lean`](Papers/arxiv_2212_09861/Hypercube.lean) | Subsection 4.4 | `standardPattern`, `lem_standardPattern_isKLGrundySeq`, `thm_Lcube`, `lem_dregular`, `prop_Lcube_sub_one_sub_two`, `thm_Lcube_upper` |
| [`Grid.lean`](Papers/arxiv_2212_09861/Grid.lean) | Subsection 4.5 | `minDegree_pathGraph_boxProd`, `thm_grid` (repaired for $m, n \ge 2$), `thm_grid_rectGridGraph`, `kGrundyDominationNumber_two_grid_n_eq_one`, `cor_lgrid`, `cor_lgrid_all` |
| [`Conjectures.lean`](Papers/arxiv_2212_09861/Conjectures.lean) | Section 3, Subsection 4.4 & Section 5 | `sec3_kforcing_conjecture_status`, `HypercubeKLGrundyConjecture` (Conjecture 4.9) + resolved cases, `z2RectSubgrid`, `gridAsymptoticUpperDensity`, `triangulatedGridGraph_two_two_kGrundyDominationNumber`, `IsKLGrundyFullOrder`, `KLGrundyBoxProductQuestion`, `not_kLGrundyBoxProductQuestion` |
| [`Errata.lean`](Papers/arxiv_2212_09861/Errata.lean) | Formalization notes verification | `ClaimedThmGridStatement`, `not_claimedThmGridStatement`, `errataSec3Graph`, `not_sec3KForcingEqualityStandingConjecture`, `not_sec3KForcingEqualityUnrestricted` |
