# Topological Data Analysis of Truncated Contagion Maps

Formalization in Lean 4 of Florian Klimm, *"Topological data analysis of truncated contagion maps"*, `arXiv:2203.01720v1` (DOI: `10.1063/5.0090114`).

## Formalization Notes

The notes below record two mathematical discrepancies identified during the Lean 4 formalization of Florian Klimm, *"Topological data analysis of truncated contagion maps"*, `arXiv:2203.01720v1` (`topologicalAnalysisTruncated.tex`). Each item cites the exact location in the compiled source, explains the mathematical issue, and points to the formal counterexamples and amended statements in the repository.

---

### 1. Undirected Non-Geometric Edge Count in $\mathrm{NRL}(N, d^{(G)}, d^{(NG)})$

- **Source location**: `arXiv:2203.01720v1` (`topologicalAnalysisTruncated.tex`, Section II.A, line 140).
- **Compiled source statement**:
  > *"Third, we construct $N\times d^{(NG)}$ non-geometric edges uniformly at random such that each node is has [sic] exactly $d^{(NG)}$ non-geometric edges. In practice, the non-geometric edges are constructed with \emph{stub-matching}: We create a list of stubs that contains each node exactly $d^{(NG)}$ times. Then we construct edges iteratively by drawing without replacement uniformly at random from this list while rejecting self-edges or parallel edges."*
- **Note**:
  A stub multiset containing each of the $N$ vertices with multiplicity $d^{(NG)}$ has total cardinality $N \cdot d^{(NG)}$ (`stubMultiset`). Because each undirected simple edge pairs two stubs, the handshaking lemma implies that every simple $d^{(NG)}$-regular graph $G^{(NG)}$ on $N$ vertices has exactly $(N \cdot d^{(NG)}) / 2$ undirected edges rather than $N \cdot d^{(NG)}$ whenever $N > 0$ and $d^{(NG)} > 0$ (and no $d^{(NG)}$-regular simple graph exists when $N \cdot d^{(NG)}$ is odd). In particular, for the benchmark network $\mathrm{NRL}(50, 2, 2)$ in Figure 2, pairing $50 \times 2 = 100$ stubs yields $(50 \times 2) / 2 = 50$ undirected non-geometric edges (and $50 + 50 = 100$ total undirected edges), rather than $50 \times 2 = 100$ non-geometric edges.
- **Formalization & counterexamples** (`Papers/arxiv_2203_01720/NoisyGeometricNetworks.lean`):
  - `card_stubMultiset_eq_mul`: `(stubMultiset N d_NG).card = N * d_NG`.
  - `two_mul_card_edgeFinset_of_isRegularOfDegree` and `card_edgeFinset_of_isRegularOfDegree`: for any $d^{(NG)}$-regular simple graph `G_NG` on `Fin N`, `G_NG.edgeFinset.card = (N * d_NG) / 2`.
  - `not_exists_regular_card_edgeFinset_eq_mul`: for all `0 < N` and `0 < d_NG`, there exists no $d^{(NG)}$-regular simple graph on `Fin N` with `N * d_NG` edges.
  - `not_exists_regular_card_edgeFinset_fin_fifty_two`: concrete counterexample at $(N, d^{(NG)}) = (50, 2)$ showing no $2$-regular simple graph on `Fin 50` has $50 \times 2 = 100$ edges.
  - `card_edgeFinset_chordJumpGraph_fifty` and `card_edgeFinset_noisyRingLatticeFifty`: explicit realization `noisyRingLatticeFifty` of $\mathrm{NRL}(50, 2, 2)$ with $50$ non-geometric edges and $100$ total undirected edges.

---

### 2. Symmetric Contagion Matrix $\mathbf{X}_{\mathrm{symmetric}} = \mathbf{X} + \mathbf{X}^\top$ as a Semimetric

- **Source location**: `arXiv:2203.01720v1` (`topologicalAnalysisTruncated.tex`, Section II.C, line 162, and Section II.D, line 226).
- **Compiled source statements**:
  - Section II.C, line 162: *"To study an embedding that defines a semimetric, we investigate the symmetric contagion map $\mathbf{X}_{\text{symmetric}} = \mathbf{X} + \mathbf{X}^\top$."*
  - Section II.D, line 226: *"As for full contagion maps, we study exclusively the symmetric contagion maps $\mathbf{X}_{\text{symmetric}} = \mathbf{X} + \mathbf{X}^\top$ such that we obtain a semimetric."*
- **Note**:
  Under cluster seeding, the contagion seeded at node $j$ initializes $S_j = \{j\} \cup \mathcal{N}(j)$ as active at $t = 0$. Consequently, every neighbor $i \in \mathcal{N}(j)$ has activation time $a_j^{(i)} = 0$, so $x_j^{(i)} = 0$ for every truncation parameter $s \ge 0$ (and symmetrically $x_i^{(j)} = 0$). Whenever $\{i, j\} \in E(G)$ is an edge of $G$, the off-diagonal entry
  $$(\mathbf{X}_{\mathrm{symmetric}})_{i, j} = x_j^{(i)} + x_i^{(j)} = 0 + 0 = 0$$
  vanishes even though $i \neq j$. Therefore, $\mathbf{X} + \mathbf{X}^\top$ satisfies nonnegativity, diagonal vanishing ($d(i, i) = 0$), and symmetry ($d(i, j) = d(j, i)$)—making it a symmetric premetric—but fails the identity of indiscernibles ($d(i, j) = 0 \iff i = j$) required of a semimetric (`Metric.IsSemimetric`) whenever $G$ contains at least one edge. Moreover, $\mathbf{X} + \mathbf{X}^\top$ fails the triangle inequality whenever $G$ has an induced path of length $2$ (i.e., whenever $G$ is not a cluster graph). By contrast, endowing $V$ with the Euclidean distance between the rows $\mathbf{x}^{(i)} \in \mathbb{R}^V$ of $\mathbf{X}$ (as used in Section II.E for Vietoris–Rips persistence) defines a genuine pseudometric (`PseudoMetricSpace V`).
- **Formalization & counterexamples** (`Papers/arxiv_2203_01720/ContagionMaps.lean`):
  - `isSymmetricPremetric_symmTruncatedContagionDist` and `isSymmetricPremetric_symmFullContagionDist`: $\mathbf{X} + \mathbf{X}^\top$ is always a symmetric premetric (`IsSymmetricPremetric`).
  - `isSemimetric_symmTruncatedContagionDist_iff`: for $0 \le T$ and $0 < s$, `symmTruncatedContagionDist G T s` satisfies `Metric.IsSemimetric` if and only if $G = \bot$ is edgeless.
  - `not_isSemimetric_symmTruncatedContagionDist_ringLattice_fifty`: concrete counterexample on the geometric ring lattice `ringLattice 50 1` ($N = 50, d^{(G)} = 2$) showing `symmTruncatedContagionDist (ringLattice 50 1) T s` is not a semimetric because vertices $0 \neq 1$ are adjacent and hence at distance $0$.
  - `symmTruncatedContagionDist_triangle_iff`: for $0 \le T$ and $0 < s$, `symmTruncatedContagionDist G T s` satisfies the triangle inequality if and only if $G$ is a cluster graph.
  - `not_triangle_symmTruncatedContagionDist_ringLattice_fifty`: concrete counterexample on `ringLattice 50 1` showing failure of the triangle inequality on $(0, 1, 2)$ for every $0 \le T$ and $0 < s$.
  - `truncatedContagionPseudoMetric`: repaired `PseudoMetricSpace V` obtained by pulling back the Euclidean metric on $\mathbb{R}^V$ along the row embedding $i \mapsto \mathbf{x}^{(i)}$.

## Source & Attribution

- **Title**: *Topological data analysis of truncated contagion maps*
- **Author(s)**: Florian Klimm
- **Copyright**: Copyright © 2022 Florian Klimm (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.01720 (`arXiv:2203.01720v1`); DOI: https://doi.org/10.1063/5.0090114; *Chaos: An Interdisciplinary Journal of Nonlinear Science* (AIP Publishing)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

All definitions, mathematical structures, theorems, and counterexamples in this formalization are verified in Lean 4 (`namespace Papers.arxiv_2203_01720`) strictly under the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no additional axioms and no unproven placeholders.

The formalization covers the mathematical theory across Sections I–VI of `arXiv:2203.01720v1`:

1. **Noisy geometric networks and noisy ring lattices $\mathrm{NRL}(N, d^{(G)}, d^{(NG)})$** (Section II.A, Figure 2): general noisy geometric graphs `SimpleGraph.geometricGraph w r ⊔ G_NG`, uniform unit-circle embeddings $\mathbf{w}^{(i)} = (\cos(2\pi i/N), \sin(2\pi i/N)) \in \mathcal{M} = S^1 \subset \mathbb{R}^2$, exact chord-distance identity $\|\mathbf{w}^{(i)} - \mathbf{w}^{(j)}\|_2 = 2\sin(\pi\,d_{\mathrm{cyc}}(i, j)/N)$, geometric realization of `ringLattice N k` for $2k < N$, stub-matching multisets, handshaking edge counts, deterministic chord-jump realizations for $(N, d^{(G)}, d^{(NG)}) \in \{(50, 2, 2), (400, 6, 2)\}$, and the noisiness ratio $\alpha = d^{(NG)} / d^{(G)}$.
2. **Synchronous homogeneous Watts threshold model (WTM)** (Sections II.B, II.C, III, Figure 4): one-step update operator `wtmStep`, cumulative active set `wtmActiveSet`, monotonicity in time and seed set, antitonicity in threshold $T$, steady-state convergence in at most $N - 1$ steps for $0 \le T$, exact extended-natural activation times `wtmActivationTime : ℕ∞` bounded above by $N - 1 < 2N$, sharp attainment on `SimpleGraph.pathGraph (N + 1)`, normalized contagion fraction $q(t) \in [0, 1]$, global cascade time, and disjoint geometric/non-geometric activating-edge decomposition.
3. **Full and truncated contagion maps** (Sections II.C, II.D, Equation (1), Algorithms 1–2): cluster seeding $S_j = \{j\} \cup \mathcal{N}(j)$, full contagion matrix $\mathbf{X}$ with non-activation sentinel $2N$, truncated contagion matrix with cutoff $s$ and sentinel $2s$ (Equation (1)), bounded step iteration matching Algorithm 2 (`wtmBoundedActivationTime`), exact specialization at $s = N$ and upon early steady state or global cascade, characterization of when $\mathbf{X} + \mathbf{X}^\top$ is a symmetric premetric, semimetric, or satisfies the triangle inequality, induced Euclidean `PseudoMetricSpace` on rows $\mathbf{x}^{(i)} \in \mathbb{R}^V$, and closed-form contagion maps on `ringLattice N 1`.
4. **Bifurcation regimes, WFP/ANC dynamics, and computational complexity** (Sections III, V, VI, Equations (4)–(5), Figures 3, 4, 7): critical thresholds $T^{(\mathrm{WFP})} = 1/(2 + 2\alpha)$ and $T^{(\mathrm{ANC})} = \alpha/(1 + \alpha)$ intersecting at $(\alpha, T) = (1/2, 1/3)$, partition of $(T, \alpha)$-space into four contagion regimes, benchmark regime verification at $\alpha = 1/3$ for $T \in \{0.05, 0.2, 0.3, 0.45\}$, dynamical wave front propagation (WFP) and appearance of new clusters (ANC) theorems on noisy ring lattices, heuristic truncation $s^* = \lfloor N / 10 \rfloor$, work bounds $\mathcal{O}(N^2 d)$ versus $\mathcal{O}(N s d)$, and log-linear power-law scaling $\delta t = \zeta N^\gamma$.
5. **Vietoris–Rips persistent homology and ring stability** (Sections II.E, IV, Equations (2)–(3), Figures 1, 5, 6): closed Vietoris–Rips simplicial complexes $\mathrm{VR}(X, d, \alpha)$ (Equation (2)) and filtrations (Equation (3)), equivalence with clique complexes of threshold graphs, persistent homology diagrams over $\mathbb{F}_2$, unit-circle Betti number $b_1 = 1$, and 1D barcode ring stability $\Delta = l_1 - l_2$.
6. **Single-cell transcriptomics pipeline and cell-group separation** (Section VI, Figure 8): minimum-cell gene filtering (`minCells = 3`), symmetric $k$-nearest-neighbor cell-similarity graphs, sample-median cell-group separation ratio $C$, positivity and scaling properties, and a multi-stage mouse oocyte developmental witness across primordial, growing, and antral stages.
7. **End-to-end truncated contagion pipeline** (Sections I–VI, Figure 1): composition of noisy geometric networks, truncated WTM contagion embeddings, Vietoris–Rips persistent homology diagrams, ring stability $\Delta$, and cell-group separation $C$, together with full recovery at $s = N$ and joint intended-domain witnesses on `noisyRingLatticeFifty` and `noisyRingLatticeFourHundred` at $T = 0.3$.

Empirical numerical simulations and figure plots (such as Ripser timings, PCA projections, UPGMA clustering, and empirical power-law exponents $\gamma \approx 2.24, 1.79, 0.58$ from external datasets/runs) are represented via their exact mathematical definitions, symbolic scaling laws, and constructive finite witnesses.

## Section-to-Module Mapping

| Paper Section / Item | Topic | Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |:--- |
| Overview (all sections) | Umbrella module re-exporting the full formalization | `Papers/arxiv_2203_01720.lean` | Imports all 7 submodules below |
| Sec. I, Fig. 1 | Truncated contagion map & persistent homology pipeline overview | `TruncatedPipeline.lean` | `contagionPersistenceDiagram`, `fullContagionPersistenceDiagram`, `pipeline_witness_fourHundred`, `pipeline_witness_fifty` |
| Sec. II.A, Fig. 2 | Noisy geometric networks, unit circle $\mathcal{M} = S^1$, $\mathrm{NRL}(N, d^{(G)}, d^{(NG)})$, stub matching, noisiness $\alpha$ | `NoisyGeometricNetworks.lean` | `noisyGeometricGraph`, `unitCircleManifold`, `circleNodeLocation`, `dist_circleNodeLocation`, `ringLattice`, `ringLattice_eq_geometricGraph`, `IsNoisyRingLattice`, `stubMultiset`, `card_edgeFinset_of_isRegularOfDegree`, `chordJumpGraph`, `noisyRingLatticeFifty`, `noisyRingLatticeFourHundred`, `noisiness` |
| Sec. II.B | Synchronous homogeneous Watts threshold model (WTM) | `WattsThresholdModel.lean` | `activeNeighborCount`, `activatesAt`, `wtmStep`, `wtmActiveSet`, monotonicity & antitonicity lemmas |
| Sec. II.C, Alg. 1, Alg. 2 | Steady-state $N - 1$ bound, line-graph witness, cluster seeding, full contagion matrix $\mathbf{X}$ & $\mathbf{X} + \mathbf{X}^\top$ | `WattsThresholdModel.lean`, `ContagionMaps.lean` | `wtmStep_wtmActiveSet_card_sub_one`, `wtmActivationTime`, `wtmActivationTime_pathGraph_last`, `clusterSeed`, `fullContagionMatrix`, `symmFullContagionMatrix`, `fullContagionEmbedding` |
| Sec. II.D, Eq. (1) | Truncated contagion maps, cutoff $s$, $s = N$ recovery, premetric/semimetric analysis, Euclidean pseudometric | `ContagionMaps.lean` | `truncatedContagionEntry`, `truncatedContagionMatrix`, `wtmBoundedActivationTime`, `truncatedContagionMatrix_card_eq_full`, `isSymmetricPremetric_symmTruncatedContagionDist`, `isSemimetric_symmTruncatedContagionDist_iff`, `symmTruncatedContagionDist_triangle_iff`, `truncatedContagionPseudoMetric` |
| Sec. II.E, Eqs. (2)–(3) | Vietoris–Rips complexes, simplicial filtrations, barcodes, ring stability $\Delta = l_1 - l_2$ | `TopologicalDataAnalysis.lean` | `closedVietorisRipsComplex`, `closedVietorisRipsComplex_eq_cliqueComplex`, `closedVietorisRipsFunctor`, `vietorisRipsPersistenceDiagram`, `longestPersistence`, `secondLongestPersistence`, `ringStability` |
| Sec. III, Eqs. (4)–(5), Figs. 3–4 | Temporal size $q(t)$, activating edges, critical thresholds $T^{(\mathrm{WFP})}, T^{(\mathrm{ANC})}$, 4 regimes, WFP/ANC dynamics, $s^* = N/10$ | `WattsThresholdModel.lean`, `BifurcationAndComplexity.lean` | `contagionFraction`, `globalCascadeTime`, `activatingEdges`, `card_activatingEdges_sup_eq_add`, `wfpThreshold`, `ancThreshold`, `IsExclusivelyWFP`, `ringLattice_ball_subset_wtmActiveSet_of_lt_wfpThreshold`, `not_activatesAt_of_ancThreshold_le_of_disjoint_ringLattice`, `heuristicTruncation` |
| Sec. IV, Figs. 5–6 | Topological recovery of unit circle ($b_1 = 1$), ring stability on contagion embeddings, $s \to N$ limit | `TopologicalDataAnalysis.lean`, `TruncatedPipeline.lean` | `bettiNumber_unitSphere_two_one`, `bettiNumber_closedVietorisRipsComplex_unitCircleFour_mid`, `contagionPersistenceDiagram_card_eq_full`, `contagionPersistenceDiagram_eq_full_of_globalCascade` |
| Sec. V, Fig. 7 | Computational complexity $\mathcal{O}(N^2 d)$ vs. $\mathcal{O}(N s d)$ and power-law scaling $\delta t = \zeta N^\gamma$ | `BifurcationAndComplexity.lean` | `fullContagionWorkBound`, `truncatedContagionStepWork`, `truncatedContagionWorkBound`, `truncatedContagionStepWork_le_full`, `powerLawScaling`, `log_powerLawScaling` |
| Sec. VI, Fig. 8 | Single-cell gene filtering (`minCells = 3`), $k$-NN cell-similarity graph, cell-group separation $C$, mouse oocyte trajectory | `SingleCellTranscriptomics.lean`, `TruncatedPipeline.lean` | `scanpyDefaultMinCells`, `expressedGenes`, `kNearestNeighborGraph`, `cellGroupSeparation`, `one_lt_cellGroupSeparation_of_separated`, `OocyteStage`, `cellGroupSeparation_oocyteDist`, `contagionCellGroupSeparation`, `twoClusterCellGraph_separation_witness` |
