# Statistical Shape Analysis of Shape Graphs with Applications to Retinal Blood-Vessel Networks

Lean 4 formalization of the mathematical theory of:

* **Authors**: Aditi Basu Bal, Xiaoyang Guo, Tom Needham, and Anuj Srivastava
* **Title**: *Statistical Shape Analysis of Shape Graphs with Applications to Retinal Blood-Vessel Networks*
* **arXiv**: `arXiv:2211.15514v1` (2022), https://arxiv.org/abs/2211.15514

## Scope

All mathematical definitions, constructions, propositions, lemmas, and theorems in the paper
(Sections 2–4 and Appendix A) are formalized in `namespace Papers.arxiv_2211_15514` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Minor source discrepancies in
Theorem 1(2), the Appendix A Case (a) threshold, and the weighted Laplacian inverse notation
($Q^{-1}$ vs. Moore–Penrose pseudoinverse $Q^+$) are documented with formal counterexamples and
adjusted formulations in `## Formalization Notes`. Empirical retina image preprocessing and benchmark visualizations on
the STARE and DRIVE databases (Section 1 data pipeline and empirical plots in Sections 2.4.5, 3,
and 4) are experimental illustrations and are not part of the formal theorem inventory.

## Section-to-Module Mapping

| Source Section (`arXiv:2211.15514v1`) | Lean 4 Module | Key Formalized Declarations |
|:--- |:--- |:--- |
| Section 2 (intro) & shared carriers: Planar shape graphs in $\mathbb{R}^2$, attributed graphs, weighted shapes | `Papers/arxiv_2211_15514/Defs.lean` | `PlanarPoint`, `PlanarCurveEdge`, `PlanarCurveEdge.arcLength`, `PlanarCurveEdge.norm_endPoint_sub_startPoint_le_arcLength`, `PlanarCurveEdge.arcLength_eq_integral_norm_srvCurve_sq`, `PlanarShapeGraph`, `twoBranchPlanarShapeGraph`, `AdjacencyFun`, `NodeAttributedGraph`, `SubsetQuotient`, `WeightedShape`, `WeightedShape.shapeOrDefault`, `WeightedShapeGraph`, `ExtendedPlanarPoint` |
| Sections 2.1–2.2: Metric space of attributed graphs (Eqs. 1–3), SRVF model, reparameterization group $\Gamma$, $d_{\mathrm{SRV}}$, and deletion sensitivity | `Papers/arxiv_2211_15514/AttributedGraph.lean` | `dist_adjacencyFun_eq`, `isGeodesicSegment_adjacencyFun`, `isGeodesicSpace_adjacencyFun`, `edgeMatchCost`, `edgeGraphMatchDist`, `graphMatchCost`, `dGraph`, `dGraph_triangle`, `srvfFromVelocity`, `srvf`, `UnitIntervalDiffeo`, `quadUnitIntervalDiffeo`, `srvfAction`, `srvf_comp_eq_srvfAction`, `integral_norm_srvfAction_sub_sq`, `srvfDist`, `srvfDist_srvf_zero_eq_sqrt_arcLength`, `ContinuousSRVF`, `ContinuousSRVFShape`, `dist_adjacencyFun_singleEdge_delete_planarCurveEdge` |
| Section 2.3 & Appendix A: Quotient metric space $X/Y$ (Prop. 1), weighted shapes $\mathcal{W}$ (Eq. 4), Theorem 1, Cases (a)–(d), and formalization notes counterexamples | `Papers/arxiv_2211_15514/WeightedShapeSpace.lean` | `quotientMetricDist`, `prop_quotient_metric`, `hatWeightedDist`, `isClosed_zeroWeightSlice`, `infDist_zeroWeightSlice_eq`, `weightedShapeDist`, `weightedShapeMetricSpace`, `WeightedShapeWith`, `case_a_linear_weight_ineq`, `isGeodesicSegment_weightedShape_case_a`, `isGeodesicSegment_weightedShape_case_b`, `isGeodesicSegment_weightedShape_to_zero`, `isGeodesicSegment_weightedShape_from_zero`, `isGeodesicSegment_weightedShape_zero_zero`, `thm_metric_isGeodesicSpace`, `thm_metric_part1_exists`, `thm_metric_part1`, `thm_metric_part1_of_one_le_weight`, `thm_metric_part1_threshold_counterexample`, `thm_metric_part2`, `thm_metric_part2_unit_weight`, `thm_metric_part2_counterexample_of_ne_one`, `thm_metric_part3` |
| Section 2.4: Null-node padding, QAP & canonical affinity matrices $K$, extended node divergence $D$, planar weighting schemes, and sparse complexity | `Papers/arxiv_2211_15514/Registration.lean` | `padWeightedAdjSum`, `padNodeFeatSum`, `padWeightedAdjSubset`, `padNodeFeatSubset`, `extendedNodeDist`, `extendedNodeDist_triangle_of_dist_le_two_mul`, `extendedNodeDist_not_triangle_of_two_mul_lt`, `weightedShapeGraphDist`, `weightedShapeGraphDist_triangle`, `qapObjective`, `qapObjective_permMatrix_eq_sum`, `canonicalEdgeAffinityMatrix`, `canonicalAugmentedAffinityMatrix`, `qapObjective_canonicalAugmentedAffinityMatrix_eq_edge_add_node_of_no_selfLoops`, `PlanarShapeGraph.toBinaryWeightedShapeGraph`, `PlanarShapeGraph.toLengthWeightedShapeGraph`, `twoBranchPlanarShapeGraph_weighted_witness`, `weightedShapeWith_continuousSRVFShape_dist_eq_zero_iff`, `totalGraphMatchOps`, `totalGraphMatchOps_sparse_le` |
| Sections 3.1–3.3: Internal node metrics ($d^G_{\mathrm{euc}}$, $d^G_{\mathrm{geo}}$, $d^G_{\mathrm{eff}}$), Laplacian singularity, and $d^G_{\mathrm{eff}} \le d^G_{\mathrm{geo}}$ | `Papers/arxiv_2211_15514/InternalMetrics.lean` | `internalEuclideanDist`, `walkLength`, `walkLength_bypass_le`, `internalGeodesicDist`, `exists_isPath_walkLength_eq_internalGeodesicDist`, `internalEuclideanDist_le_internalGeodesicDist`, `PlanarShapeGraph.simpleGraph`, `PlanarShapeGraph.edgeArcLength`, `shapeResistorNetwork`, `graphLaplacian`, `graphLaplacian_det_eq_zero`, `not_isUnit_graphLaplacian`, `internalEffectiveResistance`, `internalEffectiveResistance_eq_quadraticForm`, `internalEffectiveResistance_triangle`, `internalEffectiveResistance_le_internalGeodesicDist`, `twoBranchPlanarShapeGraph_metrics_witness`, `triangle_effectiveResistance_lt_geodesic_witness` |
| Section 3.4 & Section 4: Complete-linkage dendrogram cuts, multiscale representation $G^h$ (Karcher mean & 2D similarity alignment), resolution matching, Fréchet mean, Algorithm 1, TPCA Gram matrix, and pairwise distance matrix | `Papers/arxiv_2211_15514/MultiscaleAndStatistics.lean` | `dendrogramCluster`, `dendrogramCluster_isClusterPartition`, `dendrogramCluster_diam_le`, `dendrogramMultiscaleNodeFeat`, `dendrogramMultiscaleWeightedShapeGraph`, `dendrogramMultiscale_twoBranch_witness`, `multiscaleNodeFeat`, `multiscaleNodeFeat_clusterWCSS_le`, `multiscaleNodeFeat_partitionWCSS_le`, `IsInterclusterKarcherMean`, `isInterclusterKarcherMean_iff_mem_empiricalFrechetMeanSet`, `planarSimilarity`, `PlanarCurveEdge.alignEndpoints`, `PlanarCurveEdge.alignEndpoints_arcLength`, `multiscaleAdj`, `IsKarcherMultiscaleAdj`, `resolutionMatchedDist`, `resolutionMatchedDist_le_fullResolution`, `shapeGraphFrechetObjective`, `IsShapeGraphFrechetMean`, `isShapeGraphFrechetMean_iff_mem_empiricalFrechetMeanSet`, `algoMeanObjective_registrationStep_le`, `sampleMeanAlignedGraph`, `shootingVectorAdj`, `shootingVectorNode`, `algoMeanObjective_meanStep_le`, `shapeGraphFrechetObjective_algoMeanStep_le`, `tpcaGramMatrix`, `tpcaGramMatrix_psd`, `tpcaGramMatrix_trace_eq_algoMeanObjective`, `pairwiseGraphDistMatrix`, `pairwiseGraphDistMatrix_triangle` |

## Formalization Notes

The notes below record minor mathematical discrepancies observed while formalizing:

* Aditi Basu Bal, Xiaoyang Guo, Tom Needham, and Anuj Srivastava,
  *Statistical Shape Analysis of Shape Graphs with Applications to Retinal Blood-Vessel Networks*,
  `arXiv:2211.15514v1` (2022).

---

### 1. Theorem 1, Item (2): Missing Factor of $w_0$ in $d_\eta(([q_0], w_0), ([q_1], 0))$

* **Location in `arXiv:2211.15514v1`**: Section 2.3, Theorem 1, item (2) (`main.tex` line 315).
* **Printed statement**:
  > "2. If $w_0 > 0$ then $d_\eta(([q_0], w_0), ([q_1], 0)) = \eta$ and a geodesic joining
  > $([q_0], w_0)$ to $([q_1], 0)$ is given by $([q_u], w_u)$, where $[q_u]$ is constantly $[q_0]$
  > (utilizing the equivalence $([q_1], 0) \sim ([q_0], 0)$) and $w_u$ is a linear interpolation
  > from $w_0$ to $0$;"
* **Note**:
  By Equation (4) (, `main.tex` line 307),
  $$d_\eta(([q_0], w_0), ([q_1], 0)) = \min\{d_{\mathrm{SRV}}([q_0], [q_1]) + \eta |w_0 - 0|,\, \eta(w_0 + 0)\} = \eta w_0,$$
  which also matches the slice-distance formula
  $\hat{d}_\eta(([q], w), \mathcal{S} \times \{0\}) = \eta w$ calculated in Appendix A (`main.tex`
  line 661). The printed value $\eta$ holds under the unit-weight convention $w_0 = 1$ (discussed
  on `main.tex` line 300), whereas for general $w_0 > 0$ the distance is $\eta w_0$.
* **Formalized statements and counterexample (`Papers/arxiv_2211_15514/WeightedShapeSpace.lean`)**:
  * Repaired general theorem: `Papers.arxiv_2211_15514.thm_metric_part2` proves
    `weightedShapeDist η (mkWeightedShape q₀ w₀) (mkWeightedShape q₁ 0) = η * (w₀ : ℝ)` together
    with the geodesic segment property.
  * Unit-weight specialization: `Papers.arxiv_2211_15514.thm_metric_part2_unit_weight` proves
    `weightedShapeDist η (mkWeightedShape q₀ 1) (mkWeightedShape q₁ 0) = η`.
  * General counterexample for $w_0 \neq 1$:
    `Papers.arxiv_2211_15514.thm_metric_part2_counterexample_of_ne_one` proves that for any
    $\eta > 0$, shapes $q_0, q_1$, and weight $w_0 \neq 1$,
    `weightedShapeDist η (mkWeightedShape q₀ w₀) (mkWeightedShape q₁ 0) = η * (w₀ : ℝ) ≠ η`,
    instantiated concretely on `PlanarPoint` with $w_0 = 2, \eta = 1$ in
    `Papers.arxiv_2211_15514.thm_metric_part2_counterexample_planar`.

---

### 2. Appendix A, Proof of Theorem 1, Item (1): Threshold $\eta \ge \frac{1}{2} d_{\mathrm{SRV}}([q_0], [q_1])$ Requires $w_0, w_1 \ge 1$

* **Location in `arXiv:2211.15514v1`**: Appendix A, proof of Theorem 1, item (1) (`main.tex`
  line 722).
* **Printed argument**:
  > "1. When $\eta \ge \frac{1}{2} d_{\mathrm{SRV}}([q_0], [q_1])$, we are in the situation of
  > case (a) above, so the claim follows."
* **Note**:
  Case (a) holds if and only if
  $$d_{\mathrm{SRV}}([q_0], [q_1]) + \eta |w_0 - w_1| \le \eta(w_0 + w_1).$$
  Since $(w_0 + w_1) - |w_0 - w_1| = 2 \min(w_0, w_1)$, the exact threshold for general positive
  weights $w_0, w_1 > 0$ is
  $$\eta \ge \frac{d_{\mathrm{SRV}}([q_0], [q_1])}{2 \min(w_0, w_1)}.$$
  This validates the existential statement of Theorem 1, item (1) ("for sufficiently large $\eta$",
  formalized in `Papers.arxiv_2211_15514.thm_metric_part1_exists`), and reduces to
  $\eta \ge \frac{1}{2} d_{\mathrm{SRV}}([q_0], [q_1])$ whenever $w_0, w_1 \ge 1$ (in particular,
  under the binary unit-weight convention $w_0 = w_1 = 1$), whereas
  $\eta = \frac{1}{2} d_{\mathrm{SRV}}([q_0], [q_1])$ is strictly below the Case (a) threshold
  whenever $\min(w_0, w_1) < 1$ and $d_{\mathrm{SRV}}([q_0], [q_1]) > 0$.
* **Formalized statements and counterexample (`Papers/arxiv_2211_15514/WeightedShapeSpace.lean`)**:
  * Verbatim existential theorem: `Papers.arxiv_2211_15514.thm_metric_part1_exists`.
  * Repaired general theorem: `Papers.arxiv_2211_15514.thm_metric_part1` proves Theorem 1(1)
    under the sharp threshold `dist q₀ q₁ / (2 * min (w₀ : ℝ) (w₁ : ℝ)) ≤ η`.
  * Specialization for weights $\ge 1$:
    `Papers.arxiv_2211_15514.thm_metric_part1_of_one_le_weight` and
    `Papers.arxiv_2211_15514.thm_metric_part1_of_max_dist_le` prove the paper's threshold
    `dist q₀ q₁ / 2 ≤ η` and triangle-inequality corollary whenever `1 ≤ w₀` and `1 ≤ w₁`.
  * General counterexample when $\min(w_0, w_1) < 1$:
    `Papers.arxiv_2211_15514.thm_metric_part1_threshold_counterexample` proves that for any
    $q_0, q_1$ with $d(q_0, q_1) > 0$ and $\min(w_0, w_1) < 1$, the choice
    $\eta = d(q_0, q_1) / 2$ strictly realizes the apex branch $\eta (w_0 + w_1)$ rather than
    $d(q_0, q_1) + \eta |w_0 - w_1|$, instantiated concretely on `PlanarPoint` in
    `Papers.arxiv_2211_15514.thm_metric_part1_threshold_counterexample_planar`.

---

### 3. Section 3, Item (3): Weighted Graph Laplacian $Q = S - W$ Is Singular ($Q^{-1}$ Must Be Read as Moore–Penrose Pseudoinverse $Q^+$)

* **Location in `arXiv:2211.15514v1`**: Section 3, item (3) (`main.tex` lines 466–468).
* **Printed formula**:
  > "$d^G_{\mathrm{eff}}(v_i, v_j) = (\mathbf{e}_i - \mathbf{e}_j)^T Q^{-1} (\mathbf{e}_i - \mathbf{e}_j)$,
  > where ... $Q^{-1}$ is the inverse of the weighted Laplacian $Q$ given by $Q = S - W$ where
  > $W$ is the matrix whose element $w_{ij}$ is the reciprocal of the length of the edge
  > connecting nodes $v_i$ and $v_j$ if they are connected and $0$ otherwise and $S$ is the
  > diagonal matrix of strengths $S_{ii} = \sum_{j=1}^n w_{ij}$."
* **Note**:
  Every row of $Q = S - W$ sums to zero, so $Q \mathbf{1} = \mathbf{0}$ and therefore $\det Q = 0$
  on every nonempty finite vertex set $V$. Consequently $Q$ never admits an ordinary matrix
  inverse $Q^{-1}$; the standard definition of effective graph resistance (Ellens et al., 2011)
  uses the Moore–Penrose pseudoinverse $Q^+$ instead.
* **Formalized statements (`Papers/arxiv_2211_15514/InternalMetrics.lean`)**:
  * Singularity of $Q$: `Papers.arxiv_2211_15514.graphLaplacian_mulVec_ones`,
    `Papers.arxiv_2211_15514.graphLaplacian_det_eq_zero`, and
    `Papers.arxiv_2211_15514.not_isUnit_graphLaplacian` prove $Q \mathbf{1} = 0$, $\det Q = 0$,
    and $\neg \mathrm{IsUnit}(Q)$ for every nonempty finite resistor network.
  * Repaired Moore–Penrose formula and equivalence:
    `Papers.arxiv_2211_15514.internalEffectiveResistance_eq_quadraticForm` proves
    $d^G_{\mathrm{eff}}(u, v) = (\mathbf{e}_u - \mathbf{e}_v)^T Q^+ (\mathbf{e}_u - \mathbf{e}_v)$
    using `Matrix.hermitianPseudoInverse`, together with variational equivalence
    (`internalEffectiveResistance_eq_variational`), metric axioms
    (`internalEffectiveResistance_triangle_of_connected`,
    `internalEffectiveResistance_eq_zero_iff`), the geodesic upper bound
    (`internalEffectiveResistance_le_internalGeodesicDist`), and concrete witnesses
    (`twoBranchPlanarShapeGraph_metrics_witness`, `triangle_effectiveResistance_lt_geodesic_witness`).

## Source & Attribution

- **Title**: *Statistical Shape Analysis of Shape Graphs with Applications to Retinal Blood-Vessel Networks*
- **Author(s)**: Aditi Basu Bal, Xiaoyang Guo, Tom Needham, Anuj Srivastava
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2211.15514 (`arXiv:2211.15514v1`); arXiv stat.ME (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
