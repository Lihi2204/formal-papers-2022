# Formalization of `arXiv:2207.07261v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, algebraic flux correction (AFC) schemes,
well-balancedness, positivity-preservation, semi-discrete entropy stability, wetting-and-drying
algorithms, and analytical benchmark solutions in Hennes Hajduk and Dmitri Kuzmin, *Bound-preserving
and entropy-stable algebraic flux correction schemes for the shallow water equations with
topography* (`arXiv:2207.07261v1`).

## Source & Attribution

- **Title**: *Bound-preserving and entropy-stable algebraic flux correction schemes for the shallow water equations with topography*
- **Author(s)**: Hennes Hajduk, Dmitri Kuzmin
- **Copyright**: Copyright © 2022 Hennes Hajduk, Dmitri Kuzmin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.07261 (`arXiv:2207.07261v1`, `iccfd11-3003.tex`); arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Axiom footprint**: Every theorem and lemma is proved under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.
- **Namespace**: All declarations live strictly inside `namespace Papers.arxiv_2207_07261` and are
  re-exported by [Papers/arxiv_2207_07261.lean](Papers/arxiv_2207_07261/).
- **Mathematical coverage**: All compiled mathematical statements in `iccfd11-3003.tex` (Sections
  2.1–2.3, 3.1–3.4, 4, and the analytical formulas in Section 5) are formalized, including:
  - Lemma 2, Lemma 4, Remark 5,
    Theorem 6, Corollary 7, and Theorem 9
    (`iccfd11-3003.tex:830`, *Properties of flux correction schemes for (7)* (`\eqref{eq-swe-topo}`),
    parts (i)–(iv)), following the shared `thmctr` counter defined in `latex-hdr.tex`.
  - Concrete $P_1$ nodal finite element instantiations of Corollary 7 and Theorem 9(iv) on
    conforming simplicial meshes, together with a concrete witness on the uniform triangulation of
    $(0, 1)^2$.
  - Two minor statement discrepancies in the source preprint (`iccfd11-3003.tex:746–776` and
    `iccfd11-3003.tex:945–950`) are documented with compiling counterexamples and sharp repairs in
    [Formalization Notes](#formalization-notes).
- **Numerical experiments boundary**: In Section 5, the adaptive SSP-RK CFL
  time-step rule, dry-island lake-at-rest setup and 6-node shoreline-aligned witness, smooth 1D
  moving-water steady state, and Thacker's exact oscillating parabolic-lake solution are formalized
  and proved. The empirical 1D simulation plots (`fig:lar`–`fig:lake`) and experimental
  convergence-rate table (`tab:3-swe`) are numerical experiments rather than mathematical theorems
  and are outside the theorem-proving scope.

## Module Map

| Module | Source sections / labels | Main declarations |
| :--- | :--- | :--- |
| [`Papers/arxiv_2207_07261.lean`](Papers/arxiv_2207_07261/) | Top-level entry point | Re-exports all modules below |
| [`ConservationLawAFC.lean`](Papers/arxiv_2207_07261/ConservationLawAFC.lean) | Sec. 2.1 | `galerkinRhs`, `afcRhs`, `rawAntidiffusiveFlux`, `alfBarState`, `mclBarState`, `forwardEulerAfc_mem_convex`, `heunStepAfc_mem_convex`, `shuOsherRK3Afc_mem_convex` |
| [`ContinuousAndTargetSWE.lean`](Papers/arxiv_2207_07261/ContinuousAndTargetSWE.lean) | Sec. 2.1–2.3, 3.1 | `IsContinuousConsLawSolution`, `IsContinuousSWESolution`, `IsContinuousLakeAtRest`, `isContinuousSWESolution_of_isLakeAtRest`, `movingWater1D_steady_pde`, `sweSourceQuadrature_eq_sweSourceConsistent_of_const`, `sweSourceQuadrature_p1_2elem_witness`, `IsDiscreteLakeAtRest`, `sweTargetMomRhs_edge_eq_zero_iff`, `sweTarget_wellBalanced_of_isDiscreteLakeAtRest` |
| [`LowOrder.lean`](Papers/arxiv_2207_07261/LowOrder.lean) | Sec. 3.2 (`\label{eq-naive}`, `L675–684`) | `rusanovCoeff`, `bathymetryLimiter`, `lowOrderHeightBarState`, `lowOrderMassRhs`, `wellBalanced_bathymetryLimiter`, `lowOrderMomRhs`, `lowOrderMomBarState`, `lowOrderHeightBarState_nonneg_of_rusanov`, `lowOrderMomRhs_eq_zero_of_isDiscreteLakeAtRest` |
| [`WettingDrying.lean`](Papers/arxiv_2207_07261/WettingDrying.lean) | Sec. 4 (`\label{sec:wad}`, `L945–950`) | `rbVelocityFix`, `agpVelocityFix`, `kpVelocityFix`, `sweFlatEntropy`, `convexOn_sweFlatEntropy_admissible`, `sweFlatEntropy_barState_bound`, `sweFlatEntropy_heunStep_bound`, `sweFlatEntropy_shuOsherRK3_bound`, `erratum2_entropyVelocityFixPaper_violates_bound`, `entropyVelocityFix`, `sweFlatEntropy_entropyDischargeUpdate_le`, `blFrictionVelocity`, `blVelocityFix`, `blVelocityFix_eq_zero_of_isDiscreteLakeAtRest` |
| [`EntropyStability.lean`](Papers/arxiv_2207_07261/EntropyStability.lean) | Sec. 3.2 | `sweEntropy`, `sweEntropyFlux`, `sweEntropyVar`, `sweEntropyPotential`, `tadmorEntropyP`, `tadmorEntropyQ`, `exists_rusanov_tadmor_coeff`, `rem_tadmor_flat_alpha_zero`, `local_semidiscrete_entropy_ineq`, `global_semidiscrete_entropy_ineq`, `p1Nodal_global_semidiscrete_entropy_ineq` |
| [`MonolithicLimiting.lean`](Papers/arxiv_2207_07261/MonolithicLimiting.lean) | Sec. 3.3 (`L693–742`) | `rawMassFlux`, `rawMomFlux`, `localHeightMin`, `localHeightMax`, `limitedMassFlux`, `limitedHeightBarState`, `limitedLowOrderHeightBarState`, `velocityBarState` |
| [`MomentumLimiting.lean`](Papers/arxiv_2207_07261/MomentumLimiting.lean) | Sec. 3.3 (`L743–779`, repaired `\label{eq-swe-v-constr}`) | `localVelElem`, `localVelMin`, `localVelMax`, `lowOrderMomBarState_mem_velBounds`, `momFluxG`, `limitedMomFluxG`, `limitedMomFlux`, `limitedMomBarState`, `limitedMomBarState_mem_velBounds` |
| [`MonolithicLimitingErrata.lean`](Papers/arxiv_2207_07261/MonolithicLimitingErrata.lean) | Sec. 3.3 (`L746–776`, Discrepancy 1) | `momFluxG_paper`, `limitedMomBarState_paper`, `localVelMin_paper`, `localVelMax_paper`, `erratum1_momLimitingPaper_empty_admissible`, `erratum1_momLimitingPaper_nonzero_at_dry`, `erratum1_velBoundsPaper_violated_at_lowOrder` |
| [`EntropyFix.lean`](Papers/arxiv_2207_07261/EntropyFix.lean) | Sec. 3.4 (`L780–835`, Theorem 9(i)) | `tadmorEntropyR`, `entropyLimiterCoeff`, `entropyLimitedHeightBarState`, `entropyLimitedMomBarState`, `entropyLimitedMomBarState_mem_velBounds`, `flatBottom_entropyLimited_eq_afc` |
| [`EntropyFixAndProperties.lean`](Papers/arxiv_2207_07261/EntropyFixAndProperties.lean) | Sec. 3.4 (`L835–841`, Theorem 9(ii)–(iii)) | `sweEntropyLimitedRhs`, `sweStageEntropyLimiterCoeff`, `forwardEuler_sweEntropyLimiterCoeff_height_nonneg`, `heunStep_sweEntropyLimiterCoeff_height_nonneg`, `heunStep_sweEntropyLimiterCoeff_height_pos_of_inv`, `shuOsherRK3_sweEntropyLimiterCoeff_height_nonneg`, `shuOsherRK3_sweEntropyLimiterCoeff_height_pos_of_inv`, `entropyLimited_wellBalanced_of_lowOrderDeriv`, `sweEntropyLimitedRhs_eq_zero_of_isDiscreteLakeAtRest` |
| [`EntropyLimitedStability.lean`](Papers/arxiv_2207_07261/EntropyLimitedStability.lean) | Sec. 3.4 (`L842–852`, Theorem 9(iv)) | `fluxCorrectedEntropyFlux`, `fluxCorrectedEntropyConsistencyErr`, `local_entropyLimiterCoeff_semidiscrete_entropy_deriv_ineq`, `global_entropyLimiterCoeff_semidiscrete_entropy_ineq`, `p1Nodal_entropyLimiterCoeff_global_semidiscrete_entropy_ineq` |
| [`AdaptiveCfl.lean`](Papers/arxiv_2207_07261/AdaptiveCfl.lean) | Sec. 5 (`\label{sec:swe-num}`, `L997–1000`) | `adaptiveCflDt`, `adaptiveCflDt_cfl`, `heunStep_adaptiveCfl_sweEntropyLimiterCoeff_height_pos_of_inv`, `shuOsherRK3_adaptiveCfl_sweEntropyLimiterCoeff_height_pos_of_inv`, `adaptiveCfl_heunStep_sweEntropyLimited_witness` |
| [`BenchmarksAndWitnesses.lean`](Papers/arxiv_2207_07261/BenchmarksAndWitnesses.lean) | Sec. 5 (`L1012–1013`, `L1395–1412`) | `dryIslandLakeAtRest_witness`, `thacker_wet_isContinuousSWESolution`, `thacker_dry_isContinuousSWESolution`, `thacker_paper_params_witness`, `movingWater1D_concrete_witness`, `isTriangulationSimplicialComplex_uniformTriMesh`, `unitSquare_p1Nodal_entropyLimiter_witness` |

## Formalization Notes

Source: Hennes Hajduk and Dmitri Kuzmin, *Bound-preserving and entropy-stable algebraic flux
correction schemes for the shallow water equations with topography*, `arXiv:2207.07261v1`
(`iccfd11-3003.tex`).

This document records two minor statement discrepancies in the compiled LaTeX source for which
counterexamples and sharp repairs are formalized under standard Lean axioms, together with two
minor typographical notes.

### 1. Momentum limiting bar-state heights and velocity-bound denominators (Section 3.3, lines 746–776)

### Part A: Use of $\bar{h}_{ij}^*$ instead of $\bar{h}_{ij}^{b,*}$ (`iccfd11-3003.tex:746–768`)

In `\eqref{eq-swe-v-constr}` and the subsequent formulas for $\vec{g}_{ij}^{h\mathbf{v}}$,
$\vec{g}_{ij}^{h\mathbf{v},*}$, and $\vec{f}_{ij}^{h\mathbf{v},*}$, the preprint uses the
unmodified limited height bar state $\bar{h}_{ij}^*$ in place of the bathymetry-limited height bar
state $\bar{h}_{ij}^{b,*} = \bar{h}_{ij}^* + \frac{1}{2}\alpha_{ij}^b (b_j - b_i)$. Although
$\bar{h}_{ij}^{b,*} \ge 0$ is guaranteed by the sequential height limiter `\eqref{eq-mcl-H}`, the
shifted quantity $\bar{h}_{ij}^*$ can be negative or strictly positive when $\bar{h}_{ij}^{b,*} = 0$:

- **Empty admissible discharge interval**:
  `Papers.arxiv_2207_07261.erratum1_momLimitingPaper_empty_admissible`
  ([`MonolithicLimitingErrata.lean`](Papers/arxiv_2207_07261/MonolithicLimitingErrata.lean)) constructs a 4-node 1D $P_1$
  chain mesh ($\Delta x = 1$, consistent mass $m_{ij} = \int \varphi_i \varphi_j\,\mathrm{d}x$,
  lumped mass $m_k = (1/2, 1, 1, 1/2)$, and discrete gradient
  $\mathbf{c}_{ij} = \int \varphi_i \varphi_j'\,\mathrm{d}x \neq 0$ on stencil edges) with
  $h = (1/2, 0, 2, 4) \ge 0$, $b = (0, 0, 4, 4)$, $v = (e_0, 0, 0, 0)$,
  $(h\mathbf{v})_k = h_k \mathbf{v}_k$, $d_{ij} = 2 \ge d_{ij}^{\mathrm{Rus}}$, and raw mass flux
  $f^h = \mathrm{rawMassFlux}$ driven by low-order time derivatives
  $\dot{h}_k = m_k^{-1} L_k^{\mathrm{low},h}$ (giving $f_{12}^{h,*} = f_{12}^h = -139/24$), where
  $\bar{h}_{12}^{b,*} = 53/96 > 0$, yet $\bar{h}_{12}^* = -43/96 < 0$ and
  $v_1^{\min} \le -1/2 < 21/20 \le v_1^{\max}$, so no $w \in \mathbb{R}$ satisfies
  $\bar{h}_{12}^* v_1^{\min} \le w \le \bar{h}_{12}^* v_1^{\max}$.
- **Nonzero discharge forced at dry bar state**:
  `Papers.arxiv_2207_07261.erratum1_momLimitingPaper_nonzero_at_dry`
  ([`MonolithicLimitingErrata.lean`](Papers/arxiv_2207_07261/MonolithicLimitingErrata.lean)) constructs a 2-node 1D $P_1$
  mesh ($\Delta x = 1$, consistent mass $m_{ij}$, lumped mass $m_k = (1/2, 1/2)$, nonzero edge
  gradient $\mathbf{c}_{ij}$) with $h = (2, 0)$, $b = (4, 0)$, $v = (e_0, 0)$,
  $d_{ij} = 2 \ge d_{ij}^{\mathrm{Rus}}$, and raw fluxes `rawMassFlux`/`rawMomFlux` driven by
  low-order time derivatives, where $\bar{h}_{01}^{b,*} = 0$ yet $\bar{h}_{01}^* = 5/4 > 0$,
  forcing the literal formula `limitedMomBarState_paper` to output
  $\overline{(hv)}_{01}^{b,*} = 29/16 \neq 0$ at zero water height.

### Part B: Division by $\bar{h}_{ij}$ instead of $\bar{h}_{ij}^b$ in velocity bounds (`iccfd11-3003.tex:771–776`)

To ensure that the subsequent entropy limiter preserves `\eqref{eq-swe-v-constr}`, Section 3.3
extends $\mathbf{v}_i^{\min}, \mathbf{v}_i^{\max}$ by including the low-order ratios
$\overline{(h\mathbf{v})}_{ij}^b / \bar{h}_{ij}$ instead of
$\overline{(h\mathbf{v})}_{ij}^b / \bar{h}_{ij}^b$. When $b_j < b_i$ and
$0 < \bar{h}_{ij}^b < \bar{h}_{ij}$, dividing by $\bar{h}_{ij}$ underestimates the low-order bar
velocity and fails to enclose the low-order momentum bar state:

- **Violation at low order on strictly wet nodes**:
  `Papers.arxiv_2207_07261.erratum1_velBoundsPaper_violated_at_lowOrder`
  ([`MonolithicLimitingErrata.lean`](Papers/arxiv_2207_07261/MonolithicLimitingErrata.lean)) constructs a 2-node 1D $P_1$
  mesh (nonzero edge gradient $\mathbf{c}_{ij}$) with $h = (3, 1) > 0$, $b = (2, 0)$,
  $v = (2 e_0, 0)$, and $d_{ij} = 3 \ge d_{ij}^{\mathrm{Rus}}$, yielding
  $0 < \bar{h}_{01}^b = 3/2 < 5/2 = \bar{h}_{01}$ and
  $\bar{h}_{01}^b v_0^{\max,\mathrm{paper}} = 14/5 < 11/3 = \overline{(hv)}_{01}^b$.

### Sharp repair

In [`MomentumLimiting.lean`](Papers/arxiv_2207_07261/MomentumLimiting.lean):
- `localVelElem`, `localVelMin`, and `localVelMax` divide by $\bar{h}_{ij}^b$ (falling back to
  $\bar{\mathbf{v}}_{ij}$ when $\bar{h}_{ij}^b \le 0$), yielding
  `lowOrderMomBarState_mem_velBounds`.
- `momFluxG`, `limitedMomFluxG`, `limitedMomFlux`, and `limitedMomBarState` replace
  $\bar{h}_{ij}^*$ by $\bar{h}_{ij}^{b,*}$, proving `limitedMomBarState_mem_velBounds` and
  (in [`EntropyFix.lean`](Papers/arxiv_2207_07261/EntropyFix.lean))
  `entropyLimitedMomBarState_mem_velBounds`.

### 2. Height factor in the flat-bottom entropy velocity fix threshold (Section 4, lines 945–950)

In the unnumbered piecewise velocity-clamping formula of Section 4 (`iccfd11-3003.tex:945–950`),
the branch condition enforcing `\eqref{eq-entropy-bound}` is written as
$|\widetilde{(h\mathbf{v})}_i| \le h_i Q_i$ using the previous-step height $h_i$ rather than the
updated height $\tilde{h}_i$. Whenever $\tilde{h}_i < h_i$, an intermediate discharge satisfying
$\tilde{h}_i Q_i < |\widetilde{(h\mathbf{v})}_i| \le h_i Q_i$ passes unclamped and exceeds
$\eta_i^{\max}$:

- **Counterexample**:
  `Papers.arxiv_2207_07261.erratum2_entropyVelocityFixPaper_violates_bound`
  ([`WettingDrying.lean`](Papers/arxiv_2207_07261/WettingDrying.lean)) verifies that for $g = 1$, $h_i = 2$,
  $\tilde{h}_i = 1$, $\eta_i^{\max} = 1$, and $\widetilde{(hv)}_i = 3/2$, the verbatim formula
  `entropyVelocityFixPaper` leaves the discharge unclamped and gives
  $\eta(\tilde{h}_i, \tilde{h}_i \tilde{v}_i) = 13/8 > 1 = \eta_i^{\max}$.
- **Sharp repair**:
  `entropyVelocityFix` and `entropyDischargeUpdate` ([`WettingDrying.lean`](Papers/arxiv_2207_07261/WettingDrying.lean))
  test $|\widetilde{(h\mathbf{v})}_i| \le \tilde{h}_i Q_i$ (and return $0$ when $\tilde{h}_i \le 0$
  or $2\eta_i^{\max}/\tilde{h}_i - g\tilde{h}_i < 0$), proving
  `sweFlatEntropy_entropyDischargeUpdate_le`.

### 3. Minor typographical notes in compiled TeX

- **Unmatched bracket in $R_{ij}$** (`iccfd11-3003.tex:800`): the first component of $R_{ij}$ is
  printed as $g[h_i - h_j + \alpha_{ij}^b(b_i - b_j) - \frac{1}{2}(|\mathbf{v}_i|^2 -
  |\mathbf{v}_j|^2)$ with an unclosed `[`. By comparison with $P_{ij}$ (`iccfd11-3003.tex:522`) and
  $G_{ij}^*$ (`iccfd11-3003.tex:847`), the intended grouping is
  $g[h_i - h_j + \alpha_{ij}^b(b_i - b_j)] - \frac{1}{2}(|\mathbf{v}_i|^2 - |\mathbf{v}_j|^2)$,
  which is formalized in `tadmorEntropyR`
  ([`EntropyFix.lean`](Papers/arxiv_2207_07261/EntropyFix.lean)).
- **Surface-elevation symbol in Section 5.1.1** (`iccfd11-3003.tex:1013`): the dry-island
  lake-at-rest benchmark writes $h_0(x) = \max\{0.2\,\mathrm{H}(0.5 - x) +
  0.1\,\mathrm{H}(x - 0.5), b(x)\}$, using the depth symbol $h_0$ where the expression defines the
  free-surface elevation $H_0(x) = h_0(x) + b(x)$. In
  [`BenchmarksAndWitnesses.lean`](Papers/arxiv_2207_07261/BenchmarksAndWitnesses.lean), this is formalized as
  `lakeAtRestIslandSurface` ($H_0$) and `lakeAtRestIslandDepth` ($h_0 = H_0 - b \ge 0$).
