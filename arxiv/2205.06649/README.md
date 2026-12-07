# arXiv:2205.06649 — Space-Time Domain Decomposition 4D-Var

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of:

> Luisa D'Amore, Emil Constantinescu, and Luisa Carracciuolo,
> *A scalable space-time domain decomposition approach for solving large-scale nonlinear regularized
> inverse ill-posed problems in 4D variational data assimilation*,
> `DD4DVARrevisedversion2021.tex` (`arXiv:2205.06649v1`,
> DOI: `10.1007/s10915-022-01826-7`).

## Source & Attribution

- **Title**: *A scalable space-time domain decomposition approach for solving large-scale nonlinear regularized inverse ill-posed problems in 4D variational data assimilation*
- **Author(s)**: Luisa D'Amore, Emil Constantinescu, Luisa Carracciuolo
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2205.06649 (`arXiv:2205.06649v1`); DOI: https://doi.org/10.1007/s10915-022-01826-7; Journal of Scientific Computing, Springer, 2022 - Published online 6 April 2022
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Inventory

All declarations reside strictly inside `namespace Papers.arxiv_2205_06649` (and `.ShallowWater`).

| Module | Source Coverage | Key Formalized Results |
| :--- | :--- | :--- |
| [Defs.lean](Papers/arxiv_2205_06649/Defs.lean) | Secs. 2–3 & 6 | `VarAssimilationProb`, `ContinuousForecastModel`, `ContinuousObsOperator`, `ContinuousDomainDecomp` (`TauCeti` Lipschitz domains), `contRO`/`contEO`, `restrictForecastModel`, `DiscreteSpaceTimeDecomp`, `restrictCovMat`, `restrictObsMat`, `restrictDiscreteRollout`, `restrictStepTLM`, `overlapPenalty`, `UniformDecompGrid`, `scaleupFactor`, `weakScaleupAlpha`, `overheadAlpha` |
| [Decomposition.lean](Papers/arxiv_2205_06649/Decomposition.lean) | Sec. 3 (Def. 3.2–Thm. 3.12) | `contRO_sum_contEO_eq_of_compatible`, `sum_rawLocalCost_eq_costFunctional_of_partition`, `sum_weightedLocalCost_eq_costFunctional_of_diagonal`, `overlapPenalty_spaceOnly_eq`, `overlapPenalty_timeOnly_eq`, `costFunctional_le_extLocalVec`, `costFunctional_le_tildeUDA`, `costFunctional_eq_assembled_of_separable`, Section 3 source-divergence counterexamples |
| [Algorithms.lean](Papers/arxiv_2205_06649/Algorithms.lean) | Sec. 4 (Algs. 1–7, Eqs. (38)–(46)) | `cumTLM`, `hasFDerivAt_linearizedObs`, `hasGradientAt_leastSquaresHalfNormSq`, `gnStep`, `posDef_gnHessian`, `hasGradientAt_gnObjective`, `isGlobalMinimizer_gnObjective_iff`, `existsUnique_gnStep`, `posDef_lmHessian`, `posDef_bfgsHessianUpdate`, `precondNormalEq_iff_gnNormalEq`, `alg64DVarStep_eq_gnStep`, `localGnStep`, `costFunctional_alg1Gather_le`, `alg1Gather_eq_tildeUDA`, Section 4 counterexamples |
| [Convergence.lean](Papers/arxiv_2205_06649/Convergence.lean) | Sec. 5 (Prop. 5.1) | `asm_increment_convergence`, `asm_increment_convergence_subdomain`, `tendsto_ddError_ddOuterApprox`, `asm_increment_convergence_eps`, `asm_increment_convergence_of_contractingWith`, `asm_increment_convergence_piLp_top_id`, `ddOuterApprox_uncoupled_counterexample` |
| [Performance.lean](Papers/arxiv_2205_06649/Performance.lean) | Sec. 6 (Eqs. (55)–(58)) | `localAlgTimeCost_isBigO_sq`, `rhoDD_lt_rhoGlobal_of_lt`, `scaleupFactor_ge_of_polynomial_bounds`, `scaleupFactor_ge_of_uniformGrid`, `tendsto_weakScaleupAlpha_nloc`, `tendsto_scaleup_qp_diverges`, `ddSurfaceToVolume_of_uniform`, `strong_scaling_*`, `weak_scaling_*`, `measured_scaleup_interval_of_speedup`, Section 6 counterexamples |
| [ShallowWater.lean](Papers/arxiv_2205_06649/ShallowWater.lean) | Sec. 7 (SWEs, Turkel–Zwas, Tables) | `sweOperator`, `coriolisMetric_energy_orthogonal`, `sweTendencyH_hasDerivAt_expand`, `turkelZwasRHS_alpha_zero`, `localSweGridSize_eq_div_iff`, `tabSpaceAndFig5Entries_consistent`, `tabSpaceAndFig5Entries_avg_speedup_gt_18`, `weakScalingEntries_consistent`, `benchmark_tables_strictMono`, Section 7 counterexamples |

## Upstream Infrastructure Reuse

- `TauCeti.Analysis.Sobolev.LipschitzDomain.Basic` (`Set.IsLipschitzDomain` in `ContinuousDomainDecomp.IsLipschitzDecomp`)
- `PaperLib.Analysis.Matrix.WeightedNorm` (`Matrix.weightedNorm`, Cholesky/SPD weighted quadratic norms)
- `PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares` (`Matrix.isLeastSquaresSol_iff_normal_eq`, generalized inverse characterization)
- `PaperLib.NumericalAnalysis.LinearAlgebra.Preconditioning` (`Matrix.symmPrecond_toEuclideanLin_eq_iff`)
- `PaperLib.Optimization.TrustRegion.QuadraticModel` (`Optimization.quadraticModel`, `Optimization.hasGradientAt_quadraticModel`, `Optimization.quadraticModel_diff_eq`)

## Joint Non-Vacuity Witnesses

Each major section includes an explicit non-degenerate witness verifying simultaneous satisfiability of all joint hypotheses on intended-domain objects:

- `Papers.arxiv_2205_06649.exists_decomposition_nondegenerate_witness` (`Decomposition.lean`): overlapping `K = 3, M = 2, Q = 2, P = 2` space-time decomposition with non-unit SPD covariances `B, R`, multiplicity `2`, exact reconstruction, exact weighted functional decomposition, zero compatible overlap penalty, and global minimality.
- `Papers.arxiv_2205_06649.exists_algorithm_nondegenerate_witness` (`Algorithms.lean`): multi-step (`M = 3, K = 3, nobs = 2`) assimilation problem with non-diagonal `B = V * Vᵀ`, distinct step TLMs (`cumTLM 2 ≠ stepTLM 1`), nonzero misfits, SPD direct and preconditioned Hessians, strict descent `gnObjective`, `alg64DVarStep = u + gnStep`, and `alg1Gather` optimality.
- `Papers.arxiv_2205_06649.exists_ddOuterApprox_convergence_witness` (`Convergence.lean`): non-constant geometric sequences on `PiLp ⊤ (Fin 2)` with distinct nonzero limits `uLim ≠ uStar` and explicit decay `(5 / 2) * (1 / 2) ^ l`.
- `Papers.arxiv_2205_06649.exists_performance_swe_witness` (`Performance.lean`): Sec. 7 GPU SWE configuration (`n_loc = 32, QP = 64, D_t = 32, D_s = 3072, s_loc = 15.3`) with nontrivial quadratic polynomial `2 x^2 + 3 x + 5`, verifying `weakScaleupAlpha ∈ (0, 1)` and `overheadAlpha ∈ (1, QP)`.
- `Papers.arxiv_2205_06649.ShallowWater.earthSpherical_witness`, `earthContinuity_witness`, `earthTurkelZwas_witness` (`ShallowWater.lean`): Earth planetary parameters `(a = 6.371 × 10^6, g = 9.81, Ω = 7.292 × 10^-5)`, mid-latitude flow `(u, v, h) = (10, 5, 5000)`, energy neutrality, spherical continuity tendency, and `4 × 4` Turkel–Zwas grid behavior.

## Formalization Notes

Where `DD4DVARrevisedversion2021.tex` (`arXiv:2205.06649v1`) contains typographical sign/index slips or unstated regularity/separability/coupling hypotheses, this formalization proves explicit compiling counterexamples to the literal printed expressions under standard Lean axioms alongside sharp repaired theorems:

1. **Partition-of-unity weights on ≥ 3-way overlaps** (`DD4DVARrevisedversion2021.tex:294-313, 340-343`, Def. 3.2, Eq. (12)): The printed `{1, 1/2, 1/4}` branching assigns constant weight `1/2` on all spatial or temporal overlaps (and swaps `(\bar{h}, \bar{k})`), giving `(1/2 + 1/2 + 1/2) = 3/2 ≠ 1` on a 3-way spatial overlap. Disproved in `Papers.arxiv_2205_06649.contPrintedRO_three_way_overlap_counterexample` and `Papers.arxiv_2205_06649.printedDiscSpaceRO_three_way_overlap_counterexample`; repaired via exact reciprocal overlap multiplicities `contWeight` and `discSpaceWeight` in `ContinuousDomainDecomp.sum_contEO_contRO_eq_of_isCovering` and `DiscreteSpaceTimeDecomp.sum_discSpaceExtend_discSpaceRO_eq_of_isCovering`.
2. **Left-inverse identity `RO_{ji}[∑ EO[u_{kh}]] = u_{ji}`** (`DD4DVARrevisedversion2021.tex:347-355`, Eq. (14)): Fails on overlapping subdomains unless local functions agree on shared points (`(1 + 3)/2 = 2 ≠ 1`). Disproved in `Papers.arxiv_2205_06649.contRO_sum_contEO_overlap_counterexample`; repaired under overlap agreement in `ContinuousDomainDecomp.contRO_sum_contEO_eq_of_compatible`.
3. **Squared norms and overlap/covariance weights in local cost functionals** (`DD4DVARrevisedversion2021.tex:449-505, 576-584`, Eqs. (16), (17), (19), (25)):
   - (a) Eqs. (16), (17), and (25) omit the exponent `^2` on the weighted Euclidean norms, scaling linearly (`1 → 2` instead of `1 → 4`) and losing differentiability at `u^b` (`Papers.arxiv_2205_06649.unsquaredLocalCost_counterexample`). Repaired with squared weighted norms in `rawLocalCost`, `weightedLocalCost`, and `localRegularizedCost`.
   - (b) Unweighted summation `∑ J_{ji}^{EO}` fails Eq. (19) both on overlapping subdomains (`2 > 1`) and when `B⁻¹` has nonzero off-diagonal entries across disjoint subdomains (`2 ≠ 3`). Disproved in `Papers.arxiv_2205_06649.sum_rawLocalCost_overlap_counterexample` and `Papers.arxiv_2205_06649.sum_rawLocalCost_coupled_cov_counterexample`; repaired in `sum_rawLocalCost_eq_costFunctional_of_partition` (disjoint partition + separable covariances) and `sum_weightedLocalCost_eq_costFunctional_of_diagonal` (arbitrary overlapping coverings with diagonal `B⁻¹`).
4. **Proof steps of Theorem 3.12** (`DD4DVARrevisedversion2021.tex:608-677`): While the inequality `J(u^{DA}) ≤ J(\tilde{u}^{DA})` (Eq. (28)) holds unconditionally by global optimality (`costFunctional_le_extLocalVec`, `costFunctional_le_tildeUDA`), the proof's intermediate claims that zero-extended local minimizers satisfy `\nabla J = 0` (`line 634`), attain `J(u^{DA}) = J(\tilde{u}^{DA})` under convexity (`line 649`), and that `RO_{ji}` reflects strict inequalities (`line 660`) are false even on strictly convex diagonal quadratic problems. Disproved in `Papers.arxiv_2205_06649.theorem215_strict_ineq_convex_counterexample` and `Papers.arxiv_2205_06649.theorem215_order_reflection_counterexample`; glued equality under additive local minimality is proved in `costFunctional_eq_assembled_of_separable`.
5. **Linearization, Gauss–Newton normal equations, and `B`-preconditioning** (`DD4DVARrevisedversion2021.tex:793-1040`):
   - (a) Eq. (38) (`line 796`) omits `1/2` in front of `\delta u^T \nabla^2 J \delta u` (`5 ≠ 4` and step `-1/2` vs `-1` on `x^2` at `x = 1`); disproved in `printedQuadModel_taylor_counterexample` and formalized with `Optimization.quadraticModel`.
   - (b) Eq. (39) (`line 805` & footnote) equates the linear Taylor expansion with the quadratic Gauss–Newton residual (`0 ≠ 1/2`) and `(1/2)‖F‖²` with `‖F‖²`; disproved in `printedModelGN_linear_eq_sq_counterexample` and proved in `half_norm_sq_add_eq_linearTaylor_add`.
   - (c) Algorithms 4 (`line 863`) and 5 (`line 887`) print `\nabla J = \nabla F^T \nabla F` (`1 ≠ 0` at a minimizer) instead of `\nabla F^T F`; disproved in `printedGrad_jacSq_counterexample` and proved in `hasGradientAt_leastSquaresHalfNormSq`.
   - (d) Eq. (41) (`lines 917-927`) writes single-step blocks `H^k M^{k-1,k}` rather than cumulative propagators `H_k M^{0,k}` (`6 ≠ 3` at `k = 2`); disproved in `printedG_singleStep_counterexample` and proved in `hasFDerivAt_linearizedObs`.
   - (e) Eq. (42) (`line 942`) uses `R_{ji}` instead of `R_{ji}^{-1}` (`5 ≠ 5/4`), and Eq. (43) (`line 948`) omits `-B_{ji}^{-1}(u_{ji}^l - u_{ji}^b)` from the RHS; disproved in `printedGN_cov_not_inv_counterexample` and `printedGN_missing_bg_grad_counterexample`, and proved in `hasGradientAt_gnObjective` and `isGlobalMinimizer_gnObjective_iff`.
   - (f) Eqs. (45)–(46) (`lines 969-978`) and Algorithm 7 (`line 1035`) omit congruence `V^T (\cdot) V`, the background gradient term, and the recovery map `\delta u = V \delta w` (`2/5 ≠ 4/5`); disproved in `printedPrecond_change_of_vars_counterexample` and proved in `precondNormalEq_iff_gnNormalEq` and `alg64DVarStep_eq_gnStep`.
6. **Inner-loop ASM schedule coupling in Proposition 5.1** (`DD4DVARrevisedversion2021.tex:1047-1088`): Keeping inner index `r` independent of outer index `l` (before substituting `r = l` at `line 1085`) fails outer-loop convergence when `r` does not diverge (`r ≡ 0` gives constant error `1` in `ddOuterApprox_uncoupled_counterexample`). Repaired by requiring `Filter.Tendsto r Filter.atTop Filter.atTop` in `asm_increment_convergence` and `asm_increment_convergence_subdomain`.
7. **Iteration products, scale-up attenuation, and measured scale-up interval** (`DD4DVARrevisedversion2021.tex:1140-1284`):
   - (a) `∀ j i, m_{ji} l_{ji} < m_G l_G` does not imply `(\max m_{ji})(\max l_{ji}) < m_G l_G` (`16 > 9` for `(1, 4), (4, 1)` vs `(3, 3)`); disproved in `rhoDD_lt_rhoGlobal_counterexample` and proved under factorwise or shared-maximizer bounds in `rhoDD_lt_rhoGlobal_of_lt` and `rhoDD_lt_rhoGlobal_of_common_max`.
   - (b) Proposition 6.4 (Eq. (55), `line 1172`) mixes `1/N` and `1/N_{loc}^d` in the numerator and writes `(QP / N_{loc})^k` in the denominator (tending to `0` as `QP → ∞`), while Corollary 6.6 (`line 1197`) writes `\lim_{QP → N_{loc}} Sc_{1,QP} = \beta N_{loc}^{d-1}` whereas the unbounded weak-scaling limit `QP → ∞` diverges as `QP^{d-1}` (`printedScaleupAlpha_counterexample`, `tendsto_scaleup_qp_diverges`, `weakScaleupAlpha`, `tendsto_weakScaleupAlpha_nloc`).
   - (c) Proposition 6.10 (`line 1271`) asserts `s_{loc} ∈ [1, QP] ⇒ Sc^{meas} ∈ (Sc, QP · Sc)` without requiring `s_{loc} > 1`, low relative overhead `0 ≤ sv < 1 - 1/s_{loc}`, and `(s_{loc} < QP ∨ 0 < sv)`; disproved in `measured_scaleup_interval_counterexample` and proved in `measured_scaleup_interval_of_speedup`.
8. **Spherical shallow-water equations, Turkel–Zwas discretization, and 2D halo sizing** (`DD4DVARrevisedversion2021.tex:1319-1459`):
   - (a) Eq. (61) (`lines 1322-1324`) and `F_2` (`line 1356`) print `+(f + u \tan\theta / a) u` instead of `-(f + u \tan\theta / a) u`, breaking kinetic energy neutrality (`erratum_equV_printed_energy_ne_zero`, repaired in `coriolisMetricV` and `coriolisMetric_energy_orthogonal`).
   - (b) Eq. (62) (`line 1325`) and `F_3` (`line 1358`) print `\partial(h u \cos\theta)/\partial\theta` instead of `\partial(h v \cos\theta)/\partial\theta` (`-1/a ≠ 0` for steady zonal flow `u = \sin\theta, v = 0, h = 1` in `erratum_equH_printed_zonal_flow_counterexample`, repaired in `sweTendencyH`).
   - (c) The unnumbered semi-discrete Turkel–Zwas display `V_{i,j}` following Eq. (70) (`lines 1373, 1405-1410`; specifically `line 1406`) prints `u_{i,j+1} - u_{i,j-1}` instead of `v_{i,j+1} - v_{i,j-1}` (`erratum_turkelZwasV_printed_misses_meridional_advection`, repaired in `turkelZwasV`).
   - (d) The unnumbered semi-discrete Turkel–Zwas display `H_{i,j}` following Eq. (70) (`lines 1373, 1411-1417`) prints outer factor `-\alpha` (vanishing identically when `\alpha = 0` and producing spurious tendencies at `\alpha ≠ 0, h = 0`) and omits `h_{i,j} / \cos\theta_j` on the meridional divergence term (`erratum_turkelZwasH_printed_alpha_zero_vanishes`, `erratum_turkelZwasH_printed_misses_sigma_and_h`); repaired in `turkelZwasH` with directional finite-difference scaling `-\sigma_{lon}`, `-\sigma_{lat}` matching `U_{i,j}, V_{i,j}` and the restored `h_{i,j} / \cos\theta_j` meridional divergence factor (using periodic `ZMod nlon`, `ZMod nlat` index carriers where the manuscript omits polar boundary conditions).
   - (e) Eqs. (73) and (74) (`lines 1450-1458`) equate `3 n^2 / (p_1 p_2)` with `(n/p_1 + 2 o_x)(n/p_2 + 2 o_y) · 3`, which holds iff `o_x = 0 ∧ o_y = 0` (`3072 < 3468` at `n = 64, p_1 = p_2 = 2, o_x = o_y = 1` in `erratum_eqR_fails_with_overlap`, proved in `localSweGridSize_eq_div_iff`).
