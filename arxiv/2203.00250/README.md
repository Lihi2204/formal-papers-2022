# A Nonlinear Weighted Anisotropic Total Variation Regularization for Electrical Impedance Tomography

Lean 4 formalization of Yizhuang Song, Yanying Wang, and Dong Liu, *"A nonlinear weighted anisotropic total variation regularization for electrical impedance tomography"* (`arXiv:2203.00250v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in namespace `Papers.arxiv_2203_00250`.

## Formalization Notes

The notes below record mathematical and typographical discrepancies observed in the compiled LaTeX source of Yizhuang Song, Yanying Wang, and Dong Liu, *"A nonlinear weighted anisotropic total variation regularization for electrical impedance tomography"* (`arXiv:2203.00250v1`, `tbme_weighted_anisotropicTV_20220301.tex`), together with machine-checked counterexamples satisfying the paper's standing assumptions and verified repairs in `Papers/arxiv-2203.00250/`.

### 1. Omitted Minus Sign in Linearized Reciprocity Perturbation (Eq. (3), Section II, line 204)

- **Source location**: `tbme_weighted_anisotropicTV_20220301.tex`, Section II, Eq. (3) (line 204) and sensitivity matrix entry $S_{pq}$ beneath Eq. (4) (line 213).
- **Printed statement**: With $\sigma(\mathbf{r}) = \sigma_0 + \delta\sigma(\mathbf{r})$ and compactly supported $\delta\sigma$, Eq. (3) writes
  $$\int_\Omega \delta\sigma(\mathbf{r})\,\nabla u_0^i(\mathbf{r}) \cdot \nabla u_0^j(\mathbf{r})\,d\mathbf{r} = I\bigl(V_i^j[\sigma] - V_i^j[\sigma_0]\bigr) =: I\,\delta V_i^j[\sigma],$$
  and line 213 defines $S_{pq} = \frac{1}{I}\int_{T_q} \nabla u_0^m(\mathbf{r}) \cdot \nabla u_0^n(\mathbf{r})\,d\mathbf{r}$ in $\mathbf{S}\delta\bm{\sigma} = \delta\mathbf{V}$.
- **Note**: By the Complete Electrode Model variational identity (`CompleteElectrode.impedancePairing_sub_eq_neg_integral`), increasing conductivity reduces the effective resistance and lowers boundary voltage differences, producing a minus sign on the exact identity and its Fréchet derivative at $\sigma_0$:
  $$I\bigl(V_i^j[\sigma] - V_i^j[\sigma_0]\bigr) = -\int_\Omega (\sigma(\mathbf{r}) - \sigma_0(\mathbf{r}))\,\nabla u_\sigma^i(\mathbf{r}) \cdot \nabla u_0^j(\mathbf{r})\,d\mathbf{r}.$$
- **Formal counterexample**: `Papers.arxiv_2203_00250.exists_thoraxDisk_reci_diff_sign_counterexample` (`Papers/arxiv-2203.00250/ForwardModel.lean`) constructs on the paper's 16-electrode 2D thorax disk `thoraxDiskOpens` (for any positive contact impedance vector $z$, unit background $\sigma_0 = 1$, and $I = 1$) a measurable, compactly supported perturbation $0 \le \delta\sigma \le 1$ supported in a sub-disk strictly inside `thoraxDiskOpens` for which $\int_\Omega \delta\sigma \langle \nabla u_0^j, \nabla u_0^j \rangle > 0$ whereas $I\,\delta V_j^j[1 + \delta\sigma] < 0$ and the Fréchet derivative at $t = 0$ equals $-\int_\Omega \delta\sigma \langle \nabla u_0^j, \nabla u_0^j \rangle < 0$.
- **Amended formalization**: `mul_voltagePerturbation_eq_neg_integral` and `hasDerivAt_mul_voltagePerturbation` (`ForwardModel.lean`), plus `cemSensitivityMatrix := -unsignedSensitivityMatrix`, `abs_cemSensitivityMatrix_mulVec_sub_voltageDiffVec_le`, and `abs_thoraxSensitivityMatrix_mulVec_sub_le` (`SensitivityMatrix.lean`), where the unsigned printed matrix matches $V_n^m[\sigma_0] - V_n^m[\sigma]$ and the negated sensitivity matrix matches $\delta V_n^m[\sigma] = V_n^m[\sigma] - V_n^m[\sigma_0]$ to order $O(\varepsilon^2)$.

### 2. Sensitivity Row-to-Pair Index Formulas and Bracket Convention (Section II, lines 213–215)

- **Source location**: `tbme_weighted_anisotropicTV_20220301.tex`, Section II, lines 213–215 beneath Eq. (4).
- **Printed statement**: For row $p \in \{1, \dots, E(E - 3)\}$ and column $q \in \{1, \dots, N\}$, the electrode indices $(m, n)$ are written as
  $$m = \left[\frac{p - 1}{N - 3}\right] + 1, \qquad n = p - 12\left[\frac{p - 1}{N - 3}\right] + 2,$$
  with $[\cdot]$ described in prose as *"the largest integer less than $\cdot$"*.
- **Mathematical discrepancies**:
  1. The quotient divides by $N - 3$ (the mesh element count minus $3$) instead of $E - 3$ (the non-adjacent measurement count per injection), while the coefficient $12 = (E - 3) - 1$ in $n$ specializes to $E = 16$. Under the Section V-B 2D parameters $E = 16$, $N = 1024$, $m$ collapses to $1$ on all $208$ rows.
  2. The formula for $n$ omits cyclic modular reduction modulo $E$, producing electrode indices outside $\{1, \dots, E\}$ even when $N - 3$ is replaced by $E - 3 = 13$.
  3. Reading $[\cdot]$ literally as the strict predecessor $\lceil q \rceil - 1$ rather than the floor $\lfloor q \rfloor$ yields $[(1 - 1)/(16 - 3)] + 1 = 0 \notin \{1, \dots, 16\}$ at row $p = 1$.
- **Formal counterexamples**: In `Papers/arxiv-2203.00250/ElectrodeIndexing.lean`:
  - `printedInjectionIdx_const_one_sectionVB`: proves `printedInjectionIdx 1024 p = 1` for every $p \in \{1, \dots, 208\}$.
  - `printedMeasurementIdx_out_of_range_sectionVB`: proves `printedMeasurementIdx 1024 15 = 17`, `printedMeasurementIdx 1024 208 = 210`, and `printedMeasurementIdx 16 208 = 30`, all outside $\{1, \dots, 16\}$.
  - `strictLtInt_at_first_row_zero`: proves `strictLtInt ((1 - 1) / (16 - 3)) + 1 = 0 ∉ {1, …, 16}`, whereas floor gives `1`.
- **Amended formalization**: `nonAdjacentPairEquiv` (`Fin (E * (E - 3)) ≃ {pair : Fin E × Fin E // IsNonAdjacentPair pair.1 pair.2}`), `repairedInjectionIdx`, `repairedMeasurementIdx`, `repairedIdx_toFin_eq_nonAdjacentPair`, and `repairedMeasurementIdx_16_eq_mod_printedMeasurementIdx` (`ElectrodeIndexing.lean`).

### 3. Appendix A Soft-Thresholding Proof: Sign Condition and Negative-Branch Value (Appendix A, Eq. (15), lines 666–668 and line 693)

- **Source location**: `tbme_weighted_anisotropicTV_20220301.tex`, Appendix A, Eq. (15) (lines 666–668) and the negative active-branch evaluation (line 693).
- **Printed statements**:
  1. Lines 665–668 deduce unconditionally from Eq. (14) ($z_{n+1}[k] = Q_k - (\lambda p_n[k] / \rho)\,\mathrm{sgn}(z_{n+1}[k])$, where $Q_k = (\mathbf{D}\delta\bm{\sigma}_{n+1})_k + y_n[k]/\rho$) and $\lambda p_n[k]/\rho \ge 0$ that
     $$\mathrm{sgn}(z_{n+1}[k]) = \mathrm{sgn}(Q_k).$$
  2. Line 693 prints the objective value $F_{\rho,\lambda}(Q_k + G_k)$ for $Q_k < -G_k$ ($G_k = \lambda p_n[k]/\rho$) as
     $$-\frac{2\lambda}{\rho} p_n[k] Q_k + 3\frac{\lambda^2}{\rho^2} p_n^2[k].$$
- **Mathematical discrepancies**:
  1. Eq. (14) only characterizes nonzero stationary points ($z_{n+1}[k] \neq 0$). In the deadzone $0 < |Q_k| \le G_k$, the unique minimizer is $z_{n+1}[k] = h_{G_k}(Q_k) = 0$, so $\mathrm{sgn}(z_{n+1}[k]) = 0 \neq \mathrm{sgn}(Q_k)$.
  2. Expanding $F_{\rho,\lambda}(Q_k + G_k) = G_k^2 + 2G_k(-(Q_k + G_k))$ gives $-2G_k Q_k - G_k^2$, not $-2G_k Q_k + 3G_k^2$. Because line 697 concludes $F_{\rho,\lambda}(Q_k + G_k) < Q_k^2 = F_{\rho,\lambda}(0)$, the printed $+3 G_k^2$ expression fails that inequality whenever $-3 G_k \le Q_k < -G_k$.
- **Formal counterexamples**: In `Papers/arxiv-2203.00250/AdmmThresholding.lean`:
  - `exists_deadzone_sign_ne_at_minimizer`: exhibits $G = 1$, $Q = 1/2$ where $z^* = h_G(Q) = 0$ is the global minimizer of $F_{\rho,\lambda}$ yet `Real.sign z* = 0 ≠ 1 = Real.sign Q`.
  - `exists_appendix_neg_branch_formula_gt_zero_val`: exhibits $\lambda = \rho = p_k = 1$, $Q = -2$ ($G = 1$, $Q < -G$) where $-2GQ + 3G^2 = 7 > 4 = F_{1,1}(0)$ while the actual value at $z^* = -1$ is $3 < 4$.
- **Amended formalization**: `sign_and_lt_abs_of_stationary_coordProxObj`, `coordProxObj_neg_branch_lt_zero`, and `isMin_nwatvAugLag_z_iff_eq_zUpdate` (`AdmmThresholding.lean`).

### 4. `MSE(n)` Exponent in PSNR Definition (Section V-A, line 347)

- **Source location**: `tbme_weighted_anisotropicTV_20220301.tex`, Section V-A, inline formula immediately after the `PSNR(n)` display (line 347).
- **Printed statement**:
  $$PSNR(n) = 10 \log_{10} \frac{\max(\bm{\sigma}_n \odot \bm{\sigma}_n)}{MSE(n)}, \qquad MSE(n) = \frac{1}{N^2}\sum_{i=1}^{N^2}\left[\bm{\sigma}_n(i) - \bm{\sigma}^\ast(i)\right]^{1/2}.$$
- **Note**: The exponent is printed as $1/2$ instead of $2$. Whenever $\bm{\sigma}_n(i) < \bm{\sigma}^\ast(i)$ (for example comparing background $1.0$ S/m against the Section V-B lung inclusion $1.1$ S/m), the real $1/2$-power is undefined; furthermore, even when $\bm{\sigma}_n(i) > \bm{\sigma}^\ast(i)$ everywhere, replacing exponent $2$ by $1/2$ breaks scale invariance of `PSNR` under unit rescaling $\bm{\sigma} \mapsto c\,\bm{\sigma}$ ($c > 0$).
- **Formal counterexamples**: In `Papers/arxiv-2203.00250/PreprocessingMetrics.lean`:
  - `not_exists_sq_eq_sub_phantom_fin256`: on `Fin 256 × Fin 256`, for positive conductivities $\sigma_n \equiv 1.0$ and $\sigma^* \equiv 1.1$, every difference $\sigma_n(i) - \sigma^*(i) = -1/10 < 0$ has no real square root.
  - `literalPsnr_smul_hundred_fin256`: on `Fin 256 × Fin 256`, for positive differences $\sigma_n \equiv 2$ and $\sigma^* \equiv 1$, rescaling both fields by $c = 100$ shifts the $1/2$-power expression by $+30$ dB, whereas repaired `psnr` satisfies exact scale invariance (`psnr_smul`).
- **Amended formalization**: `meanSquareError` (using exponent `2`), `psnr`, `psnr_lt_psnr_of_meanSquareError_lt`, `psnr_smul`, and `tvPsnr_smul` (`PreprocessingMetrics.lean`).

## Source & Attribution

- **Title**: *A nonlinear weighted anisotropic total variation regularization for electrical impedance tomography*
- **Author(s)**: Yizhuang Song, Yanying Wang, Dong Liu
- **Copyright**: Copyright © 2022 Yizhuang Song, Yanying Wang, Dong Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.00250 (`arXiv:2203.00250v1`, compiled source `tbme_weighted_anisotropicTV_20220301.tex`); arXiv math.AP (2022).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Boundaries

- **Formalized mathematics**: Every mathematical definition, variational identity, optimization reformulation, iterative reconstruction scheme, phantom geometry, and accuracy metric in Sections II–VI and Appendix A of `arXiv:2203.00250v1` is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or unproven conjecture hypotheses.
- **Complete Electrode Model (CEM) instantiation**: The forward PDE model of Section II is formalized on the canonical `TauCeti` Lipschitz-domain Sobolev space $H^1(\Omega)$ via `PaperLib/Analysis/PDE/CompleteElectrode/` (`CompleteElectrode.Basic` and `CompleteElectrode.Sensitivity`) for real, bounded, uniformly elliptic conductivities $\sigma$ (stationary frequency $\omega = 0$, matching Section II's real conductivity $\sigma$ and inverse problem Eqs. (1)–(4)). The complex admittivity $\gamma = \sigma + i\omega\epsilon$ is defined in `Papers.arxiv_2203_00250.admittivity` and specializes to $\sigma$ at $\omega = 0$.
- **ADMM convergence**: Section VI explicitly leaves convergence analysis of the *adaptive* (weight-recomputing) NWATV iteration for future study; accordingly, we prove global optimality of both ADMM subproblems (`isMin_nwatvAugLag_sigma_iff_eq_sigmaUpdate`, `isMin_nwatvAugLag_z_iff_eq_zUpdate`), primal-residual and dual-step convergence to `0` for fixed-weight ADMM (`tendsto_fixedWeightAdmmStep_primal_residual_zero`, `tendsto_fixedWeightAdmmStep_dual_step_zero`), and strict weight positivity, stopping-criterion validity, exterior preservation, and zero-voltage fixed-point recovery for the adaptive MNWATV/NWATV loop (`AlgorithmLoop.lean`, `thorax_cem_mnwatv_end_to_end`).
- **Empirical experiments & plots**: Literature comparison summaries (Section I, Table I), runtime and clinical frame benchmarks (Sections V-B–V-D, Tables II–IV), 3D EIDORS finite-element mesh telemetry, and empirical figure plots (`Figs. 1–10`) are experimental evaluations rather than mathematical theorems; the underlying 2D thorax-lung phantom geometry (`1 ≤ k ≤ 10`), `256 × 256` discretization, `16`-electrode `208 × (256 × 256)` sensitivity linearization, and reconstruction metrics (`RE`, `MSE`, `PSNR`, `\widetilde{RE}`, `\widetilde{PSNR}`) are fully formalized.
- **Discrepancies documented in `## Formalization Notes`**: Four literal discrepancies in the compiled preprint—the omitted minus sign in Eq. (3), the sensitivity row-to-pair index formulas, two steps in the Appendix A soft-thresholding derivation, and the `MSE(n)` exponent in Section V-A—are documented with machine-checked counterexamples and verified repairs in `## Formalization Notes`.

## Module Map

### Supporting `PaperLib` Foundations

- [`PaperLib/Analysis/PDE/CompleteElectrode/Basic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/PDE/CompleteElectrode/Basic.lean): Weak Hilbert-space formulation of the Somersalo–Cheney–Isaacson Complete Electrode Model on bounded Lipschitz domains (`CemSpace`, `cemBilinForm`, `isCoercive_cemBilinForm`, Lax–Milgram `cemSolution`, `isWeakCemSolution_of_normalFlux`, coercivity-sharpness counterexamples, and spherical-cap ball instantiation).
- [`PaperLib/Analysis/PDE/CompleteElectrode/Sensitivity.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/PDE/CompleteElectrode/Sensitivity.lean): Electrode potential map, `impedancePairing`, exact reciprocity and Joule power decomposition, nonvanishing interior potential gradients under disjoint electrode closures, Calderón–Geselowitz sensitivity identity, quadratic Taylor remainder, directional Fréchet derivative, and Harrach–Seo monotonicity inequalities.
- Reuses canonical `PaperLib` optimization and linear-algebra modules (`GeneralTikhonov`, `AdmmSplitting`, `TikhonovLasso`, `LeastSquares`, `SparseRegression`, `SmoothDomain`) alongside `TauCeti` Lipschitz-domain Sobolev spaces (`W1p`, frontier traces, Rellich–Kondrachov, Poincaré–Wirtinger, Lax–Milgram).

### Paper Formalization (`Papers/arxiv-2203.00250/`)

- [`Papers/arxiv-2203.00250.lean`](Papers/arxiv_2203_00250/): Umbrella module re-exporting all nine formalization leaves.
- [`Papers/arxiv-2203.00250/ElectrodeIndexing.lean`](Papers/arxiv_2203_00250/ElectrodeIndexing.lean): Cyclic neighboring-protocol electrode adjacency (`nextElectrode`, `prevElectrode`), non-adjacent ordered pair bijection `Fin (E * (E - 3)) ≃ {pair // IsNonAdjacentPair pair.1 pair.2}` (`nonAdjacentPairEquiv`, `card_nonAdjacentPairs_16`), repaired 1-based row-to-pair formulas, and Section II indexing counterexamples.
- [`Papers/arxiv-2203.00250/ThoraxPhantom.lean`](Papers/arxiv_2203_00250/ThoraxPhantom.lean): Radius-`0.1` m smooth connected 2D thorax disk (`thoraxDisk2D`, `thoraxDiskOpens`), the 10 two-lung orthogonal-ellipse phantom conductivities (`lungPhantomConductivity`, `1 ≤ k ≤ 10`), separation and compact support inside `closedBall 0 0.092`, and isometric transport to `WithLp 2 (ℝ × ℝ)`.
- [`Papers/arxiv-2203.00250/ForwardModel.lean`](Papers/arxiv_2203_00250/ForwardModel.lean): Complex `admittivity`, `neighboringCurrent`, CEM forward solvability (`existsUnique_neighboring_cemSolution`), `adjacentVoltage` reciprocity and power decomposition, Calderón–Geselowitz linearization and $O(\varepsilon^2)$ bound, and 16-electrode 2D thorax disk instantiation with `exists_thoraxDisk_reci_diff_sign_counterexample`.
- [`Papers/arxiv-2203.00250/WeightedTV.lean`](Papers/arxiv_2203_00250/WeightedTV.lean): Linearized least squares, sensitivity column correlation and singularity, penalized regularization, 2D stacked difference operator `stackedDiff`, regularized edge weights `regEdgeIndicator`, `nwatvObj`, `nwatvAugLag`, and unique closed-form `sigmaUpdate` optimality (`isMin_nwatvAugLag_sigma_iff_eq_sigmaUpdate`).
- [`Papers/arxiv-2203.00250/AdmmThresholding.lean`](Papers/arxiv_2203_00250/AdmmThresholding.lean): Soft-thresholding operator `softThresholdFormula`, closed-form `zUpdate`, Appendix A coordinatewise derivative proof and discrepancy counterexamples, Section VI $(\lambda, \rho, \mathbf{y})$ scaling invariance (`zUpdate_scale_invariant`), `yUpdate`, fixed-weight ADMM primal-residual and dual-step convergence, and adaptive `nwatvStep`.
- [`Papers/arxiv-2203.00250/PreprocessingMetrics.lean`](Papers/arxiv_2203_00250/PreprocessingMetrics.lean): Boundary Tikhonov voltage pre-processing (`preprocessedVoltage`), variational uniqueness and dual resolvent form, zero-damping limit, `interiorBlock`, quantitative reconstruction indicators (`relativeError`, `meanSquareError`, `psnr`, `tvRelativeError`, `tvPsnr`), decibel scale invariance (`psnr_smul`), and Section V-A `MSE(n)` witnesses.
- [`Papers/arxiv-2203.00250/AlgorithmLoop.lean`](Papers/arxiv_2203_00250/AlgorithmLoop.lean): Algorithm 1 MNWATV/NWATV iteration (`admmInitState`, `mnwatvStep`, `mnwatvLoop`, `mnwatvReconstruct`, `nwatvReconstruct`), tolerance stopping criterion (`mnwatvLoop_stopping_criterion`), exterior conductivity invariance (`mnwatvReconstruct_of_notMem`), and zero-voltage fixed-point recovery.
- [`Papers/arxiv-2203.00250/AnchoredDifferences.lean`](Papers/arxiv_2203_00250/AnchoredDifferences.lean): Dirichlet-anchored 2D discrete difference matrices (`anchoredDiffX`, `anchoredDiffY`), unconditional joint-trivial-kernel well-posedness (`hasJointTrivialKernel_stackedDiff_anchored`), and the `256 × 256` thorax-lung phantom sampling benchmark (`benchmark_fin256_sectionVB`).
- [`Papers/arxiv-2203.00250/SensitivityMatrix.lean`](Papers/arxiv_2203_00250/SensitivityMatrix.lean): Piecewise-constant mesh perturbation (`piecewisePerturbation`), `E(E - 3) × N` CEM sensitivity matrices (`unsignedSensitivityMatrix`, `cemSensitivityMatrix`), exact partition linearization (`cemSensitivityMatrix_mulVec_apply`), `256 × 256` pixel partition and quadratic error bound (`abs_thoraxSensitivityMatrix_mulVec_sub_le`), and end-to-end 16-electrode 2D thorax-lung CEM + MNWATV/NWATV pipeline (`thorax_cem_mnwatv_end_to_end`).
