# MmWave 6D Radio Localization with a Snapshot Observation from a Single BS (`arXiv:2204.05189v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical model, maximum-likelihood and manifold optimization formulation, three-step geometric 6D estimator, analytical localization Jacobian, Fisher information / constrained Cramér–Rao bounds, and appendices of Mohammad A. Nazari, Gonzalo Seco-Granados, Pontus Johannisson, and Henk Wymeersch, *MmWave 6D Radio Localization with a Snapshot Observation from a Single BS* (`arXiv:2204.05189v2`), developed inside `namespace Papers.arxiv_2204_05189` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *MmWave 6D Radio Localization with a Snapshot Observation from a Single BS*
- **Author(s)**: Mohammad A. Nazari, Gonzalo Seco-Granados, Pontus Johannisson, Henk Wymeersch
- **Copyright**: Copyright © 2022 Mohammad A. Nazari, Gonzalo Seco-Granados, Pontus Johannisson, Henk Wymeersch (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.05189 (`arXiv:2204.05189v2`); arXiv eess.SP (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: All definitions, derivations, estimators, Fisher information / Schur-complement EFIM / Stoica–Ng CCRB matrix inequalities, RMSE bounds, and appendices in Sections II–V and Appendices A–C of `main.tex` (`arXiv:2204.05189v2`), as well as the Section VI-A Euler-angle orientation and path-loss/antenna-pattern channel gain formulas, Table I default indoor geometry, and Section VI-B Eq. (45) Von Mises Fisher information identity (`κ I₁(κ) / I₀(κ)`).
- **Out-of-scope empirical content**: Section VI's Monte Carlo MATLAB/Manopt simulations (CDF, RMSE vs. transmit power, parameter-sweep curves, and contour plots in Figures 6–11) are empirical simulation experiments rather than mathematical theorems; the underlying geometric/FIM models and Table I indoor configuration are verified directly in Lean (`WitnessesAndErrata.lean`).
- **Source discrepancies**: Five compiled-source statement discrepancies (with counterexamples on genuine intended-domain carriers paired with sharp repaired theorems) and one Section II-B / V-A noise-figure and pilot-scaling convention note are documented in [Formalization Notes](#formalization-notes).

## Canonical Carriers & Upstream Reuse

The formalization states all geometric, manifold, probability, and statistical results directly on shared upstream carriers:
- **3D Euclidean geometry & `SO(3)`**: `EuclideanSpace ℝ (Fin 3)`, `WithLp.toLp 2`, `crossProduct` (`⨯₃`), `Matrix.specialOrthogonalGroup (Fin 3) ℝ`, `Dynamics.rotMat{X,Y,Z}`, `TauCeti.crossProductMatrix`, `Matrix.exp_smul_crossProductMatrix_of_unit`, `Real.arctan2`, `Real.arccos`, `Complex.slitPlane`.
- **Manifold optimization**: `Matrix.orthogonalRiemannianGrad`, `Matrix.stiefelPolarFactor`, `Matrix.stiefelTangentSubspace`, `Matrix.posSemidefRpow`.
- **Likelihoods & Fisher information**: `TauCeti.Probability.vonMisesPDFReal`, `TauCeti.Probability.vonMisesMeasure`, `TauCeti.Probability.multivariateGaussianPDFReal`, `TauCeti.Probability.properComplexGaussianMeasure`, `InformationTheory.fisherMatrix`, `InformationTheory.fisherInfo`, `InformationTheory.HasScoreAt`, `InformationTheory.HasLinearScoreOpAt`, `InformationTheory.dotProduct_mulVec_fisherMatrix_inv_le_integral`, and `Matrix.schurComplement`. Note that `TauCeti.Probability.vonMisesPDFReal` is normalized with respect to the unit-mass Haar probability measure `AddCircle.haarAddCircle` rather than `[0, 2π)` Lebesgue measure (which carries an extra `1 / (2π)` factor per angle in Eqs. (8a)–(8b)); this constant scale factor `(2π)^{-4(M+1)}` cancels in the Eq. (13) negative log-likelihood `negLogLikelihood` and ML equivalence `jointMeasurementLikelihood_le_iff_negLogLikelihood_le`.

## Section-to-Module Mapping

| Paper Section / Equations | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Root umbrella export | [`Papers/arxiv_2204_05189.lean`](Papers/arxiv_2204_05189/) | Re-exports all eight formalization modules |
| Sec. II (System Model), Eqs. (1)–(6), Sec. VI-A setup | [`GeometryModel.lean`](Papers/arxiv_2204_05189/GeometryModel.lean) | `actSO3`, `dirVec`, `arrivalDir`, `departureDir`, `aoaAz`, `aoaEl`, `aodAz`, `aodEl`, `toa`, `los_direction_condition`, `arrayResponse`, `noiselessSignal`, `eulerRotation`, `channelGainSq` |
| Sec. III (6D Localization Methodology), Eqs. (7)–(17), Sec. VI-B Eq. (45) | [`LikelihoodAndManifold.lean`](Papers/arxiv_2204_05189/LikelihoodAndManifold.lean) | `toaLikelihood`, `anglePairLikelihood`, `jointMeasurementLikelihood`, `negLogLikelihood`, `jointMeasurementLikelihood_le_iff_negLogLikelihood_le`, `so3TangentProj`, `so3PolarRetractionMat`, `so3PolarRetractionMat_mem_specialOrthogonalGroup`, `riemannianGradientStep`, `hasScoreAt_vonMisesMeasure`, `fisherInfo_vonMisesMeasure` |
| Sec. IV-A Eq. (24), Sec. IV-B Eq. (26), Appendices B–C | [`HalfLineDistance.lean`](Papers/arxiv_2204_05189/HalfLineDistance.lean) | `orthoProjMat`, `orthoProj`, `unconstrainedT1`, `unconstrainedT2`, `halfLineDistSq`, `isLeast_halfLineDistSq`, `halfLineDist_eq_zero_iff_intersect`, `skewLinesClosestPoint`, `isLeast_sum_lineSqDist_skewLinesClosestPoint` |
| Appendix A, Eqs. (46)–(52), Sec. V-B Eq. (37) | [`JacobianDerivatives.lean`](Papers/arxiv_2204_05189/JacobianDerivatives.lean) | `auxUnitA`, `auxUnitD`, `dAoaElDRUE`, `dAoaAzDRUE`, `gradElU`, `gradAzU`, `chanMap`, `localizationJacobian`, `hasFDerivAt_chanMap` |
| Sec. IV-A (Estimation of UE Rotation Matrix), Lemmas 1–2, Eqs. (18)–(25) | [`RotationEstimate.lean`](Papers/arxiv_2204_05189/RotationEstimate.lean) | `baseLoSMatrix`, `baseLoSMatrix_antiparallel_singularity`, `tendsto_baseLoSMatrix_of_unit_orth`, `baseLoSRotation`, `actSO3_baseLoSRotation`, `axisAngleMatrix`, `losCompatibleRotation`, `losCompatibleRotation_mem_iff`, `scaledPos`, `nlosHalfLineDistances`, `rotationSearchObjective`, `noiseless_rotation_recovery_unique` |
| Sec. IV-B–C, Eqs. (26)–(32) | [`PositionAndClockEstimate.lean`](Papers/arxiv_2204_05189/PositionAndClockEstimate.lean) | `scaledIPEstimate`, `betaCoeff`, `rho0Estimate`, `isLeast_rho0Estimate`, `estUEPos`, `estIPPos`, `biasEstimate`, `isLeast_biasEstimate`, `noiseless_step2_recovery`, `noiseless_step3_recovery`, `endToEnd_noiseless_6d_recovery_and_ml_optimal`, `endToEnd_noiseless_6d_from_angles` |
| Sec. V (Fisher Information Analysis), Eqs. (33)–(40) | [`FisherInformation.lean`](Papers/arxiv_2204_05189/FisherInformation.lean) | `slepianBangsMatrix`, `fisherMatrix_noiselessSignalChan`, `fisherMatrix_noiselessSignalChan_of_noiseFigure`, `fisherMatrix_noiselessSignalChan_scaled`, `efimChannel`, `inv_toBlocks₁₁_inv_eq_efimChannel`, `locFIM`, `fisherMatrix_comp_locJacobian`, `so3Constraint`, `constraintJacobian_mul_ccrbTangentBasis`, `constraintJacobian_mulVec_eq_zero_iff`, `ccrbMatrix_le_mseMatrix`, `oeb_sq_le_integral`, `peb_sq_le_integral`, `ipeb_sq_le_integral`, `seb_sq_le_integral` |
| Table I witnesses & compiled-source counterexamples | [`WitnessesAndErrata.lean`](Papers/arxiv_2204_05189/WitnessesAndErrata.lean) | `witnessLocVec`, `table1_nondegenerate_and_endToEnd_recovery`, `table1_jacobian_regular_and_hasFDerivAt_chanMap`, `table1_ccrb_witness`, `erratum1_lemma1_antiparallel`–`erratum5_step3_bias_sign` |

## Build

```bash
lake build
```

## Formalization Notes

### Compiled-Source Discrepancies and Formalization Notes (`arXiv:2204.05189v2`)

All entries below concern active compiled TeX in `main.tex` (`arXiv:2204.05189v2`). Counterexamples 1–5 are verified on genuine intended-domain carriers in [`WitnessesAndErrata.lean`](Papers/arxiv_2204_05189/WitnessesAndErrata.lean) and paired with the corresponding sharp theorems.

### 1. Lemma 1: Missing Antiparallel Exclusion in `R̃` (`main.tex:448–462`, Eqs. (18)–(20))

- **Source statement**: Lemma 1 (Eq. (19)) defines
  $$\widetilde{\mathbf{R}} = \mathbf{I} + [\mathbf{d}]_\times + \frac{1}{1 - \mathbf{d}_{\mathrm{A},0}^\top \mathbf{R}_{\mathrm{BS}}\mathbf{d}_{\mathrm{D},0}}[\mathbf{d}]_\times^2, \qquad \mathbf{d} = -\mathbf{d}_{\mathrm{A},0}\times \mathbf{R}_{\mathrm{BS}}\mathbf{d}_{\mathrm{D},0},$$
  and asserts that $\widetilde{\mathbf{R}}\in\mathrm{SO}(3)$ solves the LoS alignment relation $\mathbf{R}_{\mathrm{BS}}\mathbf{d}_{\mathrm{D},0} = -\mathbf{R}_{\mathrm{UE}}\mathbf{d}_{\mathrm{A},0}$ (Eq. (18)) without excluding the configuration $\mathbf{d}_{\mathrm{A},0} = \mathbf{R}_{\mathrm{BS}}\mathbf{d}_{\mathrm{D},0}$ (where the desired rotated target $-\mathbf{R}_{\mathrm{BS}}\mathbf{d}_{\mathrm{D},0}$ is antiparallel to $\mathbf{d}_{\mathrm{A},0}$).
- **Discrepancy**: When $\mathbf{d}_{\mathrm{A},0} = \mathbf{R}_{\mathrm{BS}}\mathbf{d}_{\mathrm{D},0}$ (which occurs physically when the UE reference axes are rotated by $\pi$ relative to the BS along the LoS direction, e.g. $\mathbf{p}_{\mathrm{BS}} = \mathbf{0}$, $\mathbf{p}_{\mathrm{UE}} = [0,0,1]^\top$, $\mathbf{R}_{\mathrm{BS}} = \mathbf{I}$, $\mathbf{R}_{\mathrm{UE}} = \mathbf{R}_x(\pi)$), both the denominator $1 - \mathbf{d}_{\mathrm{A},0}^\top \mathbf{R}_{\mathrm{BS}}\mathbf{d}_{\mathrm{D},0}$ and the cross-product vector $\mathbf{d}$ vanish on $S^2$. Thus Eq. (19) is an indeterminate $0/0$ singularity with no continuous extension: along any unit-speed orthonormal approach arc $\mathbf{v}(\theta) = \cos\theta\,\mathbf{u} + \sin\theta\,\mathbf{w}$ ($\theta \to 0^+$), $\widetilde{\mathbf{R}}(\mathbf{u}, \mathbf{v}(\theta))$ converges to the approach-dependent $180^\circ$ rotation $\mathbf{I} + 2[-(\mathbf{u}\times\mathbf{w})]_\times^2$ mapping $\mathbf{u} \mapsto -\mathbf{u}$ ($\neq \mathbf{I}$).
- **Witnesses & singularity analysis**: [`erratum1_lemma1_antiparallel`](Papers/arxiv_2204_05189/WitnessesAndErrata.lean#L791), [`baseLoSMatrix_antiparallel_singularity`](Papers/arxiv_2204_05189/RotationEstimate.lean#L206), [`tendsto_baseLoSMatrix_of_unit_orth`](Papers/arxiv_2204_05189/RotationEstimate.lean#L261), and [`antiparallel_limit_mulVec_ne`](Papers/arxiv_2204_05189/RotationEstimate.lean#L284).
- **Repaired formulation**: [`baseLoSMatrix_mem_specialOrthogonalGroup`](Papers/arxiv_2204_05189/RotationEstimate.lean#L418), [`baseLoSMatrix_mulVec`](Papers/arxiv_2204_05189/RotationEstimate.lean#L441), and [`actSO3_baseLoSRotation`](Papers/arxiv_2204_05189/RotationEstimate.lean#L496) add the explicit guard $\mathbf{d}_{\mathrm{A},0} \neq \mathbf{R}_{\mathrm{BS}}\mathbf{d}_{\mathrm{D},0}$.

### 2. Appendix B: Projector Index Typo in $\check{\delta}_2$ (`main.tex:1582`)

- **Source statement**: In Appendix B, the second boundary distance formula reads
  $$\check{\delta}_2 \triangleq (\mathbf{p}_{12}^\top \mathbf{P}_{\perp}(\mathbf{d}_1)\mathbf{p}_{12})^{1/2},$$
  repeating $\mathbf{P}_{\perp}(\mathbf{d}_1)$ from $\check{\delta}_1$ on line `1581`.
- **Discrepancy**: In the Case 3 boundary configuration ($t_1 = 0$, $t_2 = \check{t}_2 = \mathbf{d}_2^\top \mathbf{p}_{12} \ge 0$), minimizing over $t_2$ along $\ell_2$ projects $\mathbf{p}_{12}$ orthogonally onto $\mathbf{d}_2^\perp$, which requires $\mathbf{P}_{\perp}(\mathbf{d}_2) = \mathbf{I} - \mathbf{d}_2\mathbf{d}_2^\top$. Using $\mathbf{P}_{\perp}(\mathbf{d}_1)$ yields $\check{\delta}_2 = 2$ on $\mathbf{p}_1 = [1,2,0]^\top$, $\mathbf{d}_1 = [1,0,0]^\top$, $\mathbf{p}_2 = \mathbf{0}$, $\mathbf{d}_2 = [0,1,0]^\top$, whereas the exact minimum half-line distance is $1$.
- **Counterexample**: [`erratum2_appendixB_delta2Check`](Papers/arxiv_2204_05189/WitnessesAndErrata.lean#L846).
- **Repaired formulation**: [`boundaryDelta2CheckSq`](Papers/arxiv_2204_05189/HalfLineDistance.lean#L680) defines $\mathbf{p}_{12}^\top \mathbf{P}_{\perp}(\mathbf{d}_2)\mathbf{p}_{12}$ and [`isLeast_halfLineDistSq`](Papers/arxiv_2204_05189/HalfLineDistance.lean#L887) / [`isLeast_halfLineDist`](Papers/arxiv_2204_05189/HalfLineDistance.lean#L966) prove exact global KKT optimality.

### 3. Appendix B: Strict Inequalities Drop Boundary Optima (`main.tex:1570, 1580`)

- **Source statement**: Appendix B writes the positivity guards for the unconstrained and single-ray boundary branches with strict componentwise inequalities: $\boldsymbol{t}^* > \mathbf{0}_2$ (line `1570`), $[\check{t}_1, \check{\lambda}_2]^\top > \mathbf{0}_2$ (line `1580`), and $[\check{t}_2, \check{\lambda}_1]^\top > \mathbf{0}_2$ (line `1580`), falling back otherwise to $\delta_{\min} = \Vert\mathbf{p}_{12}\Vert$.
- **Discrepancy**: Whenever an optimal multiplier or parameter vanishes on the boundary (for instance, on $\mathbf{p}_1 = [2,0,1]^\top$, $\mathbf{d}_1 = [-1,0,0]^\top$, $\mathbf{p}_2 = \mathbf{0}$, $\mathbf{d}_2 = [0,1,0]^\top$, where $\boldsymbol{t}^* = [2, 0]^\top$, $[\check{t}_1, \check{\lambda}_2] = [2, 0]$, and $[\check{t}_2, \check{\lambda}_1] = [0, -2]$), all three strict `> 0` conditions fail simultaneously, so the literal strict decision tree returns $\Vert\mathbf{p}_{12}\Vert = \sqrt{5}$ instead of the true minimum distance $1$ attained at $(t_1, t_2) = (2, 0)$.
- **Counterexample**: [`erratum3_appendixB_strictInequality`](Papers/arxiv_2204_05189/WitnessesAndErrata.lean#L920).
- **Repaired formulation**: [`halfLineDistSq`](Papers/arxiv_2204_05189/HalfLineDistance.lean#L724) replaces every strict `>` guard by non-strict `≥ 0`, under which [`isLeast_halfLineDistSq`](Papers/arxiv_2204_05189/HalfLineDistance.lean#L887) holds unconditionally for all pairs of unit half-lines in $\mathbb{R}^3$.

### 4. Step 2: Non-Negativity of $\hat{\rho}_0$ Under Negative ToA Noise (`main.tex:782`)

- **Source statement**: In Section IV-B (`main.tex:782`), after noting $\beta_m = \rho_m^\prime + \Vert\mathbf{d}_{\mathrm{D},0} - \rho_m^\prime\mathbf{d}_{\mathrm{D},m}^\prime\Vert - 1 \ge 0$ by the triangle inequality, the text infers: *"Hence, $\hat{\rho}_0 \ge 0$, and the solution is meaningful."*
- **Discrepancy**: While $\beta_m \ge 0$ holds unconditionally ([`betaCoeff_nonneg`](Papers/arxiv_2204_05189/PositionAndClockEstimate.lean#L331)), $\hat{\rho}_0 = \bm{\beta}^\top\bm{\Delta}/(\bm{\beta}^\top\bm{\beta})$ also depends on $\Delta_m = c(\tau_m - \tau_0)$. In the noiseless case (or whenever $\tau_m \ge \tau_0$ for all $m$), $\Delta_m \ge 0$ guarantees $\hat{\rho}_0 \ge 0$; however, under measurement noise making $\tau_m < \tau_0$ (e.g. $M=1$ with $\mathbf{p}_{\mathrm{BS}}=\mathbf{0}$, $\mathbf{p}_{\mathrm{UE}}=[1,0,0]^\top$, $\mathbf{p}_1=[0,1,0]^\top$, and $\bm{\tau}=[2/c, 1/c]^\top$), $\Delta_0 = -1$ and $\beta_0 > 0$ give $\hat{\rho}_0 < 0$.
- **Counterexample**: [`erratum4_step2_rho0_neg`](Papers/arxiv_2204_05189/WitnessesAndErrata.lean#L1003).
- **Repaired formulation**: [`rho0Estimate_nonneg`](Papers/arxiv_2204_05189/PositionAndClockEstimate.lean#L546) assumes $0 \le \bm{\beta}^\top \bm{\Delta}$, and [`rho0Estimate_nonneg_of_forall_nonneg`](Papers/arxiv_2204_05189/PositionAndClockEstimate.lean#L556) proves $0 \le \hat{\rho}_0$ from $\forall m,\, 0 \le \Delta_m$.

### 5. Step 3: Sign Typo in Clock-Bias Objective vs. Estimator (`main.tex:807, 817`, Eq. (32))

- **Source statement**: Eq. (32) (`main.tex:807`) states
  $$\hat{b} = \arg\min_b \Vert \bm{\tau} - \hat{\bm{\tau}}(\hat{\rho}_0) + b\mathbf{1}_{M+1}\Vert^2,$$
  followed on line `817` by the closed-form solution $\hat{b} = \mathbf{1}^\top(\bm{\tau} - \hat{\bm{\tau}}(\hat{\rho}_0))/(M+1)$.
- **Discrepancy**: Under the physical ToA definition $\tau_m = \hat{\tau}_m + b$ (`main.tex:176–177`), the closed-form formula $\mathbf{1}^\top(\bm{\tau} - \hat{\bm{\tau}}(\hat{\rho}_0))/(M+1)$ accurately recovers $+b$ and is the unique global minimizer of $\Vert \bm{\tau} - \hat{\bm{\tau}}(\hat{\rho}_0) - b\mathbf{1}_{M+1}\Vert^2$, whereas the literal $+b\mathbf{1}_{M+1}$ objective in Eq. (32) is uniquely minimized at $-\hat{b}$. For example, when $M=1$ and $b=1$ under noiseless $\bm{\tau}$, $\hat{b} = 1$, giving value $0$ for the `-` objective and $16 > 0$ for the literal `+` objective (whose minimum is $0$ at $b' = -1$).
- **Counterexample**: [`erratum5_step3_bias_sign`](Papers/arxiv_2204_05189/WitnessesAndErrata.lean#L1057).
- **Repaired formulation**: [`isLeast_biasEstimate`](Papers/arxiv_2204_05189/PositionAndClockEstimate.lean#L687) proves unique global optimality of `biasEstimate` for $\Vert \bm{\tau} - \hat{\bm{\tau}}(\hat{\rho}_0) - b'\mathbf{1}_{M+1}\Vert^2$, while [`isLeast_biasEstimate_literal_add`](Papers/arxiv_2204_05189/PositionAndClockEstimate.lean#L717) characterizes the literal `+ b' 1_{M+1}` minimizer as `-biasEstimate`.

### 6. Section V-A: Slepian–Bangs Noise Figure $n_0$ and Pilot-Energy Factor $E_{\mathrm{s}}$ (`main.tex:138, 860, 945`, Eq. (34))

- **Source statement**: Eq. (34) (`main.tex:860`) writes
  $$[\mathbf{J}_{\bm{\eta}_{\mathrm{ch}}}]_{i,j} = \frac{2 E_\mathrm{s}}{N_0} \sum_{k=1}^K \sum_{n=1}^N \Re \left\{ \frac{\partial \widetilde{y}_{k,n}^{\mathsf{H}}}{\partial [\bm{\eta}_{\mathrm{ch}}]_i} \frac{\partial \widetilde{y}_{k,n}}{\partial [\bm{\eta}_{\mathrm{ch}}]_j} \right\}.$$
- **Discrepancy & convention**: In Section II-B (`main.tex:138`), the AWGN vector $\bm{n}_{k,n} \in \mathbb{C}^{N_{\mathrm{UE}}}$ has covariance $n_0 N_0 \mathbf{I}_{N_{\mathrm{UE}}}$ (including the UE noise figure $n_0$) and $\Vert\bm{w}_k\Vert = 1$, so the projected scalar noise $\bm{w}_k^{\mathsf{H}}\bm{n}_{k,n}$ has variance $\sigma^2 = n_0 N_0$; thus Eq. (34) omits $n_0$ in the denominator. Moreover, $E_\mathrm{s}$ enters as a prefactor $\frac{2 E_\mathrm{s}}{n_0 N_0}$ when the pilot amplitude $\sqrt{E_\mathrm{s}}$ is factored out of $x_{k,n} = \sqrt{E_\mathrm{s}}\,\tilde{x}_{k,n}$ (as in Section VI-A `main.tex:945`, with $|\tilde{x}_{k,n}| = 1$), whereas when $x_{k,n}$ already carries the pilot amplitude inside $\widetilde{y}_{k,n}$, the Slepian–Bangs prefactor is $\frac{2}{n_0 N_0}$.
- **Formalized theorems**: [`fisherMatrix_noiselessSignalChan_of_noiseFigure`](Papers/arxiv_2204_05189/FisherInformation.lean#L578) proves the unfactored identity with prefactor `2 / (n0 * N0)` under `σ ^ 2 = n0 * N0`, and [`fisherMatrix_noiselessSignalChan_scaled`](Papers/arxiv_2204_05189/FisherInformation.lean#L596) proves the factored identity with prefactor `2 * Es / (n0 * N0)` when `x_{k,n} = √E_s x̃_{k,n}`.
