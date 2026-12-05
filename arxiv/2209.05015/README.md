# Formalization of *Orthogonal Time Frequency Space Modulation -- Part III: ISAC and Potential Applications*

Lean 4 formalization of the mathematical system models, delay-Doppler (DD) transforms, estimators, information-theoretic and Cramér–Rao bounds, and channel models presented in Weijie Yuan, Zhiqiang Wei, Shuangyang Li, Robert Schober, and Giuseppe Caire, *Orthogonal Time Frequency Space Modulation -- Part III: ISAC and Potential Applications* (`arXiv:2209.05015v1`).

## Formalization Notes

The following discrepancies were identified when formalizing the compiled LaTeX source
`OTFS_tutorial.tex` (`arXiv:2209.05015v1`).

### 1. Column-Major Vectorization Index in Eq. (12)

* **Source location**: Section II-B, Eq. (12), line 325 of `OTFS_tutorial.tex` (`arXiv:2209.05015v1`).
* **Compiled statement**: For an $M \times N$ delay-Doppler grid with delay index $l' \in \{0, \ldots, M-1\}$ and Doppler index $k' \in \{0, \ldots, N-1\}$, the paper writes $\mathbf{r}^i_{\mathrm{DD}} = G_a \mathbf{X}^i_{\mathrm{DD}} \mathbf{h}^i_{\mathrm{DD}} + \mathbf{w}^i_{\mathrm{DD}}$ and states that the $(N k' + l')$-th element of $\mathbf{h}^i_{\mathrm{DD}}$ is $H^i_{\mathrm{DD}}[l', k']$.
* **Note**: For a column-major stacking of $M$ rows (delay) by $N$ columns (Doppler) into a vector of length $MN$, the index of $(l', k')$ is $M k' + l'$, not $N k' + l'$. Whenever $M > N$ (including the paper's own simulation parameters $M = 128$, $N = 20$ in Section III-B), the map $(l', k') \mapsto N k' + l'$ is not injective; whenever $M < N$, it exceeds the vector length $MN$. Only for square grids $M = N$ do the two expressions coincide.
* **Lean counterexamples** (`Papers.arxiv_2209_05015` in `SteeringAndChannels.lean`):
  * `erratum_eq12_index_not_injective_sim`: for $(M, N) = (128, 20)$, the distinct grid pairs $(20, 0)$ and $(0, 1)$ both map to $20$ under `paperEq12Index 20`.
  * `erratum_eq12_index_out_of_bounds`: for $(M, N) = (2, 3)$, the valid grid pair $(1, 2)$ maps to $7 \ge 6 = 2 \cdot 3$ under `paperEq12Index 3`.
* **Amended formalization**: `colMajorEquiv` maps `(l', k') : Fin M × Fin N` bijectively to `M * k'.val + l'.val` in `Fin (M * N)`, under which `ddCircConv_eq_mulVec` establishes the exact matrix-vector identity $\mathbf{r}^i_{\mathrm{DD}} = G_a \mathbf{X}^i_{\mathrm{DD}} \mathbf{h}^i_{\mathrm{DD}} + \mathbf{w}^i_{\mathrm{DD}}$ for arbitrary positive $M, N$.

### 2. Inverted Coordinate Ratio in Angle Prediction Eq. (17)

* **Source location**: Section III-B, Eq. (17), lines 354–356 of `OTFS_tutorial.tex` (`arXiv:2209.05015v1`), relative to Eq. (14)–(15), lines 344–346.
* **Compiled statement**: Eq. (14)–(15) express the estimated target coordinates as
  $$\hat{p}_{x,i} = \frac{c\hat{\eta}_i \sin \hat{\theta}_i}{2}, \qquad \hat{p}_{y,i} = \frac{c\hat{\eta}_i \cos \hat{\theta}_i}{2},$$
  measuring the angle $\theta_i$ clockwise from the broadside $+y$-axis (consistent with the ULA steering vector $\mathbf{a}_{N_t}(\theta_i)$ in Eq. (3)). Eq. (17) then writes the predicted angle from $\tilde{\mathbf{p}}_i = [\tilde{p}_{x,i}, \tilde{p}_{y,i}]^{\mathrm{T}}$ as
  $$\tilde{\theta}_i = \arctan \frac{\tilde{p}_{y,i}}{\tilde{p}_{x,i}}.$$
* **Note**: With $p_x = d \sin\theta$ and $p_y = d \cos\theta$, we have $p_y / p_x = \cot \theta$ rather than $\tan \theta$, whereas $\tan \theta = p_x / p_y$. Consequently, for any target at angle $\hat{\theta}_i \in (0, \pi/2) \setminus \{\pi/4\}$ with $\Delta T = 0$ (or zero velocity $\hat{\mathbf{v}}_i = \mathbf{0}$), literal Eq. (17) evaluates to the complementary angle $\frac{\pi}{2} - \hat{\theta}_i \neq \hat{\theta}_i$ (and divides by zero at broadside $\hat{\theta}_i = 0$).
* **Lean counterexamples** (`Papers.arxiv_2209_05015` in `SensingAssistedComm.lean`):
  * `erratum_eq17_angle_complement`: for any $c > 0$, $\eta > 0$, and $\theta \in (0, \pi/2)$, `paperEq17Angle (estimatePosition c η θ) = Real.pi / 2 - θ`.
  * `erratum_eq17_angle_mismatch_of_pos` and `erratum_eq17_angle_mismatch`: for $c = 3 \times 10^8$, $\eta = 10^{-6}$, and $\theta = \pi / 6 \in (-\pi/2, \pi/2)$, `paperEq17Angle (estimatePosition c η (π / 6)) = π / 3 ≠ π / 6`.
* **Amended formalization**: `predictAngle` defines $\tilde{\theta}_i = \arctan(\tilde{p}_{x,i} / \tilde{p}_{y,i})$, for which `predictAngle_estimatePosition`, `predictAngle_predictPosition_zero`, and `predictAngle_predictPosition_radial` prove exact angle recovery for all $\theta \in (-\pi/2, \pi/2)$.

## Source & Attribution

- **Title**: *Orthogonal Time Frequency Space Modulation -- Part III: ISAC and Potential Applications*
- **Author(s)**: Weijie Yuan, Zhiqiang Wei, Shuangyang Li, Robert Schober, Giuseppe Caire
- **Copyright**: Copyright © 2022 Weijie Yuan, Zhiqiang Wei, Shuangyang Li, Robert Schober, Giuseppe Caire (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.05015 (`arXiv:2209.05015v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results are proved in Lean 4 (`v4.36.0`) with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s, covering Sections I–IV and Equations (1)–(25) of `arXiv:2209.05015v1` (`OTFS_tutorial.tex`). Time-varying channel impulse responses written with Dirac delta kernels (Eqs. 4, 7, 25) are formalized directly via their continuous-time delay-Doppler and multiscale-multilag operators on transmitted signals, and statistical estimation, LMMSE, and unified ISAC feasibility/range-ML results (Eqs. 21–24) are instantiated on concrete finite-dimensional Euclidean and Gaussian probability models. Numerical Monte Carlo simulation curves (such as the simulated BER comparison in Fig. 2) are represented through exact analytical AWGN BPSK BER formulas, monotonicity/Chernoff bounds, and simulation parameter checks rather than stochastic simulation sampling. Two minor formula discrepancies found in the compiled text (Eq. (12) vectorization index and Eq. (17) angle ratio) are repaired and documented with Lean counterexamples in `## Formalization Notes`.

## Module Overview and Section Mapping

| Paper Section / Equations | Lean Module | Key Formalized Content |
|:--- |:--- |:--- |
| Sec. II-A, IV-B (Eqs. 1, 6, 11) | [Transforms.lean](Papers/arxiv_2209_05015/Transforms.lean) | `isfft`, `sfft`, `isfftEquiv`, Plancherel unitarity, uniform TF spreading of `ddImpulse`, continuous-time `heisenbergMod` and `wignerDemod`, ideal-pulse single-path (`otfsDemod_singlePath`) and multi-path (`otfsDemod_multiPath`) DD input-output theorems, and `rectPulse` biorthogonality witness. |
| Sec. II-A & II-B (Eqs. 2–5, 7–12) | [SteeringAndChannels.lean](Papers/arxiv_2209_05015/SteeringAndChannels.lean) | ULA steering vectors (`ulaSteering`), transmit beamforming (`txBeamVector`, `beamformingMatrix`), asymptotic steering orthogonality and end-fire/mirror counterexamples, LoS communication and multi-target sensing echoes, massive-MIMO interference suppression, `ddCircConv`, `colMajorEquiv`, `ddConvMatrix`, 2D-DFT BCCB diagonalization, and Eq. (12) formalization note counterexamples. |
| Sec. III-A (Eq. 13) | [SensingEstimation.lean](Papers/arxiv_2209_05015/SensingEstimation.lean) | Matched filtering (`matchedFilterVec`), constant-modulus zero-sidelobe autocorrelation, complex ML / normal equations, real linear Gaussian model (`linearGaussianModel`), OLS unbiasedness and covariance, Gaussian Fisher information and Cramér–Rao bound attainment (`cramerRao_linearGaussianModel`, `olsEstimator_attains_cramerRao`), LMMSE optimality (`lmmse_mse_le`), and unique peak-picking delay-Doppler recovery (`peakPicking_unique_max`). |
| Sec. III-B, Fig. 2 (Eqs. 14–18) | [SensingAssistedComm.lean](Papers/arxiv_2209_05015/SensingAssistedComm.lean) | Round-trip/one-way delay and Doppler conversion, 2D localization and velocity recovery in `EuclideanSpace ℝ (Fin 2)` (`estimatePosition`, `estimateVelocity`), kinematic prediction (`predictPosition`), repaired broadside angle recovery (`predictAngle`) with Eq. (17) counterexamples, downlink DD pre-equalization (`ddPreEqualize`, `otfsDemod_commReceivedTimeSignal_eq18`), simulation parameters, and analytical AWGN BPSK BER (`bpskBer`, `bpsk_ml_detection_error_prob`, `bpskBer_le_exp_neg`). |
| Sec. III-C & Sec. IV (Eqs. 19–25) | [ISACTradeoffAndApplications.lean](Papers/arxiv_2209_05015/ISACTradeoffAndApplications.lean) | Unified DD signaling (`unifiedSensingEcho`, `unifiedCommRx`), CRB trace convexity (`strictConvexOn_crbTrace_posDef`), DD MIMO channel capacity positivity, concavity, and Hadamard trace bound (`ddChannelCapacity`, `concaveOn_ddChannelCapacity`, `ddChannelCapacity_le_card_mul_logb`), ISAC feasibility (`isacFeasibleSignals`), cross-correlation diagonal dominance (`crossCorrMatrix`), ML range optimality (`isMaxOn_delayLogLikelihood_iff`), underwater MSML operator and $L^2$ scaling (`msmlChannelOp`, `integral_norm_sq_msml_singlePath`), static optical multipath, and quasi-periodic SAGIN grids. |
| Umbrella Re-export | [arxiv_2209_05015.lean](Papers/arxiv_2209_05015/) | Publicly exports all five formalization modules under `namespace Papers.arxiv_2209_05015`. |
