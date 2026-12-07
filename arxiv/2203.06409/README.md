# Optimal Precoding Design for Monostatic ISAC Systems: MSE Lower Bound and DoF Completion

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical model, spectral MSE lower bounds, degrees-of-freedom (DoF) completion scheme, and semidefinite relaxation (SDR) rank-one optimality results of Yuanhao Cui, Fan Liu, Weijie Yuan, Junsheng Mu, Xiaojun Jing, and Derrick Wing Kwan Ng, *"Optimal Precoding Design for Monostatic ISAC Systems: MSE Lower Bound and DoF Completion"* (`arXiv:2203.06409v1`).

## Formalization Notes

Read against compiled source `bare_jrnl.tex` (`arXiv:2203.06409v1`).

### 1. Prior Covariance Omitted in the LMMSE Estimator Formula (Eq. 9)

- **Location**: `bare_jrnl.tex`, Section II-D, Eq. (9) (line 148).
- **Note**: Eq. (9) writes
  $$\mathbf{g}_{\mathrm{MMSE}} = (\bar{\mathbf{X}}^H \bar{\mathbf{X}} + \delta_{\mathrm{S}}^2 \mathbf{I})^{-1} \bar{\mathbf{X}}^H \mathbf{y}_{\mathrm{S}}$$
  for a zero-mean Gaussian target vector $\mathbf{g} \sim \mathcal{CN}(\mathbf{0}, \mathbf{R}_{\mathrm{g}})$, and immediately states in Eq. (10) (line 154) that the resulting MSE is $\mathrm{Tr}\{(\delta_{\mathrm{S}}^{-2}\bar{\mathbf{X}}^H\bar{\mathbf{X}} + \mathbf{R}_{\mathrm{g}}^{-1})^{-1}\}$. The formula in Eq. (9) omits the prior covariance $\mathbf{R}_{\mathrm{g}}$ (giving the unit-prior estimator for $\mathbf{R}_{\mathrm{g}} = \mathbf{I}$); for general positive-definite $\mathbf{R}_{\mathrm{g}} \neq \mathbf{I}$, the Bayesian LMMSE estimator achieving Eq. (10) is
  $$\mathbf{W}^* = \mathbf{R}_{\mathrm{g}} \bar{\mathbf{X}}^H (\bar{\mathbf{X}} \mathbf{R}_{\mathrm{g}} \bar{\mathbf{X}}^H + \delta_{\mathrm{S}}^2 \mathbf{I})^{-1} = (\delta_{\mathrm{S}}^{-2}\bar{\mathbf{X}}^H\bar{\mathbf{X}} + \mathbf{R}_{\mathrm{g}}^{-1})^{-1} \delta_{\mathrm{S}}^{-2}\bar{\mathbf{X}}^H.$$
- **Counterexample**: Verified in `Papers.arxiv_2203_06409.errata_eq9_unitPrior_estimator_suboptimal` (`Papers/arxiv_2203_06409/ErrataExamples.lean`): for $\mathbf{R}_{\mathrm{g}} = 2\mathbf{I}_2$, $\bar{\mathbf{X}} = \mathbf{I}_2$, and $\delta_{\mathrm{S}} = 1$, the Bayesian LMMSE estimator $\mathbf{W}^* = \frac{2}{3}\mathbf{I}_2$ attains MSE $\frac{4}{3}$, whereas $(\bar{\mathbf{X}}^H\bar{\mathbf{X}} + \delta_{\mathrm{S}}^2 \mathbf{I})^{-1}\bar{\mathbf{X}}^H = \frac{1}{2}\mathbf{I}_2$ yields strictly larger MSE $\frac{3}{2} > \frac{4}{3}$.
- **Formalization resolution**: `SystemModel.lean` defines `lmmseEstimatorMatrix` with the prior covariance $\mathbf{R}_{\mathrm{g}}$ included and proves global MSE optimality and uniqueness (`lmmseEstimator_optimal`, `lmmseEstimator_optimal_eq_iff`) as well as the Woodbury MSE identity (`linearEstimatorMse_lmmseEstimatorMatrix_eq`).

### 2. Receive-Antenna Factor $N_R$ Omitted in MSE Lower Bound Displays (Eqs. 13, 16, and 22)

- **Location**: `bare_jrnl.tex`, Section III, Theorem 1 Eq. (13) (line 181), Corollary 1 Eq. (16) (line 207), and Section IV, Eq. (22) (line 263).
- **Note**: Eq. (11) (line 165) defines the total sensing MSE across $N_R$ receive antennas as $\mathbf{E}(\mathbf{R}_{\mathrm{P}}) = N_R \mathrm{Tr}\{(\delta_{\mathrm{S}}^{-2}\mathbf{R}_{\mathrm{P}} + \mathbf{R}_{\mathrm{g}_{\mathrm{T}}}^{-1})^{-1}\}$, whereas Eqs. (13), (16), and (22) write $\mathbf{E}(\mathbf{R}_{\mathrm{P}}) \ge \sum_{i=1}^{N_T} (\delta_{\mathrm{S}}^{-2}\sigma_{i,\mathrm{P}} + \sigma_{i,\mathrm{g}_{\mathrm{T}}}^{-1})^{-1}$ without the prefactor $N_R$ (implicitly working with the normalized per-receive-antenna MSE $\mathbf{E}(\mathbf{R}_{\mathrm{P}}) / N_R$, as shown in the proof of Corollary 1 on line 214).
- **Counterexample**: Verified in `Papers.arxiv_2203_06409.errata_eq12_missing_NR_factor` (`Papers/arxiv_2203_06409/ErrataExamples.lean`): for $N_R = 2$, $N_T = 1$, $\mathbf{R}_{\mathrm{P}} = \mathbf{I}_1$, $\mathbf{R}_{\mathrm{g}_{\mathrm{T}}} = \mathbf{I}_1$, and $\delta_{\mathrm{S}} = 1$, the total sensing MSE is $\mathbf{E}(\mathbf{R}_{\mathrm{P}}) = 1$, while the normalized bound is $\frac{1}{2}$.
- **Formalization resolution**: `SystemModel.lean` and `MseLowerBound.lean` explicitly distinguish `normalizedMse` and `sensingMse N_R` (with `sensingMse_eq_mul_normalizedMse`) and prove both the normalized bounds (`normalizedMse_ge_sum_sortedEig`, `rankDeficient_normalizedMse_ge`) and the $N_R$-scaled bounds (`sensingMse_ge_sum_sortedEig`, `rankDeficient_sensingMse_ge`, `augmented_sensingMse_ge_sum_sortedEig`).

### 3. Repeated $\mathbf{Q}_k$ Subscript Inside the SDR Interference Sum (Eqs. 28 and 29)

- **Location**: `bare_jrnl.tex`, Section V, Eq. (28) (line 289) and Eq. (29) (line 296).
- **Note**: In the linearized SDR SINR constraint, Eqs. (28) and (29) write
  $$\mathrm{tr}(\mathbf{H}_k \mathbf{Q}_k) \ge \gamma_0 \Bigl(\sum_{j \in \mathcal{K}/k} \mathrm{tr}(\mathbf{H}_k \mathbf{Q}_k) + \delta_{\mathrm{C}}^2\Bigr),$$
  repeating the subscript $k$ on $\mathbf{Q}_k$ inside the sum over $j \in \mathcal{K}/k$ instead of $\mathbf{Q}_j$. Under $\mathbf{Q}_j = \mathbf{p}_j \mathbf{p}_j^H$, the per-user SINR in Eq. (3) (line 97) has multi-user interference $\sum_{j \in \mathcal{K}/k} |\mathbf{h}_k^H \mathbf{p}_j|^2 = \sum_{j \in \mathcal{K}/k} \mathrm{tr}(\mathbf{H}_k \mathbf{Q}_j)$.
- **Counterexample**: Verified in `Papers.arxiv_2203_06409.errata_eq28_repeated_Qk_infeasible` (`Papers/arxiv_2203_06409/ErrataExamples.lean`): for $K = 2$, $N_T = 2$, $\gamma_0 = 1$, $\delta_{\mathrm{C}}^2 = 1$, and orthogonal channels $\mathbf{h}_1 = \mathbf{e}_1, \mathbf{h}_2 = \mathbf{e}_2$, the literal formula with $\mathbf{Q}_k$ inside the sum requires $\mathrm{tr}(\mathbf{H}_1 \mathbf{Q}_1) \ge 1 \cdot (\mathrm{tr}(\mathbf{H}_1 \mathbf{Q}_1) + 1)$, which has no positive-semidefinite solution, whereas the corrected SDR formulation `IsSdrFeasible` is feasible with $\mathbf{Q}_k = \mathbf{e}_k \mathbf{e}_k^H$.
- **Formalization resolution**: `WaveformOptimization.lean` defines `sdrUserSinrConstraint` with `Q (j.castLE hK)` inside the sum over `j ∈ Finset.univ.erase k` and proves exact equivalence (`sinr_ge_iff_trace_ge`) with the original SINR constraint of Eq. (3).

### 4. Transpose and $1/L$ Normalization in the Kronecker Gram Identity (Eq. 11)

- **Location**: `bare_jrnl.tex`, Section II-D, leading into Eq. (11).
- **Note**: Under column-major vectorization $\mathrm{vec}(\mathbf{G}\mathbf{X}) = (\mathbf{X}^T \otimes \mathbf{I}_{N_R})\,\mathrm{vec}(\mathbf{G})$ in Eq. (6) ($\bar{\mathbf{X}} = \mathbf{X}^T \otimes \mathbf{I}_{N_R}$), the Gram matrix evaluates to $\bar{\mathbf{X}}^H \bar{\mathbf{X}} = (\mathbf{X}^T)^H \mathbf{X}^T \otimes \mathbf{I}_{N_R} = (\mathbf{X}\mathbf{X}^H)^T \otimes \mathbf{I}_{N_R}$. The paper writes $\bar{\mathbf{X}}^H \bar{\mathbf{X}} = (\mathbf{X}\mathbf{X}^H) \otimes \mathbf{I}_{N_R} = \mathbf{R}_{\mathrm{P}} \otimes \mathbf{I}_{N_R}$, omitting both the transpose $(\cdot)^T$ (which agrees with $\mathbf{X}\mathbf{X}^H$ only when $\mathbf{X}\mathbf{X}^H$ is real) and the $1/L$ factor from Eq. (4) ($\mathbf{R}_{\mathrm{P}} = \frac{1}{L}\mathbf{X}\mathbf{X}^H$).
- **Formalization resolution**: `SystemModel.lean` proves the exact Kronecker Gram identity $\bar{\mathbf{X}}^H \bar{\mathbf{X}} = (\mathbf{X}\mathbf{X}^H)^T \otimes \mathbf{I}_{N_R}$ (`equivSensingMatrix_conjTranspose_mul_self`) and passes the explicit hypothesis `hX : (X * Xᴴ)ᵀ = R_P` in `linearEstimatorMse_lmmse_kronecker_eq_sensingMse`.

### 5. Cross-Stream Orthogonality and $1/L$ Normalization for DoF-Completion Data Streams (Eqs. 19–20)

- **Location**: `bare_jrnl.tex`, Section IV, Eqs. (19)–(20).
- **Note**: Eq. (19) defines the augmented waveform $\hat{\mathbf{X}} = [\mathbf{P} \quad \mathbf{P}_{\mathrm{A}}] \begin{bmatrix} \mathbf{S} \\ \mathbf{S}_{\mathrm{A}} \end{bmatrix} \in \mathbb{C}^{N_T \times L}$ and states $\mathbf{S}_{\mathrm{A}}\mathbf{S}_{\mathrm{A}}^H = \mathbf{I}_{N_T-K}$, followed by Eq. (20) stating $\mathbf{R}_{\hat{\mathrm{X}}} = \mathbf{P}\mathbf{P}^H + \mathbf{P}_{\mathrm{A}}\mathbf{P}_{\mathrm{A}}^H = \mathbf{R}_{\hat{\mathrm{P}}}$. Under the sample-covariance convention $\mathbf{R}_{\hat{\mathrm{X}}} = \frac{1}{L}\hat{\mathbf{X}}\hat{\mathbf{X}}^H$ of Eq. (4) (with $\frac{1}{L}\mathbf{S}\mathbf{S}^H = \mathbf{I}_K$), obtaining $\mathbf{R}_{\hat{\mathrm{X}}} = \mathbf{P}\mathbf{P}^H + \mathbf{P}_{\mathrm{A}}\mathbf{P}_{\mathrm{A}}^H$ requires both the $1/L$-normalized condition $\frac{1}{L}\mathbf{S}_{\mathrm{A}}\mathbf{S}_{\mathrm{A}}^H = \mathbf{I}_{N_T-K}$ and cross-stream orthogonality $\mathbf{S}\mathbf{S}_{\mathrm{A}}^H = \mathbf{0}$ so that the cross-terms between $\mathbf{P}\mathbf{S}$ and $\mathbf{P}_{\mathrm{A}}\mathbf{S}_{\mathrm{A}}$ vanish.
- **Formalization resolution**: `DoFCompletion.lean` makes both hypotheses explicit in `augmentedWaveform_cov_eq` (`hS : ((1 / (L : Complex)) • (S * Sᴴ)) = 1`, `hSA : ((1 / (L : Complex)) • (S_A * S_Aᴴ)) = 1`, and `hOrth : S * S_Aᴴ = 0`).

### 6. Generalization of Auxiliary Covariance Reconstruction Beyond Rank-One SDR Solutions (Eq. 31)

- **Location**: `bare_jrnl.tex`, Section V, Eq. (31).
- **Note**: Given a relaxed SDR optimum $\{\hat{\mathbf{Q}}_k\}_{k=1}^{N_T}$ with total covariance $\hat{\mathbf{R}}_{\hat{\mathrm{P}}} = \sum_{k=1}^{N_T} \hat{\mathbf{Q}}_k$ and reconstructed communication beamformers $\mathbf{p}_k = (\mathbf{h}_k^H \hat{\mathbf{Q}}_k \mathbf{h}_k)^{-1/2} \hat{\mathbf{Q}}_k \mathbf{h}_k$ ($k \in \mathcal{K}$) from Eq. (30), Eq. (31) sets $\mathbf{P}_{\mathrm{A}}\mathbf{P}_{\mathrm{A}}^H = \hat{\mathbf{R}}_{\hat{\mathrm{P}}} - \sum_{k \in \mathcal{K}} \hat{\mathbf{Q}}_k$ with an $N_T \times (N_T - K)$ auxiliary precoder $\mathbf{P}_{\mathrm{A}}$. If a relaxed SDR solution has $\mathrm{rank}(\hat{\mathbf{Q}}_k) > 1$ for some $k \in \mathcal{K}$, only $\hat{\mathbf{Q}}_k - \mathbf{p}_k\mathbf{p}_k^H \succeq \mathbf{0}$ holds rather than $\hat{\mathbf{Q}}_k = \mathbf{p}_k\mathbf{p}_k^H$, so subtracting $\sum_{k \in \mathcal{K}} \hat{\mathbf{Q}}_k$ omits $\sum_{k \in \mathcal{K}} (\hat{\mathbf{Q}}_k - \mathbf{p}_k\mathbf{p}_k^H)$ from the total transmit covariance, and the residual covariance can have rank up to $N_T$.
- **Formalization resolution**: `WaveformOptimization.lean` defines `reconstructedResidualCov h hK Q = sdrTotalCov Q - P * Pᴴ` (proved positive semidefinite in `posSemidef_reconstructedResidualCov`) and constructs an $N_T \times N_T$ auxiliary precoder `reconstructedAuxPrecoder h hK Q = CFC.sqrt (reconstructedResidualCov h hK Q)` satisfying `P * Pᴴ + P_A * P_Aᴴ = sdrTotalCov Q` unconditionally for arbitrary SDR-feasible families `Q` (`reconstructed_totalCov_eq`, `reconstructed_sdr_global_optimal`). When $\mathrm{rank}(\hat{\mathbf{Q}}_k) \le 1$ ($k \in \mathcal{K}$), `reconstructedResidualCov_eq_tail_of_rank_one` and `reconstructedResidualCov_eq_tail_of_feasible_rank_one` recover Eq. (31)'s tail expression `sdrTotalCov Q - ∑ k : Fin K, Q (k.castLE hK)`.

## Source & Attribution

- **Title**: *Optimal Precoding Design for Monostatic ISAC Systems: MSE Lower Bound and DoF Completion*
- **Author(s)**: Yuanhao Cui, Fan Liu, Weijie Yuan, Junsheng Mu, Xiaojun Jing, Derrick Wing Kwan Ng
- **Copyright**: Copyright © 2022 Yuanhao Cui, Fan Liu, Weijie Yuan, Junsheng Mu, Xiaojun Jing, Derrick Wing Kwan Ng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.06409 (`arXiv:2203.06409v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, constructions, and proofs in `Papers.arxiv_2203_06409` and its supporting `PaperLib` modules are proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.
- Covers all analytical definitions, equations, theorems, corollaries, and proofs in Sections II–V of `arXiv:2203.06409v1` (`bare_jrnl.tex`, Eqs. 1–31). Section VI contains empirical Monte Carlo simulation plots (`Fig. 2` and `Fig. 3`) rather than mathematical theorems and is not formalized.
- Three minor typographical discrepancies in the compiled preprint (Eq. 9 unit-prior estimator vs. Bayesian LMMSE estimator, Eqs. 13/16/22 missing $N_R$ prefactor, and Eqs. 28–29 repeated $\mathbf{Q}_k$ subscript inside the interference sum) and three formalization clarifications (Eq. 11 transpose and $1/L$ normalization, Eqs. 19–20 cross-stream orthogonality and $1/L$ normalization, and Eq. 31 general-rank SDR residual covariance reconstruction) are documented in `## Formalization Notes`.

## Module Map

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2203_06409.lean` | Umbrella | Re-exports all modules in `Papers.arxiv_2203_06409` |
| `Papers/arxiv_2203_06409/SystemModel.lean` | Section II (Eqs. 1–11) | `downlinkReceivedSignal`, `userSinr`, `userRate`, `waveformSampleCov_eq_precoderCov`, `vec_sensingEchoMatrix`, `extendedTargetCov`, `lmmseEstimatorMatrix`, `woodbury_mse_identity`, `lmmseEstimator_optimal`, `lmmseEstimator_optimal_eq_iff`, `sensingMse_eq_mul_normalizedMse`, `linearEstimatorMse_lmmse_kronecker_eq_sensingMse` |
| `Papers/arxiv_2203_06409/MseLowerBound.lean` | Section II Eq. (12), Section III (Eqs. 13–18), Section IV Eq. (22) | `normalizedMse_ge_sum_sortedEig`, `sensingMse_ge_sum_sortedEig`, `normalizedMse_eq_lowerBound_iff`, `eq_conj_diagonal_of_normalizedMse_eq_of_strictAnti`, `waterFilling_sum_inv_le`, `waterFillingPrecoder_optimal`, `rankDeficient_normalizedMse_ge`, `rankDeficient_mse_strict_pos_gap`, `tendsto_fullRank_lowerBound_zero`, `tendsto_rankDeficient_lowerBound`, `augmented_sensingMse_ge_sum_sortedEig` |
| `Papers/arxiv_2203_06409/DoFCompletion.lean` | Section IV (Eqs. 19–23) | `augmentedWaveform_eq_add`, `augmentedWaveform_cov_eq`, `dofCompletionPrecoder`, `dofCompletionPrecoder_rank_eq`, `dofCompletionPrecoder_rank_and_posDef`, `dofCompletion_rank_and_posDef`, `dofCompletion_cov_achievability`, `tendsto_dofCompletion_mse_zero`, `tendsto_augmentedPrecoder_mse_zero` |
| `Papers/arxiv_2203_06409/WaveformOptimization.lean` | Section V (Eqs. 24–31) | `IsPrecoderFeasible`, `IsSdrFeasible`, `sinr_ge_iff_trace_ge`, `precoderFeasible_to_sdrFeasible`, `reconstructedUserBeamformer`, `rank_reconstructedRankOne_eq_one`, `reconstructed_sinr_ge`, `reconstructedAuxPrecoder`, `reconstructed_sdr_global_optimal`, `reconstructed_sdr_global_optimal_of_lt`, `reconstructed_sdr_global_optimal_sub`, `reconstructedResidualCov_eq_tail_of_rank_one` |
| `Papers/arxiv_2203_06409/ErrataExamples.lean` | Benchmarks & Formalization notes | `errata_eq9_unitPrior_estimator_suboptimal`, `errata_eq12_missing_NR_factor`, `errata_eq28_repeated_Qk_infeasible`, `benchmark_rankDeficient_vs_dofCompletion` |
| `PaperLib/LinearAlgebra/Matrix/EigenvalueMajorization/Basic.lean` | Spectral Prerequisites | `TauCeti.MajorizedBy.sum_comp_eq_iff_of_strictConvexOn`, `TauCeti.MajorizedBy.sum_inv_ge`, `TauCeti.MajorizedBy.sum_inv_eq_iff`, `Matrix.IsHermitian.re_trace_conjTranspose_mul_mul_le`, `Matrix.IsHermitian.interlacing_eigenvalues₀`, `Matrix.IsHermitian.eigenvalues₀_add_majorizes` |
| `PaperLib/LinearAlgebra/Matrix/EigenvalueMajorization/TraceInverse.lean` | Spectral Prerequisites | `Matrix.PosDef.eigenvalues₀_inv_eq`, `Matrix.IsHermitian.re_trace_mul_ge`, `Matrix.IsHermitian.exists_common_eigenvectorUnitary_of_incSort_add_eq`, `Matrix.PosSemidef.trace_add_inv_ge_sum_eigenvalues₀`, `Matrix.PosSemidef.trace_add_inv_eq_iff`, `Matrix.PosSemidef.eq_conj_diagonal_of_trace_add_inv_eq_of_strictAnti` |
