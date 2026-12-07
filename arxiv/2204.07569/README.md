# Formalization of arXiv:2204.07569

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sina Abbasi and Ebrahim Bedeer, *"Deep Learning-based List Sphere Decoding for Faster-than-Nyquist (FTN) Signaling Detection"* (`arXiv:2204.07569v1`).

## Formalization Notes

This document records minor statement discrepancies and boundary conditions observed when formalizing Sina Abbasi and Ebrahim Bedeer, *"Deep Learning-based List Sphere Decoding for Faster-than-Nyquist (FTN) Signaling Detection"* (`arXiv:2204.07569v1`).

### 1. Bit-index typo in Equation (10) (Section II, a posteriori LLR definition)

- **Source text**: Equation (10) writes
  $$L_D(x_k \mid \bm{y}) = \log \frac{P(\mathrm{map}(x_j) = +1 \mid \bm{y})}{P(\mathrm{map}(x_j) = -1 \mid \bm{y})},$$
  indexing the numerator and denominator probabilities by $x_j$ while the left-hand side and surrounding prose concern bit $x_k$.
- **Formalization note**: `Papers.arxiv_2204_07569.posteriorLLR` in `BayesLLR.lean` aligns the right-hand side bit index with $k$, matching the subsequent Bayes decomposition in Equation (11).
- **Counterexample**: `Papers.arxiv_2204_07569.posteriorLLR_index_mismatch_counterexample` constructs explicit parameters ($N = 2$, $\sigma = 1$, $\bm{H} = I_2$, $\bm{y} = 0$, $p = (1/3, 2/3)$) where $L_D(x_0 \mid \bm{y}) \ne L_D(x_1 \mid \bm{y})$.

### 2. Gaussian normalization exponent in Equation (13) (Section II, conditional likelihood)

- **Source text**: Equation (13) writes the conditional Gaussian likelihood over a real $N$-vector $\bm{y}$ with noise variance $\sigma^2$ as
  $$p(\bm{y} \mid \bm{x}) = \frac{\exp\!\left(-\frac{1}{2\sigma^2}\|\bm{y} - \bm{H}\bm{a}\|^2\right)}{(2\pi\sigma^2)^N}.$$
  For $N$ independent real $\mathcal{N}(0, \sigma^2)$ noise coordinates, the normalized density denominator is $(2\pi\sigma^2)^{N/2}$ (whereas $(2\pi\sigma^2)^N$ arises for $2N$ real degrees of freedom in complex circular signaling).
- **Formalization note**: `Papers.arxiv_2204_07569.conditionalLikelihood` preserves Equation (13)'s denominator `(2 * Real.pi * σ ^ 2) ^ N` verbatim; `posteriorLLR_eq_unnormalized_log_ratio` and `approxLLR_eq_unnormalized_log_ratio` confirm that any nonzero normalization factor cancels identically in the LLR numerator/denominator ratio.
- **Counterexample**: `Papers.arxiv_2204_07569.gaussianNormalization_real_vs_complex_ne` verifies $(2\pi \cdot 1^2)^2 \ne \sqrt{(2\pi \cdot 1^2)^2}$ at $N = 2, \sigma = 1$.

### 3. Arithmetic illustrations in Section III.A

- **Source text**:
  - Section III.A states that for $N = 25$, evaluating Equation (11) at complexity $O(2^N N^2)$ requires "$25 \times 2^{25} \approx 2 \times 10^{10}$ operations" (omitting the square on $25$ in the written product).
  - Section III.A also states that for $N_{\mathrm{L}} = 32$ and $N = 25$, evaluating Equation (14) at complexity $O(N_{\mathrm{L}} N^2)$ requires "$25 \cdot 25^2 \approx 1.5 \times 10^3$ operations" (substituting $25$ in place of $N_{\mathrm{L}} = 32$ and writing $10^3$ instead of $10^4$).
- **Formalization note**: `exactLLROpCount` ($2^N N^2$) and `approxLLROpCount` ($N_{\mathrm{L}} N^2$) implement the stated asymptotic formulas directly.
- **Counterexample**: `Papers.arxiv_2204_07569.complexity_example_arithmetic_discrepancy` verifies `exactLLROpCount 25 = 20971520000` (whereas $25 \cdot 2^{25} < 10^9$) and `approxLLROpCount 32 25 = 20000` (while $25 \cdot 25^2 = 15625$).

### 4. Half-list nonemptiness boundary in Equation (14) (Section III.A, approximate LLR)

- **Source text**: Equation (14) forms $\tilde{L}_A(x_k) + \ln \frac{\sum_{\bm{x} \in \bm{\mathcal{L}}_{k,+1}} \cdots}{\sum_{\bm{x} \in \bm{\mathcal{L}}_{k,-1}} \cdots}$ from the pruned list $\bm{\mathcal{L}}$ of size $N_{\mathrm{L}}$. When all $N_{\mathrm{L}}$ closest lattice points share the same value of bit $x_k$, one of the two half-lists $\bm{\mathcal{L}}_{k,+1}$ or $\bm{\mathcal{L}}_{k,-1}$ is empty.
- **Formalization note**: `approxLLR` and `dlLsdApproxLLR` implement Equation (14) directly, and `listBitPriorProb_mem_Ioo` explicitly isolates the nonemptiness hypotheses `(listSetPos L j).Nonempty` and `(listSetNeg L j).Nonempty` needed for well-defined interior bit priors $p_{\bm{\mathcal{L}}, j} \in (0, 1)$.
- **Counterexample**: `Papers.arxiv_2204_07569.exists_closest_list_empty_half_list` constructs an explicit $N = 2, N_{\mathrm{L}} = 2$ instance ($\bm{H} = I_2$, $\bm{y} = (3, 2)$, $d_0 = 4$, $\delta_d = 1$) whose exact terminal closest list $\bm{\mathcal{L}}$ has cardinality $2$ and satisfies $\bm{\mathcal{L}}_{0,-1} = \emptyset$.

### 5. Termination hypotheses in the Proposed DL-LSD Algorithm (Section III.C)

- **Source text**: The `while` loop in the unnumbered "The Proposed DL-LSD Algorithm" block increments $d \leftarrow d + \delta_d$ until $|\bm{\mathcal{L}}| \ge N_{\mathrm{L}}$, without explicitly stating $\delta_d > 0$ and $N_{\mathrm{L}} \le 2^N$ inside the pseudocode block.
- **Formalization note**: `exists_step_card_sphereCandidates_ge`, `dlLsdStoppingStep`, and `card_dlLsdFinalList` include the explicit domain hypotheses `0 < δ_d` and `N_L ≤ 2 ^ N`.
- **Counterexamples**: `Papers.arxiv_2204_07569.not_exists_step_of_gt_two_pow` and `Papers.arxiv_2204_07569.not_exists_step_of_delta_nonpos` prove that the loop condition is never met if $N_{\mathrm{L}} > 2^N$, or if $\delta_d \le 0$ and $d_0$ lies below the minimum lattice distance (with $N_{\mathrm{L}} \ge 1$).

## Source & Attribution

- **Title**: *Deep Learning-based List Sphere Decoding for Faster-than-Nyquist (FTN) Signaling Detection*
- **Author(s)**: Sina Abbasi, Ebrahim Bedeer
- **Copyright**: Copyright © 2022 Sina Abbasi, Ebrahim Bedeer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.07569 (`arXiv:2204.07569v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Source version**: `arXiv:2204.07569v1` (latest staged arXiv version).
- **Formalized mathematical content**:
  1. **Orthonormal-basis pulse expansion & operation region (`PulseRepresentation.lean`)**: shift-orthonormal pulses (`IsShiftOrthonormal`), continuous and square-integrable bandlimited spectra (`IsBandLimitedSpectrum`), flat passband spectra (`HasFlatPassbandSpectrum`), discrete-time Fourier series (`sampledPulseDTFT`) and alias-free identity (`spectrum_eq_mul_sampledPulseDTFT`), spectral windowing (`pulse_eq_inv_const_mul_integral_mul_spectrum`), Plancherel passband gain identity $\|C_0\|^2 = \tau T$ (`norm_sq_passband_const_of_shiftOrthonormal`), Lemma 1 and its full Appendix proof (`hasSum_pulse_of_shiftOrthonormal`, `pulse_eq_tsum_of_shiftOrthonormal`, `hasSum_pulseSampleCoeff_mul_shift`), root-raised-cosine operation region $\tau < \frac{1}{1 + \beta_h}$ (`rrcBandwidth_lt_nyquist_iff_tau_lt`), concrete Section II/IV operating points ($\beta_h = 0.35$, $\tau \in \{0.6, 0.74, 0.9\}$), and an explicit non-vacuity witness (`exists_shiftOrthonormal_lemma_condition_witness`).
  2. **Equivalent FTN transmission model, matched filter & BPSK lattice (`SystemModel.lean`)**: continuous-time FTN transmit signal (`ftnTransmitSignal`, `finiteFtnTransmitSignal`), orthonormal-basis series expansion (`finiteFtnTransmitSignal_eq_tsum_equivBasis`, `finiteFtnTransmitSignal_eq_tsum_of_shiftOrthonormal`), matched-filter sampled output (`matchedFilterOutput_finset_sample_eq_add`, `matchedFilterOutput_tsum_sample_eq_add`) and Kronecker noise-whitening covariance identity (`matchedFilter_noise_covariance_eq_kronecker`), Toeplitz ISI matrix (`isiMatrix`, `isiMatrix_toeplitz`) and vector observation model (`receivedVector_eq_isiMatrix_mulVec_add`, `receivedVector_bpsk_eq_skewedLatticePoint_add`), and BPSK candidate lattice partitions (`bpskMap`, `bpskVector`, `skewedLatticePoint`, `bpskSetPos`, `bpskSetNeg`, `activeOtherIndices`).
  3. **A priori and a posteriori LLRs (`BayesLLR.lean`)**: prior LLR (`priorLLR`, `priorLLR_half`), independent bit-block prior factorization (`bitPriorProb`, `productBitPrior`, `sum_productBitPrior_eq_one`, `productBitPrior_of_mem_bpskSetPos`, `productBitPrior_of_mem_bpskSetNeg`), Gaussian conditional likelihood (`conditionalLikelihood`, `conditionalLikelihood_pos`), exact Bayes a posteriori LLR decomposition (`posteriorLLR_eq_priorLLR_add_log_ratio`, `posteriorLLR_eq_unnormalized_log_ratio`, `posteriorLLR_of_uniform_prior`), and an explicit non-vacuity witness (`exists_nontrivial_posteriorLLR_witness`).
  4. **List sphere decoding & approximate LLR (`ListSphereDecoding.lean`)**: Euclidean skewed-lattice distance and Gaussian likelihood monotonicity (`conditionalLikelihood_le_iff_distSq_ge`), hypersphere candidate sets (`sphereCandidates`), candidate list radius (`listMaxRadius`), canonical $N_{\mathrm{L}}$-closest subset extraction (`closestCandidates`, `skewedLatticeDist_le_of_mem_closestCandidates`), single-step LSD list-pruning update (`lsdUpdateList`), approximate LLR (`approxLLR`), exact full-list recovery (`approxLLR_univ_eq_posteriorLLR`), and operation-count reduction (`approxLLROpCount_lt_exactLLROpCount`).
  5. **Deep-learning radius regression & proposed DL-LSD algorithm (`RadiusRegressionAndAlgorithm.lean`)**: ReLU-activated initial radius (`reluPredictedRadius` reusing `NeuralNetwork.relu`), five-layer `(N, 128, 128, 64, 1)` RNN/FC predictor (`reluRnnLayerStep`, `reluDenseLayer`, `dlLsdFiveLayerPredictor`), full-dataset and mini-batch MSE losses (`mseLoss`, `miniBatchMseLoss`) with epoch mini-batch averaging (`mean_miniBatchMseLoss_eq_mseLoss`), Adam parameter updates and rollouts (`dlLsdAdamStep`, `dlLsdAdamRollout`, `abs_dlLsdAdamRollout_step_le_of_bounded` reusing `Optimization.adamStep` and `Optimization.adamRollout`), proposed DL-LSD algorithm radius-expansion loop (`dlLsdRadiusAtStep`), guaranteed finite termination (`exists_step_card_sphereCandidates_ge`, `dlLsdStoppingStep`), exact cardinality $N_{\mathrm{L}}$ (`card_dlLsdFinalList`), global $N_{\mathrm{L}}$-closest and maximum-likelihood optimality across $\bm{\mathcal{X}}$ (`dlLsdFinalList_globally_closest`, `conditionalLikelihood_le_of_mem_dlLsdFinalList`), sharpness counterexamples (`not_exists_step_of_gt_two_pow`, `not_exists_step_of_delta_nonpos`), and joint non-vacuity witness (`exists_dlLsd_nontrivial_witness`).
- **Simulation plots and Section IV parameters**: Section III.C (Figure 3) and Section IV (Figures 4–7) present the empirical training-radius histogram and Monte Carlo bit-error-rate and floating-point-operation simulation curves using a rate-$1/2$ convolutional code `(7, [171, 133])`, Viterbi decoding, and experimentally trained RNN/FC weights. All mathematical definitions, constructions, Lemma 1 (including its full Appendix proof), system and LLR equations, the proposed DL-LSD algorithm, and the explicit Section II/IV operation-region and complexity parameter points ($\beta_h = 0.35$, $\tau \in \{0.6, 0.74, 0.9\}$, $N = 25$, $N_{\mathrm{L}} = 32$) are formalized; minor typographical and boundary-condition notes are recorded in `## Formalization Notes`.

## Module Structure

- `Papers/arxiv_2204_07569.lean` — root module re-exporting all submodules inside `namespace Papers.arxiv_2204_07569`.
- `Papers/arxiv_2204_07569/PulseRepresentation.lean` — Lemma 1, Appendix Fourier/Plancherel proofs, and rRC operation region.
- `Papers/arxiv_2204_07569/SystemModel.lean` — FTN transmit/receive equations, matched-filter noise whitening, Toeplitz ISI matrix, and BPSK lattice partitions.
- `Papers/arxiv_2204_07569/BayesLLR.lean` — a priori LLRs, Gaussian conditional likelihood, and Bayes a posteriori LLR decomposition.
- `Papers/arxiv_2204_07569/ListSphereDecoding.lean` — likelihood monotonicity, hypersphere candidate sets, LSD pruning, approximate LLR, and complexity reduction.
- `Papers/arxiv_2204_07569/RadiusRegressionAndAlgorithm.lean` — ReLU radius regression, five-layer RNN/FC predictor, MSE/mini-batch MSE, Adam linkage, and proposed DL-LSD algorithm termination and optimality.
- `## Formalization Notes` — statement discrepancies and formalization notes relative to `arXiv:2204.07569v1`.
