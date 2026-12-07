# Quantized Compressed Sensing with Score-Based Generative Models

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Quantized Compressed Sensing with Score-Based Generative Models** (`arXiv:2211.13006v4`) by **Xiangming Meng** and **Yoshiyuki Kabashima**.

## Overview & Scope

This formalization covers the complete mathematical theory of `arXiv:2211.13006v4` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s:

- **Measurement & quantization models (Section 2.1)**: noisy linear compressed sensing `y = A x + n`, memoryless scalar quantization `y = Q(A x + n)` with extended-real interval thresholds `[l_{y_m}, u_{y_m})`, uniform `Q`-bit quantizers (`2^Q` codewords and thresholds), and 1-bit sign quantization `y = sign(A x + n)`.
- **Structural assumptions & noise propagation (Section 3.1, Appendices C–D)**: the uninformative prior assumption `p(x ∣ x̃) ∝ p(x̃ ∣ x)` and row-orthogonality `A Aᵀ = diag(‖a_m‖₂²)`, the Gaussian law `N(0, σ² I_M + β² A Aᵀ)` of the effective noise `ñ = n + β A w`, component-wise independence of `ñ_m` under row-orthogonality, and the exact interval probability `ℙ(l ≤ ẑ + ñ_m < u) = Φ(-ũ) - Φ(-l̃)`.
- **Noise-perturbed pseudo-likelihood score (Section 3.1, Theorem 1, Corollaries 1–2, Appendices C–D)**:
  - **Theorem 1**: `∇_{x̃} log ℙ(y ∣ x̃) = Aᵀ G(β_t, y, A, x̃)` proved directly from the joint quantization probability `P.real {ω | ∀ m, l_m ≤ (A(x̃ + β w) + n)_m < u_m}` (and `Q.quantizesVec`), as well as via Appendix A eq. (19) marginalization `∫ p(y ∣ x) p(x ∣ x̃) dx` under `IsUninformativePrior`, covering both noisy (`σ ≠ 0`) and noiseless (`σ = 0`, `β ≠ 0`, nonzero rows) regimes.
  - **Corollary 1**: closed-form 1-bit score entries in terms of `Φ(z̃_m)` and `exp(-z̃_m² / 2)` proved directly on `signQuantizer.quantizesVec`.
  - **Corollary 2**: unquantized linear score `Aᵀ (σ² I_M + β_t² A Aᵀ)⁻¹ (y - A x̃)` for general `A` (with exact Lebesgue PDF identification for `y = A(x̃ + β w) + n` and Appendix A eq. (19) marginalization), and its diagonal simplification `Aᵀ G_linear` when `A` is row-orthogonal.
- **Posterior score decomposition & QCS-SGM dynamics (Section 2.2, Section 3, Algorithm 1)**: additive decomposition `∇_x log p(x ∣ y) = ∇_x log p(x) + ∇_x log p(y ∣ x)` (for both unnormalized and normalized `bayesPosteriorDensity`), quantized/1-bit/linear posterior score approximations, strict monotonicity of the geometric annealing schedule `β_t = β_max (β_min / β_max)^((t - 1) / (T - 1))`, the annealed Langevin transition steps and loops of Algorithm 1, and a joint non-vacuity check on a concrete `2 × 3` compressed sensing system (including `σ = 0`).
- **Asymptotic verification of the modeling assumptions (Appendices A–B)**:
  - **Appendix A**: exact conjugate Gaussian posterior `N(x; m_exact, v_exact)` for a scalar Gaussian prior `N(0, σ₀²)` and convergence `m_exact → x̃`, `v_exact / β² → 1` as `β → 0`.
  - **Appendix B**: exact `χ²(N)` law of the rescaled diagonal entry `C_{ii} / σ_A²`, exact `Gamma(N / 2, 2 σ_A²)` (shape-scale, i.e., rate `1 / (2 σ_A²)`) law, mean `N σ_A²`, and variance `2 N σ_A⁴` of `C_{ii}` (for nonempty `N` and `σ_A ≠ 0`), together with zero mean, variance `N σ_A⁴`, `O(1 / N)` asymptotic decay (`1 / (α² N) → 0` as `N → ∞` when `σ_A² = 1 / M` and `M = α N`), and convergence in probability of off-diagonal entries `C_{ij}` (`i ≠ j`) of `C = A Aᵀ` for i.i.d. Gaussian sensing matrices across all measurement ratios `α > 0` (including `0 < α < 1`).

Empirical image-reconstruction experiments on MNIST, CIFAR-10, CelebA, and FFHQ in Section 4 and Appendices E–I are computational benchmarks rather than mathematical theorems and are not formalized.

## Module Structure

| Module | Paper Sections | Key Declarations |
| :--- | :--- | :--- |
| [`Papers/arxiv_2211_13006/Models.lean`](Papers/arxiv_2211_13006/Models.lean) | Section 2.1, Section 3.1 (Assumptions 1–2) | `ScalarQuantizer`, `uniformQuantizer`, `signQuantizer`, `IsUninformativePrior`, `bayesPosteriorDensity`, `IsRowOrthogonal` |
| [`Papers/arxiv_2211_13006/GaussianPropagation.lean`](Papers/arxiv_2211_13006/GaussianPropagation.lean) | Appendix C (eqs. (27)–(36)), Appendix D (eqs. (37)–(40)) | `effectiveNoiseVar`, `effectiveNoiseCov`, `effectiveNoise_hasLaw`, `effectiveNoise_coord_iIndepFun`, `stdNormCDF`, `gaussianIntervalProb_eq_cdf_sub` |
| [`Papers/arxiv_2211_13006/PseudoLikelihoodScore.lean`](Papers/arxiv_2211_13006/PseudoLikelihoodScore.lean) | Section 3.1 (Theorem 1, Corollaries 1–2), Appendices C–D | `quantizedJointProb_eq_pseudoLikelihood`, `quantizedCondLikelihood_integral_eq_pseudoLikelihood`, `theorem_noise_likelihood_score`, `theorem_noise_likelihood_score_quantizer`, `theorem_noise_likelihood_score_of_uninformativePrior`, `corollary_noise_likelihood_score_1bit`, `linearCondLikelihood_integral_eq_pseudoLikelihood`, `corollary_noise_likelihood_score_linear`, `corollary_noise_likelihood_score_linear_diag` |
| [`Papers/arxiv_2211_13006/PosteriorDynamics.lean`](Papers/arxiv_2211_13006/PosteriorDynamics.lean) | Section 2.2, Section 3 (eq. (10)), Algorithm 1 | `bayes_score_decomposition`, `bayes_score_decomposition_normalized`, `qcs_posterior_score_approx_of_jointProb`, `qcs_posterior_score_approx_1bit`, `qcs_posterior_score_approx_linear`, `geometricNoiseSchedule_strictAnti`, `qcsSgmStep`, `qcsSgmAnnealedLoop`, `example_qcsSgm_joint_nonvacuity` |
| [`Papers/arxiv_2211_13006/AsymptoticVerification.lean`](Papers/arxiv_2211_13006/AsymptoticVerification.lean) | Appendix A (eqs. (19)–(24)), Appendix B (eqs. (25)–(26)) | `exactPosterior_eq_gaussianPDF`, `tendsto_exactPosteriorMean`, `tendsto_exactPosteriorVar_ratio`, `diag_gram_hasLaw_rescaled_chiSquared`, `diag_gram_hasLaw_gamma`, `diag_gram_variance`, `offDiag_gram_variance`, `offDiag_gram_variance_tendsto_zero`, `offDiag_gram_tendsto_inProbability`, `offDiag_gram_tendsto_inProbability_seq`, `example_appendixB_inProbability_nonvacuity` |

## Formalization Notes

- **Appendix A scalar Gaussian posterior display (`iclr2023_conference.tex:458-460`)**: The manuscript writes `p(x \mid \tilde{x}) = \mathcal{N}(\tilde{x}; m_{\mathrm{exact}}, v_{\mathrm{exact}})` with `\tilde{x}` in place of `x` as the first Gaussian density argument; `exactPosterior_eq_gaussianPDF` formalizes the intended posterior density at `x`.
- **Appendix B compressed-sensing asymptotic scaling (`iclr2023_conference.tex:497-502`)**: For a general measurement ratio `α > 0` (including the compressed-sensing regime `0 < α < 1`, such as `α = 0.5`), the integer relation `M = α N` cannot hold for every natural number `N ≥ 1` simultaneously (nor can distinct indices `i N ≠ j N` exist when `M N < 2`). `offDiag_gram_tendsto_inProbability` therefore formalizes the scaling via `M N / N → α` with eventual (`∀ᶠ N in atTop`) dimension, variance, and off-diagonal index hypotheses, while `offDiag_gram_tendsto_inProbability_seq` handles exact `(M k : ℝ) = α * (N k : ℝ)` along any diverging sequence `N k → ∞`; `example_appendixB_inProbability_nonvacuity` witnesses both theorems non-vacuously at `α = 1 / 2`.

## Source & Attribution

- **Title**: *Quantized Compressed Sensing with Score-based Generative Models*
- **Authors**: Xiangming Meng, Yoshiyuki Kabashima
- **Source**: [arXiv:2211.13006](https://arxiv.org/abs/2211.13006) (`arXiv:2211.13006v4`)
- **Copyright**: Copyright © 2022 Xiangming Meng, Yoshiyuki Kabashima (retained under the license)
- **License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided without warranties of any kind, as set forth in Section 5 of the [CC BY 4.0 legal code](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Adaptation Notice**: The Lean 4 files in `Papers/arxiv_2211_13006/`, along with `README.md`, constitute an AI-generated Lean 4 formalization adapted from `arXiv:2211.13006v4`.
- **Non-Endorsement**: Neither Xiangming Meng nor Yoshiyuki Kabashima endorses this adapted formalization.
