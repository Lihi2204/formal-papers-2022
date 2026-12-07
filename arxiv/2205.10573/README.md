# Spectral Neural Operators (`arXiv:2205.10573v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record discrepancies between compiled formulas in Vladimir Fanaskov and Ivan Oseledets, *Spectral Neural Operators* (`arXiv:2205.10573v2`, `main.tex`), and the exact mathematical identities satisfied by the corresponding PDE solutions.

### 1. Flux-Form vs. Convective Nonlinearity Coefficient in the KdV Benchmark (`p = 6` vs. `p = 3` and `p = 1` vs. `p = 1/2`)

- **Source location**: `main.tex` (`arXiv:2205.10573v2`), Section 5.1.5 (KdV equation), lines 268, 271, and 277.
- **Note**: Line 268 writes the Korteweg–de Vries equation in conservative flux form
  $$\partial_t u(x, t) + p\,\partial_x\bigl(u(x, t)^2\bigr) + \partial_x^3 u(x, t) = 0,$$
  and then sets $p = 1$ for the single-soliton solution (Eq. (9), line 271) and $p = 6$ for the two-soliton interaction (Eq. (10), line 277). Because $\partial_x(u^2) = 2 u\,\partial_x u$, the parameters $1$ and $6$ belong to the convective form $\partial_t u + \alpha u\,\partial_x u + \partial_x^3 u = 0$, corresponding to $p = 1/2$ and $p = 3$ in flux form.
- **Formal counterexample**:
  - `Papers.arxiv_2205_10573.kdvFluxResidual_one_kdvSingleSoliton_lt_zero` and `Papers.arxiv_2205_10573.kdvFluxResidual_one_kdvSingleSoliton_ne_zero` in [KdvSolitons.lean](Papers/arxiv_2205_10573/KdvSolitons.lean) prove that at the benchmark-domain parameters $a = 10 \in [10, 25]$, $x_0 = 0 \in [-1, 1]$, $x = 1/10 \in [-1, 1]$, and $t = 0 \in [0, 0.001]$, the single-soliton profile `kdvSingleSoliton 10 0` has strictly negative `p = 1` flux residual (`kdvFluxResidual 1 (kdvSingleSoliton 10 0) (1 / 10) 0 < 0`, hence `≠ 0`).
  - `Papers.arxiv_2205_10573.kdvFluxResidual_six_kdvTwoSoliton_pos` and `kdvFluxResidual_six_kdvTwoSoliton_ne_zero` in [KdvErrata.lean](Papers/arxiv_2205_10573/KdvErrata.lean) prove that at the benchmark-domain parameters $a_1 = 16 \in [10, 25]$, $\chi = 5/8 \in [1/2, 1]$, $a_2 = 10 = \chi a_1$, $x_0^1 = -3/5$, $x_0^2 = -1/2$, $x = 3/5 \in [-1, 1]$, and $t = 0 \in [0, 0.005]$, the two-soliton solution `kdvTwoSoliton` has strictly positive `p = 6` flux residual.
- **Sharp amended statements**:
  - `Papers.arxiv_2205_10573.kdvFluxResidual_half_kdvSingleSoliton` in [KdvSolitons.lean](Papers/arxiv_2205_10573/KdvSolitons.lean) proves `kdvFluxResidual (1 / 2) (kdvSingleSoliton a x₀) x t = 0` globally on $\mathbb{R}^2$.
  - `Papers.arxiv_2205_10573.kdvFluxResidual_three_kdvTwoSoliton` in [KdvSolitons.lean](Papers/arxiv_2205_10573/KdvSolitons.lean) proves `kdvFluxResidual 3 (kdvTwoSoliton a₁ a₂ x₀₁ x₀₂) x t = 0` globally on $\mathbb{R}^2$ for all $a_1 > 0$ and $|a_2| \le a_1$.

### 2. Missing Squares on $\sinh \phi_1$ and $\cosh \phi_2$ in Eq. (10) (Two-Soliton Solution)

- **Source location**: `main.tex` (`arXiv:2205.10573v2`), Section 5.1.5 (Eq. (10)), lines 282–284.
- **Note**: Eq. (10) defines the numerator terms of the two-soliton solution as
  $$\psi_1(x, t) = 2 a_2^2 (a_1^2 - a_2^2) \sinh \phi_1, \qquad \psi_2(x, t) = 2 a_1^2 (a_1^2 - a_2^2) \cosh \phi_2,$$
  omitting the squares on $\sinh \phi_1$ and $\cosh \phi_2$ in Yoneyama's two-soliton identity
  $$u(x, t) = 2\,\partial_x^2 \log(a_1 \cosh \phi_1 \cosh \phi_2 - a_2 \sinh \phi_1 \sinh \phi_2) = \frac{2 a_2^2 (a_1^2 - a_2^2) \sinh^2 \phi_1 + 2 a_1^2 (a_1^2 - a_2^2) \cosh^2 \phi_2}{(a_1 \cosh \phi_1 \cosh \phi_2 - a_2 \sinh \phi_1 \sinh \phi_2)^2}.$$
- **Formal counterexample**:
  - `Papers.arxiv_2205_10573.kdvFluxResidual_three_kdvTwoSolitonLiteral_ne_zero` and `kdvFluxResidual_six_kdvTwoSolitonLiteral_ne_zero` in [KdvErrata.lean](Papers/arxiv_2205_10573/KdvErrata.lean) prove that the literal unsquared profile `kdvTwoSolitonLiteral` fails both the $p = 3$ and $p = 6$ flux-form KdV equations at $(a_1, a_2, x_0^1, x_0^2, x, t) = (16, 10, -3/5, -1/2, 3/5, 0)$ inside the paper's benchmark parameter domain.
- **Sharp amended statement**:
  - `Papers.arxiv_2205_10573.kdvTwoSoliton_eq_deriv_logDeriv`, `isKdVSolution_kdvTwoSoliton`, and `kdvFluxResidual_three_kdvTwoSoliton` in [KdvSolitons.lean](Papers/arxiv_2205_10573/KdvSolitons.lean) prove that with $\sinh^2 \phi_1$ and $\cosh^2 \phi_2$ in the numerator, $u = 2\,\partial_x^2 \log \tau$ satisfies Hirota's bilinear equation and solves the KdV equation globally on $\mathbb{R}^2$ for all $a_1 > 0$ and $|a_2| \le a_1$.

### 3. Constant-Mode Bias Padding vs. Grid Broadcasting in Appendix C.1.3

- **Source location**: `main.tex` (`arXiv:2205.10573v2`), Appendix C.1.3 (Eq. (21)), lines 500–505.
- **Note**: For the channel-mixing layer $U^{(n+1)} = \sigma(U^{(n)} A + b)$ with $b \in \mathbb{C}^{1 \times m}$, sequence zero-padding adds $b_j$ only to the constant mode ($i = 0$ in Chebyshev coefficient space `snoChannelLayer`, or $i = N$ in centered Fourier space `snoModeChannelLayer`), yielding addition of the constant function $b_j$ (`chebSynthesis_snoChannelLayer_id`). Under `dct1Equiv` (`xSNO(Ch)`) and `trigSamplingFinEquiv` (`xSNO(F)`), this transforms directly into uniform row broadcasting `snoGridChannelLayer` on grid nodes (`dct1Equiv_transformCols_snoChannelLayer`, `trigSamplingEquiv_transformCols_snoModeChannelLayer`).

## Source & Attribution

- **Title**: *Spectral Neural Operators*
- **Author(s)**: V. Fanaskov, I. Oseledets
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2205.10573 (`arXiv:2205.10573v2`); arXiv math.NA (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Scope

This directory contains a Lean 4 formalization of the mathematical definitions, analytical theorems, spectral dualities, operator architectures, and exact ODE/PDE benchmark solutions from Vladimir Fanaskov and Ivan Oseledets, *Spectral Neural Operators* (`arXiv:2205.10573v2`). All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with every declaration isolated inside `namespace Papers.arxiv_2205_10573`.

- **Formalized scope**: All mathematical definitions, lemmas, propositions, theorems, TikZ/quasimatrix diagrams, architecture equations, and analytical benchmark solutions across Sections 1–5 and Appendices A–C of `arXiv:2205.10573v2`.
- **Unformalized empirical content**: Numerical GPU training runs, optimization trajectories, and empirical test-error tables in Section 5 and Appendices C–E are experimental benchmarks and are not formalized as deductive theorems.
- **Formalization notes**: Two minor formula discrepancies in the Section 5.1.5 Korteweg–de Vries benchmark specification and the Appendix C.1.3 constant-mode bias padding convention are documented in `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sections 1–3 (Chebyshev and trigonometric polynomials) | [FourierDuality.lean](Papers/arxiv_2205_10573/FourierDuality.lean) | `trigHarmonic`, `uniformGrid`, `centeredUniformGrid`, `discreteFourierCoeff`, `trigSamplingEquiv`, `norm_intervalFourierCoeff_le_of_contDiff`, `deriv_trigSeries`, `trigSeries_shift`, `integral_trigSeries`, `trigSeries_mul` |
| Sections 2–3 (Chebyshev and trigonometric polynomials) | [ChebyshevDuality.lean](Papers/arxiv_2205_10573/ChebyshevDuality.lean) | `chebyshevGrid`, `eval_T_alias_add_chebyshevGrid`, `eval_T_alias_sub_chebyshevGrid`, `lobattoWeight`, `dct1Coeff`, `dct1Equiv`, `chebyshevCoeff`, `abs_chebyshevCoeff_le_of_contDiff`, `two_mul_eval_T_mul_eval_T`, `integral_eval_T_neg_one_one` |
| Section 3.1 (Aliasing error, Footnote 3) | [AliasingParseval.lean](Papers/arxiv_2205_10573/AliasingParseval.lean) | `realFourierModeCoeff`, `fourierAliasingError`, `fourierAliasingErrorRefined`, `chebyshevModeCoeff`, `chebyshevAliasingError`, `chebyshevAliasingErrorRefined`, `hasSum_two_mul_norm_realFourierModeCoeff_sq`, `hasSum_chebyshevModeCoeff_sq_mul_weight` |
| Appendix A (Proof of Theorem 1, Eqs. (12)–(16)) | [ReluChebyshevSeries.lean](Papers/arxiv_2205_10573/ReluChebyshevSeries.lean) | `reluChebyshevCoeff`, `chebyshevModeCoeff_relu`, `summable_abs_reluChebyshevCoeff`, `hasSum_reluChebyshevCoeff_mul_cos`, `tsum_reluChebyshevCoeff_mul_eval_T`, `relu_eval_T_eq_tsum`, `relu_cos_pi_mul_eq_tsum` |
| Section 3.1 (Theorem 1) & Appendix A (Eqs. (12)–(16)) | [ReluAliasingTheorem.lean](Papers/arxiv_2205_10573/ReluAliasingTheorem.lean) | `tsum_reluChebyshevCoeff_sq_from_two`, `fourierAliasingError_cos_relu`, `chebyshevAliasingError_T_relu`, `aliasing_and_relu`, `relu_aliasing_constant_bounds`, `fourierAliasingErrorRefined_cos_relu`, `tendsto_fourierAliasingErrorRefined_cos_relu` |
| Section 1 (Figure 1a) & Section 3.2 (Super-resolution) | [SuperResolution.lean](Papers/arxiv_2205_10573/SuperResolution.lean) | `reluHat`, `pathologicalReluNet`, `pathologicalReluANN`, `pathologicalReluNet_grid_sampling_witness`, `relativeL2IntervalError`, `fourierBandProj`, `relativeL2IntervalError_eq_one_of_out_of_band`, `relativeL2IntervalError_upward_shift_eq_one`, `relativeL2IntervalError_downward_shift_eq_one` |
| Section 4 (Spectral neural operator), Figure 3, Appendix C.1.3 | [SpectralNeuralOperator.lean](Papers/arxiv_2205_10573/SpectralNeuralOperator.lean) | `chebSynthesis`, `zeroPadAdd`, `chebSynthesis_zeroPadAdd`, `chebWeightedInner`, `integral_chebSynthesis_mul_measureT`, `chebLowRankIntegralOp`, `chebSynthesis_chebLowRankIntegralOp`, `snoChannelLayer`, `snoModeChannelLayer`, `snoGridChannelLayer`, `snoSpectralLayer`, `xcsnoResidualBlock`, `transformCols_snoSpectralLayer`, `dct1Equiv_transformCols_snoChannelLayer`, `trigSamplingEquiv_transformCols_snoModeChannelLayer` |
| Sections 5.1.1–5.1.2 (Random functions & elementary operators) & Appendix B (Eq. (18)) | [BenchmarkOperators.lean](Papers/arxiv_2205_10573/BenchmarkOperators.lean) | `realHarmonicBand`, `normalizedHarmonicSample`, `integral_normalizedHarmonicSample_sq`, `indefiniteIntegralOp`, `shiftProductOp`, `derivOp`, `parametricODESol`, `parametricODESol_unique`, `abs_parametricODESol_sub_linearization_le`, `relativeL2RealIntervalError_const_one_parametricODESol_le` |
| Sections 5.1.3–5.1.4 (1D/2D elliptic equations & viscous Burgers) | [EllipticAndBurgers.lean](Papers/arxiv_2205_10573/EllipticAndBurgers.lean) | `darcyCoeff1D`, `elliptic1DSol`, `hasDerivAt_neg_darcyCoeff1D_mul_deriv_elliptic1DSol`, `elliptic1D_unique`, `darcyCoeff2D`, `elliptic2DOp`, `elliptic2DOp_energy_coercive`, `burgersFluxResidual`, `burgersFluxResidual_eq_viscousBurgersResidual` |
| Section 5.1.5 (KdV solitons, Eqs. (9)–(10)) | [KdvSolitons.lean](Papers/arxiv_2205_10573/KdvSolitons.lean) | `kdvFluxResidual`, `isKdVSolution_one_iff_kdvFluxResidual`, `kdvSingleSoliton`, `kdvFluxResidual_half_kdvSingleSoliton`, `kdvTwoSoliton`, `hirotaBilinear_kdvTwoSolitonTau_eq_zero`, `isKdVSolution_kdvTwoSoliton`, `kdvFluxResidual_three_kdvTwoSoliton` |
| Section 5.1.5 (Two-soliton KdV notes, Eq. (10)) | [KdvErrata.lean](Papers/arxiv_2205_10573/KdvErrata.lean) | `kdvTwoSolitonLiteral`, `kdvFluxResidual_six_kdvTwoSoliton_pos`, `kdvFluxResidual_three_kdvTwoSolitonLiteral_ne_zero`, `kdvFluxResidual_six_kdvTwoSolitonLiteral_ne_zero` |
| Section 5.1.6 (Kuznetsov–Ma breather, Eq. (11)) | [KuznetsovMaBreather.lean](Papers/arxiv_2205_10573/KuznetsovMaBreather.lean) | `breatherP`, `breatherOmega`, `kuznetsovMaDenom`, `kuznetsovMaBreather`, `kuznetsovMaBreather_neg_x`, `norm_kuznetsovMaBreather_add_period`, `kuznetsovMaBreather_nls_eq` |
