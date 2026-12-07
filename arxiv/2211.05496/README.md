# Lean 4 Formalization of `arxiv-2211.05496`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Title**: *Error bound analysis of the stochastic parareal algorithm*  
**Authors**: Kamran Pentland, Massimiliano Tamborrino, and T. J. Sullivan  
**Source**: `arXiv:2211.05496v2` (*SIAM J. Sci. Comput.* 45(5), 2023; originally submitted as `v1`)  
**Namespace**: `Papers.arxiv_2211_05496`

## Source & Attribution

- **Title**: *Error bound analysis of the stochastic parareal algorithm*
- **Author(s)**: Kamran Pentland, Massimiliano Tamborrino, T. J. Sullivan
- **Copyright**: Copyright © 2022 Kamran Pentland, Massimiliano Tamborrino, T. J. Sullivan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.05496 (`arXiv:2211.05496v2`, submitted 2022-11-10 as `v1`, updated 2023-03-10 as `v2`); arXiv math.NA, cs.NA, stat.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Upstream Library Reuse

This directory contains a complete, `sorry`-free Lean 4 formalization (`10` leaf modules) under standard Lean axioms of every definition, assumption, recurrence lemma, convergence theorem, corollary, asymptotic/inner-product remark, and ODE numerical benchmark in `arXiv:2211.05496v2`, built directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- **`PaperLib`**:
  - `PaperLib.NumericalAnalysis.TimeIntegration.Parareal` (`seqTraj`, `IsSeqTrajOn`, `pararealStep`, `pararealIter`)
  - `PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta` (`forwardEulerStep`)
  - `PaperLib.Probability.Distributions.UniformSphere` (`integral_sq_eq_one_of_Icc_neg_sqrt_three`)
- **`TauCeti`**:
  - `TauCeti.Dynamics.Flow.OfLipschitz` (`TauCeti.flowOfLipschitz`, `TauCeti.eq_flowOfLipschitz`, `TauCeti.lipschitzWith_flowOfLipschitz`)
  - `TauCeti.Probability.Distributions.Uniform.Basic` (`TauCeti.Probability.uniformMeasure`)
  - `TauCeti.Probability.Distributions.Gaussian.Moments` (`TauCeti.Probability.integral_sq_gaussianReal`)
- **`Mathlib`**:
  - `Fin d → ℝ` ($L^\infty$ norm, matching Section 1.2), `InnerProductSpace ℝ E` ($L^2$ remark), `Matrix (Fin d) (Fin d) ℝ` (`NormedSpace.exp`), `MeasureTheory.Measure.infinitePi`, `ProbabilityTheory.iIndepFun`, `ProbabilityTheory.gaussianReal`, and `Real.arsinh`.

## Module Summary

| Module | Scope |
| :--- | :--- |
| `Recurrences.lean` | Appendix A–B: Peter–Paul inequalities, negative binomial power series, `doubleRecBound` & generating functions, affine recurrences, `charRoot` two-step bounds, and recurrence sharpness counterexamples. |
| `Schemes.lean` | Sections 2, 3, 4.0: uniform mesh, `classicParareal`, stopping criterion, `spararealIter`, `sampledPerturbation`, `SamplingRule` (1–4), `spararealSamplingIter`, `mse`/`maxMse`, assumptions 4.1–4.5. |
| `StateIndependent.lean` | Section 4.1: `spararealConstA`/`B`/`Lambda`, $L^2$ measurability/integrability, double recurrence, first-sweep bound, `superlinear_bound`, `linear_bound`. |
| `StateIndependentRefinements.lean` | Section 4.1 remarks: `loose_superlinear_bound`/`loose_linear_bound`, $\Delta T \to 0^+$ & $q \to \infty$ limits, $q = 0$ sharpness, centered inner-product $L^2$ bounds, `rMax = 1` sharpness, and active witnesses. |
| `SamplingMoments.lean` | Sections 3.2 & 4.2: `samplingNoiseVec`, `HasSamplingNoiseLaw`, `samplingMomentFactor` ($\kappa_{\mathrm{rule}, d}$ exact evaluation & multi-dimensional growth), `samplingDrawMeasure`, `indepFun_spararealSamplingIter_raw`, factored $L^2$ bounds. |
| `StateDependent.lean` | Section 4.2: repaired 5-term & 3-term recurrences, `linear_bound_rule24`, `linear_bound_rule13`, `d = 1` specializations, scalar affine-defect exact published formula, `fiveTermNumBound`. |
| `StateDependentErrata.lean` | Section 4.2 sharpness analysis: `paperLiteralSR24Bound`, `paperLiteralSR13Bound`, and four compiling end-to-end counterexamples ($d \ge 2$ affine and $d = 1$ nonlinear/affine). |
| `LinearSystemNumerics.lean` | Sections 2.1 & 5.1: `autonomousODESolution`, `linearODESolution`, `linearExactFlow`, `linearForwardEuler`, $B < 1$ & $B \ge 1$ witnesses, scaled Gaussian/uniform noise, $\Delta T^{2q+1}$ MSE lower bounds, and benchmark parameter verifications. |
| `NonlinearScalarNumerics.lean` | Section 5.2: $u' = \sqrt{u^2 + 2}$, $u(-1) = 5$, initial-value verification, $1 < B$ for all $\Delta T > 0$, global `HasCoarseDefectBound`, end-to-end `superlinear_bound_nonlinearScalar` + witness. |
| `StateDependentNumerics.lean` | Sections 5.1 & 5.2 (state-dependent): geometric contraction of perturbation second moments, linear-system & nonlinear-scalar sampling bounds, `fiveTermNumBound` sandwiches, and intended-domain witnesses. |

## Source-to-Lean Correspondence

| Source Item | Location | Primary Lean Declarations (`Papers.arxiv_2211_05496.*`) |
| :--- | :--- | :--- |
| Autonomous IVP & mesh Eq. (2.1) | `2_Parareal.tex:7–15` | `meshStep`, `meshNode`, `autonomousODESolution`, `eq_autonomousODESolution_of_isIntegralCurveOn`, `isExactFlowOn_autonomousODESolution` |
| Definition 2.1, Eq. (2.6), Remark 2.2 | `2_Parareal.tex:39–63` | `classicParareal`, `classicParareal_succ_succ`, `MeetsStoppingCriterion`, `meetsStoppingCriterion_classicParareal`, `classicParareal_eq_seqTraj_of_le` |
| Definition 3.1, Eq. (3.5), Eq. (3.6) | `3_SParareal.tex:15–51` | `spararealIter`, `spararealIter_zero_noise`, `spararealIter_eq_seqTraj_of_le`, `sampledPerturbation`, `coarse_add_defect_eq_add_sampledPerturbation` |
| Table 3.1 Sampling Rules 1–4 | `3_SParareal.tex:56–84` | `SamplingRule`, `samplingStd`, `uniformRescale`, `sampledAlpha`, `spararealSamplingIter`, `spararealSamplingIter_eq_seqTraj_of_le`, `HasIndependentSamplingDraws`, `samplingDrawMeasure` |
| MSE Eq. (4.1), Eq. (4.2), Assumptions 4.1–4.5 | `4_Convergence.tex:5–85` | `mse`, `maxMse`, `IsExactFlowOn`, `HasCoarseDefectBound`, `HasPropagatorLipschitz`, `HasBoundedMoments` |
| Theorem 4.6 | `4_Convergence.tex:89–132` | `mse_spararealIter_succ_succ_le`, `mse_spararealIter_le_doubleRecBound`, `superlinear_bound` |
| Corollary 4.7 | `4_Convergence.tex:137–155` | `maxMse_spararealIter_one_le`, `maxMse_spararealIter_succ_le`, `linear_bound`, `linear_bound_of_init` |
| Remarks 4.8–4.12 ($k = 1$, loose bound, $\Delta T \to 0^+$, $q \to \infty$, centered $L^2$) | `4_Convergence.tex:158–195` | `mse_spararealIter_one_le`, `loose_superlinear_bound`, `loose_linear_bound`, `tendsto_doubleRecBound_nhdsWithin_zero`, `tendsto_doubleRecBound_q_atTop`, `superlinear_bound_centered_inner`, `linear_bound_centered_inner` |
| Corollary 4.13 | `4_Convergence.tex:207–250` | `linear_bound_rule24`, `linear_bound_rule24_dim_one`, `linear_bound_rule24_paper_of_affine_defect_dim_one`, `exists_counterexample_corr_sr24_multidim`, `exists_counterexample_corr_sr24_scalar_nonlinear` |
| Corollary 4.14 | `4_Convergence.tex:252–302` | `linear_bound_rule13`, `linear_bound_rule13_dim_one`, `exists_counterexample_corr_sr13_multidim`, `exists_counterexample_corr_sr13_scalar` |
| Remark 4.15 | `4_Convergence.tex:304–307` | `fiveTermNumBound`, `mse_spararealSamplingIter_le_fiveTermNumBound_of_rule24`, `mse_spararealSamplingIter_le_fiveTermNumBound_of_rule13`, `fiveTermNumBound_le_pow_charRoot` |
| Section 5.1 Linear ODEs | `5_Numerics.tex:80–122` | `linearODESolution`, `linearExactFlow`, `linearForwardEuler`, `hasCoarseDefectBound_linearForwardEuler`, `linearSystem_mse_sandwich`, `linearSystem_sampling_rule24_bound`, `linearSystem_sampling_rule13_bound`, `exists_witness_linearSystem_stateDependent` |
| Section 5.2 Scalar Nonlinear ODE | `5_Numerics.tex:123–180` | `nonlinearScalarSol`, `one_lt_lipschitz_nonlinearForwardEuler`, `hasCoarseDefectBound_nonlinearForwardEuler`, `superlinear_bound_nonlinearScalar`, `mse_nonlinearScalarVec_le_fiveTermNumBound_of_rule24`, `mse_nonlinearScalarVec_le_fiveTermNumBound_of_rule13` |
| Appendix A–B (Lemma A.1, Theorem A.2, Lemmas B.1–B.2) | `7_Appendix.tex:8–139` | `two_mul_norm_mul_le`, `inv_one_sub_pow_eq_tsum`, `double_rec_le`, `double_rec_le_paper_sum`, `tsum_doubleRecBound_mul_pow`, `two_step_rec_le_pow_charRoot_of_le`, `two_step_rec_le_max_mul_pow_charRoot` |

## Formalization Notes

Six repairable mathematical discrepancies in `arXiv:2211.05496v2` were identified during formalization; in every case, a counterexample under all standing hypotheses and a sharp repaired theorem (together with all downstream results) are proved in Lean 4 under standard Lean axioms:

1. **State-dependent sampling-rule bounds (Corollary 4.13, `4_Convergence.tex:207–250`, and Corollary 4.14, `4_Convergence.tex:252–302`, `arXiv:2211.05496v2`)**:
   - *Multi-dimensional $L^\infty$ second-moment factor (`4_Convergence.tex:223–227, 249, 275, 301`)*: Under the uniform norm $\|\bm{u}\| = \max_{1 \le i \le d} |u_i|$ (`1_Introduction.tex:61`), the second moment $\kappa_{\mathrm{rule}, d} := \mathbb{E}[\|\bm{\zeta}_{\mathrm{rule}}\|_\infty^2]$ equals $1$ only for $d = 1$ (`Papers.arxiv_2211_05496.samplingMomentFactor_one`) and strictly exceeds $1$ for every $d \ge 2$ (`Papers.arxiv_2211_05496.one_lt_samplingMomentFactor_of_two_le`): for uniform rules 3 and 4, $\kappa_{\mathrm{rule}, d} = 3d/(d + 2)$ (`Papers.arxiv_2211_05496.samplingMomentFactor_uniform_eq`), while for Gaussian rules 1 and 2, $\sup_{d \ge 2} \kappa_{\mathrm{rule1}, d} = +\infty$ (`Papers.arxiv_2211_05496.exists_gt_samplingMomentFactor_rule1`). Consequently, the literal published formulas fail in dimension $d \ge 2$ even for affine propagators (`Papers.arxiv_2211_05496.exists_counterexample_corr_sr24_multidim`, `Papers.arxiv_2211_05496.exists_counterexample_corr_sr13_multidim`).
   - *Peter–Paul $(2 + \Delta T^{-1})$ factor on $\mathbb{E}[\|W_3\|^2]$ (`4_Convergence.tex:111, 126` vs. `232–236, 284–288`)*: Substituting the state-dependent $\mathbb{E}[\|W_3\|^2]$ bounds into Eq. (4.9) with $(\delta_1, \delta_2, \delta_3) = (\Delta T, 1, \Delta T^{-1})$ multiplies $\mathbb{E}[\|W_3\|^2]$ by $(1 + \delta_2 + \delta_3) = 2 + \Delta T^{-1}$, which was omitted from $\Lambda_1, \Lambda_2$ (and $\Lambda_3$). Even in scalar dimension $d = 1$, the literal published formulas fail (`Papers.arxiv_2211_05496.exists_counterexample_corr_sr24_scalar_nonlinear`, `Papers.arxiv_2211_05496.exists_counterexample_corr_sr13_scalar`).
   - *Sharp repairs and valid unmodified special case*: General-$d$ repaired bounds retaining both `samplingMomentFactor rule d` and $(2 + \Delta T^{-1})$ are proved in `Papers.arxiv_2211_05496.linear_bound_rule24` and `Papers.arxiv_2211_05496.linear_bound_rule13` (with $d = 1$ specializations `linear_bound_rule24_dim_one`, `linear_bound_rule13_dim_one` and numerical majorants `mse_spararealSamplingIter_le_fiveTermNumBound_of_rule24`, `mse_spararealSamplingIter_le_fiveTermNumBound_of_rule13`). When $d = 1$ and $F - G$ is affine (including all scalar linear ODEs with Runge–Kutta/forward Euler coarse maps), conditional centering eliminates the cross term and recovers the exact unmodified published formula (`Papers.arxiv_2211_05496.linear_bound_rule24_paper_of_affine_defect_dim_one`, `Papers.arxiv_2211_05496.linearSystem_sampling_rule24_paper_dim_one`).
2. **Initial-step condition in the two-step linear recurrence (Lemma B.2, `7_Appendix.tex:103–139`, `arXiv:2211.05496v2`)**: Without constraining $\hat{e}^1$, the bound $\hat{e}^k \le \hat{e}^0 \lambda_1^k$ fails (e.g., $\tilde{A} = \tilde{B} = 1$, $\hat{e}^0 = 1$, $\hat{e}^1 = 3$, $\hat{e}^2 = 4 > (3 + \sqrt{5})/2$; `Papers.arxiv_2211_05496.exists_counterexample_two_step_rec_literal`). We prove the sharp conditional bound under $\hat{e}^1 \le \hat{e}^0 \lambda_1$ (`Papers.arxiv_2211_05496.two_step_rec_le_pow_charRoot_of_le`, `two_step_rec_le_pow_charRoot`) and the unconditional bound with prefactor $\max(\hat{e}^0, \hat{e}^1 / \lambda_1)$ (`Papers.arxiv_2211_05496.two_step_rec_le_max_mul_pow_charRoot`). In SParareal, $\hat{e}^1 \le \hat{e}^0 \lambda_1$ holds automatically via `maxMse_spararealSamplingIter_one_le`, so no extra hypothesis is required in the sampling-rule corollaries.
3. **Second-moment order guard (Assumption 4.4, Theorem 4.6, Corollary 4.7, `4_Convergence.tex:68–71, 89–96, 122, 137–144`, `arXiv:2211.05496v2`)**: Assumption 4.4 allows $\tilde{r} = 1$, under which noise can have finite first moment but divergent second moment (`Papers.arxiv_2211_05496.exists_counterexample_stateIndep_rMax_one`). The repaired theorems explicitly require `(2 : ℕ∞) ≤ rMax` (`Papers.arxiv_2211_05496.superlinear_bound`, `linear_bound`, `linear_bound_of_init`).
4. **Index range and generating-function radius in the double recurrence (Lemma B.1, `7_Appendix.tex:28–37, 51`, `arXiv:2211.05496v2`)**: Assuming the recurrence only on $2 \le k < n \le N$ leaves the $k = 1 \to 2$ step and sub-diagonal unconstrained (`Papers.arxiv_2211_05496.exists_counterexample_double_rec_literal`), and the power-series expansion of $(1 - B x)^{-k}$ requires $|B x| < 1$ alongside $|x| < 1$. We prove `Papers.arxiv_2211_05496.double_rec_le` and `double_rec_le_paper_sum` inductively for all $k \ge 1, 0 \le n < N$ without restricting $B$, and `tsum_doubleRecBound_mul_pow` under $|x| < 1$ and $|B x| < 1$.
5. **Positivity of $q$ in the $\Delta T \to 0^+$ vanishing remark (Remark 4.10, `4_Convergence.tex:177–180`, `arXiv:2211.05496v2`)**: At $q = 0$, $\Lambda = 2 C_2^2 \Delta T + C_2^2 \ge C_2^2 > 0$ does not vanish as $\Delta T \to 0^+$ (`Papers.arxiv_2211_05496.le_spararealConstLambda_zero`, `exists_erratum5_q_eq_zero`). For every $q > 0$, right-hand convergence to $0$ is proved in `tendsto_spararealConstLambda_nhdsWithin_zero`, `tendsto_doubleRecBound_nhdsWithin_zero`, and `tendsto_linearBound_nhdsWithin_zero`.
6. **Numerical benchmark typos (Sections 5.1–5.2, `5_Numerics.tex:85, 91, 93, 172`, `arXiv:2211.05496v2`)**: (a) $[0, 2]$ with $N = 20$ gives $\Delta T = 2/20 = 0.1$, not $0.25$ (`Papers.arxiv_2211_05496.meshStep_two_twenty`); (b) for column vectors solving $\bm{u}' = Q \bm{u}$, the exact flow is left multiplication $e^{t Q} \bm{u}_0$, which differs from $\bm{u}_0^\intercal e^{t Q}$ for non-symmetric $Q$ (`Papers.arxiv_2211_05496.exists_matrix_exp_mulVec_ne_vecMul`); (c) the exact solution to $u' = \sqrt{u^2 + 2}$, $u(-1) = 5$ is $\sqrt{2}\sinh(t + 1 + \mathrm{arsinh}(5/\sqrt{2}))$, since $\sqrt{2}\sinh(\mathrm{arsinh}(5/2)) = 5/\sqrt{2} \neq 5$ (`Papers.arxiv_2211_05496.erratum6c_typo_nonlinearScalarSol_neg_one`, `nonlinearScalarSol_neg_one`, `eq_nonlinearScalarSol_iff`).

Note also on indexing and simulation plots:
- **Assumption 4.4 index domain (`4_Convergence.tex:67–72` vs. Definition 3.1, `3_SParareal.tex:21`)**: `Papers.arxiv_2211_05496.HasBoundedMoments` quantifies over all $1 \le k \le n$ (matching Assumption 4.4, which introduces no horizon $N$). On finite horizons $0 \le n \le N$, `spararealIter` only queries $\xi^k_n$ for $1 \le k < n < N$ (`n ≤ N - 1`), which is equivalent to bounding only $1 \le k \le n < N$ via zero-padding beyond $N - 1$ (`Papers.arxiv_2211_05496.spararealIter_congr_of_lt`, `Papers.arxiv_2211_05496.hasBoundedMoments_zeroPad_lt`).
- The empirical plots in Section 5 (`F1a.png`–`F8.png`) are Monte Carlo simulations (`500` realizations, reproduced via MATLAB in the source repository); the underlying ODE models, error bounds, noise floors, and analytical formulas are formalized directly in `LinearSystemNumerics.lean`, `NonlinearScalarNumerics.lean`, and `StateDependentNumerics.lean`.
