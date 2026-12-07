# Formalization of `arXiv:2206.03133v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All citations below refer strictly to the compiled text before `\end{document}` in
`undulation.tex` (`arXiv:2206.03133v1`).

### 1. Intermediate Proof Inequality in Theorem 4.2(a) (line 502)

* **Source statement**: In the proof of Theorem 4.2(a) (`undulation.tex`, lines
  495–504), the inequality `i(t) < \tilde{\beta} t` implies `\exp\{-i(t)\} > \exp\{-\tilde{\beta} t\}`
  for `t > 0`, from which line 502 writes
  $$\beta^* + (g_0 - \beta^*)\exp\{-i(t)\} > \beta^* + (g_0 - \beta^*)\exp\{-\tilde{\beta} t\}.$$
* **Note**: Multiplying `\exp\{-i(t)\} > \exp\{-\tilde{\beta} t\}` by `(g_0 - \beta^*)`
  preserves strict inequality only when `g_0 > \beta^*` (i.e., `\phi(0) < (\beta^*)^{-1}`). When
  `g_0 = \beta^*` both sides equal `\beta^*`, and when `g_0 < \beta^*` the intermediate inequality
  reverses direction.
* **Lean counterexample**: `Papers.arxiv_2206_03133.erratum_upper_bd_proof_step_counterexample`
  in [PositivityAndBounds.lean](Papers/arxiv_2206_03133/PositivityAndBounds.lean) exhibits `\tilde{\beta} = 1`,
  `\beta^* = 1/2`, `\gamma^* = 1/2`, `\phi \equiv 4`, and `t = 1` (satisfying H1 and H2), where
  `i(1) = -1 < 1` and the intermediate inequality reverses while the theorem's conclusion
  `g(1) > \beta^* + (g_0 - \beta^*)\exp\{-\tilde{\beta}\}` continues to hold.
* **Amended proof**: `Papers.arxiv_2206_03133.logisticRecovery_upper_bound` in
  [PositivityAndBounds.lean](Papers/arxiv_2206_03133/PositivityAndBounds.lean) proves the full conclusion of Theorem
  4.2(a) for all `\phi(0) > 0` directly from the differential identity
  $$\frac{d}{dt}\bigl[\exp(\tilde{\beta} t)\bigl(g(t) - z(t)\bigr)\bigr]
    = \exp(\tilde{\beta} t)\tilde{\beta}\gamma^* f(t - 1) g(t) > 0, \qquad
    z(t) := \beta^* + (g_0 - \beta^*)\exp(-\tilde{\beta} t).$$

### 2. Omitted `\exp\{b\}` Factor in Theorem 5.1 (lines 573–583 and 594–599)

* **Source statement**: Theorem 5.1 (`undulation.tex`, lines 573–583) states that
  every solution of (5.3) satisfies `|f(t)| \le [F_0 + V(t)]\exp\{(B - b)t\}` for
  `t \ge 0` with `F_0 := |f_0| + c \int_{-1}^0 \exp\{bs\}|\phi(s)|\,ds`.
* **Note**: In the proof (lines 594–599), substituting `u = s - 1` into
  `c \int_0^t \exp\{bs\} f(s - 1)\,ds = c \exp\{b\} \int_{-1}^{t - 1} \exp\{bu\} f(u)\,du`
  introduces a factor `\exp\{b\}` in front of the entire integral over `[-1, t - 1]`, including the
  history portion `[-1, 0]`, whereas line 596 omits `\exp\{b\}` from the `[-1, 0]` term. When
  `b > 0`, `\exp\{b\} > 1`, so the unscaled literal bound can fail.
* **Lean counterexample**: `Papers.arxiv_2206_03133.erratum_est_non_hom_counterexample` in
  [Linearization.lean](Papers/arxiv_2206_03133/Linearization.lean) exhibits `b = 3`, `c = 1/10`, `v \equiv 0`,
  `\phi(s) = 10^{-4} + s^2`, and `t = 1` (satisfying all standing assumptions), where
  `|f(1)| > [F_0 + V(1)]\exp\{(B - b)\}`.
* **Formalized statement**: `Papers.arxiv_2206_03133.nonHomLinearDelay_bound` in
  [Linearization.lean](Papers/arxiv_2206_03133/Linearization.lean) establishes the Grönwall-Bellman estimate with the
  corrected initial norm `F_0 = |f(0)| + c \exp(b) \int_{-1}^0 \exp(bs)|\phi(s)|\,ds`
  (`Papers.arxiv_2206_03133.linearDelayInitNorm`).

### 3. Imaginary-Part Band Intervals and `1 \le n` Domain Condition in Theorem 8.1 (lines 1085–1120)

* **Source statement**: In the proof of Theorem 8.1 (`undulation.tex`, lines
  1085–1092 and 1116–1120), for `x_n + b < 0`, lines 1088–1090 state that
  `0 < \cos y_n < B^{-1} e^{-1} = \cos(\epsilon\pi)` forces `y_n \in (y_n^*, y_n^* + \epsilon\pi]`
  for `n` odd and `y_n \in [y_n^* - \epsilon\pi, y_n^*)` for `n` even, where `y_n^* = (n + 1/2)\pi`.
  Theorem 8.1 states `\ln[\exp\{-(b+1)\}/(n+1)\pi] < x_n < \ln[c/n\pi]` whenever `x_n + b < 0`.
* **Note**: Because `y_n` lies in the `n`-th `2\pi`-strip `(2n\pi, (2n + 1)\pi)` where
  `\sin y_n > 0` (`y_n = c\exp\{-x_n\}\sin y_n`), the inequalities `0 < \cos y_n < \cos(\epsilon\pi)`
  with `\epsilon \in (0, 1/2)` localize `y_n` to `[2n\pi + \epsilon\pi, (2n + 1/2)\pi)` for every
  `n \ge 0` (the first quadrant of each `2\pi`-period). For odd `n`, `y_n^* = (n + 1/2)\pi` lies in
  the third quadrant, where `\sin y < 0` and `\cos y < 0` on `(y_n^*, y_n^* + \epsilon\pi]`.
  In addition, the upper bound `x_n < \ln[c/(n\pi)]` requires the implicit domain condition
  `1 \le n`, since `x_0 + b < 0` can occur and `c/(n\pi)` is undefined at `n = 0`.
* **Lean counterexample**: `Papers.arxiv_2206_03133.erratum_estimates_x_proof_band_counterexample`
  in [DecayEstimates.lean](Papers/arxiv_2206_03133/DecayEstimates.lean) constructs `b = 1`, `c = 2`, `n = 1` (`x_1 + b < 0`)
  and proves `y_1 \notin (3\pi/2, 3\pi/2 + \epsilon\pi]`.
* **Amended proof**: Theorem 8.1 (`\ln[\exp\{-(b+1)\}/(n+1)\pi] < x_n` for all `n` with
  `x_n + b < 0`, and `x_n < \ln[c/(n\pi)]` for `1 \le n` with `x_n + b < 0`) is proved via
  `Papers.arxiv_2206_03133.charRootIm_mem_quadrant`,
  `Papers.arxiv_2206_03133.charRootRe_gt_log_of_add_neg`, and
  `Papers.arxiv_2206_03133.charRootRe_lt_log_of_pos` in [DecayEstimates.lean](Papers/arxiv_2206_03133/DecayEstimates.lean).

### 4. Section 8 Modal-Estimate Conventions (lines 1025–1060 and 1123–1143)

* **Strict vs. non-strict inequalities**: In (8.1), (8.4), (8.5), (8.8), and (8.9)
  (`undulation.tex`, lines 1025–1060 and 1123–1143), the bound
  `|H(s_n)| \le |f_0| + c |x_n|^{-1}\|\phi\|\exp\{|x_n|\}` is strict (`<`) whenever
  `0 < \|\phi\|` (`0 < initSupNorm phi`), since `\int_{-1}^0 \exp\{-x_n t\}\,dt < |x_n|^{-1}` for
  `x_n < 0`. When `\|\phi\| = 0` (in particular when `f_0 = 0` and `\phi \equiv 0`), equality can
  hold in (8.1), so the universal statements in [DecayEstimates.lean](Papers/arxiv_2206_03133/DecayEstimates.lean) use
  non-strict `\le` while strict `<` is obtained under `0 < initSupNorm phi`.
* **Index cutoff in (8.8)**: Because `m` (`Papers.arxiv_2206_03133.principalCutoff b c`) is defined
  as the smallest index with `x_m < -b`, the regime `x_n + b \ge 0` of (8.4) holds precisely for
  `n < principalCutoff b c` (whereas `n = m` already lies in the `x_n + b < 0` regime of (8.5)).
  In [DecayEstimates.lean](Papers/arxiv_2206_03133/DecayEstimates.lean), the (8.4)/(8.8) mode estimate is indexed by
  `n < principalCutoff b c` rather than `n \le m`, while `n = m` is handled by (8.5); the
  resulting principal-part bound Theorem 8.2(a) (`Papers.arxiv_2206_03133.abs_principalPart_lt`)
  and Corollary 8.1 are unaffected.

### 5. Missing `(m + 1) E^{-1}` Prefactor in the Section 9 Kernel Modal Bound (lines 1220–1225)

* **Source statement**: In Section 9 (`undulation.tex`, lines 1220–1225), substituting `f_0 = 1`
  and `\|\phi\| = 0` into the modal estimate gives the unnumbered display inequality
  $$|\mathfrak{K}(t)| < 2(c|x_0|)^{-1}\exp\{-|x_0|(t+1)\}
    + 2(Ec)^{-1}\zeta(t+1)\exp\{-\lambda(t+1)\}, \qquad t > 1.$$
* **Note**: For `\mathfrak{K}`, `H(s_n) = 1`, so `|H(s_n)| / |1 + b + s_n|` is bounded by
  `(c E)^{-1}\exp(-|x_n|)` across all `m + 1` modes `0 \le n \le m` (and `c^{-1}\exp(-|x_n|)` on
  the subset where `x_n + b \ge 0`), yielding the principal-part prefactor `2(m + 1)(Ec)^{-1}`.
  Replacing the principal-part factor by `(c|x_0|)^{-1}` omits `(m + 1)` when `m > 0` and can
  even understate the `n = 0` term when `|x_0| > E^{-1}` (which occurs when `m = 0` or for large
  `b`), falsifying the literal inequality for `t > 1`. (By contrast, (8.4) in Section 8,
  lines 1056–1057, holds as written whenever `0 < \|\phi\|`.)
* **Lean counterexample**: `Papers.arxiv_2206_03133.erratum_delayKernel_bound_counterexample`
  in [EpidemicExample.lean](Papers/arxiv_2206_03133/EpidemicExample.lean) exhibits `\tilde{\beta} = 1201/200`,
  `\beta^* = 1200/1201`, `\gamma^* = 1/1201` (so `b = 6`, `c = 1/200`, `1 < B < \pi`,
  `x_0 < 0`, `c < \pi`) and `t = 2 > 1`, where `|\mathfrak{K}(2)| = (c\exp(6) - 1)\exp(-12)`
  strictly exceeds the RHS of lines 1220–1225.
* **Formalized statement**: `Papers.arxiv_2206_03133.delayKernel_principal_and_remainder_bound`
  in [NonlinearStability.lean](Papers/arxiv_2206_03133/NonlinearStability.lean) establishes the modal kernel bound with
  the valid prefactor `2(m + 1)(Ec)^{-1}`, from which the numbered exponential decay bound
  (9.2) (`Papers.arxiv_2206_03133.delayKernel_exp_decay`) follows unconditionally.

## Source & Attribution

- **Title**: *Epidemics: towards understanding undulation and decay*
- **Author(s)**: Niko Sauer
- **Copyright**: Copyright © 2022 Niko Sauer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.03133 (`arXiv:2206.03133v1`, `undulation.tex`); arXiv q-bio.PE (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, lemmas, propositions, theorems, and
corollaries in Sections 2–12 of `arXiv:2206.03133v1`, including the SIR conservation and
constitutive derivation ((2.1)–(2.9)), dimensionless normalization and theta-model reduction
((3.1)–(3.4)), global positivity and upper bounds (Theorems 4.1–4.2), equilibrium shift and
Grönwall-Bellman estimate (Theorem 5.1), characteristic quasipolynomial root structure and
critical delay threshold (Lemma 6.1, Propositions 6.1–6.2, (6.10), Theorem 6.1), Laplace transform
and Mellin-Bromwich contour residue inversion ((6.1), (7.1), (7.2)), modal asymptotic estimates
and uniform exponential decay (Theorems 8.1–8.2, Corollary 8.1), fundamental delay kernel bounds,
variation-of-constants representation, and nonlinear asymptotic stability ((9.1)–(9.4),
Theorem 9.1), Section 10 epidemic parameter analysis, Section 11 trapezoidal numerical step
identities, and Section 12 Van der Plank perturbation form.

Every theorem and counterexample is verified in **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms. All paper
declarations live inside `namespace Papers.arxiv_2206_03133`. Minor statement, domain-convention,
and proof-step notes for `arXiv:2206.03133v1` (including four compiling Lean counterexamples and
amended proofs/statements) are documented in `## Formalization Notes`.

## Source-to-Module Mapping

| Paper section / results | Module | Key Lean declarations |
|:--- |:--- |:--- |
| Sections 2, 3, 12 ((2.8), (2.9), (3.3)) | [ModelReduction.lean](Papers/arxiv_2206_03133/ModelReduction.lean) | `deriv_infectious_of_conservation`, `logisticRecovery_rhs_eq`, `thetaLogisticRecovery_rhs_eq`, `tendsto_normalizedInfectious_eq`, `scaledBeta`, `starBeta`, `starGamma`, `reproductionRecip`, `linCoeffB`, `linCoeffC`, `charGain`, `rescaledInfectious_iff`, `thetaRescaledInfectious_ode_iff`, `vanDerPlank_rhs_eq` |
| Section 4 ((4.5), Theorems 4.1–4.2) | [PositivityAndBounds.lean](Papers/arxiv_2206_03133/PositivityAndBounds.lean) | `delayHistoryIntegral`, `integratingFactor`, `exp_integratingFactor_mul_eq`, `bernoulliInvSol`, `logisticRecoverySol`, `logisticRecoverySol_pos`, `logisticRecoverySol_hasDerivAt`, `logisticRecoverySol_unique`, `logisticRecovery_upper_bound`, `logisticRecovery_lt_max`, `logisticRecovery_tendsto_one`, `erratum_upper_bd_proof_step_counterexample` |
| Section 5 ((5.1)–(5.3), Theorem 5.1) | [Linearization.lean](Papers/arxiv_2206_03133/Linearization.lean) | `shifted_logisticRecovery_hasDerivAt`, `IsNonHomLinearDelaySol`, `linearDelaySol`, `isNonHomLinearDelaySol_linearDelaySol`, `linearDelayInitNorm`, `nonHomLinearDelay_bound`, `homLinearDelay_bound`, `isNonHomLinearDelaySol_unique`, `nonHomLinearDelay_continuous_dependence`, `erratum_est_non_hom_counterexample` |
| Section 6 (Lemma 6.1, Propositions 6.1–6.2, (6.10), Theorem 6.1) | [CharacteristicRoots.lean](Papers/arxiv_2206_03133/CharacteristicRoots.lean) | `charQuasiPoly`, `laplaceInitTerm`, `maxShiftParam`, `charCurveSq`, `maxAbscissa`, `charCurve`, `critBranchFn`, `critB`, `critTau`, `exists_pos_root_of_tau_add`, `charQuasiPoly_simple_roots`, `charQuasiPoly_roots_re_lt`, `charRoot`, `charRoot_eq_zero`, `charQuasiPoly_eq_zero_iff_exists_charRoot`, `charQuasiPoly_finite_nonneg_re_roots`, `charQuasiPoly_root_re_neg_of_le` |
| Sections 6, 9 ((6.1), `h(s)\hat{\mathfrak{K}}(s) = 1`) | [LaplaceTransform.lean](Papers/arxiv_2206_03133/LaplaceTransform.lean) | `integrableOn_cexp_neg_mul_linearDelaySol`, `charQuasiPoly_mul_laplaceTransform`, `integrableOn_cexp_neg_mul_delayKernel`, `charQuasiPoly_mul_laplaceTransform_delayKernel` |
| Sections 7, 9 (Mellin-Bromwich contour residue series) | [ContourInversion.lean](Papers/arxiv_2206_03133/ContourInversion.lean) | `hasSum_primitive_of_entire_numerator` |
| Sections 7, 9 ((7.1), (7.2)) | [LaplaceInversion.lean](Papers/arxiv_2206_03133/LaplaceInversion.lean) | `charModeCoeff`, `charModeAmp`, `charModePhase`, `charModeTerm`, `charModeTerm_eq_polar`, `scaledUndulationPeriod`, `undulationPeriod`, `hasSum_charModeTerm_linearDelaySol`, `tsum_charModeTerm_linearDelaySol`, `delayKernelModeTerm`, `hasSum_delayKernelModeTerm`, `tsum_delayKernelModeTerm` |
| Sections 9, 11 ((9.1), (9.3), (9.4)) | [KernelConvolution.lean](Papers/arxiv_2206_03133/KernelConvolution.lean) | `delayKernel`, `delayKernel_of_mem_Icc`, `delayKernel_hasDerivAt_gt_one`, `delayConv`, `delayConvSol`, `isNonHomLinearDelaySol_delayConvSol`, `nonHomLinearDelay_eq_add_conv`, `nonlinearForcing`, `nonlinearForcing_bound`, `integratingFactorIncrement`, `bernoulli_step_identity`, `trapezoidDeltaI`, `trapezoidStep`, `trapezoidStep_steady_state`, `trapezoidStep_steady_state_error_bound` |
| Section 8 (Theorems 8.1–8.2, Corollary 8.1) | [DecayEstimates.lean](Papers/arxiv_2206_03133/DecayEstimates.lean) | `initSupNorm`, `principalCutoff`, `principalPart`, `remainderPart`, `auxParamE`, `angleParamEps`, `charRootIm_mem_quadrant`, `charRootRe_gt_log_of_add_neg`, `charRootRe_lt_log_of_pos`, `erratum_estimates_x_proof_band_counterexample`, `abs_principalPart_lt`, `abs_remainderPart_lt`, `linearDelaySol_exp_decay_uniform`, `linearDelaySol_tendsto_zero`, `linearDelaySol_uniform_tendsto_zero` |
| Section 9 ((9.2), Theorem 9.1) | [NonlinearStability.lean](Papers/arxiv_2206_03133/NonlinearStability.lean) | `delayKernel_principal_and_remainder_bound`, `delayKernel_exp_decay`, `shiftedLogisticRecoverySol`, `shiftedLogisticRecoverySol_eq_add_conv`, `shiftedLogisticRecovery_forcing_bound`, `nonlinear_stability_diff_eq`, `nonlinear_asymptotic_stability` |
| Sections 9–10 (epidemic example, kernel formalization note) | [EpidemicExample.lean](Papers/arxiv_2206_03133/EpidemicExample.lean) | `exampleTheta`, `exampleBeta`, `exampleGamma`, `exampleInitF0`, `exampleTauSub`, `exampleTauSuper`, `example_subcritical_spectral_bounds`, `example_joint_hypotheses_nonvacuous`, `example_supercritical_unstable_root`, `erratum_delayKernel_bound_counterexample` |

All submodules are re-exported by [Papers/arxiv_2206_03133.lean](Papers/arxiv_2206_03133/).
