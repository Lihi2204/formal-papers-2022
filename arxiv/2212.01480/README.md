# Lean 4 Formalization of `arXiv:2212.01480v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Yang Qi, *"An efficient numerical algorithm for the moment neural activation"* (`arXiv:2212.01480v1`).

## Formalization Notes

This file records verified statement discrepancies and domain/boundary clarifications between the compiled preprint Yang Qi, *"An efficient numerical algorithm for the moment neural activation"* (`arXiv:2212.01480v1`, `main_arxiv.tex`) and the formalization in `Papers.arxiv_2212_01480`. All counterexamples and adjusted formulations below are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Fano factor weak-fluctuation limit at threshold (`algorithms/fast_maf.tex:18-26`, Eq. `eq:heaviside`)

- **Source statement**: For $\lim_{\bar{\sigma} \to 0} \sigma^2 / \mu$, Eq. `eq:heaviside` gives `1` for $\bar{\mu} \le V_{\mathrm{th}} L$ and `0` for $\bar{\mu} > V_{\mathrm{th}} L$.
- **Mathematical note**: At the exact threshold boundary $\bar{\mu} = V_{\mathrm{th}} L$ (with admissible LIF parameters $L > 0$, $V_{\mathrm{res}} < V_{\mathrm{th}}$, $T_{\mathrm{ref}} \ge 0$), the upper integration bound vanishes ($I_{\mathrm{ub}} = 0$) while $I_{\mathrm{lb}} \to -\infty$ as $\bar{\sigma} \to 0^+$. Consequently $\mathbb{E}[T] \to +\infty$ ($\mu \to 0$), whereas $\mathrm{Var}[T] \to \frac{8}{L^2} H(0) \in (0, \infty)$. Since $\sigma^2 / \mu = \mu^2 \mathrm{Var}[T]$, the true threshold limit is $0$ rather than $1$.
- **Lean verification**:
  - Counterexamples: `Papers.arxiv_2212_01480.not_tendsto_fanoFactor_at_threshold_of_admissible` (every admissible `LIFNeuron`) and `Papers.arxiv_2212_01480.not_tendsto_fanoFactor_at_threshold` (default parameter witness `paperLIFNeuron`).
  - Adjusted formulation: `Papers.arxiv_2212_01480.tendsto_fanoFactor_weakFluct_at_threshold` ($\lim = 0$ at $\bar{\mu} = V_{\mathrm{th}} L$), paired with `tendsto_fanoFactor_weakFluct_of_lt` ($\lim = 1$ for $\bar{\mu} < V_{\mathrm{th}} L$) and `tendsto_fanoFactor_weakFluct_of_gt` ($\lim = 0$ for $\bar{\mu} > V_{\mathrm{th}} L$). Downstream, `tendsto_firingStd_weakFluct` ($\lim_{\bar{\sigma} \to 0^+} \sigma = 0$) remains valid for all $\bar{\mu} \in \mathbb{R}$.

### 2. Weak-fluctuation limit of $\partial \mu / \partial \bar{\mu}$ at threshold and typo (`algorithms/derivatives.tex:41-47`, Eq. (7))

- **Source statement**: Line 44 states $\lim_{\bar{\sigma} \to 0} \partial \mu / \partial \bar{\mu} = 0$ for $\bar{\mu} \le V_{\mathrm{th}} L$, and line 45 writes $\dfrac{V \mu^2}{\bar{\mu}(\bar{\mu} - V L)}$ for $\bar{\mu} > V_{\mathrm{th}} L$ (assuming $V_{\mathrm{res}} = 0$ and omitting the subscript on $V_{\mathrm{th}}$).
- **Mathematical note**: At $\bar{\mu} = V_{\mathrm{th}} L$, $g(I_{\mathrm{ub}}) - g(I_{\mathrm{lb}}) \to g(0) = \sqrt{\pi}/2 > 0$ while $\mu$ decays only logarithmically ($\mu \gtrsim c\,\bar{\sigma}^{1/4}$, indeed $\mu \sim L / \log(1/\bar{\sigma})$), so $\partial \mu / \partial \bar{\mu} = \frac{2}{L\sqrt{L}} \frac{\mu^2}{\bar{\sigma}} [g(I_{\mathrm{ub}}) - g(I_{\mathrm{lb}})] \to +\infty$ as $\bar{\sigma} \to 0^+$. In addition, line 45 has a minor typographical omission of the subscript `th` on $V_{\mathrm{th}}$ and specializes to $V_{\mathrm{res}} = 0$.
- **Lean verification**:
  - Counterexamples & threshold repair: `Papers.arxiv_2212_01480.not_tendsto_deriv_firingRate_mean_at_threshold_zero_of_admissible`, `Papers.arxiv_2212_01480.not_tendsto_deriv_firingRate_mean_at_threshold_zero`, and `Papers.arxiv_2212_01480.tendsto_deriv_firingRate_mean_at_threshold_atTop`.
  - Away-from-threshold repair ($\bar{\mu} \ne V_{\mathrm{th}} L$, general $V_{\mathrm{res}}$ and $V_{\mathrm{res}} = 0$): `weakFluctDerivFiringRateMeanLimit`, `weakFluctDerivFiringRateMeanLimit_eq_of_vres_zero`, and `tendsto_deriv_firingRate_mean_weakFluct`.

### 3. Domain restriction and threshold divergence of $\partial \sigma / \partial \bar{\sigma}$ (`algorithms/derivatives.tex:56-60`, Eq. (9))

- **Source statement**: Eq. (9) writes
  $$\lim_{\bar{\sigma}\to 0} \frac{\partial \sigma}{\partial \bar{\sigma}} = \frac{1}{\sqrt{2L}} \mu^{3/2} \sqrt{\frac{1}{(V_{\mathrm{th}} L - \bar{\mu})^2} - \frac{1}{\bar{\mu}^2}}$$
  without explicitly specifying $\bar{\mu} > V_{\mathrm{th}} L$ (and specializing to $V_{\mathrm{res}} = 0$).
- **Mathematical note**:
  1. For any nonzero $\bar{\mu} < \frac{1}{2} V_{\mathrm{th}} L$ (with $V_{\mathrm{th}} L > 0$), $(V_{\mathrm{th}} L - \bar{\mu})^2 > \bar{\mu}^2$, so the radicand $(V_{\mathrm{th}} L - \bar{\mu})^{-2} - \bar{\mu}^{-2}$ is strictly negative. The true weak-fluctuation limit throughout the subthreshold region $\bar{\mu} < V_{\mathrm{th}} L$ is $0$.
  2. At the threshold boundary $\bar{\mu} = V_{\mathrm{th}} L$, $\mu \gtrsim C_1^{-1} \bar{\sigma}^{1/4}$ and $\sigma \gtrsim c_{\sigma} \bar{\sigma}^{3/8}$, while $(-I_{\mathrm{lb}}) g(I_{\mathrm{lb}}) \to 1/2$ and $(-I_{\mathrm{lb}})^3 h(I_{\mathrm{lb}}) \to 1/8$, yielding $\partial \sigma / \partial \bar{\sigma} \gtrsim c\,\bar{\sigma}^{-3/8} \to +\infty$ as $\bar{\sigma} \to 0^+$.
- **Lean verification**:
  - Negative-radicand witnesses: `Papers.arxiv_2212_01480.firingStdStdLimit_radicand_neg` and `Papers.arxiv_2212_01480.paperLIFNeuron_firingStdStdLimit_radicand_neg`.
  - Threshold divergence & counterexamples: `Papers.arxiv_2212_01480.tendsto_deriv_firingStd_std_at_threshold_atTop`, `Papers.arxiv_2212_01480.not_tendsto_deriv_firingStd_std_at_threshold_of_admissible`, and `Papers.arxiv_2212_01480.not_tendsto_deriv_firingStd_std_at_threshold`.
  - Away-from-threshold repair ($\bar{\mu} \ne V_{\mathrm{th}} L$, general $V_{\mathrm{res}}$ and $V_{\mathrm{res}} = 0$): `weakFluctDerivFiringStdStdLimit`, `weakFluctDerivFiringStdStdLimit_eq_of_vres_zero`, and `tendsto_deriv_firingStd_std_weakFluct`.

### 4. Weak-fluctuation limit of $\partial \chi / \partial \bar{\mu}$ at threshold (`algorithms/derivatives.tex:63-70`, Eq. (10))

- **Source statement**: Lines 63–70 state Eq. (10) holds `"for \bar{\mu} > V_{\rm th} L and zero otherwise"`.
- **Mathematical note**: At the threshold boundary $\bar{\mu} = V_{\mathrm{th}} L$, factoring $\sqrt{\mu}/\bar{\sigma}$ out of the exact derivative $\partial \chi / \partial \bar{\mu}$ (`derivatives.tex` Eq. (5)) leaves a bounded factor whose limit as $\bar{\sigma} \to 0^+$ is $\frac{\pi \log 2 / 16 - H(0)}{\sqrt{2} L H(0)^{3/2}}$. Using the rigorous inequality $H(0) > \frac{\pi \log 2}{16}$, this coefficient is strictly negative, so $\partial \chi / \partial \bar{\mu} \to -\infty$ as $\bar{\sigma} \to 0^+$.
- **Lean verification**:
  - Analytic lower bound: `Papers.arxiv_2212_01480.dawsonIntH_zero_gt_pi_mul_log_two_div_sixteen` ($H(0) > \frac{\pi \log 2}{16}$, proved via Tonelli's theorem on $[0, 6]^2$, Taylor polynomial bounds on $[0, 4/3]$, and Komatsu's lower bound on $[4/3, 6]$).
  - Divergence & counterexamples: `Papers.arxiv_2212_01480.tendsto_deriv_linearResponse_mean_at_threshold_atBot`, `Papers.arxiv_2212_01480.not_tendsto_deriv_linearResponse_mean_at_threshold_zero_of_admissible`, and `Papers.arxiv_2212_01480.not_tendsto_deriv_linearResponse_mean_at_threshold_zero`.
  - Away-from-threshold repair ($\bar{\mu} \ne V_{\mathrm{th}} L$, general $V_{\mathrm{res}}$ and $V_{\mathrm{res}} = 0$): `weakFluctDerivLinearResponseMeanLimit`, `weakFluctDerivLinearResponseMeanLimit_eq_of_vres_zero`, and `tendsto_deriv_linearResponse_mean_weakFluct`.

### 5. Weak-fluctuation limit of $\partial \chi / \partial \bar{\sigma}$ at threshold (`algorithms/derivatives.tex:71-74`, Eq. (11))

- **Source statement**: Lines 71–74 state $\lim_{\bar{\sigma} \to 0} \partial \chi / \partial \bar{\sigma} = 0$ without excluding $\bar{\mu} = V_{\mathrm{th}} L$.
- **Mathematical note**: At $\bar{\mu} = V_{\mathrm{th}} L$, $\chi / \bar{\sigma} \gtrsim c_{\chi}\,\bar{\sigma}^{-7/8}$ while the dominant contribution inside the bracket of `derivatives.tex` Eq. (6) is $\frac{1}{L}\mu (-I_{\mathrm{lb}}) g(I_{\mathrm{lb}}) \gtrsim c\,\bar{\sigma}^{1/4}$ (since $(-I_{\mathrm{lb}}) g(I_{\mathrm{lb}}) \to 1/2$ and the second bracket term is $\mathcal{O}(\bar{\sigma})$), giving $\partial \chi / \partial \bar{\sigma} \gtrsim c'\,\bar{\sigma}^{-5/8} \to +\infty$ as $\bar{\sigma} \to 0^+$.
- **Lean verification**:
  - Divergence & counterexamples: `Papers.arxiv_2212_01480.tendsto_deriv_linearResponse_std_at_threshold_atTop`, `Papers.arxiv_2212_01480.not_tendsto_deriv_linearResponse_std_at_threshold_zero_of_admissible`, and `Papers.arxiv_2212_01480.not_tendsto_deriv_linearResponse_std_at_threshold_zero`.
  - Away-from-threshold repair ($\bar{\mu} \ne V_{\mathrm{th}} L$): `Papers.arxiv_2212_01480.tendsto_deriv_linearResponse_std_weakFluct`.

### 6. Minor prose typo (`algorithms/derivatives.tex:76`)

- **Source statement**: `"Note that in call cases, the derivatives vanish to zero for sufficiently large I_{\rm ub}."`
- **Mathematical note**: Typographical `"call"` for `"all"`. All six partial derivatives vanish in the subthreshold limit $\bar{\mu} \to -\infty$ (`I_{\mathrm{ub}} \to +\infty$) for any fixed $\bar{\sigma} > 0$, proved in `SubthresholdAndIntermediate.lean`.

## Source & Attribution

- **Title**: *An efficient numerical algorithm for the moment neural activation*
- **Author(s)**: Yang Qi
- **Copyright**: Copyright © 2022 Yang Qi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.01480 (`arXiv:2212.01480v1`); arXiv physics.bio-ph (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, special-function identities, asymptotic expansions, partial derivative formulas, weak-fluctuation limits, subthreshold estimates, intermediate-regime domain transformations, threshold counterexamples, and adjusted formulations are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero external megatheorems.

- **Formalized mathematical content**: Every compiled analytical formula and limit claim across `algorithms/moment_activation.tex`, `algorithms/fast_dawson.tex`, `algorithms/fast_maf.tex`, and `algorithms/derivatives.tex` is formalized in `namespace Papers.arxiv_2212_01480`, generalizing to arbitrary admissible `LIFNeuron` parameters (`0 < L`, `Vres < Vth`, `0 ≤ Tref`) alongside `Vres = 0` and default parameter (`paperLIFNeuron`) specializations.
- **Boundary and domain repairs (`## Formalization Notes`)**: Five compiled boundary/domain overclaims in the preprint—the weak-fluctuation Fano factor threshold value in `fast_maf.tex` Eq. `eq:heaviside`, and the threshold-boundary (`m = Vth * L`) and Eq. (9) radicand-domain claims in `derivatives.tex` Eqs. (7), (9), (10), and (11)—are accompanied by explicit standard-Lean-axioms counterexamples and adjusted formulations; see [Formalization Notes](#formalization-notes).
- **Non-deductive numerical sections**: Numerical spiking-neuron / network simulation experiments and figures (`algorithms/intnfire.tex`, Figs. 1–2) and least-squares Chebyshev lookup-table coefficient fitting (`algorithms/fast_maf.tex` Section 3.4) are computational validation/implementation rather than mathematical theorems; the analytical rational domain transform (`rationalTransform`) and exponential scaling (`scaledDawsonIntH`) underlying Section 3.4 are formalized.

## Canonical Upstream Carriers

- `TauCeti.Analysis.SpecialFunctions.Erf` (`TauCeti.Real.erfc`, `erfc_zero`, `integral_Ioi_exp_neg_sq`)
- `PaperLib.Analysis.SpecialFunctions.ComplexErfi` (`Real.erfi`)
- `PaperLib.Analysis.SpecialFunctions.ErfcAsymptotics` (`TauCeti.Real.erfcAsympCoeff`)
- `PaperLib.Analysis.SpecialFunctions.ScaledErfc` (`Real.erfcx`, `Real.two_mul_div_two_mul_sq_add_one_lt_erfcx`)
- `Mathlib.NumberTheory.Harmonic.EulerMascheroni`, `Mathlib.Analysis.Real.Pi.Bounds`, `Mathlib.Analysis.Complex.ExponentialBounds`, `Mathlib.MeasureTheory.Integral.Prod`

## Module Map

Root umbrella: [`Papers/arxiv-2212.01480.lean`](Papers/arxiv_2212_01480/)

1. **`DawsonFunctions.lean`** (`algorithms/moment_activation.tex` `eq:g`–`eq:H`, `algorithms/fast_dawson.tex` `eq:g_pos`, `eq:G_pos`, `eq:h_pos`)
   - Defines `dawsonG`, `dawsonH`, `dawsonIntG`, and `dawsonIntH`; proves regularity, positivity, strict monotonicity, exact derivatives (`hasDerivAt_dawson*`), bridges to `erfc`/`erfcx`/`erfi`, and reflection identities (`dawsonG_pos_eq`, `dawsonIntG_pos_eq`, `dawsonH_zero`, `dawsonH_pos_eq`).
2. **`DawsonIntegralBounds.lean`** (supports `algorithms/derivatives.tex` Eq. (10))
   - Proves `dawsonIntH_zero_gt_pi_mul_log_two_div_sixteen` ($H(0) > \frac{\pi \log 2}{16}$) via Tonelli's theorem on $[0, 6]^2$, exact rational polynomial Taylor estimates on $[0, 4/3]$, and Komatsu's lower bound on $[4/3, 6]$.
3. **`Asymptotics.lean`** (`algorithms/fast_dawson.tex` Section 3.1)
   - Proves arbitrary-order big-`O` asymptotic expansions as $x \to -\infty$ (`isBigO_dawsonG_sub_asymp`, `isBigO_dawsonIntG_sub_asymp`, `isBigO_dawsonH_sub_asymp`, `isBigO_dawsonIntH_sub_asymp`), explicit recursive coefficients (`dawsonHCoeff_zero`..`dawsonHCoeff_six`), four-/seven-term specializations, and leading $x \to +\infty$ asymptotics (`tendsto_dawsonIntG_neg_div_erfi_atTop`, `tendsto_dawsonIntH_div_sq_erfi_atTop`, `tendsto_dawsonIntH_div_asymp_atTop`).
4. **`MomentActivation.lean`** (`algorithms/moment_activation.tex` `eq:LIF`–`eq:linear_res`, `algorithms/derivatives.tex` Eqs. (1)–(6))
   - Defines `LIFNeuron`, `LIFNeuron.Admissible`, `paperLIFNeuron`, `upperBound`, `lowerBound`, `meanISI`, `varISI`, `firingRate`, `firingVar`, `firingStd`, `momentActivation`, `linearResponse`, `outputCorrelation`, and `outputCovariance`; proves positivity, integral identities, closed-form linear response, and exact partial derivatives (`hasDerivAt_*`, `deriv_*`).
5. **`SubthresholdAndIntermediate.lean`** (`algorithms/fast_maf.tex` Sections 3.3–3.4, `algorithms/derivatives.tex` line 76)
   - Formalizes `rationalTransform` (`bijOn_rationalTransform`) and `scaledDawsonIntH` (`tendsto_scaledDawsonIntH_atTop`), and proves subthreshold super-exponential divergence of ISIs and vanishing of $\mu, \sigma, \chi$ and all six partial derivatives as $\bar{\mu} \to -\infty$.
6. **`WeakFluctuation.lean`** (`algorithms/fast_maf.tex` Section 3.2)
   - Proves weak-fluctuation limits ($\bar{\sigma} \to 0^+$) for $\mu$ (`tendsto_firingRate_weakFluct`), the Fano factor $\sigma^2/\mu$ (`tendsto_fanoFactor_weakFluct_of_lt`, `tendsto_fanoFactor_weakFluct_of_gt`, `tendsto_fanoFactor_weakFluct_at_threshold`, and threshold counterexamples `not_tendsto_fanoFactor_at_threshold*` for `eq:heaviside`), $\sigma$ (`tendsto_firingStd_weakFluct`), and $\chi$ (`tendsto_linearResponse_weakFluct`).
7. **`WeakFluctuationDerivSubthreshold.lean`** (`algorithms/derivatives.tex` Eqs. (7)–(11) for $\bar{\mu} < V_{\mathrm{th}} L$)
   - Proves $\lim_{\bar{\sigma} \to 0^+} = 0$ for all six partial derivatives in the subthreshold regime $\bar{\mu} < V_{\mathrm{th}} L$.
8. **`WeakFluctuationDerivatives.lean`** (`algorithms/derivatives.tex` Eqs. (7)–(11) away from threshold)
   - Defines `weakFluctDerivFiringRateMeanLimit`, `weakFluctDerivFiringStdStdLimit`, and `weakFluctDerivLinearResponseMeanLimit` (with `_eq_of_vres_zero` specializations) and proves weak-fluctuation convergence for all six partial derivatives whenever $\bar{\mu} \ne V_{\mathrm{th}} L$.
9. **`WeakFluctuationDerivThreshold.lean`** (`algorithms/derivatives.tex` Eqs. (7), (9), (10), (11) formalization notes)
   - Proves negative-radicand witnesses (`firingStdStdLimit_radicand_neg`, `paperLIFNeuron_firingStdStdLimit_radicand_neg`), threshold blow-ups (`tendsto_deriv_firingRate_mean_at_threshold_atTop`, `tendsto_deriv_firingStd_std_at_threshold_atTop`, `tendsto_deriv_linearResponse_mean_at_threshold_atBot`, `tendsto_deriv_linearResponse_std_at_threshold_atTop`), and explicit counterexamples (`not_tendsto_deriv_*_at_threshold*`).
