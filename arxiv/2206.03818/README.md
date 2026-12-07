# Fractional Brownian Motion with Random Hurst Exponent (`arXiv:2206.03818v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Michał Balcerek, Krzysztof Burnecki, Samudrajit Thapa, Agnieszka Wyłomańska, and Aleksei Chechkin, *"Fractional Brownian motion with random Hurst exponent: accelerating diffusion and persistence transitions"* (`arXiv:2206.03818v2`, *Chaos* 32, 093114 (2022), DOI `10.1063/5.0101913`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Fractional Brownian motion with random Hurst exponent: accelerating diffusion and persistence transitions*
- **Author(s)**: Michał Balcerek, Krzysztof Burnecki, Samudrajit Thapa, Agnieszka Wyłomańska, Aleksei Chechkin
- **Copyright**: Copyright © 2022 Michał Balcerek, Krzysztof Burnecki, Samudrajit Thapa, Agnieszka Wyłomańska, Aleksei Chechkin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.03818 (`arXiv:2206.03818v2`); DOI: https://doi.org/10.1063/5.0101913; *Chaos* 32, 093114 (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

- **Formalized mathematical content**: Every definition, identity, asymptotic regime, and qualitative transition in Sections 2 and 3, the log-log linearity vs. strict convexity of the mean squared displacement noted in Section 5.2, the analytical parameter benchmarks of Section 4, and the derivations and asymptotics in Appendices A–D are formalized in Lean 4 on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.
- **Numerical and empirical figures**: Monte Carlo trajectory simulations (Section 4, Figs. 1 and 3–8) and empirical single-particle-tracking histogram fits (Section 5.1, Figs. 9–10) are numerical and experimental illustrations rather than mathematical theorems; the exact analytical formulas and parameter regimes underlying Section 4 are formalized in `NumericalBenchmarksAndErrata.lean`.
- **Statement discrepancies**: Six algebraic/prefactor discrepancies in `Chaos_text.tex` (`arXiv:2206.03818v2`) are documented below under `## Formalization Notes`, accompanied by Lean counterexamples and repaired statements.

## Module Map

- [`Papers/arxiv_2206_03818.lean`](Papers/arxiv_2206_03818/): Top-level module importing all nine sub-modules.
- [`Papers/arxiv_2206_03818/Defs.lean`](Papers/arxiv_2206_03818/Defs.lean): Definitions and `@[simp]` API for `fbmPrefactor`, `mandelbrotVanNessKernel`, `incompleteBetaTailIntegral`, `twoSidedBrownianExt`, `fgnIncrement`, `fgnACVF`, `gaussianAbsMomentConst`, `stdNormalCDF`, `fbmrePDF`, `fbmreMoment`, `fbmreMSD`, `fbmreACVF`, the two-point, uniform, and Beta Hurst exponent measures, and the conditional-law predicate `IsFBMRE`.
- [`Papers/arxiv_2206_03818/PrefactorAndFGN.lean`](Papers/arxiv_2206_03818/PrefactorAndFGN.lean): Two-sided Brownian extension covariance, Appendix A integration-by-parts and Beta/Gamma/Euler-reflection derivation of `A_H`, isonormal white-noise representation of fractional Brownian motion (`mandelbrotVanNessIntegral`), self-similarity, and the `H = 1 / 2` Brownian equivalence (Section 2 and Appendix A).
- [`Papers/arxiv_2206_03818/FractionalGaussianNoise.lean`](Papers/arxiv_2206_03818/FractionalGaussianNoise.lean): Stationarity, increment autocovariance, short-lag (`τ → 0⁺`) and long-lag (`τ → ∞`) asymptotics, and persistence (`1 / 2 < H < 1`) versus anti-persistence (`0 < H < 1 / 2`) of fractional Gaussian noise (Section 2).
- [`Papers/arxiv_2206_03818/GeneralFbmre.lean`](Papers/arxiv_2206_03818/GeneralFbmre.lean): Measurable Markov kernel `fbmPathKernel` on continuous path space `C(ℝ≥0, ℝ)` witnessing `IsFBMRE` for any probability law supported on `(0, 1)` (plus concrete non-vacuity `nonvacuity_isFBMRE_twoPoint`), stationary zero-mean increments, Gaussian scale-mixture marginal PDF and spatial symmetry, conditional expectation and MGF formulas for `q`-th absolute moments, MSD and its log-log linearity vs. strict convexity, and increment ACVF (Section 2 and Section 5.2).
- [`Papers/arxiv_2206_03818/TwoPointAndUniform.lean`](Papers/arxiv_2206_03818/TwoPointAndUniform.lean): Exact MGF, marginal PDF (including the standard normal CDF form and two-sided large-`|x|` tail asymptotics for the uniform law), MSD, and increment ACVF, short-time and long-time accelerating diffusion asymptotics, short-lag and long-lag ACVF asymptotics, and the antipersistent-to-persistent sign transition for two-point and uniform Hurst exponent distributions (Sections 3.1–3.2 and Appendix B).
- [`Papers/arxiv_2206_03818/BetaDistribution.lean`](Papers/arxiv_2206_03818/BetaDistribution.lean): Kummer confluent hypergeometric series, transformation, and large-argument asymptotics, exact MGF, Lebesgue density, marginal PDF, MSD, short-time and long-time accelerating diffusion asymptotics, and increment ACVF for Beta Hurst exponent distributions on `(0, 1)` and `[H₁, H₂]` (Section 3.3 and Appendix C).
- [`Papers/arxiv_2206_03818/BetaACVFAsymptotics.lean`](Papers/arxiv_2206_03818/BetaACVFAsymptotics.lean): Short-lag (`τ → 0⁺`), large-step (`Δ ≫ τ ≫ 1`), and three-term long-lag (`τ / Δ ≫ 1`) ACVF asymptotics for scaled Beta Hurst exponent distributions on `[H₁, H₂]` (Appendix D).
- [`Papers/arxiv_2206_03818/SourceDiscrepancies.lean`](Papers/arxiv_2206_03818/SourceDiscrepancies.lean): Explicit counterexample witnesses for the compiled source discrepancies documented under `## Formalization Notes` (Notes 2–6; Note 1 is in `PrefactorAndFGN.lean`).
- [`Papers/arxiv_2206_03818/NumericalBenchmarksAndErrata.lean`](Papers/arxiv_2206_03818/NumericalBenchmarksAndErrata.lean): Analytical specializations for the Section 4 parameter regimes and the Appendix B `Δ ≪ τ ≪ 1` uniform ACVF bound (re-exporting `SourceDiscrepancies.lean`).

## Formalization Notes

All line and label references below refer to the compiled LaTeX source `Chaos_text.tex` (`arXiv:2206.03818v2`, *Chaos* 32, 093114 (2022)).

### 1. Finite-`a` integration-by-parts boundary terms in Appendix A (`\label{eq-dera3}`, `Chaos_text.tex:884-886`)

- **Compiled statement**: For the incomplete-beta auxiliary integral $I(a, H) = \int_0^a u^{2H - 1} (1 + 1/u)^{H - 1/2}\,du$, `\label{eq-dera3}` writes an exact equality
  $$I(a, H) = \frac{a^{2H}}{2H} + \frac{a^{2H-1}}{2} + \frac{H - 3/2}{4H} \int_0^a u^{2H - 3}\left(1 + \frac{1}{u}\right)^{H - 5/2}\,du,$$
  omitting the non-divergent boundary terms of order $O(a^{2H - 2})$ generated by the two integrations by parts.
- **Counterexample witness**: At $H = 1/2$ and $a = 1$, $I(1, 1/2) = \int_0^1 1\,du = 1$, whereas the right-hand side of `\label{eq-dera3}` evaluates to $1 + \frac{1}{2} - \frac{1}{2} \int_0^1 (u + 1)^{-2}\,du = \frac{5}{4}$ (`Papers.arxiv_2206_03818.incompleteBetaTailIntegral_eq_dera3_counterexample` in `PrefactorAndFGN.lean`).
- **Repaired formalization**: `Papers.arxiv_2206_03818.incompleteBetaTailIntegral_eq_exact_ibp` proves the exact finite-$a$ identity including the boundary terms, and `Papers.arxiv_2206_03818.tendsto_incompleteBetaTailIntegral_sub_asymptotic` proves that the difference vanishes as $a \to \infty$, preserving `\label{eq-dera4}` and the derivation of $A_H$.

### 2. Factor of `1 / 2` in the uniform-distribution increment ACVF (`\label{acvf_unif}`, `Chaos_text.tex:364-366`)

- **Compiled statement**: Substituting the uniform MGF $M_{\mathcal{H}}(s) = \frac{e^{H_2 s} - e^{H_1 s}}{s(H_2 - H_1)}$ into $C_{\mathcal{H}}(\tau, \Delta) = \frac{1}{2}[M_{\mathcal{H}}(2\log(\tau+\Delta)) + M_{\mathcal{H}}(2\log|\tau-\Delta|)] - M_{\mathcal{H}}(2\log\tau)$ yields prefactors $\frac{1}{4(H_2 - H_1)}$ on the $(\tau \pm \Delta)$ terms and $\frac{1}{2(H_2 - H_1)}$ on the $\tau$ term, because evaluating $M_{\mathcal{H}}(2\log(\cdot))$ introduces an additional denominator factor of $2$. In `\label{acvf_unif}`, the prefactors are written as $\frac{1}{2(H_2 - H_1)}$ and $\frac{1}{H_2 - H_1}$ (twice the true ACVF).
- **Counterexample witness**: For $H_1 = 1/4$, $H_2 = 3/4$, $\tau = 3$, and $\Delta = 1$, `Papers.arxiv_2206_03818.paperUniformACVF_eq_two_mul_fbmreACVF` and `Papers.arxiv_2206_03818.erratum_acvf_unif_counterexample` (in `SourceDiscrepancies.lean`) show that the printed expression equals twice `fbmreACVF (uniformHurstMeasure (1 / 4) (3 / 4)) 3 1` and differs from it.
- **Repaired formalization**: `Papers.arxiv_2206_03818.uniformHurstMeasure_fbmreACVF` (in `TwoPointAndUniform.lean`) proves the exact formula with prefactors $\frac{1}{4(H_2 - H_1)}$ and $\frac{1}{2(H_2 - H_1)}$.

### 3. Uniform-distribution ACVF asymptotics in Appendix B (`\label{app_unif}`, `Chaos_text.tex:907-912`)

- **Compiled statement**:
  1. Both the small-lag ($\tau/\Delta \ll 1$, ll. 907–908) and large-lag ($\tau/\Delta \gg 1$, ll. 911–912) formulas carry over the missing factor of $1/2$ from `\label{acvf_unif}`, writing $\frac{1}{H_2 - H_1}$ instead of $\frac{1}{2(H_2 - H_1)}$.
  2. In the small-lag formula (ll. 907–908),
     $$\frac{1}{(H_2 - H_1)\log(\Delta)}\left[\Delta^{2H_2}\left(1 - \left(\frac{\tau}{\Delta}\right)^{2H_2}\right) - \Delta^{2H_1}\left(1 - \left(\frac{\tau}{\Delta}\right)^{2H_1}\right)\right],$$
     the $\tau$-dependent difference $C_{\mathcal{H}}(0, \Delta) - C_{\mathcal{H}}(\tau, \Delta)$ is replaced by the full expression with $\log(\Delta)$ in place of $\log(1/\tau)$ in the denominator of $\tau^{2H_1}$. For fixed $\Delta > 0$ ($\Delta \neq 1$), as $\tau \to 0^+$, the true difference $C_{\mathcal{H}}(0, \Delta) - C_{\mathcal{H}}(\tau, \Delta)$ decays as $\frac{\tau^{2H_1}}{2(H_2 - H_1)\log(1/\tau)} \to 0$, whereas the printed expression approaches the nonzero value $2 C_{\mathcal{H}}(0, \Delta) = \frac{\Delta^{2H_2} - \Delta^{2H_1}}{(H_2 - H_1)\log\Delta}$.
- **Counterexample witnesses**: `Papers.arxiv_2206_03818.erratum_appB_shortLag_counterexample` and `Papers.arxiv_2206_03818.erratum_appB_longLag_counterexample` (in `SourceDiscrepancies.lean`).
- **Repaired formalization**: `Papers.arxiv_2206_03818.uniformHurstMeasure_fbmreACVF_tendsto_nhdsGT_zero`, `Papers.arxiv_2206_03818.uniformHurstMeasure_fbmreACVF_twoTerm_bound`, `Papers.arxiv_2206_03818.uniformHurstMeasure_fbmreACVF_tendsto_atTop` (in `TwoPointAndUniform.lean`), and `Papers.arxiv_2206_03818.uniformHurstMeasure_fbmreACVF_smallTau_twoTerm_bound` / `Papers.arxiv_2206_03818.uniformHurstMeasure_fbmreACVF_smallTau_tendsto` (in `NumericalBenchmarksAndErrata.lean`).

### 4. Gamma prefactor in short-time MSD asymptotic on `[H₁, H₂]` (`\label{beta_small}`, `Chaos_text.tex:417`)

- **Compiled statement**: For the scaled Beta distribution on $[H_1, H_2]$ with shape parameters $\alpha, \beta > 0$, `\label{beta_small}` states that as $t \to 0^+$,
  $$\mathbb{E}\left(B_{\mathcal{H}}^2(t)\right) \sim \frac{\Gamma(\alpha+\beta)\,t^{2H_1}}{\Gamma(\alpha)\,(2(H_2-H_1)\log(1/t))^{\alpha}}.$$
  Applying Kummer's transformation ${}_1F_1(\alpha, \alpha+\beta, z) = e^z {}_1F_1(\beta, \alpha+\beta, -z)$ with $z = 2(H_2 - H_1)\log t \to -\infty$ replaces the first parameter $\alpha$ by $\beta$, so the denominator contains $\Gamma(\beta)$ rather than $\Gamma(\alpha)$ (as written consistently in the $(0, 1)$ specialization `\label{beta_small_1}` at `Chaos_text.tex:945`).
- **Counterexample witness**: For $H_1 = 1/4$, $H_2 = 3/4$, $\alpha = 1$, and $\beta = 3$, the true asymptotic ratio tends to $1$ whereas the ratio against the printed prefactor tends to $\Gamma(1)/\Gamma(3) = 1/2 \neq 1$ (`Papers.arxiv_2206_03818.erratum_beta_small_msd_counterexample` in `SourceDiscrepancies.lean`).
- **Repaired formalization**: `Papers.arxiv_2206_03818.betaIntervalHurstMeasure_fbmreMSD_tendsto_nhdsGT_zero` (in `BetaDistribution.lean`).

### 5. Gamma prefactor in large-step ACVF asymptotic in Appendix D (`Chaos_text.tex:976`)

- **Compiled statement**: In case (b) $\Delta \gg \tau \gg 1$ of Appendix D (`Chaos_text.tex:975-978`), the leading prefactor is written as $\frac{\Gamma(\alpha+\beta)}{\Gamma(\beta)[2(H_2-H_1)]^\beta}\frac{\Delta^{2H_2}}{\log^\beta(\Delta)}$. Because $2(H_2 - H_1)\log\Delta \to +\infty$, `\label{sim1}` gives ${}_1F_1(\alpha, \alpha+\beta, z) \sim \frac{\Gamma(\alpha+\beta)}{\Gamma(\alpha)} e^z z^{-\beta}$, so the denominator contains $\Gamma(\alpha)$ rather than $\Gamma(\beta)$.
- **Counterexample witness**: For $H_1 = 1/4$, $H_2 = 3/4$, $\alpha = 1$, and $\beta = 3$, the ratio of $C_{\mathcal{H}}(2, \Delta)$ to the printed leading asymptotic tends to $\Gamma(3)/\Gamma(1) = 2 \neq 1$ as $\Delta \to \infty$ (`Papers.arxiv_2206_03818.erratum_beta_largeStep_acvf_counterexample` in `SourceDiscrepancies.lean`).
- **Repaired formalization**: `Papers.arxiv_2206_03818.betaIntervalHurstMeasure_fbmreACVF_largeDelta_tendsto`, `Papers.arxiv_2206_03818.betaIntervalHurstMeasure_fbmreACVF_largeDelta_tendsto_of_pos`, and `Papers.arxiv_2206_03818.betaIntervalHurstMeasure_fbmreACVF_largeDelta_twoFactor_tendsto` (in `BetaACVFAsymptotics.lean`).

### 6. Missing factors of `2` in the three-term long-lag Beta ACVF expansion (`\label{beta_app3}`, `Chaos_text.tex:983-984`)

- **Compiled statement**: Expanding $h(2h - 1)$ for $h = H_1 + (H_2 - H_1)u$ gives
  $$h(2h - 1) = H_1(2H_1 - 1) + (H_2 - H_1)(4H_1 - 1)\,u + 2(H_2 - H_1)^2\,u^2.$$
  Integrating against the $\mathrm{Beta}(\alpha, \beta)$ density on $(0, 1)$ yields coefficients $(4H_1 - 1)$ and $2(H_2 - H_1)^2$ on the ${}_1F_1(\alpha+1, \alpha+\beta+1, \cdot)$ and ${}_1F_1(\alpha+2, \alpha+\beta+2, \cdot)$ terms, whereas `\label{beta_app3}` writes $(2H_1 - 1)$ and $(H_2 - H_1)^2$ (omitting a factor of $2$ in each).
- **Counterexample witness**: `Papers.arxiv_2206_03818.erratum_beta_app3_poly_identity`, `Papers.arxiv_2206_03818.erratum_beta_app3_counterexample`, and `Papers.arxiv_2206_03818.erratum_beta_app3_asymp_counterexample` (in `SourceDiscrepancies.lean`) show that at $H_1 = 1/4$, $H_2 = 3/4$, $\alpha = 1$, and $\beta = 1$, the printed formula is strictly smaller than the true expansion for all $\tau, \Delta > 0$, and as $\tau \to \infty$ the ratio $C_{\mathcal{H}}(\tau, \Delta) / \text{RHS}_{\text{true}} \to 1$ while $C_{\mathcal{H}}(\tau, \Delta) / \text{RHS}_{\text{paper}} \to -3 \neq 1$ (wrong sign and wrong magnitude).
- **Repaired formalization**: `Papers.arxiv_2206_03818.betaIntervalHurstMeasure_fbmreACVF_longLag_threeTerm_bound` (in `BetaACVFAsymptotics.lean`).
