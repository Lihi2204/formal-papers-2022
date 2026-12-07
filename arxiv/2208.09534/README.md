# Richter's Local Limit Theorem, Its Refinement, and Related Results (`arXiv:2208.09534v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Sergey Bobkov, Gennadiy Chistyakov, and
Friedrich Götze, *Richter's local limit theorem, its refinement, and related results*
(`arXiv:2208.09534v2`), verified completely under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms. All paper-specific
declarations reside inside `namespace Papers.arxiv_2208_09534` and are exported through the root
module [`Papers.arxiv_2208_09534`](Papers/arxiv_2208_09534/).

## Formalization Notes

The notes below record minor statement and intermediate-display discrepancies encountered while
formalizing Sergey Bobkov, Gennadiy Chistyakov, and Friedrich Götze, *Richter's local limit
theorem, its refinement, and related results* (`arXiv:2208.09534` / `arXiv:2208.09534v2`,
`main.tex`) in Lean 4 under standard Lean axioms. None of these points affects the main theorems
(Theorems 1.1, 1.2, and 1.4, or Corollary 1.3).

### 1. Remark 2.3, Attainment Remark After Equation (2.7) (`main.tex`, lines 526–530)

- **Compiled statement**: Equation (2.7) states $M(\xi) \ge \frac{1}{12\,\sigma}$ for a random
  variable $\xi$ with density $q$ and standard deviation $\sigma > 0$, followed on lines 529–530 by
  the remark that equality is attained for the uniform distribution on bounded intervals $(a, b)$.
- **Formalization note**: Equation (2.7) itself holds
  (`Papers.arxiv_2208_09534.one_div_twelve_sqrt_variance_le_of_pdf_ae_le` in
  `StatuljavicusDecay.lean`), and the calculation on lines 538–542 establishes the sharper bound
  $\sigma^2 \ge \frac{1}{12}$ under $M(\xi) = 1$, i.e., $M(\xi) \ge \frac{1}{2\sqrt{3}\,\sigma}$
  (`Papers.arxiv_2208_09534.one_div_two_sqrt_three_sqrt_variance_le_of_pdf_ae_le`). For any
  uniform distribution on $(a, b)$ with $a < b$, the essential supremum of the density is
  $(b - a)^{-1} = \frac{1}{2\sqrt{3}\,\sigma}$, which attains the sharp bound
  (`Papers.arxiv_2208_09534.eLpNormEssSup_pdf_id_uniformMeasure_eq_sharp` and
  `Papers.arxiv_2208_09534.stdUniformLaw_sharp_uncertainty_eq`) rather than $\frac{1}{12\,\sigma}$
  (`Papers.arxiv_2208_09534.uniformMeasure_inv_sub_ne_one_div_twelve_sqrt_variance` and
  `Papers.arxiv_2208_09534.stdUniformLaw_ne_one_div_twelve_sqrt_variance`).

### 2. Section 4, Intermediate Displays in Characteristic-Function Analyticity and Lemma 4.2 (`main.tex`, lines 712 and 787)

- **Compiled statement**: In the opening of Section 4 (line 712), the analyticity strip for
  $f(z) = \mathbb{E}\,e^{izX}$ with $z = t + iy$ ($t, y \in \mathbb{R}$) is written as
  $|y| = |\operatorname{Re}(z)| < b$. In the proof of Lemma 4.2 (line 787), Cauchy's integral
  formula for $K^{(k)}(z)$ around $z$ is displayed as
  $K^{(k)}(z) = \frac{k!}{2\pi i}\int_{|w - z| = r} \frac{K(w)}{w^{k+1}}\,dw$.
- **Formalization note**: Both are minor typographical slips in intermediate displays whose
  intended forms are used in the surrounding proofs and in `AnalyticCharFun.lean`: the analyticity
  strip for $z = t + iy$ is $|y| = |\operatorname{Im}(z)| < b$, and the integrand in Cauchy's
  formula around $z$ has denominator $(w - z)^{k+1}$ rather than $w^{k+1}$. Using the corrected
  displays yields Lemma 4.1 and Equation (4.3) of Lemma 4.2 as stated
  (`Papers.arxiv_2208_09534.norm_deriv_complexCharFun_le`,
  `Papers.arxiv_2208_09534.norm_iteratedDeriv_complexCGF_le`).

### 3. Proposition 5.2, Uniqueness Radius and Modulus in Equation (5.3) (`main.tex`, lines 1019–1025)

- **Compiled statement**: For complex $|\tau| \le \frac{\alpha^3}{32}$, Proposition 5.2 states that
  $K'(z) = \tau$ has a unique solution $z_0 = z_0(\tau)$ without specifying the target disc in $z$,
  and Equation (5.3) writes $|z_0(\tau)| \le 2\tau \le \frac{\alpha^3}{16}$.
- **Formalization note**:
  1. In Equation (5.3), modulus bars around $\tau$ are omitted in the middle term $2\tau$: for real
     $\tau \in [-\alpha^3 / 32, 0)$, $2\tau < 0 \le |z_0(\tau)|$
     (`Papers.arxiv_2208_09534.not_norm_saddlePoint_le_two_mul_of_neg` in `SaddlePoint.lean`).
     With modulus bars restored, $|z_0(\tau)| \le 2|\tau| \le \frac{\alpha^3}{16}$ holds throughout
     $|\tau| \le \frac{\alpha^3}{32}$
     (`Papers.arxiv_2208_09534.norm_saddlePoint_le_two_mul_norm` in
     `CumulantAndSaddlePoint.lean`).
  2. Uniqueness of the solution to $K'(z) = \tau$ holds inside the closed disc
     $|z| \le \frac{\alpha^3}{16}$ established in the proof
     (`Papers.arxiv_2208_09534.existsUnique_saddlePoint_closedBall`), whereas a bounded-density
     law satisfying all standing normalization and exponential-moment assumptions can admit a
     second root inside the larger analyticity disc $|z| \le \frac{\alpha}{2}$
     (`Papers.arxiv_2208_09534.exists_bounded_pdf_two_saddlePoints_closedBall_half` in
     `SaddlePoint.lean`).

### 4. Section 6, Intermediate Condition (6.6) and Remainder Displays (6.7)–(6.9) (`main.tex`, lines 1452–1495)

- **Compiled statement**: Under $|\tau| \le \frac{\varepsilon}{80\,M^2 n_0}$ and
  $0 \le \varepsilon \le \frac{\alpha^3}{80}$ in Equation (6.6), Equation (6.7) divides the
  representation of $p_n(x)$ by $\varphi(x) = \frac{1}{\sqrt{2\pi}} e^{-x^2/2}$ and writes the
  remainder as $\theta R_n e^{x^2 / 2}$, and lines 1476–1495 state that $R_n e^{x^2 / 2}$ (with
  $R_n = 5 M \exp(-\frac{\varepsilon^2 n}{5200 M^2 n_0})$ and $x = \tau\sqrt{n}$) is bounded by
  $5 M \exp(-\frac{c \varepsilon^2 n}{M^2 n_0})$ for an absolute constant $c > 0$.
- **Formalization note**:
  1. In Equation (6.7), dividing $\theta R_n$ by $\varphi(x) = \frac{1}{\sqrt{2\pi}} e^{-x^2/2}$
     introduces a factor of $\sqrt{2\pi}$, giving $\theta \sqrt{2\pi}\, R_n e^{x^2/2}$ rather than
     $\theta R_n e^{x^2/2}$. The formalization in `LocalLimitContour.lean`
     (`Papers.arxiv_2208_09534.normalizedSumDensity_div_gaussianPDFReal_sub_saddleQuadratic_le`)
     retains this $\sqrt{2\pi}$ factor, which is absorbed into the absolute constant $C$ in
     Theorem 1.4.
  2. Because $\tau^2$ scales with $(M^2 n_0)^{-2}$ while the decay exponent in $R_n$ scales with
     $(M^2 n_0)^{-1}$, on the centered unit-variance uniform distribution
     $\mathrm{Unif}(-\sqrt{3}, \sqrt{3})$ (`stdUniformLaw`, where $n_0 = 1$ and
     $M = (2\sqrt{3})^{-1}$) evaluating at the boundary $\tau = \frac{\varepsilon}{80 M^2 n_0}$
     gives $-\frac{\varepsilon^2 n}{5200 M^2 n_0} + \frac{\tau^2 n}{2} =
     \frac{93}{10400}\,\varepsilon^2 n > 0$, which diverges to $+\infty$ as $n \to \infty$
     (`Papers.arxiv_2208_09534.tendsto_atTop_stdUniformLaw_remainder` and
     `Papers.arxiv_2208_09534.not_exists_pos_decay_stdUniformLaw_remainder` in
     `StronglySubgaussian.lean`). Tightening the numerical denominator $80$ in Equation (6.6) (for
     example to $1000$, using $M \ge \frac{1}{12}$ and $n_0 \ge 1$) restores uniform exponential
     decay (`Papers.arxiv_2208_09534.repaired_remainder_exponent_le` in
     `StronglySubgaussian.lean`), leaving Theorem 1.4 unchanged since Theorem 1.4 states the
     existence of an absolute constant $c > 0$ in $\tau_0 = \frac{c \alpha^3}{M^2 n_0}$.

## Source & Attribution

- **Title**: *Richter's local limit theorem, its refinement, and related results*
- **Author(s)**: Sergey Bobkov, Gennadiy Chistyakov, Friedrich Götze
- **Copyright**: Copyright © 2022–2023 Sergey Bobkov, Gennadiy Chistyakov, Friedrich Götze
  (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.09534v2 (`arXiv:2208.09534`, version `v2`);
  DOI: https://doi.org/10.1007/s10986-023-09598-9; *Lith. Math. J.* 63 (2023), 138–160.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Formalized Scope

This formalization covers all definitions, propositions, lemmas, theorems, and corollaries in
Sections 1–8 of `main.tex` (`arXiv:2208.09534v2`), using canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers (`ProbabilityTheory.gaussianReal`, `gaussianPDFReal`,
`charFun`, `cumulant`, `cgf`, `InformationTheory.renyiDiv`, `klDiv`, `maxDiv`, `TauCeti.hermiteℝ`,
and `MeasureTheory.Measure.maxDensity`). Two reusable paper-independent library modules were added
to `PaperLib` under standard Lean axioms to supply Ball's sinc $L^p$ inequality and
Rogozin/Hensley/Ball maximum-of-density bounds:

- `PaperLib.Analysis.SpecialFunctions.SincLp`: $L^p(\mathbb{R})$ integrability for $p > 1$,
  exact $L^2(\mathbb{R})$ energy $\pi$, quartic/quadratic Gaussian envelopes, and Keith Ball's 1D
  sinc $L^p$ inequality ($p \ge 2$) with sharpness at $p = 1$, $p \in (1, 2)$, $p = 2$, and $p = 4$.
- `PaperLib.Probability.AntiConcentration.MaxDensity`: `MeasureTheory.Measure.maxDensity` and
  `ProbabilityTheory.maxDensity`, convolution monotonicity, Hensley's variance-density uncertainty
  bound $(2\sqrt{3}\,\sigma)^{-1}$, Rogozin's convolution theorem, and Ball's cube-slicing
  linear-form bounds.

All results hold unconditionally under standard Lean axioms. Minor intermediate statement and
display discrepancies discovered in `arXiv:2208.09534v2` (Remark 2.3 uniform attainment, Section 4
intermediate displays, Proposition 5.2 / Equation (5.3) uniqueness radius and modulus bars, and
Section 6 Equation (6.6)–(6.9) $\sqrt{2\pi}$ factor and boundary remainder exponent) are documented
with compiling counterexamples and amended bounds in `## Formalization Notes`; Theorems 1.1, 1.2,
1.4, and Corollary 1.3 hold as stated.

## Module Map (`Papers/arxiv_2208_09534/`)

- **Analytic Characteristic Functions, Saddle Points, and Cramér Series (Sections 4–5)**:
  - `AnalyticCharFun.lean`: `complexCharFun` and `complexCGF` (built atop Mathlib's `complexMGF`),
    horizontal-strip analyticity, derivative and Taylor estimates on `‖z‖ ≤ α / 2`, and
    `norm_complexCharFun_le_exp_neg_sq_div_five`.
  - `CumulantAndSaddlePoint.lean`: moment/cumulant characterization of normal laws,
    `IsSaddlePoint`, `saddlePointDomain`, `saddlePoint`, and `existsUnique_saddlePoint_closedBall`.
  - `CramerSeries.lean`: Cramér series `cramerSeries` ($\lambda(\tau)$), power series
    representations, and leading cumulant asymptotics (`isBigO_cramerSeries_sub_cumulant`).
  - `SaddlePoint.lean`: `richterMu` ($\mu(\tau)$), Proposition 5.6 ($\rho_2^{-1/2} = e^{-\mu(\tau)}$),
    `isBigO_richterMu_sub_cumulant`, real-line saddle-point convexity, and Proposition 5.2
    counterexamples.
- **Convolved Densities and Statuljavičus Characteristic-Function Decay (Sections 2–3)**:
  - `StatuljavicusDecay.lean`: Proposition 3.2 and uniform density-based bounds on
    `charFunSupAway`.
  - `NormalizedSumDensity.lean`: `normalizedSum`, `normalizedSumLaw`, `normalizedSumDensity`,
    Proposition 2.1 Plancherel smoothing, and Fourier inversion (`normalizedSumDensity_eq_re_integral`).
  - `ConvolvedMaxDensity.lean`, `SymmCharFunNorm.lean`, `CharFunInterpolation.lean`,
    `TightStatuljavicus.lean`, `ConvolvedCharFun.lean`: Proposition 2.2 convolution decay,
    Proposition 3.1, and Corollary 3.3 (`setIntegral_norm_charFun_pow_le`, Eq. (3.4)).
- **Contour Integration, Edgeworth Expansion, and Main Local Limit Theorems (Sections 6–7)**:
  - `GaussianApproximation.lean`: saddle-point Gaussian integral asymptotics for Sections 6–7.
  - `ContourIntegration.lean`: Cauchy contour shift to $\mathrm{Im}\,z = z_0(\tau)$ and sector bounds.
  - `LocalLimitContour.lean`: Lemma 6.1, Theorem 1.4 explicit quantitative formula
    (`richter_local_limit_refined_uniform`), and the uniform specialization `stdUniformLaw_richter_local_limit_refined`.
  - `EdgeworthExpansion.lean`: Chebyshev–Hermite Gaussian Fourier inversion (`fourierIntegral_hermite_gaussian`)
    and central Edgeworth error (`exists_central_edgeworth_rel_error_le_of_abs_le`).
  - `LocalLimitTheorems.lean`: **Theorem 1.2** (`richter_local_limit_refined`), **Theorem 1.1**
    (`richter_local_limit`, `richter_local_limit_of_isLittleO`).
  - `UniformCLTZones.lean`: exact Gaussian identity and uniform ratio convergence in
    $|x| = o(n^{1/6})$ (Eq. (1.5)) and $|x| \le \varepsilon_n n^{1/2 - 1/m}$.
- **Strong Subgaussianity, Rényi/Tsallis Divergences, and Corollary 1.3 (Sections 1 & 8)**:
  - `StronglySubgaussian.lean`: `IsStronglySubgaussian`, parity/negativity of the first non-zero
    cumulant (`IsStronglySubgaussian.exists_even_four_le_cumulant_neg`), canonical `stdUniformLaw`
    ($\mathrm{Unif}(-\sqrt{3}, \sqrt{3})$) and `stdUniformIIDMeasure`, and Section 6 (6.6)–(6.9)
    exponent witness/repair.
  - `RenyiTsallisDivergence.lean`: `InformationTheory.renyiDiv`, `klDiv`, and `maxDiv` bridges for
    `normalizedSumLaw X P n` vs. `gaussianReal 0 1`, `tsallisDivInf` ($T_\infty$),
    `exp_maxDiv_normalizedSumLaw_gaussianReal_eq`, `restrictedTsallisSup`, and the compact-support
    absolute-error phenomenon (`stdUniformLaw_abs_rel_err_eq_one`).
  - `TsallisLocalLimit.lean`: Section 8 compact-interval Edgeworth bound
    (`abs_normalizedSumDensity_sub_gaussianPDFReal_div_le_of_abs_le`), **Corollary 1.3**
    (`richter_local_limit_tsallis_upper`, `isStronglySubgaussian_richter_local_limit_tsallis_upper`),
    and joint intended-domain non-vacuity witnesses (`stdUniformLaw_joint_local_limit_theorems`,
    `stdUniformIIDMeasure_joint_tsallis_witness`).

## Formalization Context

All standing hypotheses of Theorems 1.1, 1.2, 1.4, and Corollary 1.3 are proved to hold jointly on
the non-Gaussian centered unit-variance uniform law `stdUniformLaw` ($\mathrm{Unif}(-\sqrt{3}, \sqrt{3})$,
with $n_0 = 1$, $M = (2\sqrt{3})^{-1}$, $\alpha = \log 2 / \sqrt{3}$, $m = 4$, and $\gamma_4 = -6/5 < 0$)
and on its canonical i.i.d. product process `stdUniformIIDMeasure` in
`stdUniformLaw_joint_local_limit_theorems` and `stdUniformIIDMeasure_joint_tsallis_witness`. See
`## Formalization Notes` for full details and counterexamples on the source discrepancies.
