# A decay estimate for the Fourier transform of certain singular measures in $\mathbb{R}^{4}$ and applications (`arXiv:2204.11347`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A decay estimate for the Fourier transform of certain singular measures in $\mathbb{R}^{4}$ and applications*
- **Author(s)**: Tomás Godoy, Pablo Rocha
- **Copyright**: Copyright © 2022 Tomás Godoy, Pablo Rocha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.11347 (`arXiv:2204.11347v2`); arXiv math.CA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 formalization of Godoy and Rocha (`arXiv:2204.11347`, `main.tex`, 2022-04-24), including all definitions, lemmas, propositions, theorems, corollaries, and the Section 5 example. All declarations live strictly inside `namespace Papers.arxiv_2204_11347` and rely only on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry` and no external axioms.

A small number of statement and proof discrepancies identified in the source preprint during formalization—together with compiling Lean counterexamples and sharp repairs—are documented in [Formalization Notes](#formalization-notes).

## Main Formalized Results

- **Section 2 (Spectral preliminaries & Euler slice identity)**:
  - `elliptic_point_eigenvalueK1_eigenvalueK2`, `isEllipticPoint_iff_drury`: characterization of elliptic points via the eigenvalues of $K(x)$ and equivalence with Drury–Guo nondegeneracy (Lemma 1).
  - `exists_analytic_eigenfunctions`: existence of homogeneous real-analytic eigenvalue functions $\Lambda_1, \Lambda_2$ on $V^{a,b}$ with local minimum dominance, polynomial vanishing rates at $\sigma$, and uniform compact lower bounds away from $\sigma$ (Lemma 2).
  - `alpha_one_sq_mul_quadFormQ_eq`, `abs_sliceH_ge_left`, `abs_sliceH_ge_right`, `abs_sliceH_ge_compact`: slice homogeneity identity $\alpha_1^2 Q_{(1, s)}(\zeta) = H(\zeta, s)$ and sharp $\alpha_1^2$-weighted lower bounds (Lemma 3 and repaired Remark 4).
- **Section 3 (Fourier transform decay estimate)**:
  - `norm_integral_oscillatory_three_term_le`: uniform three-term nonisotropic oscillatory integral estimate via Van der Corput estimates (Lemma 5).
  - `exists_local_sublevelI_components`, `exists_local_sublevelJ_components`, `exists_local_sublevelK_connected`: local sublevel component count bounds (Lemma 6 and Remark 7).
  - `integral_rpow_neg_inv_le_of_deriv_sq_ge`, `integral_rpow_neg_inv_le_of_deriv_mul_second_ge`, `integral_rpow_neg_inv_le_of_mul_second_ge`, `integral_rpow_neg_inv_le_of_mul_second_le`: weighted $|f|^{-1/\gamma}$ integrability lemmas via elementary integration and Sturm comparison (Lemmas 8–11).
  - `fourierMeasureUnnorm_singularMeasure_eq_iterated_integral`, `exists_fourierMeasureUnnorm_singularMeasure_bound`: iterated polar integral representation (Eq. (16)) and decay bound $\|\widehat{\mu}(\xi', \xi'')\| \le C \|\xi''\|^{-(\alpha_1 + \alpha_2)/m}$ (**Theorem 12**).
- **Section 4 (Fourier restriction & $L^p$-improving convolution type set)**:
  - `knapp_necessary_condition`, `hasRestrictionBound_two_of_fourierMeasure_conv`: Knapp homogeneity necessary condition (Lemma 13) and Tomas–Stein $TT^*$ reduction (Lemma 14).
  - `gelfandShilovIz`, `gelfandShilovIz_fourierUnnorm`, `exists_exp_bound_gamma_left_line`, `exists_exp_bound_gamma_right_line`: entire 2D Gelfand–Shilov analytic distribution family $I_z$, Fourier identity $\widehat{I_z} = 2\pi I_{2-z}$, and vertical-line Stirling bounds.
  - `restriction_theorem`, `restriction_quadrilateral`: necessary and sufficient $L^p(\mathbb{R}^4) \to L^2(\Sigma, d\mu)$ restriction (**Theorem 15**) and closed quadrilateral $L^p(\mathbb{R}^4) \to L^q(\Sigma, d\mu)$ boundedness (**Corollary 16**).
  - `prop_restrict_mu`, `convex_typeSetE`, `type_set_theorem`: necessary slope condition for $E_\mu$ (**Proposition 17**), convexity of $E_\mu$, and exact boundary vertex $(1/p_0, 1 - 1/p_0) \in \partial E_\mu$ (**Theorem 18**).
- **Section 5 (Concrete example)**:
  - `examplePhi_satisfies_H1_H4`, `examplePhi_hasEigenvalueDegeneracy`, `examplePhi_fourier_decay`, `examplePhi_restriction_theorem`, `examplePhi_restriction_quadrilateral`, `examplePhi_prop_restrict_mu`, `examplePhi_type_set_theorem`: explicit polynomial map $\varphi(x, y)$ on $V^{0,2}$ with $\alpha_1 = 1/2$, $\alpha_2 = 1$, $m = 6$, $c = 97/99$, $d = 1$, $\sigma = 1$, $n_1 = n_2 = 1$ instantiating all main results.

## Module Structure

- `Papers/arxiv_2204_11347.lean`: top-level umbrella module re-exporting all 21 submodules.
- `Papers/arxiv_2204_11347/Defs.lean`: Euclidean splits, nonisotropic dilations/sectors, Hessian quadratic form $Q_x$, matrix $K(x)$, hypotheses H1–H4, $\Sigma$, $\mu$, Fourier transforms, $\mathcal{R}$, $T_\mu$, and $E_\mu$.
- `Papers/arxiv_2204_11347/AnalyticSquareRoot.lean`: real-analytic square root of nonnegative real-analytic functions on open intervals (`exists_analyticOnNhd_sqrt_of_nonneg`).
- `Papers/arxiv_2204_11347/SpectralPreliminaries.lean`: eigenvalue formulas, Lemma 1, Drury–Guo equivalence, and Lemma 2.
- `Papers/arxiv_2204_11347/Preliminaries.lean`: Euler homogeneity identity (Lemma 3) and Remark 4 with $\alpha_1^2$ tracking.
- `Papers/arxiv_2204_11347/ThreeTermPhaseRoots.lean`: three-term fractional-power Vandermonde identity and derivative root bounds for Lemma 5.
- `Papers/arxiv_2204_11347/OscillatoryIntegralLemma.lean`: change of variables and first- through third-order Van der Corput estimates (reusing `PaperLib.Analysis.ScatteringDispersionEstimates.{VanDerCorput, OscillatoryPhase}`), proving Lemma 5.
- `Papers/arxiv_2204_11347/SublevelComponents.lean`: Rolle-based open sublevel component count bounds for `iteratedDeriv n`.
- `Papers/arxiv_2204_11347/MulSecondDerivativeIntegral.lean`: Lemma 10 (covering both $(s-\theta_1)^\alpha$ and $(\theta_2-s)^\alpha$ cases via reflection).
- `Papers/arxiv_2204_11347/SturmComparisonIntegral.lean`: trigonometric Sturm comparison barrier and beta-type integral bound for Lemma 11.
- `Papers/arxiv_2204_11347/WeightedIntegralInequalities.lean`: Lemmas 8 and 9, plus the Lemma 8 case `(c)` counterexample.
- `Papers/arxiv_2204_11347/CalculusInequalities.lean`: Section 3 sublevel component counting (Lemma 6, Remark 7) and component-level $|G|^{-(\alpha_1+\alpha_2)/m}$ bounds.
- `Papers/arxiv_2204_11347/FourierDecay.lean`: nonisotropic polar Jacobian, iterated integral Eq. (16), and Theorem 12.
- `Papers/arxiv_2204_11347/GelfandShilovGaussian.lean`: 2D Gaussian subtraction integrability and Riesz-kernel identities.
- `Papers/arxiv_2204_11347/GelfandShilov.lean`: 2D Gelfand–Shilov family $I_z$, Fourier identity $2\pi I_{2-z}$, Gaussian counterexample against $4\pi$, and vertical Stirling estimates.
- `Papers/arxiv_2204_11347/RestrictionNecessary.lean`: Knapp necessary condition (Lemma 13) and Tomas–Stein $TT^*$ reduction (Lemma 14).
- `Papers/arxiv_2204_11347/RestrictionKernel.lean`: Gaussian-damped analytic convolution kernel $K_\varepsilon(w, x)$ and strip boundary estimates for Theorem 15.
- `Papers/arxiv_2204_11347/RestrictionTheorem.lean`: Stein complex interpolation, $L^1 \to L^q$, Riesz–Thorin interpolation, Theorem 15, and Corollary 16.
- `Papers/arxiv_2204_11347/TypeSetConvexity.lean`: Riesz–Thorin interpolation for measure convolution on $\mathbb{R}^4$ (`hasConvBound_interp`).
- `Papers/arxiv_2204_11347/TypeSetKernel.lean`: Gaussian-regularized analytic kernel $S_{z,\varepsilon}$ and critical endpoint `(invP0, 1 - invP0) \in typeSetE μ`.
- `Papers/arxiv_2204_11347/RestrictionAndTypeSet.lean`: Proposition 17, $A_\delta$-radius counterexample, elementary $E_\mu$ bounds, convexity of $E_\mu$, and Theorem 18.
- `Papers/arxiv_2204_11347/Example.lean`: Section 5 concrete polynomial example, instantiations of Theorems 12, 15, and 18, Corollary 16, Proposition 17, and Remark 4 `(iii)` counterexample.

Shared oscillatory integral, interpolation, restriction, and vertical Stirling infrastructure is reused from `PaperLib.Analysis.ScatteringDispersionEstimates.{VanDerCorput, OscillatoryPhase}`, `PaperLib.Analysis.Interpolation.SteinInterpolation`, `PaperLib.Analysis.FourierRestriction.SteinTomasConv`, and `PaperLib.Analysis.SpecialFunctions.VerticalStirling`.

## Formalization Notes

During formalization of Tomás Godoy and Pablo Rocha, *"A decay estimate for the Fourier transform of certain singular measures in $\mathbb{R}^{4}$ and applications"* (`arXiv:2204.11347`, `main.tex`), four localized discrepancies were observed between the compiled preprint text and exact mathematical statements under the paper's stated conventions. Each item below is accompanied by a compiling Lean 4 counterexample satisfying all standing assumptions of the preprint, together with the repaired statement proved in the formalization.

---

### 1. Missing $\alpha_1^2$ Factor in Remark 4

- **Compiled source location**: `main.tex`, lines 365–371 (Remark 4, parts `(i)`–`(iii)`).
- **Discrepancy**: Using Lemma 3 ($\alpha_1^2 Q_{(1, s)}(\zeta) = H(\zeta, s)$) together with Lemmas 1 and 2, Remark 4 states:
  - `(i)` $|H(\zeta, s)| \ge D |s - \sigma|^{n_1}$ for $s \in (\sigma - \delta, \sigma)$,
  - `(ii)` $|H(\zeta, s)| \ge D |s - \sigma|^{n_2}$ for $s \in (\sigma, \sigma + \delta)$,
  - `(iii)` $|H(\zeta, s)| \ge \tilde{D}$ on any closed interval $I \subset [c, d] \setminus \{\sigma\}$,
  where $D, \tilde{D} > 0$ are the constants from Lemma 2. This drops the prefactor $\alpha_1^2$ from Lemma 3.
- **Counterexample**: `Papers.arxiv_2204_11347.remark_lower_bound_missing_alpha1_sq_counterexample` (`Papers/arxiv_2204_11347/Example.lean`). Taking the paper's own Section 5 polynomial map `examplePhi` ($\alpha_1 = 1/2$, $\alpha_2 = 1$, $m = 6$, $[c, d] = [97/99, 1]$, $\sigma = 1$) and the compact interval $I = [97/99, 98/99] \subset [97/99, 1] \setminus \{1\}$, the sharp positive constant $\tilde{D} = \min_{s \in I} \min(|\Lambda_1(1, s)|, |\Lambda_2(1, s)|)$ satisfies Lemma 2 `(iv)`, yet at a minimizer $s_0 \in I$ and minimizing direction $\zeta_0 \in S^1$,
  $$|H(\zeta_0, s_0)| = \alpha_1^2 \tilde{D} = \frac{1}{4}\tilde{D} < \tilde{D}.$$
- **Repair**: `abs_sliceH_ge_left`, `abs_sliceH_ge_right`, and `abs_sliceH_ge_compact` (`Papers/arxiv_2204_11347/Preliminaries.lean`) carry the sharp $\alpha_1^2$ factor, giving $|H(\zeta, s)| \ge \alpha_1^2 D |s - \sigma|^{n_j}$ and $|H(\zeta, s)| \ge \alpha_1^2 \tilde{D}$. Downstream results are unaffected because $\alpha_1^2 > 0$ is absorbed into constants.

---

### 2. Misprinted Constant $A$ vs. $A^{1/2}$ in Lemma 8, Case `(c)`

- **Compiled source location**: `main.tex`, line 561 (proof of Lemma 8, case `c)`).
- **Discrepancy**: Under $(f'(t))^2 \ge A (t - \theta_1)^\alpha$ on $I = [a, b]$ with $f' > 0$ and unique zero $s_0 \in (a, b)$, cases `a)` (line 549) and `b)` (line 555) integrate $f'(t) \ge A^{1/2} (t - \theta_1)^{\alpha/2}$ to obtain the factor $A^{1/2} / (1 + \alpha/2)$, whereas case `c)` (line 561) omits the square root and prints
  $$|f(s)| \ge \frac{A}{1 + \alpha/2}\Big((s_0 - \theta_1)^{1 + \alpha/2} - (s - \theta_1)^{1 + \alpha/2}\Big) \ge \frac{A}{1 + \alpha/2}(s_0 - s)^{1 + \alpha/2}.$$
- **Counterexample**: `Papers.arxiv_2204_11347.integral_rpow_neg_inv_case_c_counterexample` (`Papers/arxiv_2204_11347/WeightedIntegralInequalities.lean`). For $[\theta_1, \theta_2] = I = [0, 1]$, $A = 25$, $\alpha = 2$, $\gamma = 3$, and $f(s) = 5s - 4$ (satisfying $(f'(t))^2 = 25 \ge 25 t^2$ with unique root $s_0 = 4/5 \in (0, 1)$), evaluating at $s = 0 \in [0, s_0]$ gives
  $$|f(0)| = 4 < 8 = \frac{25}{2}\big((4/5)^2 - 0^2\big) = \frac{25}{2}(4/5 - 0)^2.$$
- **Repair**: `integral_rpow_neg_inv_le_of_deriv_sq_ge` (`Papers/arxiv_2204_11347/WeightedIntegralInequalities.lean`) uses the true factor $A^{1/2} / (1 + \alpha/2)$ (which evaluates to $8/5 \le 4$ on the example), establishing Lemma 8 faithfully for both $(s - \theta_1)^\alpha$ and $(\theta_2 - s)^\alpha$ weights.

---

### 3. Fourier Transform Factor $2\pi$ vs. $4\pi$ for the 2D Gelfand–Shilov Distribution $I_z$

- **Compiled source location**: `main.tex`, lines 897, 911, 918, 936, 1038, and 1041 (proofs of Theorem 15 and Theorem 18).
- **Discrepancy**: With the paper's unnormalized Fourier convention $\widehat{f}(\xi) = \int_{\mathbb{R}^d} e^{-i \langle x, \xi \rangle} f(x)\,dx$, line 897 states $\widehat{I_z} = 4\pi I_{2-z}$, leading to the factor $2^{z/2 + 1} / \Gamma(1 - z/2)$ on lines 911, 918, 936, 1041 and $\widehat{J_z} = 1 \otimes 4\pi I_{2-z}$ on line 1038. Under this Fourier normalization in $\mathbb{R}^2$, the exact identity is instead $\widehat{I_z} = 2\pi I_{2-z}$ (with constant $2^{z/2} / \Gamma(1 - z/2)$ and $\widehat{J_z} = 1 \otimes 2\pi I_{2-z}$).
- **Counterexample**: `Papers.arxiv_2204_11347.gelfandShilovIz_fourierUnnorm_gaussian_ne_four_pi` (`Papers/arxiv_2204_11347/GelfandShilov.lean`). Testing at $z = 0$ on the Schwartz Gaussian $\psi(s) = e^{-\|s\|^2/2}$ gives $\widehat{\psi}(0) = 2\pi$ and $\int_{\mathbb{R}^2} \psi = 2\pi$, so
  $$I_0(\widehat{\psi}) = \widehat{\psi}(0) = 2\pi \neq 4\pi = 4\pi \cdot \frac{1}{2\pi} \int_{\mathbb{R}^2} \psi = 4\pi I_2(\psi).$$
- **Repair**: `gelfandShilovIz_fourierUnnorm` (`Papers/arxiv_2204_11347/GelfandShilov.lean`) proves $\widehat{I_z} = 2\pi I_{2-z}$ on $-1 < \mathrm{Re}(z) < 3$, and `RestrictionKernel.lean`, `RestrictionTheorem.lean`, and `TypeSetKernel.lean` use the corresponding sharp constant $2^{z/2} / \Gamma(1 - z/2)$. All theorem conclusions (Theorem 15, Corollary 16, and Theorem 18) remain unchanged.

---

### 4. Misprinted Radius $\delta$ vs. $\delta^m$ in the Set $A_\delta$ of Proposition 17

- **Compiled source location**: `main.tex`, lines 996, 1005, and 1011 (proof of Proposition 17).
- **Discrepancy**: Line 996 defines
  $$A_\delta = \{ (x', x'') \in E_\delta \times \mathbb{R}^2 : \|x'' - \varphi(x')\|_{\mathbb{R}^2} \le \delta \}$$
  using radius $\delta$ instead of $\delta^m$, while $R_\delta$ (lines 991–992) has $\mathbb{R}^2$-vertical half-width $(2M + 1)\delta^m$. Line 1005 then asserts that $(x' - y, x'' - \varphi(y)) \in R_\delta$ for every $(x', x'') \in A_\delta$ and $y \in E_\delta$, and line 1011 asserts $|A_\delta| = C \delta^{\alpha_1 + \alpha_2 + 2m}$. For any $m > 1$ (e.g. $m = 6$ in Section 5) and sufficiently small $\delta > 0$, both assertions fail for $A_\delta^{\mathrm{misprint}}$: points at distance $\delta$ from $\varphi(x')$ exceed the $O(\delta^m)$ vertical width of $R_\delta$, and $|A_\delta^{\mathrm{misprint}}| = \pi |Q| \delta^{\alpha_1 + \alpha_2 + 2}$.
- **Counterexample**: `Papers.arxiv_2204_11347.prop_restrict_mu_A_delta_counterexample` (`Papers/arxiv_2204_11347/RestrictionAndTypeSet.lean`). Under standing hypotheses H1 and H2 with $1 < m$, for every sufficiently small $\delta > 0$, there exist $x' \in E_\delta$ and $x'' \in \mathbb{R}^2$ with $(x', x'') \in A_\delta^{\mathrm{misprint}}$ such that $(x' - y, x'' - \varphi(y)) \notin R_\delta$ for all $y \in E_\delta$, and $\mathrm{vol}(A_\delta^{\mathrm{misprint}}) = \pi |Q| \delta^{\alpha_1 + \alpha_2 + 2}$.
- **Repair**: `prop_restrict_mu` (`Papers/arxiv_2204_11347/RestrictionAndTypeSet.lean`) uses the homogeneous vertical radius $\delta^m$ in $A_\delta = \{ (x', x'') \in E_\delta \times \mathbb{R}^2 : \|x'' - \varphi(x')\|_{\mathbb{R}^2} \le \delta^m \}$ (and scales the $x_2$-half-width of $R_\delta$ by $S_{\max} := \max(|s_1|, |s_2|) + 1$ so $|x'_2 - y_2| < 2 S_{\max} \delta^{\alpha_2}$ holds even when $|s_1|, |s_2| \ge 1$), under which $(x' - y, x'' - \varphi(y)) \in R_\delta$ holds for all $y \in E_\delta$ and $|A_\delta| = \pi |Q| \delta^{\alpha_1 + \alpha_2 + 2m}$, completing the proof of Proposition 17.
