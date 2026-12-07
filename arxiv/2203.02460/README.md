# Error Distribution of the Euler Approximation Scheme for Stochastic Volterra Integral Equations

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of David Nualart and Bhargobjyoti Saikia, *Error Distribution Of The Euler
Approximation Scheme For Stochastic Volterra Integral Equations* (`arXiv:2203.02460v2`).

## Source & Attribution

- **Title**: *Error Distribution Of The Euler Approximation Scheme For Stochastic Volterra Integral Equations*
- **Author(s)**: David Nualart, Bhargobjyoti Saikia
- **Copyright**: Copyright © 2022 David Nualart, Bhargobjyoti Saikia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.02460 (`arXiv:2203.02460v2`); arXiv math.PR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization proves every compiled definition, lemma, proposition, theorem, corollary, and
remark in `main.tex` (`arXiv:2203.02460v2`) strictly inside
`namespace Papers.arxiv_2203_02460` on canonical filtered Brownian motion, Itô stochastic
integration, multivariate Gaussian, and stable convergence carriers from `Mathlib`, `TauCeti`, and
`PaperLib`. All proofs are verified under standard Lean axioms with zero `sorry`s.

Five local statement discrepancies in `arXiv:2203.02460v2` (one $L^p$ increment bound for $\alpha > 0$,
the closed-form expression for $\kappa_2$, the boundary point $t = 0$, ungridded vs. gridded
evaluation in Corollary 2.1, and the variance scale factor in Proposition 5.1) are
addressed with concrete counterexamples on canonical Wiener space and sharp repaired theorems
carrying all downstream proofs; see `## Formalization Notes` below.

## Statement Correspondence

| Source Item (`main.tex`, `arXiv:2203.02460v2`) | Lean 4 Declaration (`Papers.arxiv_2203_02460.*`) | Module |
| --- | --- | --- |
| Eqs. (1.1), (3.1), (3.2) (`L115, L215–221`) | `IsVolterraSolution`, `exists_isVolterraSolution`, `volterraSolution_sup_moment_lt`, `volterraSolution_increment_moment_le` | `VolterraSolution.lean` |
| Eqs. (1.2), (3.3) (`L120, L225–227`) | `IsEulerVolterraSolution`, `exists_isEulerVolterraSolution`, `eulerVolterraSolution_sup_moment_lt` | `EulerScheme.lean`, `EulerMoments.lean` |
| Eq. (3.4) (`L229–231`) | `eulerVolterraSolution_increment_moment_le` (repaired), `eulerVolterraSolution_grid_increment_moment_le`, `not_forall_eulerVolterra_literal_rglo` | `EulerMoments.lean`, `EulerMomentsDisproof.lean` |
| Lemma 3.1 / Eqs. (3.5) & (3.6) (`L235–240, L258–260`) | `eulerVolterraSolution_rate`, `eulerVolterraSolution_sub_moment_le`, `eulerVolterraSolution_cross_increment_moment_le` | `EulerRate.lean` |
| Proposition 4.1 / Eqs. (4.4), (4.5), (4.6) (`L290–313`) | `tendsto_sup_integral_sq_termA_sub_tildeA`, `tendsto_sup_integral_sq_termC_sub_tildeC`, `tendsto_sup_integral_sq_termZ_sub_tildeZ` | `ModifiedError.lean`, `ModifiedErrorBounds.lean` |
| Proposition 4.2 / Eq. (4.17) (`L428–433`) | `IsReformedErrorSolution`, `exists_isReformedErrorSolution`, `tendsto_sup_integral_sq_tildeY_sub_normalizedError` | `ErrorEquation.lean` |
| Proposition 4.3 (`L455–459`) & Remark (`L512–520`) | `tendstoStablyKernel_vec_tildeA_etaGrid`, `tendstoInDistribution_vec_tildeA_etaGrid`, `not_first_term_at_zero`, `not_tendsto_variance_N_n_1_half`, `not_tendstoInDistribution_N_n_1_half` | `FirstTerm.lean`, `FirstTermLimit.lean` |
| Proposition 4.4 (`L555–561`) | `tendstoStablyKernel_vec_tildeA1_add_tildeC` (with `kappa2True`), `not_prop1_literal_kappa2Paper` | `ForcingConvergence.lean`, `MainDisproofs.lean` |
| Proposition 4.5 (`L1617–1624`) | `tendstoStably_vec_tildeY1`, `tendstoInDistribution_vec_tildeY1` (with `kappa2True`) | `MainTheorems.lean` |
| Theorem 2.1 (i) (`L162–167`) | `tendstoStablyKernel_vec_termA_etaGrid`, `tendstoInDistribution_vec_termA_etaGrid` ($t_i \in (0, T]$), `not_mainthm_part1_at_zero` | `MainTheorems.lean`, `MainDisproofs.lean` |
| Theorem 2.1 (ii) (`L169–190`) | `tendstoStably_vec_errorRemY1`, `tendstoInDistribution_vec_errorRemY1`, `tendstoInDistribution_vec_errorRemY1_prod` (with `kappa2True`) | `MainTheorems.lean` |
| Proposition 5.1 (`L1684–1692`) | `tendsto_charFun_N_n_1_X_errorRemY1_sub`, `tendsto_charFun_N_n_1_errorRemY1` (with `kappa1`), `not_section5_prop_literal_unit_variance`, `not_tendsto_charFun_N_n_1_literal_unsquared` | `AsymptoticIndependence.lean`, `JointConvergence.lean` |
| Theorem 2.2 (`L194–197`) | `tendstoInDistribution_pair_termA_etaGrid_errorRemY1` ($t \in (0, T]$, `kappa2True`), `not_thmjoint_at_zero` | `JointConvergence.lean`, `MainDisproofs.lean` |
| Corollary 2.1 (`L200–204`) | `tendstoInDistribution_normalizedError_etaGrid` ($Y^n_{\eta_n(t)}$, $t \in (0, T]$, `kappa2True`), `not_cor_at_zero`, `not_cor_ungridded_at_half` | `JointConvergence.lean`, `MainDisproofs.lean` |
| Appendix Lemma 6.1 / Eqs. (6.1), (6.2) (`L1806–1817`) | `integral_sq_tildeA1_sub_le`, `integral_sq_tildeC_sub_le` | `ErrorEquation.lean` |
| Appendix Lemma 6.2 / Eqs. (6.3), (6.4) (`L1837–1849`) | `alpha1_ineq1`, `alpha1_ineq2` | `KernelBounds.lean` |
| Appendix Lemma 6.3 (`L1888–1893`) & Lemma 6.4 (`L1905–1910`) | `lema1_psi2`, `lema2_psi1` | `KernelBounds.lean` |
| Joint standing-hypothesis non-vacuity witness | `standing_hypotheses_nonvacuity_witness` (on `MultiWienerSpace (Fin 2)`) | `MainDisproofs.lean` |

## Module Structure

### Shared `PaperLib` Prerequisites

- `PaperLib/Probability/StochasticCalculus/NaturalExpDensity.lean`: density of linear
  combinations of Brownian stochastic exponentials in $L^2(\mathcal{F}^W_T)$ and natural filtration
  approximation tools.
- `PaperLib/Probability/StochasticCalculus/StableMartingaleCLT.lean`: one-dimensional
  $\mathcal{F}^W_T$-stable central limit theorem for continuous Brownian Itô integrals whose
  quadratic variation converges in probability and whose cross-variation with $W$ vanishes.
- `PaperLib/Probability/StochasticCalculus/StableMartingaleTransfer.lean`: independent filtration
  enlargement, filtration monotonicity of Itô and localized Itô integrals, unbounded factor
  extraction over $(a, b]$, multidimensional $\mathcal{F}^W_T$-stable martingale CLT, kernel-to-RV
  stable transfer, and conditional multivariate Gaussian characterization.

### Paper Modules (`Papers/arxiv_2203_02460/`)

- `Defs.lean`: grids $\eta_n, \beta_m$, discrepancy kernels $\psi_{n,1}, \psi_{n,2}, \psi_{\mathrm{collapse}}$, and constants $\kappa_1, \kappa_3, \kappa_4, \kappa_5, \kappa_{2,\mathrm{paper}}, \kappa_{2,\mathrm{true}}$.
- `KernelBounds.lean`, `VolterraKernel.lean`, `PredictableMod.lean`: singular kernel $L^2$ bounds (Appendix Lemmas 6.2, 6.3, 6.4), Itô integral increment bounds, and Kolmogorov–Chentsov strongly predictable modifications.
- `VolterraSVE.lean`, `VolterraSolution.lean`, `EulerScheme.lean`, `EulerMoments.lean`, `EulerMomentsDisproof.lean`, `EulerRate.lean`: existence, uniqueness, uniform $L^{2k}$ bounds, increment bounds, and convergence rate (Lemma 3.1) for $X$ and $X^n$.
- `ModifiedError.lean`, `ModifiedErrorBounds.lean`, `ErrorEquation.lean`: decomposition Eq. (1.4), Proposition 4.1, reformed error equation (Proposition 4.2), `tildeA1`, `tildeY1`, and Lemma 6.1.
- `FirstTerm.lean`, `FirstTermLimit.lean`: $\mathcal{F}^W_T$-stable and distributional convergence for $\widetilde{A}^n_{\eta_n(t)}$ (Proposition 4.3) and Remark non-convergence at $t = 1/2$.
- `CovarianceKernel.lean`, `CovarianceReduction.lean`, `CovarianceFluctuation.lean`, `CovarianceCellAvg.lean`, `CovarianceLimits.lean`, `CovariationConvergence.lean`, `CrossCovariation.lean`, `ForcingConvergence.lean`: reduction and convergence in probability of the bracket and cross-covariation terms to establish Proposition 4.4 with `kappa2True`.
- `LimitSVE.lean`, `DiscreteApproximation.lean`, `LimitProcess.lean`, `MainTheorems.lean`: limiting stochastic Volterra equation, discrete $\beta_m$-grid approximation, Proposition 4.5, and Theorem 2.1 (i)–(ii).
- `AsymptoticIndependence.lean`, `JointConvergence.lean`, `MainDisproofs.lean`: Section 5 asymptotic independence factorization, Theorem 2.2, Corollary 2.1, concrete counterexamples, and the `MultiWienerSpace (Fin 2)` non-vacuity witness.

## Formalization Notes

All five notes below concern local discrepancies in `main.tex`
(`arXiv:2203.02460v2`) that admit sharp repairs while preserving every downstream theorem:

1. **Euler increment bound Eq. (3.4) (`main.tex:229–231`, `arXiv:2203.02460v2`) for $\alpha \in (0, 1/2)$**:
   The literal inequality $\mathbb{E}[|X^n_t - X^n_s|^p] \le C_p |t - s|^{p(\alpha + 1/2)}$ fails
   for every $\alpha \in (0, 1/2)$ and $p \ge 2$ when $s, t$ lie inside a single grid cell (for
   $n = 1$, $\sigma \equiv 1$, $X^1_t = t^\alpha W_t$ has increment variance $\gtrsim |t - s|$
   rather than $|t - s|^{2\alpha + 1}$). This is refuted by
   `Papers.arxiv_2203_02460.not_eulerVolterra_literal_rglo_at_one`,
   `Papers.arxiv_2203_02460.not_eulerVolterra_literal_rglo`, and
   `Papers.arxiv_2203_02460.not_forall_eulerVolterra_literal_rglo` in `EulerMomentsDisproof.lean`.
   The sharp bound adding $\mathbf{1}_{\alpha \ge 0} n^{-p\alpha} |t - s|^{p/2}$ (together with the
   unmodified bound when $s, t$ are grid points) is proved in `EulerMoments.lean`
   (`Papers.arxiv_2203_02460.eulerVolterraSolution_increment_moment_le`,
   `Papers.arxiv_2203_02460.eulerVolterraSolution_grid_increment_moment_le`) and suffices for all
   downstream estimates.

2. **Limiting variance constant Eq. (2.2) (`main.tex:175`, `L650–651`, `L1223`, `L1309`, `arXiv:2203.02460v2`)**:
   In the cross-term expansion leading to Proposition 4.4, the paper omits a factor of $2$ in
   the cross-term limits Eq. (4.33) (`main.tex:1223`) and Eq. (4.34) (`main.tex:1309`)
   and flips signs at `main.tex:650–651`, arriving at
   $\kappa_{2,\mathrm{paper}}^2 = \kappa_3 + \frac{2\alpha+1}{2(\alpha+1)^2} + \kappa_4 + \kappa_5$
   instead of the exact limit
   $\kappa_{2,\mathrm{true}}^2 = \kappa_3 + \frac{1-\alpha}{2(\alpha+1)^2} + \kappa_4 - 2\kappa_5$.
   We prove the strict inequality $\kappa_{2,\mathrm{true}}(\alpha) < \kappa_{2,\mathrm{paper}}(\alpha)$
   for $\alpha \in (0, 1/2)$ (`Papers.arxiv_2203_02460.kappa2True_lt_kappa2Paper` in `Defs.lean`)
   and refute Proposition 4.4 with `kappa2Paper` on `SingleWienerSpace` at $\alpha = 1/4$
   (`Papers.arxiv_2203_02460.not_prop1_literal_kappa2Paper` in `MainDisproofs.lean`).
   Proposition 4.4, Proposition 4.5, Theorem 2.1 (ii), Theorem 2.2, and
   Corollary 2.1 are all proved with the exact constant `kappa2True`.

3. **Boundary point $t = 0$ in Proposition 4.3 (`main.tex:455–459`), Theorem 2.1 (i) (`main.tex:162–167`), Theorem 2.2 (`main.tex:194–197`), and Corollary 2.1 (`main.tex:200–204`, `arXiv:2203.02460v2`)**:
   At $t = 0$, $\eta_n(0) = 0$ forces $N^{n,1}_0 = A^n_0 = Y^{n,1}_0 = Y^n_0 = 0$ a.s., whereas
   $\kappa_1(\alpha)\sigma(X_0)Z_0$ is non-degenerate whenever $\sigma(X_0) \ne 0$. Concrete
   counterexamples at $t = 0$ are proved as `Papers.arxiv_2203_02460.not_first_term_at_zero`
   (`FirstTermLimit.lean`) and `Papers.arxiv_2203_02460.not_mainthm_part1_at_zero`,
   `Papers.arxiv_2203_02460.not_thmjoint_at_zero`, and `Papers.arxiv_2203_02460.not_cor_at_zero`
   (`MainDisproofs.lean`). The sharp statements hold for every $t \in (0, T]$ (matching the paper's
   own restriction $t \in (0, T]$ in Proposition 5.1 at `main.tex:1685`).

4. **Ungridded vs. gridded evaluation in Corollary 2.1 (`main.tex:200–204`, `arXiv:2203.02460v2`)**:
   As noted by the authors in their Remark (`main.tex:512–520`) for $\widetilde{A}^n_t$, the
   ungridded normalized error $Y^n_t$ at $t = 1/2$ fails to converge in distribution to any
   probability law when $\alpha = 1/4$ and $\sigma \equiv 1$
   (`Papers.arxiv_2203_02460.not_cor_ungridded_at_half` in `MainDisproofs.lean`, using
   `Papers.arxiv_2203_02460.not_tendstoInDistribution_N_n_1_half` in `FirstTermLimit.lean`).
   The repaired corollary (`Papers.arxiv_2203_02460.tendstoInDistribution_normalizedError_etaGrid`
   in `JointConvergence.lean`) establishes convergence of the gridded normalized error
   $Y^n_{\eta_n(t)}$ for all $t \in (0, T]$.

5. **Variance scale factor in Proposition 5.1 (`main.tex:1689`, `main.tex:1789`, `arXiv:2203.02460v2`)**:
   While `main.tex:1781` computes the limiting Gaussian characteristic factor as
   $\exp(-\frac{\lambda^2}{2}\kappa_1^2)$, the display at `main.tex:1689` omits $\kappa_1$ (writing
   $\mathbb{E}[\exp(i\lambda Z_t)]$ for unit-variance $Z_t$) and `main.tex:1789` drops the square
   on $\kappa_1$. Both literal displays fail at $\alpha = 1/4$, where $\kappa_1(1/4)^2 < 1$
   (`Papers.arxiv_2203_02460.not_tendsto_charFun_N_n_1_literal_unit`,
   `Papers.arxiv_2203_02460.not_tendsto_charFun_N_n_1_literal_unsquared`, and
   `Papers.arxiv_2203_02460.not_section5_prop_literal_unit_variance` in
   `AsymptoticIndependence.lean`). The sharp limit with $\kappa_1(\alpha) Z_t$ /
   $\exp(-\frac{\lambda^2}{2}\kappa_1^2(\alpha))$ is proved as
   `Papers.arxiv_2203_02460.tendsto_charFun_N_n_1_errorRemY1` in `JointConvergence.lean`.
