# The Multivariate Rate of Convergence for Selberg's Central Limit Theorem (`arXiv:2212.01411`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The multivariate rate of convergence for Selberg’s central limit theorem*
- **Author(s)**: Asher Roberts
- **Copyright**: Copyright © 2024 Asher Roberts (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.01411 (`arXiv:2212.01411v2`); DOI: https://doi.org/10.1214/23-aap2042; *The Annals of Applied Probability*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview

This package formalizes Asher Roberts's paper *The Multivariate Rate of Convergence for Selberg's
Central Limit Theorem* (`arXiv:2212.01411`), proving the $O((\log\log\log T)^2 / \sqrt{\log\log T})$
rate of convergence in the Dudley (bounded Wasserstein) distance for the joint distribution of
$$\left(\frac{\log|\zeta(\tfrac{1}{2}+i(\tau+h))|}{\sqrt{\tfrac{1}{2}\log\log T}},\;
  \frac{\log|\zeta(\tfrac{1}{2}+i(\tau+h'))|}{\sqrt{\tfrac{1}{2}\log\log T}}\right), \qquad \tau \sim \mathrm{Unif}(T, 2T),$$
when $|h - h'| \sim (\log T)^{-\alpha}$ for $\alpha \in (0, 1)$, together with the multivariate
central limit theorem corollary (Bourgade's theorem for $\log|\zeta|$).

All declarations live in `namespace Papers.arxiv_2212_01411` and are proved under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or megatheorems.

Four repairable discrepancies in the source text (Lemma 6's first display, Proposition 7's
$O(1/\log\log T)$ bound, Lemma 8's missing multiplicative constant $c$, and Corollary 1's
continuity-set hypothesis $\operatorname{vol}(\partial\mathcal{B}) = 0$) are each formally refuted
under standard Lean axioms and replaced with sharp repaired theorems preserving Theorem 1; see
[Formalization Notes](#formalization-notes) for full details.

---

## Source Correspondence

All 19 compiled items in `Selberg_Multivariate_Rate_of_Convergence.tex`
are formalized:

| Paper item | TeX label / lines | Lean 4 declaration(s) | Module |
| --- | --- | --- | --- |
| Definition 1 | `163–165` | `MeasureTheory.dudleyDist`, `ProbabilityTheory.dudleyDistRV` | `Defs.lean` |
| Theorem 1 |  (`171–177`) | `SelbergCLT.selberg_multivariate_clt_rate`, `SelbergCLT.selberg_multivariate_clt_rate_hasLaw` | `Main.lean` |
| Corollary 1 |  (`181–187`) | `SelbergCLT.selberg_multivariate_clt_of_null_frontier` (repaired), `SelbergCLT.not_selberg_multivariate_clt_all_measurable` (counterexample) | `Main.lean` |
| Proposition 1 |  (`205–211`) | `SelbergCLT.dudleyDistRV_vecV_vecW_isBigO` | `MovingOffAxis.lean` |
| Proposition 2 |  (`216–219`) | `SelbergCLT.dudleyDistRV_vecW_vecX_isBigO` | `MollifierSecondMoment.lean` |
| Proposition 3 |  (`222–226`) | `SelbergCLT.dudleyDistRV_vecX_vecY_isBigO` | `PrimeLargeValuesAndProps.lean` |
| Proposition 4 |  (`229–232`) | `SelbergCLT.dudleyDistRV_vecY_vecP_isBigO` | `DiscardingPrimes.lean` |
| Proposition 5 |  (`236–240`) | `SelbergCLT.dudleyDistRV_vecP_vecP1_isBigO` | `PrimeLargeValuesAndProps.lean` |
| Proposition 6 |  (`243–246`) | `SelbergCLT.dudleyDistRV_vecP1_tildeZ_isBigO` | `FourierExpectations.lean` |
| Proposition 7 |  (`249–255`) | `SelbergCLT.dudleyDist_multivariateGaussian_tildeCovMatrix_targetCovMatrix_isBigO` (repaired), `SelbergCLT.not_dudleyDist_multivariateGaussian_tildeCovMatrix_isBigO_inv_log_log` (counterexample) | `GaussianComparison.lean` |
| Lemma 1 |  (`282–284`) | `RiemannZeta.exists_offAxis_log_norm_riemannZeta_l1_bound`, `RiemannZeta.exists_offAxis_log_norm_riemannZeta_shift_bound` | `OffAxis.lean` |
| Lemma 2 |  (`311–314`) | `SelbergCLT.integral_uniformMeasure_norm_zeta_mul_mollifier_sub_one_sq_isBigO`, `SelbergCLT.exists_integral_uniformMeasure_norm_zeta_mul_mollifier_sub_one_sq_le` | `MollifierSecondMoment.lean` |
| Lemma 3 |  (`326–331`) | `RiemannZeta.selbergIntegral` | `SelbergIntegral.lean` |
| Lemma 4 |  (`389–394`) | `SelbergCLT.exists_abs_log_norm_mollifier_inv_sub_primePowerSum_le` | `MollifierPointwise.lean` |
| Lemma 5 |  (`426–434`) | `SelbergCLT.primeComboSum_odd_moment_isBigO`, `SelbergCLT.primeComboSum_even_moment_eq_diagMoment_add_error`, `SelbergCLT.primeComboSum_even_moment_le_gaussian_add_error` | `PrimeLargeValuesAndProps.lean` |
| Lemma 6 |  (`498–502`) | `SelbergCLT.sum_primes_inv_paramY_asymptotic` (repaired), `SelbergCLT.not_sum_primes_inv_paramY_sub_log_log_isBigO` (counterexample), `SelbergCLT.sum_primes_cos_div_paramY_asymptotic` | `PrimeCovarianceSums.lean` |
| Lemma 7 |  (`522–527`) | `SelbergCLT.large_values_primeSum1_isBigO`, `SelbergCLT.large_values_primeSum2_isBigO` | `PrimeLargeValuesAndProps.lean` |
| Lemma 8 |  (`577–579`) | `ProbabilityTheory.exists_const_abs_integral_sub_integral_le_fourier` (repaired), `ProbabilityTheory.exists_counterexample_fourierEstimate_without_const` (counterexample) | `FourierSmoothing.lean` |
| Lemma 9 |  (`597–601`) | `SelbergCLT.exists_norm_charFun2_vecP1_sub_gaussian_le`, `SelbergCLT.exists_norm_charFun2_vecP1_sub_gaussian_le_one` | `FourierExpectations.lean` |

Joint non-vacuity of all standing parameter choices ($K = 85000$, $K' = 1000$, $\alpha = 1/2$),
shift functions ($h = 0$, $h'(T) = (\log T)^{-1/2}$), and continuity test set ($\mathcal{B} = B(0, 1)$
with strictly positive Gaussian integral) is verified in
`SelbergCLT.exists_joint_nonvacuity_witness` (`Main.lean`).

---

## Module Map

- `Papers/arxiv_2212_01411.lean`: root umbrella importing all 22 submodules.
- `Defs.lean`: Dudley metric, weak-convergence/Portmanteau bridges, Selberg CLT parameters,
  mollifiers, prime sums, covariance matrices, and random vectors `vecV`–`vecP1`.
- `OffAxisPrep.lean`, `OffAxis.lean`, `MovingOffAxis.lean`: Hadamard zero-sum estimates, Lemma 1,
  and Proposition 1.
- `SelbergContour.lean`, `SelbergIntegralPrep.lean`, `SelbergIntegralWeights.lean`,
  `SelbergIntegralOffDiag.lean`, `SelbergIntegral.lean`: contour shift, smooth approximate
  functional equation, off-diagonal bounds, and Selberg's twisted second moment (Lemma 3).
- `MollifierSecondMomentEuler.lean`, `MollifierSecondMomentPrep.lean`, `MollifierSecondMoment.lean`:
  Rankin's trick Euler product bounds, dyadic first moment of $\zeta M$, Lemma 2, and Proposition 2.
- `MollifierPointwise.lean`: pointwise $\log |M^{-1}(s)| - \operatorname{Re}\mathcal{P}(s)$ error
  (Lemma 4).
- `DiscardingPrimes.lean`: prime-power $L^2$ tail estimate and Proposition 4.
- `PrimeMoments.lean`, `PrimeLargeValuesAndProps.lean`: diagonal/off-diagonal moment combinatorics,
  Lemma 5, $P_2$ and complex prime-sum moments, Lemma 7, Proposition 3, and Proposition 5.
- `PrimeCovarianceSums.lean`, `PrimeCovariance.lean`: Lemma 6 (with counterexample and repair) and
  asymptotics/positive definiteness of `tildeCovMatrix`.
- `FourierSmoothing.lean`: Jackson-kernel two-dimensional Fourier smoothing bound (Lemma 8, with
  counterexample and repair).
- `FourierExpectations.lean`: Bessel $J_0$ comparison, Taylor characteristic-function approximation,
  Lemma 9, and Proposition 6.
- `GaussianComparison.lean`: explicit $2 \times 2$ Cholesky coupling, Proposition 7 (with
  counterexample and repair), and bivariate Gaussian density integral formula.
- `Main.lean`: Theorem 1, Corollary 1 (repaired + $F_\sigma$ counterexample), and joint non-vacuity
  witness.

## Formalization Notes

Source file audited: `Selberg_Multivariate_Rate_of_Convergence.tex`
(Asher Roberts, *The Multivariate Rate of Convergence for Selberg's Central Limit Theorem*,
`arXiv:2212.01411`, *The Annals of Applied Probability* 2024, DOI `10.1214/23-aap2042`).

Each entry below records a discrepancy in a compiled statement of the source paper that is false
under all standing hypotheses, together with a Lean 4 disproof under standard Lean axioms and a
sharp repaired theorem preserving the main rate of convergence in Theorem 1.

---

### 1. Lemma 6 (, `Selberg_Multivariate_Rate_of_Convergence.tex:498-502`)

- **Source statement**: With $Y = T^{1/(K' \log\log T)}$, the first display of Lemma 6 states
  $$\sum_{p \le Y} \frac{1}{p} = \log\log T + O(1),$$
  and the second display states that for $|h - h'| \sim (\log T)^{-\alpha}$ ($\alpha \in (0, 1)$),
  $$\sum_{p \le Y} \frac{\cos(|h - h'| \log p)}{p} = \alpha \log\log T + O(1).$$
- **Discrepancy**: Because $\log\log Y = \log\log T - \log\log\log T - \log K'$, Mertens's second
  theorem yields $\sum_{p \le Y} 1/p = \log\log T - \log\log\log T + O(1)$, whose difference from
  $\log\log T$ diverges like $\log\log\log T$ rather than remaining $O(1)$. (The second display
  holds verbatim.)
- **Lean 4 disproof**:
  `Papers.arxiv_2212_01411.SelbergCLT.not_sum_primes_inv_paramY_sub_log_log_isBigO`
  (`Papers/arxiv_2212_01411/PrimeCovarianceSums.lean`).
- **Sharp repair**:
  `Papers.arxiv_2212_01411.SelbergCLT.sum_primes_inv_paramY_asymptotic` proves
  $\sum_{p \le Y} 1/p - (\log\log T - \log\log\log T) = O(1)$, and
  `Papers.arxiv_2212_01411.SelbergCLT.sum_primes_cos_div_paramY_asymptotic` proves the literal
  second display.

---

### 2. Proposition 7 (, `Selberg_Multivariate_Rate_of_Convergence.tex:249-255`, proof lines `664-686`)

- **Source statement**: For $\tilde{\mathbf{Z}} \sim \mathcal{N}(0, \tilde{C})$ (where $\tilde{C}$
  is the covariance matrix of $(P_1(s_0)/\tilde{\mathfrak{s}}, P_1(s_0')/\tilde{\mathfrak{s}})$
  with $\tilde{\mathfrak{s}}^2 = \frac{1}{2} \sum_{p \le Y} 1/p$) and
  $\mathbf{Z} \sim \mathcal{N}(0, C)$ with $C = \begin{pmatrix} 1 & \alpha \\ \alpha & 1 \end{pmatrix}$,
  Proposition 7 claims
  $$d_{\mathcal{D}}(\tilde{\mathbf{Z}}, \mathbf{Z}) \ll \frac{1}{\log\log T}.$$
- **Discrepancy**: Because of the $-\log\log\log T$ term in $\sum_{p \le Y} 1/p$ (Entry 1), the
  off-diagonal entry of $\tilde{C}$ satisfies
  $$\tilde{C}_{0,1} = \frac{\alpha \log\log T + O(1)}{\log\log T - \log\log\log T + O(1)} = \alpha + \alpha \frac{\log\log\log T}{\log\log T} + O\!\left(\frac{1}{\log\log T}\right),$$
  whereas the diagonal entries satisfy $\tilde{C}_{i,i} = 1 + O((\log\log\log T)^2 / (\log\log T)^2)$.
  Testing against the $1$-Lipschitz bounded function $f(x_0, x_1) = \tfrac{1}{2}\sin x_0 \sin x_1$
  shows $d_{\mathcal{D}}(\tilde{\mathbf{Z}}, \mathbf{Z}) \ge c\,\alpha (\log\log\log T)/(\log\log T)$
  eventually for a positive constant $c$, contradicting $O(1/\log\log T)$ for every
  $K, K' > 0$, $\alpha \in (0, 1)$, and $|h - h'| \sim (\log T)^{-\alpha}$.
- **Lean 4 disproof**:
  `Papers.arxiv_2212_01411.SelbergCLT.not_dudleyDist_multivariateGaussian_tildeCovMatrix_isBigO_inv_log_log`
  (`Papers/arxiv_2212_01411/GaussianComparison.lean`).
- **Sharp repair**:
  `Papers.arxiv_2212_01411.SelbergCLT.dudleyDist_multivariateGaussian_tildeCovMatrix_targetCovMatrix_isBigO`
  proves the sharp bound
  $$d_{\mathcal{D}}(\tilde{\mathbf{Z}}, \mathbf{Z}) = O\!\left(\frac{\log\log\log T}{\log\log T}\right),$$
  and `dudleyDist_multivariateGaussian_tildeCovMatrix_targetCovMatrix_isLittleO_rate` verifies that
  this is $o((\log\log\log T)^2 / \sqrt{\log\log T})$, so Theorem 1 holds with the paper's exact
  rate.

---

### 3. Lemma 8 (, `Selberg_Multivariate_Rate_of_Convergence.tex:577-579`)

- **Source statement**: The text of Lemma 8 introduces "There exists constant $c > 0$ such that ...",
  but the displayed inequality omits the multiplicative constant $c$ on the right-hand side:
  $$\left|\int_{\mathbb{R}^2} f\,d\mu - \int_{\mathbb{R}^2} f\,d\nu\right| \le \frac{1}{F} + \|f\|_\infty \left\{(RF)^2 \|(\hat{\mu}-\hat{\nu})\mathbf{1}_{(-F,F)^2}\|_\infty + \mu(((-R,R)^2)^c) + \nu(((-R,R)^2)^c)\right\}.$$
- **Discrepancy**: Without the multiplicative constant $c$, the inequality fails; for instance,
  taking $\mu = \delta_{(0,0)}$, $\nu = \delta_{(3,0)}$, $f(x_0, x_1) = \max(-1, \min(1, x_0 - 1))$,
  $R = 1/1000$, and $F = 100$ gives left-hand side $2$ and right-hand side at most $1.03$.
- **Lean 4 disproof**:
  `Papers.arxiv_2212_01411.ProbabilityTheory.exists_counterexample_fourierEstimate_without_const`
  (`Papers/arxiv_2212_01411/FourierSmoothing.lean`).
- **Sharp repair**:
  `Papers.arxiv_2212_01411.ProbabilityTheory.exists_const_abs_integral_sub_integral_le_fourier`
  proves the inequality with an explicit universal constant $c > 0$ restored on the right-hand side.

---

### 4. Corollary 1 (, `Selberg_Multivariate_Rate_of_Convergence.tex:181-187`)

- **Source statement**: Corollary 1 asserts that for *any measurable subset*
  $\mathcal{B} \subset \mathbb{R}^2$, as $T \to \infty$,
  $$\mathbb{P}\!\left(\bigl(\log|\zeta(\tfrac{1}{2}+i(\tau+h))|, \log|\zeta(\tfrac{1}{2}+i(\tau+h'))|\bigr) \in \sqrt{\tfrac{1}{2}\log\log T}\,\mathcal{B}\right) \to \int_{\mathcal{B}} \frac{e^{-(x^T C^{-1} x)/2}}{2\pi\sqrt{\det C}}\,dx.$$
- **Discrepancy**: Convergence in the Dudley metric metrizes weak convergence of probability
  measures, which by the Portmanteau theorem implies convergence of $\mathbb{P}(X_T \in \mathcal{B})$
  for continuity sets (measurable $\mathcal{B}$ whose topological frontier $\partial\mathcal{B}$ has
  zero Gaussian / Lebesgue measure), not for arbitrary measurable sets. Specifically, taking
  $\mathcal{B}$ to be the $F_\sigma$ countable union over integers $n \ge 10$ of the images of
  rational compact subintervals of $(n, 2n)$ avoiding zeros of $\zeta(\frac{1}{2}+i(t+h(n)))$ and
  $\zeta(\frac{1}{2}+i(t+h'(n)))$ under the scaled critical-line vector $\mathbf{V}_n$ gives a
  measurable set with $\operatorname{vol}(\mathcal{B}) = 0$ (hence Gaussian integral $0$) whose
  probability under $\mathbf{V}_n$ equals $1$ at every integer $T = n \ge 10$.
- **Lean 4 disproof**:
  `Papers.arxiv_2212_01411.SelbergCLT.not_selberg_multivariate_clt_all_measurable`
  (`Papers/arxiv_2212_01411/Main.lean`).
- **Sharp repair**:
  `Papers.arxiv_2212_01411.SelbergCLT.selberg_multivariate_clt_of_null_frontier` proves the
  exact convergence to the bivariate Gaussian integral for every measurable $\mathcal{B} \subseteq \mathbb{R}^2$
  with $\operatorname{vol}(\partial\mathcal{B}) = 0$.
