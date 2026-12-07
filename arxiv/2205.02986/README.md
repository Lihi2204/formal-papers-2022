# Formalization of `arXiv:2205.02986v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This file records minor mathematical discrepancies identified in the compiled LaTeX source
`CovariateShift.tex` (`arXiv:2205.02986v2`, *Optimally tackling
covariate shift in RKHS-based nonparametric regression* by Cong Ma, Reese Pathak, and Martin J.
Wainwright). Each entry below is repairable: we formally prove a counterexample to the literal
statement under standard Lean axioms and formalize the amended theorem together with all
downstream results.

### 1. Missing eigenvalue cap $\mu_0$ in the minimax lower bound (Theorem 2)

- **Location**: Theorem 2, eq. (14) (`CovariateShift.tex:1022-1035`) and its finite-rank and
  polynomial-decay corollaries (`CovariateShift.tex:1053-1070`).
- **Issue**: The display states
  $\inf_{\widehat{f}} \sup_{f^\star \in \mathbb{B}_{\mathcal{H}}(1)} \mathbb{E}[\|\widehat{f} - f^\star\|_Q^2] \ge c \inf_{\delta > 0}\{\delta^2 + \sigma^2 B d(\delta) / n\}$
  without capping the right-hand side by the leading eigenvalue $\mu_0$. Because every
  $f^\star \in \mathbb{B}_{\mathcal{H}}(1)$ satisfies $\|f^\star\|_Q^2 \le \mu_0$, the constant
  zero estimator always achieves risk at most $\mu_0$. Taking $\mu_j = 2^{-j}$ ($\mu_0 = 1$),
  $B = 1$, $n = 1$, and $\sigma = \sqrt{2 / c}$ makes the right-hand side at least $2 > 1$ for
  every proposed universal constant $c > 0$.
- **Formal counterexample**:
  `Papers.arxiv_2205_02986.not_minimax_lower_bound_unguarded`
  (`Papers/arxiv_2205_02986/LowerBound.lean`).
- **Formalization**: Replace $\inf_{\delta > 0}\{\delta^2 + \sigma^2 B d(\delta) / n\}$ by
  $\min\!\big(\inf_{\delta > 0}\{\delta^2 + \sigma^2 B d(\delta) / n\},\, \mu_0\big)$
  (`Papers.arxiv_2205_02986.minimaxRisk_lower_bound`,
  `Papers.arxiv_2205_02986.minimax_lower_bound`,
  `Papers.arxiv_2205_02986.minimax_lower_bound_regular`, and
  `Papers.arxiv_2205_02986.minimax_lower_bound_integral`), and add the matching high-SNR guards
  $\sigma^2 B D / n \le \mu_{D-1}$ in `Papers.arxiv_2205_02986.minimax_lower_bound_finiteRank` and
  $(\sigma^2 B / n)^{2\alpha/(2\alpha+1)} \le c_1$ in
  `Papers.arxiv_2205_02986.minimax_lower_bound_polyDecay`.

### 2. Missing upper bound $r^2 \le \mu_0$ in the localized-ellipse packing lemma (Lemma 3, Appendix A)

- **Location**: Lemma 3 (unlabeled packing lemma in Appendix A, `CovariateShift.tex:2511-2519`).
- **Issue**: The lemma claims that for every $r \in (0, \delta_n]$ there is a packing of the
  localized ellipse $\mathcal{E}(r)$ with $\log M = d(\delta_n) / 64$ and pairwise squared
  $\ell^2$ separation at least $r^2 / 4$. When $\delta_n^2 > \mu_0$, however, every
  $\theta \in \mathcal{E}(r)$ satisfies $\|\theta\|_2^2 \le \mu_0$, so any two points in
  $\mathcal{E}(r)$ have squared distance at most $4 \mu_0$. For $\mu_j = 2^{-(j+1)}$ and
  $r = \delta_n = 10$, every pair in $\mathcal{E}(r)$ has squared distance at most
  $2 < 25 = r^2 / 4$, so no packing with $\log M \ge d(\delta_n)/64$ exists.
- **Formal counterexample**:
  `Papers.arxiv_2205_02986.not_packing_lemma_unguarded_radius`
  (`Papers/arxiv_2205_02986/LowerBound.lean`).
- **Formalization**: Add the hypothesis $r^2 \le \mu_0$
  (`Papers.arxiv_2205_02986.exists_localizedEllipse_packing`).

### 3. Sample-size boundary $n \ge 2$ omitted in Theorem 6

- **Location**: Theorem 6 (`CovariateShift.tex:3428-3444`).
- **Issue**: The theorem requires $\lambda \ge c_1 \kappa^2 \log n / n$ without specifying
  $n \ge 2$. When $n = 1$, $\log 1 = 0$ vacates the lower bound on $\lambda$, allowing
  arbitrarily small $\lambda > 0$ and large $\|f^\star\|_{\mathcal{H}}$ to violate the expected
  squared $L^2(Q)$ bound for every choice of universal constants $c_1, c_2 > 0$.
- **Formal counterexample**:
  `Papers.arxiv_2205_02986.not_unweightedKRR_bounded_exp_n_eq_one`
  (`Papers/arxiv_2205_02986/ExpectationBounded.lean`).
- **Formalization**: Require $n \ge 2$ (`Papers.arxiv_2205_02986.unweightedKRR_bounded_exp`,
  `Papers.arxiv_2205_02986.unweightedKRR_bounded_exp_of_three_le`,
  `Papers.arxiv_2205_02986.unweightedKRR_bounded_exp_thirtytwo`).

### 4. Missing division by $B$ in the regularization parameter of Corollary 3

- **Location**: Corollary 3 (`CovariateShift.tex:3452-3467`, line 3465).
- **Issue**: Line 3465 specifies $\lambda = \delta_n^2$ rather than $\lambda = \delta_n^2 / B$.
  Because the bias term in Theorem 6 scales as $\lambda B \|f^\star\|_{\mathcal{H}}^2$,
  setting $\lambda = \delta_n^2$ introduces an extra factor of $B$: on a rank-one Mercer RKHS with
  large $B$ and $\delta_n^2 = \varepsilon \in (0, 1)$, the expected squared $L^2(Q)$ error stays at
  least $1/8$ while $C \inf_{\delta > 0}\{\delta^2 + \sigma^2 B d(\delta) \log n / n\} \le 1/16$
  for any $C, c > 0$.
- **Formal counterexample**:
  `Papers.arxiv_2205_02986.not_corKRR_bounded_exp_lambda_eq_delta_sq`
  (`Papers/arxiv_2205_02986/ExpectationBounded.lean`).
- **Formalization**: Set $\lambda = \delta_n^2 / B$ (with $n \ge 2$)
  (`Papers.arxiv_2205_02986.unweightedKRR_bounded_exp_cor` and
  `Papers.arxiv_2205_02986.unweightedKRR_bounded_exp_cor_of_fixedPoint`).

### 5. Missing $\sigma^2$ and $d(\delta_n)$ factors in Theorem 7

- **Location**: Theorem 7 (`CovariateShift.tex:3619-3637`, lines 3630-3635).
- **Issue**: The display in Theorem 7 omits the noise-variance factor $\sigma^2$
  inside the infimum (writing $\inf_{\delta > 0}\{\delta^2 + V^2 d(\delta) \log^3 n / n\}$), and
  line 3635 omits $d(\delta_n)$ in the fixed-point equation (though the proof on line 3648 writes
  $\delta^2 \asymp \sigma^2 V^2 \log^3(n) d(\delta) / n$). Without $\sigma^2$ in the infimum,
  choosing large Gaussian noise variance $\sigma^2 \ge 1$ on a rank-one Mercer RKHS with $P = Q$
  ($V^2 = 1$) forces expected squared $L^2(Q)$ error at least $4/9$ while the $\sigma^2$-less
  bound is at most $1/8$ for any $C, c > 0$.
- **Formal counterexample**:
  `Papers.arxiv_2205_02986.not_reweightedKRR_unbounded_exp_without_sigma_sq`
  (`Papers/arxiv_2205_02986/ExpectationUnbounded.lean`).
- **Formalization**: Include $\sigma^2$ inside the infimum and $d(\delta_n)$ in the fixed-point
  equation (with $n \ge 2$) (`Papers.arxiv_2205_02986.reweightedKRR_unbounded_exp` and
  `Papers.arxiv_2205_02986.reweightedKRR_unbounded_exp_of_fixedPoint`).

### 6. Variance scale $v$ written in place of uniform bound $b$ in Lemma 9

- **Location**: Lemma 9 (`CovariateShift.tex:3826-3833`).
- **Issue**: The denominator of Talagrand's / Bousquet's concentration inequality is written as
  $2(v^2 + 2 v \mathbb{E}[Z]) + 3 v t$ using $v = \sqrt{v^2}$ instead of the uniform envelope $b$
  (compare Klein–Rio [2005], cited immediately above on line 3824). On a two-point Bernoulli space
  with $p = 10^{-4}$, $n = 1$, $b = 100$, and $t = 99$, the variance $v^2 = 9999 / 10000 < 1$ is
  much smaller than $b$, violating the literal inequality.
- **Formal counterexample**:
  `Papers.arxiv_2205_02986.not_talagrand_variance_typo`
  (`Papers/arxiv_2205_02986/BoundedUpper.lean`).
- **Formalization**: Use the uniform envelope $b$ in the denominator
  $2(v^2 + 2 b \mathbb{E}[Z]) + 3 b t$
  (`Papers.arxiv_2205_02986.talagrand_empirical_process`).

## Source & Attribution

- **Title**: *Optimally tackling covariate shift in RKHS-based nonparametric regression*
- **Author(s)**: Cong Ma, Reese Pathak, Martin J. Wainwright
- **Copyright**: Copyright © 2023 Cong Ma, Reese Pathak, Martin J. Wainwright (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.02986 (`arXiv:2205.02986v2`); DOI: https://doi.org/10.1214/23-aos2268; The Annals of Statistics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes every theorem, corollary, and lemma of Cong Ma, Reese Pathak, and
Martin J. Wainwright, *Optimally tackling covariate shift in RKHS-based nonparametric regression*
(`CovariateShift.tex`, compiled lines 1–3843) inside
`namespace Papers.arxiv_2205_02986` across the modules in `Papers/arxiv_2205_02986/`.

Six minor source discrepancies were identified during formalization (missing eigenvalue cap $\mu_0$
in the minimax lower bound and its packing lemma, missing $n \ge 2$ boundary in the bounded-LR
expectation theorem, $\lambda = \delta_n^2$ instead of $\lambda = \delta_n^2 / B$ in the
regular-kernel expectation corollary, missing $\sigma^2$ and $d(\delta_n)$ factors in the
unbounded-LR expectation theorem, and $v$ written in place of $b$ in Talagrand's inequality). For
every discrepancy, a concrete counterexample to the literal statement and the amended
theorem (plus all downstream results) are proved under standard Lean axioms; see
[Formalization Notes](#formalization-notes).

Empirical and illustrative plots in the paper (Figures 1–2 and the schematic figure in Appendix B)
are visualization figures rather than mathematical claims and are not encoded as plotting scripts;
the underlying mathematical inequalities and separation lemmas are formalized in full.

## Module Map

### Paper Modules (`Papers/arxiv_2205_02986/`)

- `Setup.lean`: Target $L^2(Q)$ prediction error (`l2ErrorSq`), source-target likelihood ratios
  (`HasLikelihoodRatio`, `IsBoundedLR`, `IsMomentBoundedLR`, `truncatedLR`), sub-Gaussian noise
  kernels (`IsSubgaussianNoiseKernel`, `sampleMeasure`), RKHS estimators (`unweightedKRR`,
  `untruncatedReweightedKRR`, `reweightedKRR`, `IsConstrainedERM`), and kernel/eigenfunction
  boundedness (`IsKappaBoundedKernel`, `IsEigenfunBounded`).
- `MercerRKHS.lean`: Mercer eigen-expansions (`MercerRKHS`), target covariance operator and
  Parseval identities, canonical `MercerSystem` / `MercerSpace` construction, and a nontrivial
  covariate-shift witness (`exists_covariateShift_mercerRKHS_witness`).
- `BoundedUpper.lean`: Operator Bernstein (`operator_bernstein`), Bousquet/Talagrand concentration
  (`talagrand_empirical_process` and counterexample `not_talagrand_variance_typo`), covariance
  domination (`lemBasicCov`), high-probability upper bounds for unweighted KRR under bounded
  (`unweightedKRR_bounded_upper`, `unweightedKRR_bounded_regular`,
  `unweightedKRR_bounded_finiteRank`, `unweightedKRR_bounded_polyDecay`) and moment-bounded
  (`unweightedKRR_momentBounded_upper`) likelihood ratios.
- `LowerBound.lean`: Localized-ellipse packing (`exists_localizedEllipse_packing` and counterexample
  `not_packing_lemma_unguarded_radius`), KL divergence control (`klDiv_obsSampleMeasure`), and Fano
  minimax lower bounds (`minimaxRisk_lower_bound`, `minimax_lower_bound`,
  `minimax_lower_bound_regular`, `minimax_lower_bound_finiteRank`, `minimax_lower_bound_polyDecay`,
  and counterexample `not_minimax_lower_bound_unguarded`).
- `ReweightedLocalization.lean`, `ReweightedTermTwoMean.lean`, `ReweightedTermTwo.lean`,
  `ReweightedKeyLemma.lean`, `ReweightedKRR.lean`: Localized shifted balls, elementary bounds
  (`abs_apply_le_sqrt_ten_mul_kernelComplexity`), symmetrization and Talagrand empirical-process
  bounds (`termTwoA_le`, `termTwoB_expectation_le`, `termTwoB_le`, `termTwo_le`), key event lemma
  (`reweighted_key_lemma`, `reweighted_key_lemma_all_noise`), and truncated likelihood-reweighted
  KRR bounds (`reweightedKRR_upper`, `reweightedKRR_all_noise`, `reweightedKRR_regular`,
  `reweightedKRR_finiteRank`, `reweightedKRR_polyDecay`).
- `ConstrainedModel.lean`, `ConstrainedCov.lean`, `ConstrainedAux.lean`,
  `ConstrainedERMKeyFun.lean`, `ConstrainedERM.lean`: Hard covariate-shift model for constrained
  ERM, empirical covariance concentration (`goodEventErm`, `constrainedGoodCovEvent`), effective
  dimension and second-moment lemmas (`constrained_effective_dimension`,
  `constrained_second_moment`), one-dimensional separation (`constrained_keyFun_inf_value`,
  `constrained_keyFun_impossible_set`), measurable constrained ERM existence
  (`exists_measurable_isConstrainedERM`), and sub-optimality (`constrainedERM_lower_bound`).
- `ExpectationMoments.lean`, `ExpectationBounded.lean`, `ExpectationUnbounded.lean`: Risk
  measurability and integrability, bias-variance decomposition, and expectation bounds for bounded
  (`unweightedKRR_bounded_exp`, `unweightedKRR_bounded_exp_cor`, counterexamples
  `not_unweightedKRR_bounded_exp_n_eq_one` and `not_corKRR_bounded_exp_lambda_eq_delta_sq`) and
  unbounded (`reweightedKRR_unbounded_exp`, counterexample
  `not_reweightedKRR_unbounded_exp_without_sigma_sq`) likelihood ratios.

### Shared Reusable Foundations (`PaperLib/`)

- `PaperLib.Analysis.InnerProductSpace.LoewnerOrder`: Loewner order, operator monotonicity,
  conjugation, and trace bounds for self-adjoint operators on Hilbert spaces.
- `PaperLib.Analysis.PositiveDefinite.WeightedKernelRidge`: Weighted empirical covariance
  operators, weighted KRR normal equations, and regular Mercer eigenvalue complexity API.
- `PaperLib.InformationTheory.Coding.SpherePacking`, `PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds`,
  `PaperLib.InformationTheory.KullbackLeibler.Gaussian`, and
  `PaperLib.Statistics.HighDimensional.MinimaxRisk`: Packing, KL divergence, and Le Cam / Fano
  minimax risk lower bounds.
- `PaperLib.Probability.Concentration.MatrixBernstein.Operator`,
  `PaperLib.Probability.Concentration.SubgaussianQuadraticForm`,
  `PaperLib.Probability.Concentration.HansonWright.Basic`,
  `PaperLib.Probability.Concentration.Bennett`, `PaperLib.Probability.Concentration.SubGamma`, and
  `PaperLib.Probability.EmpiricalProcess.Bousquet`: Operator Bernstein (Minsker), Hanson–Wright,
  Bennett, sub-gamma, and Klein–Rio / Bousquet empirical-process concentration inequalities.

## Theorem Correspondence

| Paper Claim (`CovariateShift.tex`) | Lean Declaration (`Papers.arxiv_2205_02986.*`) | Notes |
| --- | --- | --- |
| Theorem 1 (L822–838) | `unweightedKRR_bounded_upper`, `unweightedKRR_bounded_regular` | High-probability unweighted KRR upper bound (bounded LR) |
| Corollary 1 (L928–957) | `unweightedKRR_bounded_finiteRank`, `unweightedKRR_bounded_polyDecay` | Finite-rank and polynomial-decay rates |
| Theorem 2 (L1022–1035) | `minimaxRisk_lower_bound`, `minimax_lower_bound`, `minimax_lower_bound_finiteRank`, `minimax_lower_bound_polyDecay` | Repaired with $\mu_0$ cap; counterexample `not_minimax_lower_bound_unguarded` (Formalization Notes #1) |
| Theorem 3 (L1112–1124) | `constrainedERM_lower_bound`, `constrainedERM_witness_lower_bound` | Sub-optimality of constrained ERM |
| Theorem 4 (L1374–1394) | `reweightedKRR_upper`, `reweightedKRR_regular` | Truncated LR-reweighted KRR high-probability bound |
| Corollary 2 (L1424–1448) | `reweightedKRR_finiteRank`, `reweightedKRR_polyDecay` | Finite-rank and polynomial-decay rates for reweighted KRR |
| Lemma 1 (L1532–1550) | `lemBasicCov`, `targetCovOp_le_covOp_of_isBoundedLR`, `measureReal_goodEventBounded_ge` | Deterministic and high-probability covariance domination |
| Lemma 2 (L1875–1885) | `reweighted_key_lemma`, `reweighted_key_lemma_all_noise` | Localized uniform empirical-to-population control |
| Lemma 3 (Packing Lemma, App. A, L2511–2519) | `exists_localizedEllipse_packing` | Repaired with $r^2 \le \mu_0$; counterexample `not_packing_lemma_unguarded_radius` (Formalization Notes #2) |
| Lemma 4 (L2720–2728) | `constrained_keyFun_inf_value`, `constrained_keyFun_inf_value_goodEvent` | Upper bound on minimal empirical objective |
| Lemma 5 (L2735–2747) | `constrained_keyFun_impossible_set`, `constrained_keyFun_impossible_set_goodEvent` | Separation of objective near $\theta_1^\star$ |
| Lemma 6 (L2768–2779) | `constrained_effective_dimension` | Effective dimension bound for constrained model |
| Lemma 7 (L3025–3032) | `constrained_second_moment` | Noise-weighted second-moment concentration |
| Theorem 5 (L3385–3396) | `reweightedKRR_all_noise` | General noise-level reweighted KRR bound |
| Theorem 6 (L3428–3444) | `unweightedKRR_bounded_exp`, `unweightedKRR_bounded_exp_thirtytwo` | Repaired with $n \ge 2$; counterexample `not_unweightedKRR_bounded_exp_n_eq_one` (Formalization Notes #3) |
| Corollary 3 (L3452–3467) | `unweightedKRR_bounded_exp_cor`, `unweightedKRR_bounded_exp_cor_of_fixedPoint` | Repaired with $\lambda = \delta_n^2 / B$; counterexample `not_corKRR_bounded_exp_lambda_eq_delta_sq` (Formalization Notes #4) |
| Theorem 7 (L3619–3637) | `reweightedKRR_unbounded_exp`, `reweightedKRR_unbounded_exp_of_fixedPoint` | Repaired with $\sigma^2$ and $d(\delta_n)$; counterexample `not_reweightedKRR_unbounded_exp_without_sigma_sq` (Formalization Notes #5) |
| Theorem 8 (L3695–3708) | `unweightedKRR_momentBounded_upper` | Unweighted KRR under moment-bounded likelihood ratios |
| Lemma 8 (L3799–3813) | `operator_bernstein` | Self-adjoint operator Bernstein inequality |
| Lemma 9 (L3826–3833) | `talagrand_empirical_process` | Repaired with envelope $b$; counterexample `not_talagrand_variance_typo` (Formalization Notes #6) |
