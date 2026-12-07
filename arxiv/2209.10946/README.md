# Cooperative HARQ-IR over Time-Correlated Nakagami Fading Channels (`arXiv:2209.10946v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zheng Shi, Haichuan Ding, Shaodan Ma, Kam-Weng Tam, and Su Pan,
*Inverse Moment Matching Based Analysis of Cooperative HARQ-IR over Time-Correlated Nakagami
Fading Channels* (`arXiv:2209.10946v2`, compiled source `TVT_round2.tex`).

## Overview

This package formalizes the full mathematical analysis of cooperative hybrid automatic repeat
request with incremental redundancy (HARQ-IR) over time-correlated Nakagami-$m$ fading channels:

- **Channel & protocol model (§§II–III)**: baseband signal and instantaneous SNR definitions,
  Beaulieu–Xie multivariate correlated Nakagami-$m$ and Gamma fading laws, total-probability
  cooperative outage decomposition, shifted-SNR product CDF reformulations, and continuity of
  outage probability in the transmission rate $\mathcal{R}$.
- **Moment divergence (Appendix A)**: finiteness of all positive integer moments of shifted-SNR
  products $Y_K^D$, $Y_r^R$, and $Y_{K,r}^D$, together with ratio divergence of the moment series
  and non-integrability of $\exp(s Y_K^D)$ for $s > 0$ when $K > 1$ (and integrability for $s \le 0$).
- **Inverse moment matching (§III-A, Appendices B–G)**: inverse moments $\alpha_n$ and their
  confluent Lauricella $\Psi_2^{(K)}$ generalized Gaussian quadrature form, Property 1,
  Lemma 1 (Govindarajulu uniqueness), Theorem 1 uniqueness, Theorem 2 recursive Hankel-orthogonal
  expansion, Remark 1 orthonormality, lognormal base density and inverse moments, Meijer-$G$
  log-mean, bivariate $\Psi_2^{(2)}$ log-variance, closed-form lognormal orthonormal coefficients,
  and weighted lognormal CDF mixture.
- **Approximation degree selection (§III-B)**: Euler-function product bounds, exponential decay of
  orthonormal coordinates $|\eta_N| \le A (N+1) \varsigma^{-N/2}$, $L^2(F_b)$ Parseval NMSE
  identity, geometric tail upper bound, and Lambert $W_{-1}$ degree threshold $\bar{N}$.
- **Diversity order & optimal rate selection (§§IV, V-B)**: equal-SNR outage sandwich bounds,
  Theorem 3 confluent Lauricella $\Phi_2^{(M)}$ CDF of correlated Gamma sums, full diversity order
  $d = Mm$ under time-correlated fading, quasi-static diversity ($m$ for $M = 1$ and $2m$ for
  $M > 1$), and continuity, existence, and monotonicity of the outage-constrained optimal
  long-term average throughput (LTAT). Section V-A and Figures 2–8 consist of Monte-Carlo
  numerical verification plots and carry no additional theorem obligations.

## Structure

All paper declarations live inside `namespace Papers.arxiv_2209_10946` and are re-exported by
`Papers/arxiv-2209.10946.lean`:

| Module | Paper Coverage |
| --- | --- |
| `Papers/arxiv-2209.10946/ChannelModel.lean` | §II Eqs. (1)–(8), §III Eqs. (9)–(13) |
| `Papers/arxiv-2209.10946/MomentDivergence.lean` | Appendix A Eqs. (62)–(68) (MGF divergence and positive moments) |
| `Papers/arxiv-2209.10946/OutageRepresentation.lean` | §III Eqs. (11)–(15) (CDF reformulations & rate continuity) |
| `Papers/arxiv-2209.10946/LauricellaPsi2.lean` | §III-A, Appendices B & F (Lauricella $\Psi_2^{(n)}$ series & Gamma-weighted ${}_0F_1$ integral) |
| `Papers/arxiv-2209.10946/InverseMomentMatching.lean` | §III-A Eqs. (16)–(30), Property 1, Lemma 1, Theorems 1–2, Remark 1, Appendices B–E |
| `Papers/arxiv-2209.10946/LognormalApproximation.lean` | §III-A Eqs. (31)–(42), Appendices F–G |
| `Papers/arxiv-2209.10946/DegreeSelection.lean` | §III-B Eqs. (43)–(50) (coordinate decay, Parseval NMSE, Lambert $W_{-1}$ threshold) |
| `Papers/arxiv-2209.10946/DiversityAndRate.lean` | §IV Eqs. (51)–(59), Theorem 3, quasi-static diversity, §V-B Eqs. (60)–(61) LTAT optimization |
| `Papers/arxiv-2209.10946/Counterexamples.lean` | Concrete genuine-carrier counterexamples for the formalization notes below |

Paper-independent mathematical prerequisites were added as reusable `PaperLib` leaf modules
(in addition to reusing `PaperLib/Analysis/SpecialFunctions/MeijerG/Basic.lean` for the
Meijer-$G$ representation of $\mathbb{E}[\ln(1 + \gamma)]$):

- `PaperLib/Probability/Moments/InverseMoment.lean` — inverse-moment uniqueness, Hankel
  positive-definiteness, recursive Schur-complement orthogonal expansions, and lognormal Hankel
  determinants.
- `PaperLib/Analysis/SpecialFunctions/Hypergeometric/LauricellaConfluent.lean` — confluent
  Lauricella function $\Phi_2^{(n)}$, half-line Laplace uniqueness, and exact density/CDF of
  finite independent Gamma convolutions.
- `PaperLib/Probability/Distributions/CorrelatedGamma.lean` — Beaulieu–Xie multivariate
  correlated Gamma measure, marginal laws, Laplace transform, and correlation structure.
- `PaperLib/Probability/Distributions/CorrelatedNakagami.lean` — Beaulieu–Xie multivariate
  correlated Nakagami-$m$ density and power-variable pushforward to correlated Gamma.

## Main Results

- **Total-probability outage & CDF representation (§III)**:
  `Papers.arxiv_2209_10946.outageProb_eq_sum`,
  `Papers.arxiv_2209_10946.condOutageProb_eq_cdf_coopShiftedSNRProd`,
  `Papers.arxiv_2209_10946.broadcastProb_eq_sub`,
  `Papers.arxiv_2209_10946.broadcastProb_eq_last`,
  `Papers.arxiv_2209_10946.outageProb_continuous`.
- **Nonexistence of MGF for $K > 1$ (Appendix A)**:
  `Papers.arxiv_2209_10946.integrable_pow_shiftedSNRProd`,
  `Papers.arxiv_2209_10946.not_summable_rawMoment_series`,
  `Papers.arxiv_2209_10946.not_integrable_exp_mul_shiftedSNRProd`,
  `Papers.arxiv_2209_10946.not_integrable_exp_mul_relayShiftedSNRProd`,
  `Papers.arxiv_2209_10946.not_integrable_exp_mul_coopShiftedSNRProd`.
- **Property 1 (label `inverse_moment`, `TVT_round2.tex:268`)**:
  `Papers.arxiv_2209_10946.invMoment_pos`,
  `Papers.arxiv_2209_10946.invMoment_le_one`,
  `Papers.arxiv_2209_10946.invMoment_strictAnti`,
  `Papers.arxiv_2209_10946.invMoment_tendsto_zero`,
  `Papers.arxiv_2209_10946.summable_abs_invMoment_mul_pow_div_factorial`.
- **Lemma 1 (label `lem:serie_con_unique`, `TVT_round2.tex:283`)**:
  `Papers.arxiv_2209_10946.measure_eq_of_eq_invMoment`,
  `Papers.arxiv_2209_10946.cdf_eq_of_eq_invMoment`.
- **Theorem 1 (label `the:inverse_mom_based1`, `TVT_round2.tex:288`)**:
  `Papers.arxiv_2209_10946.invMoment_eq_reciprocal_moment`,
  `Papers.arxiv_2209_10946.inverseMoment_series_unique_law`.
- **Theorem 2 (label `theorem:recur_coeff`, `TVT_round2.tex:332`) & Remark 1 (label `rem:orth`, `TVT_round2.tex:371`)**:
  `Papers.arxiv_2209_10946.inv_hankelInvMomentMatrix_succ`,
  `Papers.arxiv_2209_10946.approxPDF_eq_sum_ortho`,
  `Papers.arxiv_2209_10946.integral_inv_pow_approxPDF_eq`,
  `Papers.arxiv_2209_10946.orthonormal_invPoly`.
- **Lognormal approximation & closed-form moments (§III-A, Appendices F–G)**:
  `Papers.arxiv_2209_10946.logShiftedSNRMean_eq_sum_meijerG`,
  `Papers.arxiv_2209_10946.logShiftedSNRVar_eq_sum_var_add_two_cov`,
  `Papers.arxiv_2209_10946.bivariateLogQuadApprox_eq_humbertPsi2`,
  `Papers.arxiv_2209_10946.logNormalOrthoCoeff_eq`,
  `Papers.arxiv_2209_10946.integral_logNormalApproxPDF_Ioc_eq_cdf`,
  `Papers.arxiv_2209_10946.sum_logNormalApproxWeight_eq_one`,
  `Papers.arxiv_2209_10946.mean_log_coopShiftedSNRProd_eq_add`,
  `Papers.arxiv_2209_10946.var_log_coopShiftedSNRProd_eq_add`.
- **Approximation degree selection (§III-B)**:
  `Papers.arxiv_2209_10946.abs_orthoCoord_invMoment_le`,
  `Papers.arxiv_2209_10946.l2_dist_sq_eq_tailNMSE_of_mem_span`,
  `Papers.arxiv_2209_10946.tailNMSE_invMoment_le_nmseBound`,
  `Papers.arxiv_2209_10946.tailNMSE_invMoment_le_of_ge_threshold`,
  `Papers.arxiv_2209_10946.approxDegreeThreshold_antitone`.
- **Theorem 3 (label `theorem:CDF`, `TVT_round2.tex:586`), diversity order, & LTAT (§§IV, V-B)**:
  `Papers.arxiv_2209_10946.cdf_coopSNRSum_eq_lauricellaPhi2`,
  `Papers.arxiv_2209_10946.tendsto_diversityOrder_eq_mul`,
  `Papers.arxiv_2209_10946.tendsto_quasiStaticDiversity_one`,
  `Papers.arxiv_2209_10946.tendsto_quasiStaticDiversity_gt_one`,
  `Papers.arxiv_2209_10946.exists_max_ltat_of_outage_constraint`,
  `Papers.arxiv_2209_10946.optimalLTAT_mono`.

## Formalization Notes

During formalization of `TVT_round2.tex` (`arXiv:2209.10946v2`),
six minor mathematical discrepancies in intermediate formulas or boundary conditions were
identified, verified with concrete counterexamples in `Papers/arxiv-2209.10946/Counterexamples.lean`
under standard Lean axioms, and sharply repaired so that all downstream results hold:

1. **Boundary rate $\mathcal{R} = 0$ in Eq. (15) (label `eqn:out_rel_def_1`, `TVT_round2.tex:230-237`, `arXiv:2209.10946v2`)**:
   With the paper's convention $Y_0^R \triangleq 0$, at $\mathcal{R} = 0$ we have
   $\Pr(Y_0^R < 2^0) = \Pr(0 < 1) = 1$, whereas $\Pr(I_0^R < 0) = \Pr(0 < 0) = 0$. This is
   demonstrated on valid `bealieuGammaMeasure` laws in
   `Papers.arxiv_2209_10946.broadcastProb_zero_rate_ne_last` and
   `Papers.arxiv_2209_10946.broadcastProb_zero_rate_ne_sub`. Requiring $\mathcal{R} > 0$
   restores the exact identities in `Papers.arxiv_2209_10946.broadcastProb_eq_sub` and
   `Papers.arxiv_2209_10946.broadcastProb_eq_last`.
2. **Sign of the MGF argument $s$ in Appendix A (label `eqn:series_conve`, `TVT_round2.tex:749-758`, `arXiv:2209.10946v2`)**:
   The text writes that the MGF $\mathcal{M}_{Y_K^D}(s)$ diverges for "any $s$". For $s \le 0$,
   since $Y_K^D \ge 1 > 0$ a.s., $\exp(s Y_K^D) \in (0, 1]$ is integrable and the lower-bound term
   $a_n$ can be negative (`Papers.arxiv_2209_10946.integrable_exp_neg_one_mul_shiftedSNRProd`,
   `Papers.arxiv_2209_10946.mgfLowerTerm_neg_one_lt_zero`). The formal power series diverges for
   every $s \ne 0$ (`Papers.arxiv_2209_10946.not_summable_rawMoment_series`) and the expectation
   diverges for all $s > 0$ when $K > 1$ (`Papers.arxiv_2209_10946.not_integrable_exp_mul_shiftedSNRProd`),
   which suffices for the nonexistence of the MGF in a neighborhood of $0$.
3. **Prefactor $\Gamma(m)$ vs. $\Gamma^K(m)$ in Appendix B Eq. (72) and §III-A Eq. (16) (labels `eqn_use_int` at `TVT_round2.tex:784-789` and `eqn_inv_mom_def` at `TVT_round2.tex:263-266`, `arXiv:2209.10946v2`)**:
   The Gamma-weighted product integral
   $\int_0^\infty t^{m-1} e^{-t} \prod_{l=1}^K {}_0F_1(; m; \varpi_l \zeta_{p_l} t)\,dt$
   equals $\Gamma(m)\Psi_2^{(K)}(m; m, \dots, m; \varpi_1\zeta_{p_1}, \dots, \varpi_K\zeta_{p_K})$
   rather than $\Gamma^K(m)\Psi_2^{(K)}(\dots)$, as witnessed at $m = 3, K = 2$ by
   `Papers.arxiv_2209_10946.integral_rpow_exp_prod_0F1_ne_gamma_pow` and
   `Papers.arxiv_2209_10946.gamma_mul_invMomentQuadApprox_ne`. Cancelling $\Gamma(m)$ against
   $\Gamma^{K+1}(m)$ leaves $\Gamma^K(m)$ in the denominator of
   `Papers.arxiv_2209_10946.invMomentQuadApprox` (proved in
   `Papers.arxiv_2209_10946.invMomentQuadApprox_eq_integral`).
4. **Spurious $\exp(m/\Omega'_{SD,l})$ and $\Gamma(m)$ factors in Appendix F Eqs. (95), (98) and §III-A Eq. (33) (labels `eqn_exp_log_xl` at `TVT_round2.tex:394,1045` and `eqn_exp_log_log_fur` at `TVT_round2.tex:396,1069`, `arXiv:2209.10946v2`)**:
   Under the change of variable $t = m\gamma_{SD,l}/\Omega'_{SD,l}$, the exact second log-moment is
   $\Gamma(m)^{-1}\int_0^\infty t^{m-1} e^{-t} \ln^2(1 + \frac{\Omega'_{SD,l}}{m} t)\,dt$ without
   the extra $\exp(m/\Omega'_{SD,l})$ factor (`Papers.arxiv_2209_10946.second_log_moment_prefactor_ne`,
   repaired in `Papers.arxiv_2209_10946.integral_sq_log_one_add_gammaMeasure`). Likewise, using
   the exact $\Gamma(m)\Psi_2^{(2)}$ integral in the bivariate quadrature leaves $\Gamma^2(m)$
   rather than $\Gamma(m)$ in the denominator (`Papers.arxiv_2209_10946.inv_gamma_ne_inv_gamma_sq`,
   repaired in `Papers.arxiv_2209_10946.bivariateLogQuadApprox_eq_integral` and
   `Papers.arxiv_2209_10946.bivariateLogQuadApprox_eq_humbertPsi2`).
5. **Missing $\varsigma$ factor in the inline definition of $B$ (`TVT_round2.tex:484`, following Eq. (46) label `eqn:epsilon_sq_der_upp`, `arXiv:2209.10946v2`)**:
   Line 481 correctly derives the middle term $2/(1 - \varsigma^{-1})$ inside the upper-bound
   constant, whereas line 484 writes $2\varsigma^{-1}/(1 - \varsigma^{-1})$, which is strictly
   smaller for $\varsigma > 1$ (`Papers.arxiv_2209_10946.degreeSelection_prefactor_lt_upper_bound`).
   Using the exact constant from line 481 (`Papers.arxiv_2209_10946.nmseBoundConst`) proves the
   NMSE upper bound and Lambert $W_{-1}$ degree threshold in
   `Papers.arxiv_2209_10946.tailNMSE_invMoment_le_nmseBound` and
   `Papers.arxiv_2209_10946.tailNMSE_invMoment_le_of_ge_threshold`.
6. **Exact power-series existence vs. uniqueness in Theorem 1 (label `the:inverse_mom_based1`, `TVT_round2.tex:288-297`, `arXiv:2209.10946v2`)**:
   Since $Y_K^D > 1$ a.s. when $1 \le K \le M$, no strictly positive base density $f_b > 0$ on
   $(0, \infty)$ (such as the lognormal base density of Eq. (31)) multiplied by an inverse-power
   series $\sum_{l=0}^\infty \xi_l y^{-l}$ converging absolutely at any $y_0 \in (0, 1)$ can
   represent the exact density of $Y_K^D$: vanishing a.e. on $(y_0, 1)$ forces the analytic series
   to vanish identically (`Papers.arxiv_2209_10946.not_exists_analytic_invPow_series_eq_shiftedSNRProd_density`).
   The uniqueness half of Theorem 1—that any valid inverse-moment-matching density uniquely
   determines the law and CDF of $Y_K^D$—is proved unconditionally in
   `Papers.arxiv_2209_10946.shiftedSNRProd_law_unique_of_invMoment` and
   `Papers.arxiv_2209_10946.inverseMoment_series_unique_law`, and all downstream truncated
   orthogonal approximations (Theorem 2, Remark 1, Eqs. (31)–(50)) hold without relying on exact
   infinite-series existence.

## Source & Attribution

- **Title**: *Inverse Moment Matching Based Analysis of Cooperative HARQ-IR over Time-Correlated Nakagami Fading Channels*
- **Author(s)**: Zheng Shi, Haichuan Ding, Shaodan Ma, Kam-Weng Tam, Su Pan
- **Copyright**: Copyright © 2022 Zheng Shi, Haichuan Ding, Shaodan Ma, Kam-Weng Tam, Su Pan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.10946 (`arXiv:2209.10946v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this companion `README.md` (including `## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
