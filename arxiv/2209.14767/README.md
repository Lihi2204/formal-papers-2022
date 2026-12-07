# Analysis of HARQ-IR over Time-Correlated Rayleigh Fading Channels

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zheng Shi, Haichuan Ding, Shaodan Ma, and Kam-Weng Tam, *Analysis of HARQ-IR over Time-Correlated Rayleigh Fading Channels* (`arXiv:2209.14767v1`), compiled under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.

## Source & Attribution

- **Title**: *Analysis of HARQ-IR over Time-Correlated Rayleigh Fading Channels*
- **Author(s)**: Zheng Shi, Haichuan Ding, Shaodan Ma, Kam-Weng Tam
- **Copyright**: Copyright © 2022 Zheng Shi, Haichuan Ding, Shaodan Ma, Kam-Weng Tam (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.14767 (`arXiv:2209.14767v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all mathematical models, analytical derivations, theorem/property statements, and appendices in `gamma_based_approximation.tex` (`arXiv:2209.14767v1`) under standard Lean axioms:

- **HARQ-IR channel model, correlation structure, and performance metrics (§II, §III-A, §V-B–C)**: correlated multivariate Rayleigh fading amplitudes (`rayleighChannelLaw`), received block-fading SNR (`receivedSignal_snr_eq`, `snrLaw`, Beaulieu–Hemachandra joint PDF `snrPDFReal_eq_beaulieu`), Pearson squared-amplitude correlation $\rho_{k,l} = \lambda_k^2\lambda_l^2$ for $k \ne l$ (`timeCorrCoeff_eq_of_ne`) and diagonal counterexample $\rho_{k,k} = 1$ (`not_eqn_cor_fa_diag`), accumulated mutual information $I_K^{IR}$, outage probability (`outageProb_eq_cdf`, `outageProb_lt_one`), average number of transmissions (`avgTransmissions`), `M = 1, 2` correlation invariance (`avgTransmissions_finOne_eq_one`, `avgTransmissions_finTwo_indep_lam`), LTAT, and optimal rate-design formulations (`isFeasibleRate`, `optimalLTAT`, `not_eqn_op2_min`).
- **Moments of accumulated mutual information and Gauss–Laguerre quadrature (§III-B, Appendix A)**: integrability and strict positive variance of `accumMutualInfoMoment` (`integrable_accumMutualInfo_pow`, `accumMutualInfo_variance_pos`), exact PDF, Beaulieu, and multinomial–Laplace integral identities (`accumMutualInfoMoment_eq_integral_pdf`, `accumMutualInfoMoment_eq_beaulieu_integral`, `accumMutualInfoMoment_eq_multinomial_beaulieu`, `accumMutualInfoMoment_eq_multinomial_laplace`), the Laplace transform of $\prod_l {}_0F_1(;1;a_l z)$ in terms of Lauricella's $\Psi_2^{(K)}$ (`prod_hypergeometric0F1_laplace_eq_lauricellaPsi2`), the $N_Q$-point Gauss–Laguerre approximation `gaussLaguerreMomentApprox`, and exact `i = 0` and `K = 1` evaluations. (As in the source paper, `gaussLaguerreMomentApprox` is an explicit analytical approximation rather than an asymptotic convergence theorem.)
- **Orthogonal polynomial fitting, KKT optimality, Property 1, and minimal MSE (§III-B, §III-C-2, Appendices B–C)**: positive definiteness and invertibility of the Gram matrix `A` (`gramMatrixA_posDef`, `gramMatrixA_invertible`), uniqueness and optimality of the KKT solution (`kktOptimalEta_satisfies_kkt`, `mseObj_kktOptimalEta_le`), **Property 1** establishing uniqueness of the optimal polynomial and invariance of the minimal MSE across orthogonalizing measures (`optimalPoly_unique_and_minQuadFit_eq`, `optimalPoly_unique_and_minMSE_eq`), diagonalization under $d\mu = \varphi\,dx$, three-term recurrence formulas, minimal MSE monotonicity (`minMSE_antitone`), and MSE reduction `mseReduction`.
- **Moment-matched Gamma basis, mixture CDF expansion, and $L^2(\varphi)$ integrability (§III-B, §III-C)**: admissibility of the moment-matched Gamma weight `gammaBasisPDF` (`hasPositivePolyWeight_gammaBasisPDF`), closed-form Gamma-mixture CDF expansion $\sum_{i=0}^N \kappa_i W_i(x)$ (`approxMutualInfoCDF_eq_sum_kappa_mul_W`) with weight conservation $\sum_{i=0}^N \kappa_i = 1$ (`sum_gammaMixWeight_eq_one`), vanishing $\Delta_1 = \Delta_2 = 0$ (`gammaMseReduction_one_eq_zero`, `gammaMseReduction_two_eq_zero`), adaptive degree selection (`selectedPolyDegree_stopping`), and an exact $K = 1$ analysis (`GammaL2Witness.lean`) characterizing $\psi \in L^2(\varphi)$ via $\zeta < 2$ vs. $2 \le \zeta$, with a concrete `μ₀ = 1 / 20` non-vacuity witness (`witness_minMSE_and_property1_inhabited`) and `μ₀ = 2^{100}` divergence witness (`exists_finOne_two_le_gammaShape`). (The quadratic objective and KKT minimization hold unconditionally for all valid channels even when $\int_0^\infty \varphi\psi^2 = \infty$.)
- **Full diversity order under partial correlation and fully correlated collapse (§IV, Theorem 1, Remark 1)**: AM-GM / Jensen mutual-information bounds and outage probability sandwich (`outageProb_sandwich`), **Theorem 1** expressing the CDF of $Y = \sum_{l=1}^M \gamma_l$ via $\Phi_2^{(M)}$ (`sumSnrCdf_eq_lauricellaPhi2`), high-SNR limits proving full diversity order $d = M$ (`diversityOrder_eq_M`) and slowly varying prefactor (`outageProb_asymp_factor`), and **Remark 1** proving collapse to $d = 1$ under fully correlated Rayleigh fading (`fullyCorrelatedOutageProb_eq`, `fullyCorrelated_diversityOrder_eq_one`).

Empirical Monte-Carlo simulations and plots in Section V (Figures 3–8) are numerical evaluations outside the scope of symbolic theorem proving; the analytical claims in Section V (`M = 1, 2` correlation independence and the Section V-C optimal rate design problem) are formalized in full.

## Modules

- [`Papers/arxiv-2209.14767.lean`](Papers/arxiv_2209_14767/): Top-level module re-exporting all six formalized submodules.
- [`Papers/arxiv-2209.14767/ChannelModel.lean`](Papers/arxiv_2209_14767/ChannelModel.lean): Multivariate correlated Rayleigh channel model, received SNR law, correlation coefficients, HARQ-IR outage/LTAT metrics, `M = 1, 2` invariance, moments, and `eqn_cor_fa` / `eqn_op2` counterexamples.
- [`Papers/arxiv-2209.14767/MomentsAndQuadrature.lean`](Papers/arxiv_2209_14767/MomentsAndQuadrature.lean): Multinomial–Laplace moment derivations (Appendix A), Lauricella $\Psi_2^{(K)}$ Laplace identity, and Gauss–Laguerre quadrature moment approximation.
- [`Papers/arxiv-2209.14767/OrthogonalPolyFit.lean`](Papers/arxiv_2209_14767/OrthogonalPolyFit.lean): Gram matrix positive definiteness (Appendix B), KKT optimality, Property 1 measure invariance (Appendix C), $d\mu = \varphi\,dx$ diagonalization, three-term recurrences, and minimal MSE monotonicity.
- [`Papers/arxiv-2209.14767/GammaApproximation.lean`](Papers/arxiv_2209_14767/GammaApproximation.lean): Moment-matched Gamma basis, Gamma-mixture CDF expansion, weight conservation, $\Delta_1 = \Delta_2 = 0$, adaptive degree selection, approximated LTAT design, and `eqn:vec_b_rew1` counterexample.
- [`Papers/arxiv-2209.14767/GammaL2Witness.lean`](Papers/arxiv_2209_14767/GammaL2Witness.lean): Exact $K = 1$ density, $\zeta < 2$ vs. $2 \le \zeta$ $L^2(\varphi)$ integrability dichotomy, concrete `μ₀ = 1 / 20` joint non-vacuity witness, and `μ₀ = 2^{100}` high-SNR boundary witness.
- [`Papers/arxiv-2209.14767/DiversityOrder.lean`](Papers/arxiv_2209_14767/DiversityOrder.lean): Theorem 1 ($\Phi_2^{(M)}$ CDF of correlated exponential sums), outage probability sandwich, full diversity order $d = M$, and Remark 1 fully correlated collapse $d = 1$.
- [Formalization Notes](#formalization-notes): Formalization notes and verified counterexamples for statement discrepancies in `gamma_based_approximation.tex` (`arXiv:2209.14767v1`).

## Formalization Notes

This document records statement discrepancies and typographical notes identified while formalizing
Zheng Shi, Haichuan Ding, Shaodan Ma, and Kam-Weng Tam, *Analysis of HARQ-IR over Time-Correlated
Rayleigh Fading Channels* (`gamma_based_approximation.tex`,
`arXiv:2209.14767v1`), together with their repairs and Lean 4 counterexamples in
`Papers.arxiv_2209_14767`.

### 1. Diagonal Entry of Squared-Amplitude Time Correlation (Section II-B, `eqn_cor_fa`, lines 85–89)

- **Printed statement**:
  $$\rho_{k,l} = \frac{\mathrm{E}(|h_k|^2 |h_l|^2) - \mathrm{E}(|h_k|^2)\mathrm{E}(|h_l|^2)}{\sqrt{\mathrm{Var}(|h_k|^2)\mathrm{Var}(|h_l|^2)}} = \lambda_k^2 \lambda_l^2 < 1, \quad k, l \in [1, K].$$
- **Discrepancy**: For distinct rounds $k \ne l$, the generalized multivariate Rayleigh model (Section II-B, `eqn_corr_rayleigh`) with $|\lambda_j| < 1$ indeed has Pearson squared-amplitude correlation $\rho_{k,l} = \lambda_k^2 \lambda_l^2 < 1$. On the diagonal $k = l$, however, the Pearson correlation of $|h_k|^2$ with itself equals $\mathrm{Var}(|h_k|^2)/\mathrm{Var}(|h_k|^2) = 1$, which is neither $\lambda_k^4$ (since $|\lambda_k| < 1$) nor strictly less than $1$.
- **Formalized counterexample and repair** (`Papers/arxiv-2209.14767/ChannelModel.lean`):
  - `not_eqn_cor_fa_diag`: exhibits valid `K = 2` channel parameters (`σ = 1`, `lam = 1 / 2`) satisfying `∀ j, 0 < σ j` and `∀ j, |lam j| < 1` for which `timeCorrCoeff 2 σ lam 0 0 ≠ lam 0 ^ 2 * lam 0 ^ 2` and `¬ (timeCorrCoeff 2 σ lam 0 0 < 1)`.
  - `timeCorrCoeff_eq_of_ne`: proves `timeCorrCoeff K σ lam k l = lam k ^ 2 * lam l ^ 2` and `< 1` for every `k ≠ l`.
  - `timeCorrCoeff_self_eq_one`: proves `timeCorrCoeff K σ lam k k = 1` for every `k`.

### 2. Second Entry of Moment-Projection Vector $\mathbf{b}$ (Section III-B, `eqn:vec_b_rew1`, line 316)

- **Printed statement**:
  $$\mathbf{b} = \left[\begin{array}{cccc} \sum_{k=0}^0 C_{0,k} \mathcal{M}(k) & \sum_{k=0}^1 C_{0,k} \mathcal{M}(k) & \cdots & \sum_{k=0}^N C_{N,k} \mathcal{M}(k) \end{array}\right]^{\mathrm{T}}.$$
- **Discrepancy**: The second component prints polynomial coefficients $C_{0,k}$ instead of $C_{1,k}$ (cf. the coefficient vector formula in Section III-B, `eqn:eta_exp`, line 336, which uses $\sum_{k=0}^1 C_{1,k} \mathcal{M}(k)$). Under the paper's orthogonalizing measure $d\mu(x) = \varphi(x)\,dx$ (`P_0 = 1`, `P_1(x) = x - \mathcal{M}(1)`), the true second entry of $\mathbf{b}$ is $0$ whereas the printed expression evaluates to $C_{0,0}\mathcal{M}(0) = 1$.
- **Formalized counterexample and repair** (`Papers/arxiv-2209.14767/GammaApproximation.lean`, `Papers/arxiv-2209.14767/OrthogonalPolyFit.lean`):
  - `not_eqn_vec_b_rew1_entry_one`: proves for every `K ≥ 1`, valid channel `(σ, lam, P, noise)`, and `N ≥ 1` that `rhsB (accumMutualInfoMoment K σ lam P noise) (gammaOrthoPoly ζ θ) N ⟨1, _⟩ = 0` while `∑ k ∈ Finset.range 2, (gammaOrthoPoly ζ θ 0).coeff k * accumMutualInfoMoment K σ lam P noise k = 1`, so they are not equal.
  - `vec_b_rew1` (`OrthogonalPolyFit.lean`): proves the repaired expansion `rhsB M P N n = ∑ k ∈ Finset.range (n.1 + 1), (P n.1).coeff k * M k` using the `n`-th basis polynomial coefficients.

### 3. Minimization vs. Maximization in Optimum Rate Design (Section V-C, `eqn_op2`, lines 578–585)

- **Printed statement**:
  $$\min_{\mathcal{R}} \bar{\mathcal{R}} = \frac{\mathcal{R}(1 - P_{out}^{IR}(M))}{\bar{\mathcal{N}}} \quad \text{s.t.} \quad P_{out}^{IR}(M) \le \varepsilon.$$
- **Discrepancy**: Section V-C states "To maximize the LTAT, the rate should be properly designed" (line 577) and discusses maximizing $\bar{\mathcal{R}}$ (lines 589–602), so `\min_{\mathcal{R}}` is a misprint for `\max_{\mathcal{R}}`. For any $\varepsilon \ge 0$, $\mathcal{R} = 0$ is feasible with $\bar{\mathcal{R}}(0) = 0$ and $\bar{\mathcal{R}}(\mathcal{R}) \ge 0$ for all $\mathcal{R} \ge 0$ (and $\bar{\mathcal{R}}(\mathcal{R}) = \mathcal{R} < 0$ for unrestricted $\mathcal{R} < 0$), making minimization trivial ($0$ on $\mathcal{R} \ge 0$, unbounded below on $\mathbb{R}$).
- **Formalized counterexamples and repair** (`Papers/arxiv-2209.14767/ChannelModel.lean`, `Papers/arxiv-2209.14767/GammaApproximation.lean`):
  - `not_eqn_op2_min`: proves for any `M ≥ 1`, valid `(σ, lam, P, noise)`, and `ε ≥ 0` that `R = 0` satisfies `isFeasibleRate` with `ltat ... 0 = 0 ≤ ltat ... R` for all `R ≥ 0` while `0 < ltat ... R` for all `R > 0`, and for every `R < 0`, `outageProb ≤ ε` with `ltat ... R = R < 0`.
  - `isFeasibleRate`, `optimalLTAT`, `approxIsFeasibleRate`, `approxOptimalLTAT`, `isFeasibleRate_zero`, `approxIsFeasibleRate_zero`: formalize the intended maximization formulation and confirm `approxLTAT_N_zero_pos` (`0 < approxLTAT ... 0 R` for `R > 0`).

### 4. Integration Limit and Multiplier Algebra Typographical Notes (Section III-B, `eqn:def_mtr_A`, line 225; `eqn:det_varsigma`, line 330)

- **Matrix $\mathbf{A}$ entry $(0, 0)$ (Section III-B, `eqn:def_mtr_A`, line 225)**: Entry $(0, 0)$ prints $\int_{-\infty}^\infty \varphi(x)\mathcal{P}_0^2(x)\,dx$, whereas all remaining entries (lines 225–229), the Lagrangian (`eqn:lag_fun`, line 216), and the quadratic form (Appendix B, `eqn:quad_form`, line 656) integrate over $(0, \infty)$. Since the Gamma basis density $\varphi$ (Section III-B, `eqn_log_gamma`, line 161) vanishes for $x \le 0$, its integral over $(-\infty, \infty)$ agrees with `(0, ∞)` (`gramMatrixA` integrates uniformly over `Set.Ioi (0 : ℝ)`).
- **Lagrange multiplier formula (Section III-B, `eqn:det_varsigma`, line 330)**: Substituting $\mathbf{A} = \mathrm{diag}(\mathcal{D}_0, \dots, \mathcal{D}_N)$ (`eqn:diag_matr`), $\mathbf{b}_0 = C_{0,0}\mathcal{M}(0)$ (`eqn:vec_b_rew1`), and $\mathbf{d} = (1, 0, \dots, 0)^{\mathrm{T}}$ (`eqn:d_exp_det`) into $\varsigma = 2(\mathbf{b}^{\mathrm{T}}\mathbf{A}^{-1}\mathbf{d} - 1) / (\mathbf{d}^{\mathrm{T}}\mathbf{A}^{-1}\mathbf{d})$ (`eqn:sol_to_fir_der`) gives
  $$\varsigma = 2(C_{0,0}\mathcal{M}(0) - \mathcal{D}_0),$$
  rather than the printed intermediate fraction $(C_{0,0}\mathcal{M}(0)D_0 - 1) / D_0$. Under the paper's normalizations $C_{0,0} = \mathcal{M}(0) = \mathcal{D}_0 = 1$, both expressions equal $0$ (`kktMultiplier_eq_zero`), whereas `kktMultiplier_eq_two_mul_sub` establishes the exact algebraic identity `kktMultiplier φ P M N = 2 * ((P 0).coeff 0 * M 0 - 1)` for arbitrary `M 0` (with `D 0 = 1` from `normSq_zero_eq_one`).
