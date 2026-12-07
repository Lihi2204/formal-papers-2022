# Consistency and Asymptotic Normality in a Class of Nearly Unstable Processes

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Marie Badreau and Frédéric Proïa, *Consistency and asymptotic normality in a class of nearly unstable processes* (`arXiv:2211.03385v2`), developed in [`Papers.arxiv_2211_03385`](Papers/arxiv_2211_03385/) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record two source discrepancies (verified by compiling Lean counterexamples on genuine $\mathrm{AR}(p)$ companion matrices and Gaussian white-noise processes in [`Errata.lean`](Papers/arxiv_2211_03385/Errata.lean)) and three implicit hypothesis clarifications made while formalizing Marie Badreau and Frédéric Proïa, *Consistency and asymptotic normality in a class of nearly unstable processes* (`arXiv:2211.03385v2`, `NearlyUnstable_V2.tex`).

---

### 1. Eigenvalue Branch Swapping under Modulus-Lexicographic Sorting

- **Source location**: `arXiv:2211.03385v2`, `NearlyUnstable_V2.tex`, Section 2 (lines 144 & 164), Section 3.1 (Lemma 3.1, line 401; Lemma 3.5).
- **Note**: Section 2 specifies that the eigenvalues of $A_n$ and $A$ are sorted independently at each $n$ in descending order of modulus with ties broken by descending lexicographic order (`arEigenLe`), and asserts (Section 2, lines 144 & 164, invoked in Lemma 3.5) that the resulting ordered eigenvalues $\lambda_{n, 1}, \dots, \lambda_{n, p}$ converge to $\lambda_1, \dots, \lambda_p$ so that the Vandermonde eigenvector matrices $P_n$ satisfy $P_n \to P$ (and $P_n^{-1} \to P^{-1}$). When $A$ has distinct eigenvalues of equal modulus (for instance, $\lambda_1 = 1$, $\lambda_2 = 1/2$, $\lambda_3 = -1/2$ for $p = 3$), arbitrarily small perturbations of the coefficients of $A_n$ can invert the strict modulus comparison between $|\lambda_{n, 2}|$ and $|\lambda_{n, 3}|$, causing the modulus-lexicographic ordering to transpose the second and third branches so that $\lambda_{n, 2} \to \lambda_3$ and $\lambda_{n, 3} \to \lambda_2$ and breaking $P_n \to P$.
- **Counterexample**: [`arErratum_counterexample`](Papers/arxiv_2211_03385/Errata.lean) constructs an explicit $p = 3$ companion matrix sequence $A_n = \mathrm{comp}(\theta_n)$ with roots $(1 - 1/(2\sqrt{n}),\, 1/2 - 1/(4n),\, -1/2)$ converging to $(1, 1/2, -1/2)$ under $(\mathrm{H}_1)$, $(\mathrm{H}_{21})$, and $(\mathrm{H}_3)$, and proves that the modulus-lexicographically sorted second eigenvalue converges to $-1/2 \neq 1/2$ and $P_n \not\to P$.
- **Resolution**: Tracking the eigenvalues of $A_n$ via a continuous nearest-root branch $\mu_{n, j} \to \lambda_j$ (`arEigenBranch` in [`Companion.lean`](Papers/arxiv_2211_03385/Companion.lean)) preserves convergence $\mu_{n, j} \to \lambda_j$, $P_n \to P$, and $P_n^{-1} \to P^{-1}$ for all $n > n_0$.

---

### 2. Spectral-Radius Memory Scaling under $(\mathrm{H}_{22})$

- **Source location**: `arXiv:2211.03385v2`, `NearlyUnstable_V2.tex`, Section 2.1 (Proposition 2.1, lines 217–222) and Section 3.2 (eq. `(3.9)`, lines 607–610).
- **Note**: Proposition 2.1 states that as $n \to \infty$,
  $$\sum_{h \in \mathbb{Z}} \Gamma_n(h) \asymp (1 - \rho_n)^{-2} \qquad \text{under }(\mathrm{H}_{21})\text{ with }\lambda_1 = 1\text{ or }(\mathrm{H}_{22}).$$
  Under $(\mathrm{H}_{22})$ ($\lambda_1 = 1$, $\lambda_2 = -1$, $p \ge 2$), the total autocovariance sum scales as $|1 - \lambda_{n, 1}|^{-2}$ (coming from the positive unit-root branch $\lambda_{n, 1} \to 1$, whereas the negative unit-root branch $\lambda_{n, 2} \to -1$ contributes $(1 - \lambda_{n, 2})^{-2} \to 1/4 = O(1)$). Since $\rho_n = \rho(A_n) = \max(|\lambda_{n, 1}|, |\lambda_{n, 2}|)$ (for large $n$), whenever $\lambda_{n, 2} \to -1$ strictly faster than $\lambda_{n, 1} \to 1$ while still satisfying $(\mathrm{H}_3)$ ($1 \ll v_n \ll n$) — for instance $\lambda_{n, 1} = 1 - 1/(2 n^{1/4})$ and $\lambda_{n, 2} = -1 + 1/(2 n^{3/4})$ with $v_n = n^{3/4}$ and $c = 1/2$ — one has $1 - \rho_n = 1 - |\lambda_{n, 2}| = \frac{1}{2 n^{3/4}} \ll \frac{1}{2 n^{1/4}} = |1 - \lambda_{n, 1}|$, so $(1 - \rho_n)^{-2} = 4 n^{3/2}$ strictly dominates $\big\|\sum_{h \in \mathbb{Z}} \Gamma_n(h)\big\| \asymp n^{1/2}$.
- **Counterexample**: [`arMemErratum_counterexample`](Papers/arxiv_2211_03385/Errata.lean) constructs a stationary Gaussian $\mathrm{AR}(2)$ array with roots $\lambda_{n, 1} = 1 - 1/(2 n^{1/4})$ and $\lambda_{n, 2} = -1 + 1/(2 n^{3/4})$ ($v_n = n^{3/4}$, $c = 1/2$) satisfying $(\mathrm{H}_1)$, $(\mathrm{H}_{22})$, $(\mathrm{H}_3)$, and $\mathbb{E}[\varepsilon_1^2] = 1$, and proves that $(1 - \rho_n)^2 \big\|\sum_{h \in \mathbb{Z}} \Gamma_n(h)\big\| \to 0$.
- **Resolution**: [`isTheta_norm_tsum_arAutocov_of_isHypH22`](Papers/arxiv_2211_03385/Memory.lean) establishes the exact asymptotic order $\big\|\sum_{h \in \mathbb{Z}} \Gamma_n(h)\big\| = \Theta(|1 - \lambda_{n, 1}|^{-2})$ under $(\mathrm{H}_{22})$, and [`isTheta_norm_tsum_arAutocov_realSpectralRadius_iff_of_isHypH22`](Papers/arxiv_2211_03385/Memory.lean) proves that $(1 - \rho_n)^{-2}$ holds if and only if $1 - \rho_n = \Theta(|1 - \lambda_{n, 1}|)$.

---

### 3. Initial-State Second Moment Growth (`IsNearlyUnstableNoise.init_second_moment_o_n`)

- **Source location**: Section 1 (line 103) and Section 3.2 (Lemma 3.8, eq. `(3.13)`).
- **Clarification**: The paper assumes $\Phi_{n, 0}$ has a finite second moment for each $n$ and applies Markov's inequality to conclude $\|\Phi_{n, 0} \Phi_{n, 0}^T\| / n \xrightarrow{\mathbb{P}} 0$. In a triangular array where $\Phi_{n, 0}$ may depend on $n$, this requires $\mathbb{E}[\|\Phi_{n, 0}\|^2] / n \to 0$ (which holds automatically when $\Phi_{n, 0}$ is independent of $n$ or uniformly $L^2$-bounded). The formalization makes this explicit via the field `IsNearlyUnstableNoise.init_second_moment_o_n` in [`Process.lean`](Papers/arxiv_2211_03385/Process.lean).

---

### 4. Hypothesis $(\mathrm{H}_3)$ in Lemma 3.1

- **Source location**: Section 3.1 (Lemma 3.1).
- **Clarification**: The paper states Lemma 3.1 under $(\mathrm{H}_1)$ alone, while asserting strict sub-unitary spectral radius $1 > |\lambda_{n, 1}|$ for $n > n_0$. Because $(\mathrm{H}_1)$ only guarantees $\rho(A_n) \to 1$, the bound $|\lambda_{n, 1}| < 1$ requires $(\mathrm{H}_3)$. The formalization adds `IsHypH3` to `exists_arEigenBranch_diag_and_frobenius_bounds` and `exists_arEigenBranch_strict_norm_mono` in [`Companion.lean`](Papers/arxiv_2211_03385/Companion.lean).

---

### 5. Reality Assumption in Lemma 3.2

- **Source location**: Section 3.1 (Lemma 3.2).
- **Clarification**: The paper states Lemma 3.2 (reality of the first row of $P_n^{-1}$ for $n > n_0$) under $(\mathrm{H}_1)$ alone, which permits complex conjugate unit roots $e^{\pm i\theta}$ ($\theta \notin \{0, \pi\}$) for which row $1$ of $P_n^{-1}$ need not be real. The formalization makes the reality assumption explicit: `im_arEigenMatrix_inv_zero_eq_zero` assumes `(lam 0).im = 0`, and `exists_arEigenBranch_of_isHypH21` proves eventual reality of row $0$ of $P_n^{-1}$ under $(\mathrm{H}_1)$, $(\mathrm{H}_{21})$, and $(\mathrm{H}_3)$ in [`Companion.lean`](Papers/arxiv_2211_03385/Companion.lean).

## Source & Attribution

- **Title**: *Consistency and asymptotic normality in a class of nearly unstable processes*
- **Author(s)**: Marie Badreau, Frédéric Proïa
- **Copyright**: Copyright © 2022 Marie Badreau, Frédéric Proïa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.03385 (`arXiv:2211.03385v2`); arXiv math.ST (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

The paper studies a triangular array of nearly unstable $\mathrm{AR}(p)$ processes
$$X_{n, k} = \theta_{n, 1} X_{n, k-1} + \dots + \theta_{n, p} X_{n, k-p} + \varepsilon_k, \qquad 1 \le k \le n,$$
whose companion matrix $A_n$ converges to a limit matrix $A$ with simple nonzero eigenvalues and spectral radius $\rho(A_n) = 1 - c / v_n$ satisfying $c > 0$ and $1 \ll v_n \ll n$.

All theoretical propositions, theorems, corollaries, and structural remarks of Sections 1–3 and the asymptotic $\chi^2_1$ test statistic in Section 4 are formalized completely under standard Lean axioms:

- **Causal representation & memory (eq. `(2.4)`, Proposition 2.1)**: summability of the stationary autocovariance sequence $\Gamma_n(h)$ at fixed $n$, short- vs. long-memory asymptotics $\sum_{h \in \mathbb{Z}} \Gamma_n(h) \asymp (1 - \rho_n)^{-2}$ for $\lambda_1 = 1$ versus $O(1)$ for $\lambda_1 = -1$ under $(\mathrm{H}_{21})$, and the exact $|1 - \lambda_{n, 1}|^{-2}$ scaling under $(\mathrm{H}_{22})$.
- **Empirical covariance convergence (Proposition 2.2)**: convergence in probability of $(1 - \rho_n) (S_{n, n} / n)$ to the rank-one limit matrix $\Gamma = (\sigma^2 / 2) \, \mathrm{vec}^{-1}((A^* \otimes A^*) e_{p^2})$.
- **OLS consistency (Theorem 2.3, Remark 2.2 eq. `(2.7)`)**: convergence in probability of the anisotropically renormalized Gram matrix $V_n^{1/2} P_n^{-1} (S_{n, n-1} / n) (P_n^{-1})^T V_n^{1/2} \to H$ (eq. `(3.24)`) and consistency $\|\widehat{\theta}_n - \theta_n\| \xrightarrow{\mathbb{P}} 0$ and $\widehat{\theta}_n \xrightarrow{\mathbb{P}} \theta$ under finite second moment $\mathbb{E}[\varepsilon_1^2] = \sigma^2 < \infty$.
- **Asymptotic normality & marginal $\chi^2_1$ statistic (Theorem 2.4, Corollaries 2.5–2.6, Remark 3.4, eq. `(4.1)`)**:
  - When all eigenvalues of $A$ are real, $\sqrt{n}\, V_n^{-1/2} P_n^T (\widehat{\theta}_n - \theta_n) \xrightarrow{\mathcal{D}} \mathcal{N}_p(0, H_0^{-1})$.
  - When $A$ has complex eigenvalues, $\sqrt{n\, v_n}\, \langle L_n, \widehat{\theta}_n - \theta_n \rangle \xrightarrow{\mathcal{D}} \mathcal{N}(0, 2c / \pi_{11}^2)$, yielding $\sqrt{n\, v_n}\, (\widehat{\theta}_n - \theta_n) \xrightarrow{\mathcal{D}} \mathcal{N}(0, 2c)$ for $p = 1$ and $Z_n^2 \xrightarrow{\mathcal{D}} \chi^2_1$ for all $p \ge 1$.
  - Under $(\mathrm{H}_{22})$ ($\lambda_1 = 1$, $\lambda_2 = -1$), the modified rate matrix $V_n = \mathrm{diag}(1 - \lambda_{n,1}, 1 + \lambda_{n,2}, 1, \dots, 1)$ and $2 \times 2$ top-left precision block $\mathrm{diag}(\pi_{11}^2 / 2, \pi_{21}^2 / 2)$.

The numerical Monte Carlo simulation plots in Section 4 (`Hist`, `BInf`, `BSup` for $n = 5000$ across $3000$ replications) are empirical illustrations and are not formalized; the theoretical $\chi^2_1$ limit of the simulated statistic $Z_n^2$ (eq. `(4.1)`) is formalized in [`MarginalInference.lean`](Papers/arxiv_2211_03385/MarginalInference.lean).

## Section-to-Module Mapping

| Paper Section / References | Lean Module | Key Declarations |
|---|---|---|
| Section 1 (eqs. `(1.2)`, `(1.4)`) | [`Process.lean`](Papers/arxiv_2211_03385/Process.lean) | `arNoiseVec`, `varStateArray`, `varEmpCov`, `varEmpCovPre`, `varIsolTerm`, `varMartTerm`, `IsNearlyUnstableNoise`, `arFiltration` |
| Section 3.2 (Lemmas 3.7–3.9, eq. `(3.21)`) | [`Convergence.lean`](Papers/arxiv_2211_03385/Convergence.lean) | `tendsto_measureReal_inv_smul_varEmpCov`, `tendsto_measureReal_inv_smul_varIsolTerm`, `tendsto_measureReal_inv_smul_varMartTerm`, `tendsto_measureReal_inv_smul_varNoiseCov` |
| Section 2.1 (eq. `(2.4)`) | [`Autocovariance.lean`](Papers/arxiv_2211_03385/Autocovariance.lean) | `varCausalState`, `varStationaryCov`, `varAutocov`, `varAutocov_add_one`, `varAutocov_neg` |
| Sections 2, 3.1 (Hypotheses $(\mathrm{H}_1)$–$(\mathrm{H}_3)$, eqs. `(2.1)`, `(2.3)`, Lemmas 3.1–3.3) | [`Companion.lean`](Papers/arxiv_2211_03385/Companion.lean) | `arCompanion`, `arEigenMatrix`, `IsHypH1`, `IsHypH21`, `IsHypH22`, `IsHypH2`, `IsHypH3`, `arEigenBranch`, `exists_arEigenBranch_diag_and_frobenius_bounds`, `im_arEigenMatrix_inv_zero_eq_zero`, `re_arEigenMatrix_inv_zero_zero_pos` |
| Sections 2.1, 3.2 (Proposition 2.1, eq. `(3.9)`) | [`Memory.lean`](Papers/arxiv_2211_03385/Memory.lean) | `arScalarObs`, `arAutocov`, `summable_norm_arAutocov_of_isHypH3`, `isTheta_norm_tsum_arAutocov_of_isHypH21_one`, `tendsto_tsum_arAutocov_of_isHypH21_neg_one`, `isTheta_norm_tsum_arAutocov_of_isHypH22` |
| Sections 2, 2.1 (Section 2, Proposition 2.1) | [`Errata.lean`](Papers/arxiv_2211_03385/Errata.lean) | `arErratum_counterexample`, `arMemErratum_counterexample` |
| Sections 2.1, 3.2 (Proposition 2.2, Lemmas 3.4–3.5) | [`Covariance.lean`](Papers/arxiv_2211_03385/Covariance.lean) | `unvec`, `varKroneckerSub`, `tendsto_one_sub_smul_inv_varKroneckerSub`, `arLimitCov`, `tendsto_measureReal_one_sub_smul_inv_smul_varEmpCov` |
| Sections 2, 2.3, 3.1 (eq. `(2.2)`, Lemma 3.6, Remark 3.2) | [`Precision.lean`](Papers/arxiv_2211_03385/Precision.lean) | `arPrecisionStdComplex`, `arPrecisionComplex`, `arPrecisionStdReal`, `arPrecisionReal`, `isUnit_arPrecisionComplex`, `posDef_arPrecisionStdReal`, `posDef_arPrecisionReal`, `arPrecisionStdComplex_fin_two`, `arPrecisionStdComplex_fin_three`, `arPrecisionStdComplex_fin_four`, `isUnit_arPrecisionSubblockH22` |
| Sections 2.2, 3.3 (eqs. `(2.5)`–`(2.6)`, `(3.23)`) | [`AnisotropicRate.lean`](Papers/arxiv_2211_03385/AnisotropicRate.lean) | `arRateDiag`, `arRateDiagSqrt`, `arRateDiagSqrtInv`, `arKroneckerRate`, `tendsto_arKroneckerRate_mul_inv_varKroneckerSub`, `arRenormGramComplex`, `arRenormGramReal` |
| Section 3.3 (eq. `(3.24)`) | [`HorizonIsol.lean`](Papers/arxiv_2211_03385/HorizonIsol.lean), [`HorizonMoments.lean`](Papers/arxiv_2211_03385/HorizonMoments.lean), [`RenormGram.lean`](Papers/arxiv_2211_03385/RenormGram.lean) | `tendsto_measureReal_inv_smul_varIsolTermHorizon`, `tendsto_measureReal_inv_smul_varMartTermHorizon`, `tendsto_measureReal_arRenormGramComplex_horizon`, `tendsto_measureReal_arRenormGramComplex`, `tendsto_measureReal_arRenormGramReal` |
| Sections 1, 2.2, 3.3 (eqs. `(1.4)`, `(2.7)`, `(3.25)`, Theorem 2.3, Remark 2.2) | [`Consistency.lean`](Papers/arxiv_2211_03385/Consistency.lean) | `arOlsCrossVec`, `arOlsEst`, `arOlsEst_sub_eq_of_isUnit`, `tendsto_measureReal_norm_arOlsEst_sub`, `tendsto_measureReal_norm_arOlsEst_sub_limit` |
| Section 3.4 (eqs. `(3.26)`–`(3.29)`, `(3.31)`) | [`MartingaleCLT.lean`](Papers/arxiv_2211_03385/MartingaleCLT.lean) | `arWeightedStateProj`, `arWeightedMartDiff`, `arWeightedMartSum`, `isMartingaleDiffArray_arWeightedMartDiff`, `condExp_sq_arWeightedMartDiff_ae_eq`, `isCondLindebergArray_arWeightedMartDiff`, `tendstoInDistribution_arWeightedMartSum` |
| Section 3.4 (eq. `(3.30)`) | [`MartingaleNormality.lean`](Papers/arxiv_2211_03385/MartingaleNormality.lean) | `arRenormMartVec`, `tendstoInDistribution_arRenormMartVec_realSpectrum`, `integral_arWeightedMartSum_sq_eq`, `integral_arWeightedStateProj_sq_le` |
| Sections 2.3, 3.4 (Theorem 2.4, real spectrum) | [`AsymptoticNormality.lean`](Papers/arxiv_2211_03385/AsymptoticNormality.lean) | `arOlsNormVecReal`, `tendstoInDistribution_ols_realSpectrum` |
| Sections 2.3, 3.4, 4 (Theorem 2.4 unit-root direction, Corollaries 2.5–2.6, Remark 3.4, eq. `(4.1)`) | [`MarginalInference.lean`](Papers/arxiv_2211_03385/MarginalInference.lean) | `arLagUnitVec`, `tendstoInDistribution_ols_inner_unitRoot`, `tendstoInDistribution_ols_fin_one`, `arMarginalWaldStat`, `tendstoInDistribution_arMarginalWaldStat_chiSquared`, `arRateDiagH22`, `arPrecisionStdH22` |
