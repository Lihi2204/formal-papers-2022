# Formalization of *Asymptotic Uncertainty of False Discovery Proportion* (`arXiv:2207.00926v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Meng Mei, Tao Yu, and Yuan Jiang, *Asymptotic Uncertainty of False Discovery Proportion* (`arXiv:2207.00926v1`), covering the main article (`FDP-JASA.tex`) and its supplementary material (`Supp.tex`). All declarations live in `namespace Papers.arxiv_2207_00926` and are proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s.

## Formalization Notes

All entries below apply to the compiled source of Meng Mei, Tao Yu, and Yuan Jiang, *Asymptotic Uncertainty of False Discovery Proportion*, `arXiv:2207.00926v1` (`FDP-JASA.tex` and `Supp.tex`). Each entry includes a compiled Lean 4 witness satisfying all standing assumptions of the paper together with the repaired Lean 4 formalization under standard Lean axioms.

---

### 1. Corollary 1 (`V_1(t)` uses `p_1 \bar{\xi}(1 - \bar{\xi})` instead of `\sum_{j \in \mathcal{H}_1} \xi_j (1 - \xi_j)`)

- **Source location**: `FDP-JASA.tex:225, 229` (Corollary 1, definition of $V_1(t)$), `Supp.tex:143, 147` (`arXiv:2207.00926v1`).
- **Note**: The printed formula for $V_1(t)$ takes the second variance term to be $p_1 \bar{\xi}(1 - \bar{\xi})$ in place of $\sum_{j \in \mathcal{H}_1} \xi_j(1 - \xi_j)$. Since $S(t) = \sum_{j \in \mathcal{H}_1} t_j$ is a sum of independent $\mathrm{Bernoulli}(\xi_j)$ indicators when $\Sigma = I_p$,
  $$\mathrm{Var}(S(t)) = \sum_{j \in \mathcal{H}_1} \xi_j(1 - \xi_j) = p_1 \bar{\xi}(1 - \bar{\xi}) - \sum_{j \in \mathcal{H}_1} (\xi_j - \bar{\xi})^2.$$
  By Jensen's inequality, $p_1 \bar{\xi}(1 - \bar{\xi}) > \sum_{j \in \mathcal{H}_1} \xi_j(1 - \xi_j)$ whenever the $\xi_j$ are not all equal on $\mathcal{H}_1$. When $p_0 > 0$ and alternative signal strengths are heterogeneous, $\mathrm{Var}(\mathrm{FDP}(t)) / (V_1(t) + V_2(t))$ can remain strictly bounded away from $1$ as $p \to \infty$, even for independent tests ($\Sigma = I_p$) satisfying every hypothesis of Theorem 1.
- **Lean witnesses**:
  - `Papers.arxiv_2207_00926.not_variance_mTerm_eq_V1_add_V2` (`Moments.lean`): for $p = 3$, $\mu = (0, 1, 5)$, $\Sigma = I_3$, and $t = 1/2$, $\mathrm{Var}(m(\bar{V}, \bar{R})) \neq V_1(t) + V_2(t)$.
  - `Papers.arxiv_2207_00926.erratum_corollary_asym_var` (`AsymptoticsErratum.lean`): with $\Sigma = I_p$, $t = 1/2$, and periodic $\mu_k \in \{0, 1, 5\}$ ($k \bmod 3 = 0, 1, 2$), all hypotheses of Theorem 1 and standing positivity $p_0 > 0$, $p_1 > 0$ hold, yet $\mathrm{Var}(\mathrm{FDP}(t)) / (V_1(t) + V_2(t))$ does not converge to $1$.
- **Amended statements**:
  - `Papers.arxiv_2207_00926.corollary_asym_var_exact` (`Asymptotics.lean`): proves $\mathrm{Var}(\mathrm{FDP}(t)) / (V_1^{\mathrm{exact}}(t) + V_2(t)) \to 1$ (under standing positivity $p_0 > 0$, $p_1 > 0$ eventually) with `V1Exact` replacing $p_1 \bar{\xi}(1 - \bar{\xi})$ by $\sum_{j \in \mathcal{H}_1} \xi_j (1 - \xi_j)$.
  - `Papers.arxiv_2207_00926.corollary_asym_var_equal_alt` (`Asymptotics.lean`): proves $\mathrm{Var}(\mathrm{FDP}(t)) / (V_1(t) + V_2(t)) \to 1$ under the additional assumption $\forall^\infty p,\, \forall j \in \mathcal{H}_1,\, \xi_j = \bar{\xi}$.

---

### 2. Theorem 2(b) (`\Phi^{-1}` vs. `\Phi` in the upper bound on `t`)

- **Source location**: `FDP-JASA.tex:284, 293` (Theorem 2(b)), `Supp.tex:166, 928` (`arXiv:2207.00926v1`).
- **Note**: The statement and discussion print $t < 2\{1 - \Phi^{-1}(\sqrt{\log(3)/2})\}$ ($\approx 0.706$, though `FDP-JASA.tex:293` appends the numerical approximation $\approx 0.46$). The proof in `Supp.tex:928` requires $3a^2 < b^2$, which follows from $2 z_{t/2}^2 > \log 3$, i.e., $|z_{t/2}| > \sqrt{\log(3)/2}$ and therefore $t < 2\{1 - \Phi(\sqrt{\log(3)/2})\} \approx 0.459$ (also matching $2|z_{t/2}| > 2\sqrt{\log(3)/2}$ in `FDP-JASA.tex:313`). At $t = 2(1 - \Phi(9/20)) \approx 0.653 < 2\{1 - \Phi^{-1}(\sqrt{\log(3)/2})\}$ with $\mu_0 = 0$, $\mu_1 = 0.91 > 2|z_{t/2}| = 0.9$, and small $\sigma_{01} > 0$, $\mathrm{Cov}(t_0, t_1) > 0$.
- **Lean witness**: `Papers.arxiv_2207_00926.erratum_thm2_part_b_literal` (`CovarianceSigns.lean`).
- **Formalized statement**: `Papers.arxiv_2207_00926.thm2_part_b` (`CovarianceSigns.lean`), using `t < thm2bThreshold` where `thm2bThreshold = 2 * (1 - phiCdf (Real.sqrt (Real.log 3 / 2)))`.

---

### 3. Theorem 3 (pairwise `i \neq j \in \mathcal{H}_1` quantifier at `p_1 = 1` and non-degeneracy conditions)

- **Source location**: `FDP-JASA.tex:312–314` (Theorem 3), `Supp.tex:173–175` (`arXiv:2207.00926v1`).
- **Note**: Theorem 3 states: *"For any $i, j \in \mathcal{H}_1, i \neq j$, assume $|\mu_i| \ge 2|z_{t/2}| > 2\sqrt{\log(3)/2}$, $|\sigma_{ij}| \le \frac{|\mu|_{\min}}{|\mu|_{\max} + z_{t/2}}$ and $\mathrm{sign}(\sigma_{ij}) = \mathrm{sign}(\mu_i \mu_j)$. Then $V_2(t) > 0$."* Quantifying $|\mu_i| \ge 2|z_{t/2}| > 2\sqrt{\log(3)/2}$ only over distinct pairs $i \neq j \in \mathcal{H}_1$ leaves the signal-strength condition vacuous when $p_1 = 1$: for $p = 2$, $\mu = (0, 1/2)$ ($p_0 = 1$, $p_1 = 1$), $t = 2(1 - \Phi(1))$ ($2|z_{t/2}| = 2 > 2\sqrt{\log(3)/2}$), and small $\sigma_{01} > 0$, all standing non-degeneracy conditions ($p_0 > 0$, $p_1 > 0$, $\sigma_{01} \neq 0$) and all pairwise conditions over $i \neq j \in \mathcal{H}_1$ hold, yet $\mathrm{Cov}(t_0, t_1) > 0$ (since $|\mu_1| < \mu_t$) and hence $V_2(t) < 0$. In addition, $V_2(t) = 0$ in the degenerate regimes $p_0 = 0$ (even with $p_1 = 2$ and $\sigma_{01} \neq 0$), $p_1 = 0$, or $\Sigma = I_p$.
- **Lean witnesses**:
  - `Papers.arxiv_2207_00926.erratum_thm3_single_alt` (`CovarianceSignsErratum.lean`): exhibits a non-degenerate $p = 2$ Gaussian instance ($p_0 = 1$, $p_1 = 1$, $\Sigma_{01} > 0$, $2|z_{t/2}| > 2\sqrt{\log(3)/2}$) satisfying every pairwise hypothesis over $i \neq j \in \mathcal{H}_1$ with $V_2(t) < 0$.
  - `Papers.arxiv_2207_00926.erratum_thm3_no_nulls`, `V2_eq_zero_of_p0_eq_zero`, `V2_eq_zero_of_p1_eq_zero`, `V2_eq_zero_of_offDiag_eq_zero` (`CovarianceSignsErratum.lean`): degenerate boundary witnesses where $V_2(t) = 0$.
- **Formalized statement**: `Papers.arxiv_2207_00926.thm3_V2_pos` (`CovarianceSigns.lean`), quantifying `2 * Real.sqrt (Real.log 3 / 2) < 2 * |zQuantile t| ∧ 2 * |zQuantile t| ≤ |μ i|` over all `i ∈ H1 μ`, guarding the correlation bound/sign condition on `H1 μ` pairs with `Sigma i j ≠ 0 →` (so sparse/weakly-dependent correlation matrices with uncorrelated alternative pairs are included), and making `0 < p0 μ`, `0 < p1 μ`, and `∃ a b, a ≠ b ∧ Sigma a b ≠ 0` explicit.

---

### 4. Supplementary Lemma 3 (omitted index-overlap remainders)

- **Source location**: `Supp.tex:405–417` (Supplementary Lemma 3, `arXiv:2207.00926v1`).
- **Note**: Lines 412–414 rewrite the distinct-4 sum of pairwise products into the factored expressions
  $$3 \Bigl[\sum_{i \neq j;\, i,j \in \mathcal{H}_1} d_1(i) d_1(j) \sigma_{ij}\Bigr]^2 + 3 \Bigl[\sum_{i \neq j;\, i,j \in \mathcal{H}_1} d_1(i) d_1(j) \sigma_{ij}\Bigr] \Bigl[\sum_{k \neq l} d_2(k) d_2(l) \sigma_{kl}^2\Bigr]$$
  while omitting the index-overlap remainders where indices from the two inner sums coincide (such as $k = i$ or $k = j$). With $p \ge 4$, $t = 1/2$, two correlated alternatives $\mu_0 = \mu_1 = 1$ ($\sigma_{01} = p^{-2}$), and $p - 2$ uncorrelated nulls, the distinct-4 cumulant sum is identically $0$ and the three stated remainder terms total $O(p^{-6})$, whereas $3 I_{1,1}^2 \asymp p^{-4}$ dominates them for large $p$.
- **Lean witness**: `Papers.arxiv_2207_00926.erratum_lem6_overlap` (`MultivariateCumulants.lean`).
- **Amended statements**: `Papers.arxiv_2207_00926.lem6_distinct` (`MultivariateCumulants.lean`, keeping the exact `Distinct4` sum before factoring) and `Papers.arxiv_2207_00926.lem6_repaired` (`MultivariateCumulants.lean`, including the two overlap bounds $O(\sum_{i \in \mathcal{H}_1} (\sum_{j \in \mathcal{H}_1 \setminus \{i\}} |\sigma_{ij}|)^2)$ and $O(p \sum_{i \neq j} \sigma_{ij}^2)$, both of which remain negligible in the fourth-moment asymptotics).

---

### 5. Supplementary Lemma 5 (missing lower-fraction assumption on `p_0 / p`)

- **Source location**: `Supp.tex:580–598` (Supplementary Lemma 5, `arXiv:2207.00926v1`).
- **Note**: Supplementary Lemma 5 claims $\mathbb{E}[(R - \mathbb{E}R)^4] = o(p^4 \mathrm{Var}(m(\bar{V}, \bar{R})))$ under $\limsup_{p \to \infty} p_0 t / (p_1 \bar{\xi}) < 1$, weak dependence ($\sum_{i,j}|\sigma_{ij}| = O(p^{2-\delta})$ for some $\delta > 0$), and conditions (1)–(3) of Theorem 1, without assuming $p_0 \ge c_0 p$ for some $c_0 > 0$. In `Supp.tex:608`, the variance lower bound multiplies $\mathrm{Var}(S)$ by $[E(\bar{V}) / E(\bar{R})^2]^2 = (p_0 t / D^2)^2$ and replaces $p_0 / D^2$ by $\Omega(p^{-1})$ without bounding $p_0$ below by $c_0 p$. When $p_0 = 1$, $p_1 = p - 1$, $\mu_j = 2$ on $\mathcal{H}_1$, $\Sigma = I_p$, and $t = 1/2$, all stated assumptions of Lemma 5 hold, yet $p^4 \mathrm{Var}(m(\bar{V}, \bar{R})) \le 68 p^2$ while $\mathbb{E}[(R - \mathbb{E}R)^4] \ge c\, p^2$ for a positive constant $c > 0$. (Note: Theorem 1 and Corollary 1 themselves **do** hold without $p_0 \ge c_0 p$, because the Taylor remainder $r(\bar{V}, \bar{R})$ multiplies $(\bar{R} - \mathbb{E}\bar{R})^2$ by $\mathbb{E}\bar{V} / \mathbb{E}\bar{R} \le p_0 / p$; `thm1`, `corollary_asym_var_exact`, and `corollary_asym_var_equal_alt` are proved in full generality without `hp0_frac` via `AsymptoticsBounds.lean`.)
- **Lean witness**: `Papers.arxiv_2207_00926.erratum_lem7_R_counterexample` (`FourthMoments.lean`).
- **Amended statements**: `lem7_var_m_lower` (`FourthMomentsVariance.lean`) and `lem7_R`, `lem7_V`, `lem7_RBar`, `lem7_VBar` (`FourthMoments.lean`), assuming `∃ c0 > 0, ∀ᶠ (p : ℕ) in atTop, c0 * (p : ℝ) ≤ (p0 (μ p) : ℝ)`.

## Source & Attribution

- **Title**: *Asymptotic Uncertainty of False Discovery Proportion*
- **Author(s)**: Meng Mei, Tao Yu, Yuan Jiang
- **Copyright**: Copyright © 2022 Meng Mei, Tao Yu, Yuan Jiang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.00926 (`arXiv:2207.00926v1`); arXiv math.ST (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` constitute an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Paper-to-Module Map

| Source section / result | Module | Key declarations |
|:--- |:--- |:--- |
| `FDP-JASA.tex` §1–2 (setup, counts, FDP) | `Setup.lean` | `phiPdf`, `phiCdf`, `zQuantile`, `H0`, `H1`, `p0`, `p1`, `testInd`, `rejSet`, `VCount`, `SCount`, `RCount`, `VBar`, `SBar`, `RBar`, `fdpVal`, `nullFamily`, `statistics_fdp_eq_fdpVal`, `statistics_fdr_eq_integral_fdpVal` |
| `FDP-JASA.tex` §3.1, `Supp.tex` Lemma 2 `(P2)` (`H`, `μ_t`, `C_t^max`) | `AuxiliaryH.lean` | `Hfun`, `muRoot`, `muRoot_mem_Ioo`, `Hfun_muRoot`, `muRoot_unique`, `Hfun_pos_iff`, `Cmax`, `Hfun_le_Cmax`, `Cmax_pos` |
| `Supp.tex` §2 Lemma 1 & Lemma 6 | `HermiteDerivatives.lean` | `gHermite`, `gHermite_zero`–`gHermite_eight`, `Ccoef`, `fPartialFun`, `lem3_mixed_deriv`, `corr2x2`, `bivariateRejectCov`, `bivariateRejectDeriv`, `continuousOn_bivariateRejectCov`, `hasDerivAt_bivariateRejectCov` |
| `FDP-JASA.tex` §2, §3.1 (`\xi`, `m`, `r`, `V_1`, `V_2`) | `Moments.lean` | `xiFun`, `xiBar`, `expVBar`, `expSBar`, `expRBar`, `mTerm`, `rTerm`, `covTest`, `V1`, `V1Exact`, `V2`, `variance_mTerm_eq_V1Exact_add_V2`, `variance_mTerm_eq_V1_add_V2_sub`, `variance_mTerm_eq_V1_add_V2`, `not_variance_mTerm_eq_V1_add_V2` |
| `FDP-JASA.tex` §3.2–3.3 (Theorem 2, Theorem 3), `Supp.tex` §4 | `CovarianceSigns.lean` | `thm2_part_a`, `thm2bThreshold`, `thm2_part_b`, `erratum_thm2_part_b_literal`, `realSign`, `thm2_part_c`, `thm3_V2_pos` |
| Theorem 3 formalization note & boundary witnesses | `CovarianceSignsErratum.lean` | `V2_eq_zero_of_p0_eq_zero`, `V2_eq_zero_of_p1_eq_zero`, `V2_eq_zero_of_offDiag_eq_zero`, `erratum_thm3_no_nulls`, `erratum_thm3_single_alt` |
| `Supp.tex` §2 Lemma 2 (`(P1)`–`(P3)`) | `BivariateExpansions.lean` | `bivariateCovApprox`, `bivariateExpandConst`, `bivariateRejectCov_taylor_bound`, `lem4_P1`, `lem4_P2_eq`, `lem4_P2_in_Icc`, `lem4_P2_outside_Ioo`, `lem4_P3` |
| 1D Hermite moments & perturbed covariance spectral bounds | `GaussianSpectral.lean` | `centeredInd`, `integral_centeredInd_mul_gHermite`, `perturbMat`, `frobSq`, `perturbMat_posDef`, `det_perturbMat_ge`, `frobSq_inv_perturbMat_mul_pow_le` |
| Multivariate covariance-perturbation Taylor expansion (`d ≤ 4`) | `GaussianPerturbation.lean` | `stdFactor`, `gaussKern`, `psiLog`, `kernDerivPoly`, `integral_prod_centeredInd_std_mul_monomial`, `gaussian_centeredInd_prod_taylor_bound` |
| Submatrix projection bridge & monomial moment reduction | `CumulantReduction.lean` | `offDiagSubmatrix`, `integral_prod_sub_centered_eq`, `cubicTaylorApprox`, `cumulantExpandConst`, `gaussian_centeredInd_prod_taylor_bound_general`, `stdPolyExpect`, `monomialExpect`, `cubicTaylorApprox_eq_three_terms` |
| Centered cumulant definitions & Fubini coordinate omission | `CumulantMoments.lean` | `dCoef1`, `dCoef2`, `dCoef3`, `cumul3`, `cumul4`, `Distinct3`, `Distinct4`, `cumul3_eq`, `cumul4_eq`, `stdPolyExpect_eq_zero_of_omit` |
| Exact cubic Taylor evaluation for `d = 3` | `CubicExpansion3.lean` | `cubicTaylorApprox_d3_eq` |
| `Supp.tex` §2 Lemma 4 | `TripleCumulants.lean` | `lem5Const`, `lem5_subset`, `lem5` |
| Exact cubic Taylor evaluation for `d = 4` | `CubicExpansion4.lean` | `cubicTaylorApprox_d4_eq` |
| Pointwise fourth-order cumulant bounds & 4-tuple sum helpers | `MultivariateCumulantsPointwise.lean` | `approx4`, `pathTerm4`, `starTerm4`, `abs_cumul4_sub_approx4_le` |
| `Distinct4` reduction & index-overlap error bounds | `MultivariateCumulantsReduction.lean` | `sum4_distinct_approx4_eq`, `sum4_overlap_u1_u1_le`, `sum4_overlap_u1_u2_le` |
| `Supp.tex` §2 Lemma 3 | `MultivariateCumulants.lean` | `lem6Const`, `lem6_distinct_subset`, `lem6_distinct`, `lem6_repaired_subset`, `lem6_repaired`, `erratum_lem6_overlap` |
| PSD cross-block Frobenius & pairwise covariance bounds | `CovarianceBounds.lean` | `sum_H0_H1_sq_le`, `sum_offDiag_H0_H1_sq_le`, `abs_covTest_general_le`, `abs_covTest_H0_le`, `variance_VCount_le` |
| `Supp.tex` §2 Lemma 5 & unscaled `mTerm` variance lower bounds | `FourthMomentsVariance.lean` | `lem7_var_m_lower_pointwise`, `lem7_var_m_lower`, `var_mTerm_lower_unscaled_pointwise`, `var_mTerm_lower_unscaled` |
| Cauchy–Schwarz degree bounds & one-pair cumulant reductions | `FourthMomentsDegree.lean` | `sum_cube_abs_offDiag_sq_le`, `sum_star_H1_le_sum_cube`, `fourth_moment_sum_eq_sum_cumul4`, `abs_cumul4_one_pair_le` |
| Index-set partition & subset fourth-moment upper bound | `FourthMomentsSums.lean` | `abs_fourth_moment_sum_le` |
| Leading-term cancellation & Chebyshev sum estimates | `FourthMomentsBounds.lean` | `chebyshev_sum_one_cube_le`, `abs_I11_add_I22_le`, `abs_I11_add_I22_le_unscaled`, `abs_I11_mul_I23_le` |
| `Supp.tex` §2 Lemma 5 | `FourthMoments.lean` | `lem7_R`, `lem7_V`, `lem7_RBar`, `lem7_VBar`, `erratum_lem7_R_counterexample` |
| Unscaled fourth-moment & Gaussian tail bounds for Theorem 1 | `AsymptoticsBounds.lean` | `scaled_RBar_fourth_isLittleO`, `cross_VBar_RBar_sq_isLittleO`, `measureReal_RBar_lt_half_mul_p_sq_tendsto_zero` |
| `FDP-JASA.tex` §3.1 (Theorem 1, Corollary 1), `Supp.tex` §3 | `Asymptotics.lean` | `rTerm_sq_le`, `rTerm_sq_le_refined`, `thm1`, `corollary_asym_var_exact`, `corollary_asym_var_equal_alt` |
| Corollary 1 formalization note counterexample | `AsymptoticsErratum.lean` | `erratum_corollary_asym_var` |

## Verification

Build the entire formalization and verify all exported theorems use only standard Lean axioms:

```bash
lake build
lake exe axioms --module Papers.arxiv_2207_00926
```
