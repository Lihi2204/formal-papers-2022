# Analysis of the Dynamics Induced by a Competition Index in a Heterogeneous Population of Plants

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Antonin Della Noce and Paul-Henry Cournède**, *"Analysis of the dynamics
induced by a competition index in a heterogeneous population of plants: from an individual-based
model to a macroscopic model"*, [`arXiv:2207.01748v1`](https://arxiv.org/abs/2207.01748)
(source file `schneider_article.tex`, licensed under CC BY 4.0).

All declarations live inside `namespace Papers.arxiv_2207_01748` and are proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## Formalization Notes

The notes below record the formula and proof discrepancies identified in the compiled LaTeX source
of Antonin Della Noce and Paul-Henry Cournède, *"Analysis of the dynamics induced by a competition
index in a heterogeneous population of plants: from an individual-based model to a macroscopic
model"*, `arXiv:2207.01748v1` (`schneider_article.tex`)—each accompanied by a compiling Lean 4
counterexample on genuine model parameters and the amended statement formalized in this
development—followed by theorem-level side-condition notes.

---

### 1. Initial-Condition Discrepancy in the Competition-Free Gompertz Solution

* **Source location**: `arXiv:2207.01748v1`, Section 2.1, Equation (2)
  (`schneider_article.tex`, line 147).
* **Note**: Equation (2) states the analytical solution of the competition-free Gompertz
  initial-value problem
  $$\frac{ds}{dt}(t) = \gamma s(t)\left(\log\frac{S}{s_m} - \log\frac{s(t)}{s_m}\right), \qquad s(0) = s^0$$
  as
  $$s(t) = S\left(\frac{s^0}{s_m}\right)^{e^{-\gamma t}}.$$
  Evaluating this expression at $t = 0$ yields $S(s^0 / s_m)^1 = S s^0 / s_m$, which differs from
  the initial condition $s^0$ whenever $S \neq s_m$ and $s^0 > 0$.
* **Lean counterexample**: `Papers.arxiv_2207_01748.erratum_eq2_counterexample` in
  `Papers/arxiv_2207_01748/NumericalApproximation.lean` instantiates the valid parameters
  $s_m = 1$, $S = 2$, $\gamma = 1$, $s^0 = 2$ at $t = 0$, verifying
  $2 \cdot (2 / 1)^{e^{-1 \cdot 0}} = 4 \neq 2$.
* **Formalized statement**: The unique positive solution of the competition-free Gompertz equation
  with $s(0) = s^0$ is
  $$s(t) = s_m \left(\frac{s^0}{s_m}\right)^{e^{-\gamma t}} \left(\frac{S}{s_m}\right)^{1 - e^{-\gamma t}} = S\left(\frac{s^0}{S}\right)^{e^{-\gamma t}},$$
  formalized as `Papers.arxiv_2207_01748.gompertzSol` with derivative, uniqueness, and initial
  value verified in `hasDerivAt_gompertzSol`, `gompertzSol_unique`, and `gompertzSol_zero`
  (`Papers/arxiv_2207_01748/Basic.lean`).

---

### 2. Omitted $+4\lvert x_1\rvert^2$ Term in the Spatial Quadratic Bound

* **Source location**: `arXiv:2207.01748v1`, Section 3.3, Equation (50) (lines 954–956) and
  Appendix A.1, Equation (87) (lines 1626–1629).
* **Note**: Expanding $\lvert x_1' + x_2' - 2x_1\rvert^2$ for $x_1, x_1', x_2' \in \mathbb{R}^2$
  gives
  $$\lvert x_1' + x_2' - 2x_1\rvert^2 = 2\lvert x_1'\rvert^2 + 2\lvert x_2'\rvert^2 - \lvert x_1' - x_2'\rvert^2 + 4\lvert x_1\rvert^2 - 4\,x_1 \cdot (x_1' + x_2').$$
  Lines 954–956 and 1627–1629 omit the $+4\lvert x_1\rvert^2$ term when defining $k^x(x_1, \mu_1, \mu_2)^2$
  (and line 955 also repeats $\mu_1$ in both quadratic integrals instead of $\mu_1$ and $\mu_2$).
  Without $+4\lvert x_1\rvert^2$, taking $\mu_1 = \mu_2 = \delta_{x_0}$ and $x_1 = x_0 \neq 0$ makes
  the left-hand side equal $0$ while the printed right-hand side equals $-4\lvert x_0\rvert^2 < 0$,
  which cannot equal a square $k^x(\dots)^2 \ge 0$.
* **Lean counterexample**: `Papers.arxiv_2207_01748.erratum_kx_counterexample` in
  `Papers/arxiv_2207_01748/NumericalApproximation.lean` takes $x_0 = (1, 0) \in \mathbb{R}^2$ under
  $\mu_1 = \mu_2 = \delta_{x_0}$, verifying that the left-hand side is $0$, the unadjusted
  expression is $-4 < 0$, and including $+4\lvert x_1\rvert^2$ gives $0 \le 0$.
* **Formalized statement**: Defining
  $$k^x(x_1, \mu_1, \mu_2) = \sqrt{2\int_{\mathbb{R}^2} \lvert x\rvert^2\,\mu_1(dx) + 2\int_{\mathbb{R}^2} \lvert x\rvert^2\,\mu_2(dx) + 4\lvert x_1\rvert^2 - 4\,x_1 \cdot \left(\int_{\mathbb{R}^2} x\,\mu_1(dx) + \int_{\mathbb{R}^2} x\,\mu_2(dx)\right)}$$
  ensures nonnegativity of the radicand and preserves the spatial bound with the exact leading
  coefficient $2 \int \lvert x\rvert\,\mu_2(dx)$ from Eq. (50) and Theorem 2. Formalized in
  `spatialQuadKernel` and `integral_norm_add_sub_two_sq_le`
  (`Papers/arxiv_2207_01748/DobrushinBounds.lean`), `dobrushinFunctionalB`
  (`Papers/arxiv_2207_01748/DobrushinStability.lean`), and `integral_spatial_sq_diff_le`
  (`Papers/arxiv_2207_01748/DobrushinGronwall.lean`).

---

### 3. Constant $\alpha_S$ in the Dobrushin Stability Inequality

* **Source location**: `arXiv:2207.01748v1`, Section 3.3, Equation (51) (line 963)
  and Appendix A.1 (line 1640).
* **Note**: In Appendix A.1 (lines 1486–1490), the partial derivative bound
  $$\left\lvert \frac{\partial \mathcal{S}}{\partial S}(t, s, \gamma, S, C) \right\rvert = \left\lvert C \left(\frac{s}{s_m}\right)^{e^{-\gamma t}} \left(\frac{S}{s_m}\right)^{C - 1} \right\rvert \le \frac{s_0^{\max}}{s_m}$$
  is correctly derived and applied at line 1490. However, line 963 (Equation (51)) and line 1640
  replace the denominator $s_m$ by $S_m$, writing $\alpha_S = s_0^{\max} / S_m$. Because $S_m > s_m$,
  $s_0^{\max} / S_m < s_0^{\max} / s_m$, so the bound $\lvert \partial \mathcal{S}/\partial S\rvert \le s_0^{\max} / S_m$
  fails whenever $S_m > 4 s_m$ (for instance at $t = 0$, $s = s_0^{\max}$, $S = S_m$, and $C = 1/2$,
  where $\lvert \partial \mathcal{S}/\partial S\rvert = \frac{1}{2}(s_0^{\max}/s_m)(S_m/s_m)^{-1/2} > s_0^{\max}/S_m$).
* **Lean counterexample**: `Papers.arxiv_2207_01748.erratum_alphaS_counterexample` in
  `Papers/arxiv_2207_01748/NumericalApproximation.lean` evaluates the partial derivative at
  $s_m = 1$, $s_0^{\max} = 2$, $S_m = 5$, $R_M = 3$, $t = 0$, $s = 2$, $S = 5$, $C = 1/2$,
  verifying $\frac{1}{2} \cdot 2 \cdot 5^{-1/2} = \frac{1}{\sqrt{5}} > \frac{2}{5} = s_0^{\max} / S_m$
  while $\frac{1}{\sqrt{5}} \le 2 = s_0^{\max} / s_m$.
* **Formalized statement**: Setting $\alpha_S = s_0^{\max} / s_m$ (as in lines 1488 and 1490) makes the
  Lipschitz bound in $S$ hold unconditionally across the entire parameter domain $S \in [S_m, s_m e^{R_M}]$
  and $C \in [-1, 1]$, formalized in `flowProfile_S_lip` (`Papers/arxiv_2207_01748/DobrushinBounds.lean`)
  and `dobrushinAlphaS` (`Papers/arxiv_2207_01748/DobrushinStability.lean`).

---

### 4. Variation-of-Constants Prefactor $\gamma$ vs. $\gamma_N$ in Appendix A.1 (Equations (71) and (73))

* **Source location**: `arXiv:2207.01748v1`, Appendix A.1, Equations (71) and (73)
  (`schneider_article.tex`, lines 1413–1419 and 1441–1444), versus Section 3.1, Proposition 2,
  Equation (16) (lines 449–459), and Section 3.3, Equations (49)–(53) (lines 930–998).
* **Note**: In Proposition 2 (Equation (16)), the empirical flow satisfies
  $$\frac{d}{dt}\log\!\left(\frac{\hat{s}_N(t)}{s_m}\right) = \gamma_1\log\!\left(\frac{S_1}{s_m}\right)\left(1 - \frac{N}{N-1}\int C(\dots)\,d\hat{\mu}_N(\tau)\right) - \gamma_N(\theta_1)\log\!\left(\frac{\hat{s}_N(t)}{s_m}\right),$$
  so the variation-of-constants integral carries the prefactor $\gamma_1$ rather than
  $\gamma_N(\theta_1)$. Equations (71) and (73) misprint $\gamma_N(\theta_1)$ in front of the integral,
  leading the paper to claim $C_N \in [-1, 1]$ (Equation (72)). With the true prefactor $\gamma_1$,
  for $N \ge 2$ we have $\gamma_1 / \gamma_N(\theta_1) \le 2$, so $C_N \in [-2, 2]$ can exceed $1$;
  the exponential factor $e^{R_M}$ in Equations (49)–(53) is accordingly replaced by $e^{2 R_M}$ in
  `dobrushinStabilityRhs`, `dobrushinFunctionalA`, `dobrushinFunctionalB`, `dobrushinAlphaGamma`, and
  `dobrushinBetaN`, together with the $2 s_0^{\max} e^{2 R_M} R_M / (N - 1)$ leading $O(1/(N - 1))$ term
  in `dobrushin_gap_gronwall` and `dobrushinStabilityRhs` (where `dobrushinFunctionalA` also retains the
  $\log(S / s_m)$ factor from Appendix A.1 line 1639 omitted in Eq. (50), line 949, and
  `dobrushinStabilityRhs` retains the $1 / \beta_N$ factor on the $\alpha_\gamma$ term from
  Eq. (52), line 977, omitted in Eq. (53), line 993).
* **Lean counterexample**: `Papers.arxiv_2207_01748.erratum_eq71_prefactor_counterexample` in
  `Papers/arxiv_2207_01748/NumericalApproximation.lean` takes $N = 2$, $s_m = 1$, $R_M = 2$,
  $S = e$, $\gamma = 1$ (so $\gamma_N = 3/4$) at zero competition and $t = 2$, verifying that the
  printed formula gives $1 - e^{-3/2} < 1$ whereas the true competition exponent is
  $\frac{4}{3}(1 - e^{-3/2}) > 1$.
* **Formalized statement**: `empiricalFlow_integral_eq` (`Papers/arxiv_2207_01748/EmpiricalFlowMap.lean`)
  proves the exact variation-of-constants identity from Proposition 2, and `DobrushinStability.lean` /
  `DobrushinGronwall.lean` / `DobrushinWasserstein.lean` establish the complete Dobrushin $W_1$
  stability inequality with exact functionals `dobrushinFunctionalA`, `dobrushinFunctionalB`, and
  `dobrushinAlphaGamma`, preserving Theorem 2 intact.

---

### 5. Product-of-Marginals Coupling vs. Joint Coupling in Section 3.3

* **Source location**: `arXiv:2207.01748v1`, Section 3.3 (`schneider_article.tex`, lines 867–875,
  934–941, and 977–980).
* **Note**: Lines 873–874 form an initial coupling $\pi_0 = \pi_s \otimes \pi_x \otimes \pi_S \otimes \pi_\gamma$
  from four marginal couplings and claim $\pi_0 \in \Pi(\hat{\mu}_N(0), \mu_0)$. Whenever the
  coordinates $(s^0, x, S, \gamma)$ of $\mu_0$ are correlated (as in Section 2.4.1, lines 322–360),
  the product coupling has second marginal $\mu_0^s \otimes \mu_0^x \otimes \mu_0^S \otimes \mu_0^\gamma \neq \mu_0$.
* **Lean counterexample**: `Papers.arxiv_2207_01748.erratum_product_coupling_counterexample` in
  `Papers/arxiv_2207_01748/NumericalApproximation.lean` constructs $\mu_0 = \frac{1}{2}\delta_{(1,0,4,1)} + \frac{1}{2}\delta_{(2,0,5,1)}$
  (satisfying Eq. (42) with $s_m = 1/2 < s_0^{\min} = 3/4 < s_0^{\max} = 5/2 < S_m = 3 < 4, 5 < \frac{1}{2} e^3$)
  and four valid marginal self-couplings $\pi_s, \pi_x, \pi_S, \pi_\gamma$, verifying that their
  product $\pi_0$ assigns mass $1/4$ to $\{(1,0,5,1)\}$ in its second marginal whereas $\mu_0\{(1,0,5,1)\} = 0$.
* **Formalized statement**: `dobrushin_gap_gronwall` and `dobrushin_coupling_wasserstein_bound` hold
  for any valid joint coupling $\pi_0 \in \Pi(\hat{\mu}_N(0), \mu_0)$, and `dobrushin_wasserstein_bound`
  bounds $W_1(\hat{\mu}_N(t), \mu_\infty(t))$ in terms of the joint $2$-Wasserstein distance
  $W_2(\hat{\mu}_N(0), \mu_0)$ on $\mathbb{R}_+^* \times \Theta$, preserving Theorem 2 (`tendsto_meanFieldLimit_ae`).

---

### 6. Positive Growth-Rate Support ($0 < \gamma$ a.s.) and $N \ge 2$ in Theorem 2

* **Source location**: `arXiv:2207_01748v1`, Section 3.3, Theorem 2 (`schneider_article.tex`,
  lines 844–864).
* **Note**: `tendsto_meanFieldLimit_ae` (`Papers/arxiv_2207_01748/MeanFieldLimit.lean`) includes
  the explicit almost-sure support hypothesis $0 < \gamma$ (`0 < z.2.2.2` $\mu_0$-a.s.), matching
  the positivity requirement $\gamma_i > 0$ from Propositions 1–2 needed to ensure well-posedness and
  positivity of $\hat{s}_N$, and indexes the finite-population sequence by $N = n + 2 \ge 2$ to avoid
  division by $N - 1 = 0$. All additional integrability and finite-$2$-moment conditions needed by
  the strong law of large numbers and Varadarajan's theorem are deduced internally from `hsupp` and
  `hμ₀x_sq`.

---

### 7. Linear-Growth Uniqueness Class in Theorem 1

* **Source location**: `arXiv:2207.01748v1`, Section 3.2, Theorem 1 (`schneider_article.tex`,
  Equation (23), lines 535–555).
* **Note**: In `existsUnique_meanFieldFlow` (`Papers/arxiv_2207_01748/MeanFieldExistence.lean`),
  uniqueness of the mean-field flow $s_\infty$ is established within the weighted linear-growth
  class in logarithmic coordinates $r(t, r_0, \theta) = \log(s(t, s_m e^{r_0}, \theta) / s_m)$,
  matching the weighted Banach space $\mathcal{SL}$ (with weight $1 + \lvert r_0\rvert$) used in
  the paper's Banach fixed-point proof of Theorem 1.

## Source & Attribution

- **Title**: *Analysis of the dynamics induced by a competition index in a heterogeneous population of plants: from an individual-based model to a macroscopic model*
- **Author(s)**: Antonin Della Noce, Paul-Henry Cournède
- **Copyright**: Copyright © 2022 Antonin Della Noce, Paul-Henry Cournède (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.01748 (`arXiv:2207.01748`); arXiv math.AP (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Source-to-Module Mapping

| Paper Section | Content Formalized | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| **Sections 2.1–2.2** (Eqs. (1)–(3)) | Parameter spaces `Θ`, competition-free Gompertz ODE and exact analytical solution, pairwise competition potential `C(s, s', d)`, logarithmic potential `C_r(r, r', d)`, individual competition index `C_i^N`, and coupled `N`-plant system | [`Basic.lean`](Papers/arxiv_2207_01748/Basic.lean) | `ThetaSet`, `OpenThetaSet`, `gompertzDeriv`, `gompertzSol`, `hasDerivAt_gompertzSol`, `gompertzSol_unique`, `competitionPotential`, `logCompetitionPotential`, `competitionPotential_nonneg`, `competitionPotential_le_one`, `finiteCompetitionIndex`, `plantSystemRhs` |
| **Section 2.3** (Lemma 1, Proposition 1, Eqs. (4)–(8)) | Linear differential Grönwall comparison bounds, global well-posedness and uniqueness of the coupled `N`-plant system, strict invariance `sₘ < s_i(t) < S_i`, competition index bounds `0 ≤ C_i^N(t) ≤ 1`, and variation-of-constants integral representation | [`FinitePopulation.lean`](Papers/arxiv_2207_01748/FinitePopulation.lean) | `gronwall_linear_le`, `gronwall_linear_ge`, `existsUnique_finitePlantSol`, `finitePlantSol`, `finitePlantSol_mem_Ioo`, `finiteCompetitionIndex_finitePlantSol_mem_Icc`, `finitePlantSol_integral_eq` |
| **Section 3.1 & App. A.1** (Def. 1, Prop. 2, Eqs. (12)–(22), (71)) | Population empirical measure `μ̂_N(t, z⁰_{1:N})`, empirical competition index `Ĉ_N(s, x, μ)`, effective damping rate `γ_N(θ)`, global existence/uniqueness of the empirical flow `ŝ_N`, uniform bounds Eq. (19), particle consistency, continuity/measurability, pushforward identity Eq. (14), and integral formula Eq. (71) | [`EmpiricalFlow.lean`](Papers/arxiv_2207_01748/EmpiricalFlow.lean), [`EmpiricalFlowMap.lean`](Papers/arxiv_2207_01748/EmpiricalFlowMap.lean) | `populationEmpiricalMeasure`, `meanCompetitionPotential`, `empiricalCompetitionIndex`, `effectiveGamma`, `existsUnique_empiricalFlow`, `empiricalFlow`, `empiricalFlow_bounds`, `empiricalFlow_eq_finitePlantSol`, `continuousOn_empiricalFlow`, `measurable_empiricalFlow`, `populationEmpiricalMeasure_eq_map_empiricalFlow`, `empiricalFlow_integral_eq` |
| **Section 3.2 & App. A.1** (Theorem 1, Eqs. (23)–(39), (56)) | Logarithmic-coordinate reformulation, weighted Banach space `𝒮ℒ_{t₀, δt}`, contraction operator `Φ`, moment propagation and Grönwall growth bound Eq. (31), global existence and uniqueness of the mean-field flow `s_∞(t, s₀, θ)`, mean-field distribution `μ_∞(t)`, integral representation Eq. (56), and strict invariance `sₘ < s_∞(t, s₀, θ) < S` | [`MeanFieldLogFlow.lean`](Papers/arxiv_2207_01748/MeanFieldLogFlow.lean), [`MeanFieldExistence.lean`](Papers/arxiv_2207_01748/MeanFieldExistence.lean) | `logInitialMeasure`, `SLSpace`, `meanFieldPhi`, `exists_local_logMeanFieldSol`, `logMeanFieldSol_moment_and_growth`, `logMeanFieldSol_unique_on_Icc`, `meanFieldCompetitionIndex`, `meanFieldRhs`, `existsUnique_meanFieldFlow`, `meanFieldFlow`, `meanFieldMeasure`, `meanFieldFlow_integral_eq`, `meanFieldFlow_mem_Ioo` |
| **Section 3.3 & App. A.1** (Eqs. (45)–(53), (71)–(88)) | Weighted phase-space metrics `m_Θ`, `m_𝒵`, flow profile `𝒮(t, s, γ, S, C)` partial Lipschitz bounds, competition potential variation bounds, quadratic spatial kernel `k^x`, functionals `A(μ)`, `B(μ₁, μ₂)`, coefficients `α_S`, `α_γ`, `β_N`, Grönwall bound on `D_N^{π₀}(t)`, and Dobrushin `W₁` stability inequality | [`DobrushinBounds.lean`](Papers/arxiv_2207_01748/DobrushinBounds.lean), [`DobrushinStability.lean`](Papers/arxiv_2207_01748/DobrushinStability.lean), [`DobrushinGronwall.lean`](Papers/arxiv_2207_01748/DobrushinGronwall.lean), [`DobrushinWasserstein.lean`](Papers/arxiv_2207_01748/DobrushinWasserstein.lean) | `thetaDist`, `phaseDist`, `wassersteinPhaseCost`, `flowProfile`, `competitionPotential_variation_bound`, `spatialQuadKernel`, `dobrushinFunctionalA`, `dobrushinFunctionalB`, `dobrushinBetaN`, `dobrushinStabilityRhs`, `dobrushin_gap_gronwall`, `dobrushin_wasserstein_bound` |
| **Section 3.3** (Theorem 2, Eqs. (42)–(43), (54)–(55)) | Almost-sure convergence `lim_{N→∞} W₁(μ̂_N(t), μ_∞(t)) = 0` for all `t ≥ 0` via the strong law of large numbers, empirical `W₂` convergence, and Dobrushin stability | [`MeanFieldLimit.lean`](Papers/arxiv_2207_01748/MeanFieldLimit.lean) | `tendsto_dobrushinFunctionalA_empiricalMeasure_ae`, `tendsto_dobrushinFunctionalB_empiricalMeasure_ae`, `tendsto_meanFieldLimit_ae` |
| **Section 3.4** (Eqs. (57)–(70)) | Piecewise-constant competition potential integral evaluation, Gompertz comparison bounds, multi-index sets `A^k_d` and cardinality formula `n(k, d)`, polynomial feature families `q^k_d`, `f^3_d`, `f^5_d`, clamped `[0, 1]` predictors, and compiling formalization notes witnesses | [`NumericalApproximation.lean`](Papers/arxiv_2207_01748/NumericalApproximation.lean) | `piecewiseCompetitionIntegral`, `piecewiseCompetitionIntegral_eq`, `approxMeanFieldFlow_gompertz_bounds`, `multiIndexSet`, `card_multiIndexSet_eq_sum`, `polyFeature`, `initialSpatialFeature`, `stepSpatialFeature`, `clampedPotentialPredictor` |

---
