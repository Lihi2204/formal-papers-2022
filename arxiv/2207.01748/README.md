# Analysis of the Dynamics Induced by a Competition Index in a Heterogeneous Population of Plants

Lean 4 formalization of **Antonin Della Noce and Paul-Henry Cournède**, *"Analysis of the dynamics
induced by a competition index in a heterogeneous population of plants: from an individual-based
model to a macroscopic model"*, [`arXiv:2207.01748v1`](https://arxiv.org/abs/2207.01748)
(source file `schneider_article.tex`, licensed under CC BY 4.0).

All declarations live inside `namespace Papers.arxiv_2207_01748` and are proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## Formalization Notes

The notes below record three formula discrepancies identified in the compiled LaTeX source of
Antonin Della Noce and Paul-Henry Cournède, *"Analysis of the dynamics induced by a competition
index in a heterogeneous population of plants: from an individual-based model to a macroscopic
model"*, `arXiv:2207.01748v1` (`schneider_article.tex`)—each accompanied by a compiling Lean 4
counterexample on genuine model parameters and the amended statement formalized in this
development—followed by three proof-level and statement-level formalization notes.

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

* **Source location**: `arXiv:2207.01748v1`, Section 3.3 (lines 954–956) and
  Appendix A.1 (lines 1626–1629).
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
  ensures nonnegativity of the radicand and preserves the Dobrushin stability bound (Theorem 2).
  Formalized in `spatialQuadKernel` and `integral_norm_add_sub_two_sq_le`
  (`Papers/arxiv_2207_01748/DobrushinBounds.lean`).

---

### 3. Constant $\alpha_S$ in the Dobrushin Stability Inequality (Equation (27))

* **Source location**: `arXiv:2207.01748v1`, Section 3.3, Equation (27) (line 963)
  and Appendix A.1 (line 1640).
* **Note**: In Appendix A.1 (lines 1486–1490), the partial derivative bound
  $$\left\lvert \frac{\partial \mathcal{S}}{\partial S}(t, s, \gamma, S, C) \right\rvert = \left\lvert C \left(\frac{s}{s_m}\right)^{e^{-\gamma t}} \left(\frac{S}{s_m}\right)^{C - 1} \right\rvert \le \frac{s_0^{\max}}{s_m}$$
  is correctly derived and applied at line 1490. However, line 963 (Equation (27)) and line 1640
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

### 4. Constant Adjustment $\exp(2 R_M)$ in the Intermediate Dobrushin Stability Bound (Equation (27))

* **Source location**: `arXiv:2207.01748v1`, Section 3.3, Equation (27) and Appendix A.1.
* **Note**: In the intermediate Dobrushin stability estimate (Equation (27)), the empirical
  competition term satisfies $C_N \le 2$ rather than $C_N \le 1$, so the exponential factor
  $e^{R_M}$ is replaced by $e^{2 R_M}$ in `dobrushinStabilityRhs`
  (`Papers/arxiv_2207_01748/DobrushinGronwall.lean`) as well as in the companion functionals and
  coefficients `dobrushinFunctionalA`, `dobrushinFunctionalB`, `dobrushinAlphaGamma`, and
  `dobrushinBetaN` (`Papers/arxiv_2207_01748/DobrushinStability.lean`). This constant adjustment
  preserves the finite-horizon Dobrushin $W_1$ stability inequality and does not weaken the
  almost-sure convergence established in Theorem 2.

---

### 5. Positive Growth-Rate Support Hypothesis ($0 < \gamma$ a.s.) in Theorem 2

* **Source location**: `arXiv:2207.01748v1`, Section 3.3, Theorem 2.
* **Note**: `tendsto_meanFieldLimit_ae` (`Papers/arxiv_2207_01748/MeanFieldLimit.lean`) includes
  the explicit almost-sure support hypothesis $0 < \gamma$ (`0 < z.2.2.2` $\mu_0$-a.s.), matching
  the positivity requirement $\gamma_i > 0$ from Proposition 1 and Proposition 2 needed to ensure
  well-posedness and positivity of the finite-population empirical flow $\hat{s}_N$.

---

### 6. Linear-Growth Uniqueness Class in Theorem 1

* **Source location**: `arXiv:2207.01748v1`, Section 3.2, Theorem 1.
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
| **Sections 2.1–2.2** (Eqs. (1)–(4)) | Parameter spaces `Θ`, competition-free Gompertz ODE and exact analytical solution, pairwise competition potential `C(s, s', d)`, logarithmic potential `C_r(r, r', d)`, individual competition index `C_i^N`, and coupled `N`-plant system | [`Basic.lean`](Papers/arxiv_2207_01748/Basic.lean) | `ThetaSet`, `OpenThetaSet`, `gompertzDeriv`, `gompertzSol`, `hasDerivAt_gompertzSol`, `gompertzSol_unique`, `competitionPotential`, `logCompetitionPotential`, `competitionPotential_nonneg`, `competitionPotential_le_one`, `finiteCompetitionIndex`, `plantSystemRhs` |
| **Section 2.3** (Lemma 1, Proposition 1, Eqs. (5)–(9)) | Linear differential Grönwall comparison bounds, global well-posedness and uniqueness of the coupled `N`-plant system, strict invariance `sₘ < s_i(t) < S_i`, competition index bounds `0 ≤ C_i^N(t) ≤ 1`, and variation-of-constants integral representation | [`FinitePopulation.lean`](Papers/arxiv_2207_01748/FinitePopulation.lean) | `gronwall_linear_le`, `gronwall_linear_ge`, `existsUnique_finitePlantSol`, `finitePlantSol`, `finitePlantSol_mem_Ioo`, `finiteCompetitionIndex_finitePlantSol_mem_Icc`, `finitePlantSol_integral_eq` |
| **Section 3.1 & App. A.1** (Def. 1, Prop. 2, Eqs. (10)–(16), (28)) | Population empirical measure `μ̂_N(t, z⁰_{1:N})`, empirical competition index `Ĉ_N(s, x, μ)`, effective damping rate `γ_N(θ)`, global existence/uniqueness of the empirical flow `ŝ_N`, uniform bounds Eq. (16), particle consistency, continuity/measurability, pushforward identity Eq. (11), and integral formula Eq. (28) | [`EmpiricalFlow.lean`](Papers/arxiv_2207_01748/EmpiricalFlow.lean), [`EmpiricalFlowMap.lean`](Papers/arxiv_2207_01748/EmpiricalFlowMap.lean) | `populationEmpiricalMeasure`, `meanCompetitionPotential`, `empiricalCompetitionIndex`, `effectiveGamma`, `existsUnique_empiricalFlow`, `empiricalFlow`, `empiricalFlow_bounds`, `empiricalFlow_eq_finitePlantSol`, `continuousOn_empiricalFlow`, `measurable_empiricalFlow`, `populationEmpiricalMeasure_eq_map_empiricalFlow`, `empiricalFlow_integral_eq` |
| **Section 3.2 & App. A.1** (Theorem 1, Eqs. (18)–(25), (32)) | Logarithmic-coordinate reformulation, weighted Banach space `𝒮ℒ_{t₀, δt}`, contraction operator `Φ`, moment propagation and Grönwall growth bound Eq. (24), global existence and uniqueness of the mean-field flow `s_∞(t, s₀, θ)`, mean-field distribution `μ_∞(t)`, integral representation Eq. (32), and strict invariance `sₘ < s_∞(t, s₀, θ) < S` | [`MeanFieldLogFlow.lean`](Papers/arxiv_2207_01748/MeanFieldLogFlow.lean), [`MeanFieldExistence.lean`](Papers/arxiv_2207_01748/MeanFieldExistence.lean) | `logInitialMeasure`, `SLSpace`, `meanFieldPhi`, `exists_local_logMeanFieldSol`, `logMeanFieldSol_moment_and_growth`, `logMeanFieldSol_unique_on_Icc`, `meanFieldCompetitionIndex`, `meanFieldRhs`, `existsUnique_meanFieldFlow`, `meanFieldFlow`, `meanFieldMeasure`, `meanFieldFlow_integral_eq`, `meanFieldFlow_mem_Ioo` |
| **Section 3.3 & App. A.1** (Eqs. (26)–(29)) | Weighted phase-space metrics `m_Θ`, `m_𝒵`, flow profile `𝒮(t, s, γ, S, C)` partial Lipschitz bounds, competition potential variation bounds, quadratic spatial kernel `k^x`, functionals `A(μ)`, `B(μ₁, μ₂)`, coefficients `α_S`, `α_γ`, `β_N`, Grönwall bound on `D_N^{π₀}(t)`, and Dobrushin `W₁` stability inequality | [`DobrushinBounds.lean`](Papers/arxiv_2207_01748/DobrushinBounds.lean), [`DobrushinStability.lean`](Papers/arxiv_2207_01748/DobrushinStability.lean), [`DobrushinGronwall.lean`](Papers/arxiv_2207_01748/DobrushinGronwall.lean), [`DobrushinWasserstein.lean`](Papers/arxiv_2207_01748/DobrushinWasserstein.lean) | `thetaDist`, `phaseDist`, `wassersteinPhaseCost`, `flowProfile`, `competitionPotential_variation_bound`, `spatialQuadKernel`, `dobrushinFunctionalA`, `dobrushinFunctionalB`, `dobrushinBetaN`, `dobrushinStabilityRhs`, `dobrushin_gap_gronwall`, `dobrushin_wasserstein_bound` |
| **Section 3.3** (Theorem 2, Eqs. (30)–(31)) | Almost-sure convergence `lim_{N→∞} W₁(μ̂_N(t), μ_∞(t)) = 0` for all `t ≥ 0` via the strong law of large numbers, empirical `W₂` convergence, and Dobrushin stability | [`MeanFieldLimit.lean`](Papers/arxiv_2207_01748/MeanFieldLimit.lean) | `tendsto_dobrushinFunctionalA_empiricalMeasure_ae`, `tendsto_dobrushinFunctionalB_empiricalMeasure_ae`, `tendsto_meanFieldLimit_ae` |
| **Section 3.4** (Eqs. (32)–(38)) | Piecewise-constant competition potential integral evaluation, Gompertz comparison bounds, multi-index sets `A^k_d` and cardinality formula `n(k, d)`, polynomial feature families `q^k_d`, `f^3_d`, `f^5_d`, clamped `[0, 1]` predictors, and compiling formalization notes witnesses | [`NumericalApproximation.lean`](Papers/arxiv_2207_01748/NumericalApproximation.lean) | `piecewiseCompetitionIntegral`, `piecewiseCompetitionIntegral_eq`, `approxMeanFieldFlow_gompertz_bounds`, `multiIndexSet`, `card_multiIndexSet_eq_sum`, `polyFeature`, `initialSpatialFeature`, `stepSpatialFeature`, `clampedPotentialPredictor` |

---
