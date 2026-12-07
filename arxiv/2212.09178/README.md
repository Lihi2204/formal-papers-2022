# Formalization of *Support Vector Regression: Risk Quadrangle Framework* (`arXiv:2212.09178v6`)

> This formalization is of v6 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Anton Malandii and Stan Uryasev,
*Support Vector Regression: Risk Quadrangle Framework* (`arXiv:2212.09178v6`), under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` placeholders and
zero custom axioms. All paper-specific declarations are isolated inside
`namespace Papers.arxiv_2212_09178`.

## Formalization Notes

Ten compiled-source discrepancies are formally refuted and repaired in [Formalization Notes](#formalization-notes):
1. **Definition A.1 `(V4)` & Theorem A.1(b),(e)** (`main.tex:1344, 1361`): strict aversity
   `E[X] < V(X)` requires `X ≠ 0` rather than `X ≠ const` (`errata1_regret_aversity_counterexample`).
2. **Proposition 3.4 & Eq. `(4.14)`** (`main.tex:681, 958-961`): `S_ε(X)` requires the intersection
   `(q_{(1-α)/2}(X) + ε) ∩ (q_{(1+α)/2}(X) - ε)` rather than the Minkowski-sum union
   (`errata2_vapnik_statistic_counterexample`).
3. **Proposition 4.1(ii)** (`main.tex:761-766`): universal quantification over `[P(|Z*| < ε),
   P(|Z*| ≤ ε))` fails at atoms and when `2 ε ≥ essSup Y - essInf Y`
   (`errata3_epsSVR_not_nuSVR_at_lower_endpoint`).
4. **Property 4.1 & Lemma 4.7** (`main.tex:968-1013`): require homoskedastic residual independence
   `X ⊥ Z*` and translation equivariance of `S` (`errata_4_heteroskedastic_counterexample`), and
   empirical `l → ∞` expectation convergence requires i.i.d. sampling and uniform integrability
   (`svr_estimation_empirical_iid_tendsto_integral`).
5. **Section 4.4 Eqs. `(4.22)–(4.26)`** (`main.tex:1030-1057`): missing `(1 - α)` and
   `1 / (2 (1 - α))` rescaling in `(4.22)–(4.23)` and missing integrality `l (1 - α) ∈ ℕ` for
   `Q_α` / `Q_k` (`errata_5_stable_regression_counterexample`).
6. **Section 5 Laplace density** (`main.tex:1205`): printed `(2d)⁻¹ exp(-|x - a| / (2d))`
   integrates to `2 ≠ 1` (`errata_6_laplace_density_integral_eq_two`).
7. **Remark 3** (`main.tex:699-701`): absolute continuity alone
   allows flat CDF plateaus with non-singleton quantiles (`errata_remark3_ac_plateau_counterexample`).
8. **Remark 5 Eq. `(4.6)`** (`main.tex:834-835`): strict inequality
   `2 ε < essSup Z̄(w*) - essInf Z̄(w*)` can tighten to equality (`errata_remark5_eq4_6_counterexample`).
9. **Section 4.4 Step 4** (`main.tex:1068`): `α* = P(|ε_i| ≤ x)` requires centering at `μ = E[ε_i]`
   and zero boundary atom mass (`errata_step4_optimal_alpha_counterexample`).
10. **Section 5.2 Eq. `(5.2)`** (`main.tex:1213, 1225`): dual rescaling matches primal
    `λ = 1 / (C l)` rather than `λ = 1 / (2 C l)` (`errata_sec5_primal_dual_lambda_counterexample`).

Formalization target: Anton Malandii and Stan Uryasev, *Support Vector Regression: Risk
Quadrangle Framework*, [`arXiv:2212.09178v6`](https://arxiv.org/abs/2212.09178).

All items below concern compiled statements in `main.tex`
(`arXiv:2212.09178v6`) whose exact printed quantifiers, formulas, or hypotheses admit
counterexamples under the paper's stated assumptions. Each discrepancy is paired with a compiling
Lean 4 counterexample on canonical carriers satisfying all standing assumptions and with a sharp
amended formulation proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

---

### Note 1: Strict Aversity Hypothesis `(V4)` and Risk Quadrangle Theorem

* **Source location**: `main.tex:1344` (Appendix A.1,
  Definition A.1 `(V4)`) and Theorem A.1 parts (b) and (e) (`main.tex:1361-1416`).
* **Printed statement vs. discrepancy**: Definition A.1 `(V4)` states strict aversity of a
  regular regret measure `V` as `E[X] < V(X)` for every non-constant `X` (`X ≠ const`),
  whereas the Rockafellar–Uryasev (2013) definition of regular regret measure requires `E[X] < V(X)`
  for every nonzero `X ≠ 0` (`E(X) = V(X) - E[X] > 0` for all `X ≠ 0`). Requiring strict aversity
  only on non-constant `X` allows `E(c) = 0` on nonzero constant random variables `c ≠ 0`, causing
  the correspondence `E(X) = V(X) - E[X]` in Theorem A.1(b),(e) to fail axiom `(E4)`.
* **Compiled counterexample**: `Papers.arxiv_2212_09178.errata1_regret_aversity_counterexample`
  (`Papers/arxiv_2212_09178/Quadrangles.lean`) constructs on uniform `Bool` the functional
  `V(X) = E[X] + ‖X - E[X]‖_{L²}`, proving `V 0 = 0`, convexity, closed real sublevel sets, and
  `E[X] < V(X)` for all non-constant `X`, while `Lp.const 2 P 1 ≠ 0` yet `E(Lp.const 2 P 1) = 0`,
  so `¬ IsRegularErrorMeasure P E`.
* **Formalization**: Use the canonical Rockafellar–Uryasev `(V4)` axiom `X ≠ 0 → E[X] < V(X)`
  (`IsRegularRegretMeasure`), under which the full bijection and quadrangle generation hold in
  `quadrangleTheorem_partA` through `quadrangleTheorem_partE`
  (`Papers/arxiv_2212_09178/Quadrangles.lean`).

---

### Note 2: Quantile Symmetric Average Quadrangle Statistic (`S_ε(X)`)

* **Source location**: `main.tex:681` (Proposition 3.4) and `main.tex:958-961` (Eq. `(4.14)`,
  in Section 4.3).
* **Printed statement vs. discrepancy**: The statistic `S_ε(X) = argmin_c E_ε(X - c)` is printed
  as the union of interval midpoints
  `⋃_{α ∈ A_ε(X)} S_α(X) = ⋃_{α ∈ A_ε(X)} (1/2) (q_{(1-α)/2}(X) + q_{(1+α)/2}(X))`, where
  `A + B` denotes the Minkowski sum of quantile intervals. When `q_{(1-α)/2}(X)` or
  `q_{(1+α)/2}(X)` is a non-degenerate interval, the Minkowski sum allows points `c` for which
  `c - ε` and `c + ε` do not simultaneously belong to their respective quantile intervals.
  The exact Rockafellar–Uryasev excess-loss optimality condition at `t = ε` requires both
  `c - ε ∈ q_{(1-α)/2}(X)` and `c + ε ∈ q_{(1+α)/2}(X)`, i.e., the intersection
  `(q_{(1-α)/2}(X) + ε) ∩ (q_{(1+α)/2}(X) - ε)` (`vapnikShiftedQuantileStatistic`). Note also that
  `E_ε(X)` fails axiom `(E4)` whenever `ε > 0` (`not_isRegularErrorMeasure_vapnikError_of_pos`,
  vanishing on nonzero constant `Lp.const 2 P ε`).
* **Compiled counterexample**: `Papers.arxiv_2212_09178.errata2_vapnik_statistic_counterexample`
  (`Papers/arxiv_2212_09178/Quadrangles.lean`) takes the uniform distribution on `Fin 10` with
  `X i = 0` for `i < 7` and `X i = 2` for `i ≥ 7` at `ε = 1 / 2`. Here `2 ε < essSup X - essInf X`
  holds, `2 / 5 ∈ vapnikAlphaSet P (1 / 2) X` (with `q_{3/10}(X) = {0}`, `q_{7/10}(X) = [0, 2]`),
  and `0 ∈ cvarNormStatistic P (2 / 5) X`, yet `0 ∉ vapnikStatistic P (1 / 2) X` whereas
  `1 / 2 ∈ vapnikStatistic P (1 / 2) X`.
* **Formalization**: State the quadrangle statistic via `vapnikShiftedQuantileStatistic P ε α X` in
  `vapnikQuadrangle_of_mem_alphaSet`, `vapnikStatistic_eq_iUnion`, and
  `epsSVR_decomposition_of_mem_alphaSet`, and recover coincidence with `cvarNormStatistic` when
  the CDF is continuous and strictly increasing (`vapnikAlphaSet_eq_singleton_and_statistic_eq`).

---

### Note 3: Universal Endpoint Quantifier in `ε`-SVR to `ν`-SVR Equivalence

* **Source location**: `main.tex:761-766`
  (Proposition 4.1(ii), and Appendix A.3).
* **Printed statement vs. discrepancy**: Proposition 4.1(ii) asserts that if `(w*, b*)` minimizes
  `ε`-SVR, then `(w*, b*)` minimizes `ν`-SVR for *every* `α` in the half-open interval
  `[P(|Z*| < ε), P(|Z*| ≤ ε))` (without excluding `P(|Z*| < ε) = P(|Z*| ≤ ε)` or
  `ε ≥ essSup |Z*|`). At an atomic distribution, the lower endpoint `α = P(|Z*| < ε)` need not
  support the dual saddle point; conversely, in the atomless case `P(|Z*| = ε) = 0`, the
  half-open interval `[P(|Z*| < ε), P(|Z*| ≤ ε))` is empty while the closed interval collapses to
  `{P(|Z*| < ε)}`. Also, if `2 * ε ≥ essSup Y - essInf Y`, the unique saddle point may occur at
  `α* = 1`, outside the `ν`-SVR domain `[0, 1)`.
* **Compiled counterexample**: `Papers.arxiv_2212_09178.errata3_epsSVR_not_nuSVR_at_lower_endpoint`
  (`Papers/arxiv_2212_09178/Equivalence.lean`) constructs on uniform `Fin 10` with `X = 0`,
  `Y i = if i < 7 then 0 else 2`, `ε = 1 / 2`, and any `lam > 0` the global `ε`-SVR minimizer
  `(w*, b*) = (0, 1 / 2)` satisfying `2 * ε < essSup Y - essInf Y`, with
  `[P(|Z*| < ε), P(|Z*| ≤ ε)) = [0, 7 / 10)` containing `α = 0`, yet
  `stochNuSVRObj P X Y 0 lam 0 0 = 3 / 5 < 4 / 5 = stochNuSVRObj P X Y 0 lam wStar bStar`.
* **Formalization**: Prove existence of a saddle point
  `α* ∈ [P(|Z*| < ε), P(|Z*| ≤ ε)]` (`epsSVR_exists_saddlePoint`), guarantee `α* ∈ [0, 1)` under
  `2 * ε < essSup Y - essInf Y` and `lam > 0` (`epsSVR_imp_nuSVR_of_lt_essSup_sub_essInf`),
  and prove the unique-point atomless specialization at `α* = P(|Z*| < ε)` under
  `P(|Z*| = ε) = 0` and `P(|Z*| < ε) < 1` (`epsSVR_imp_nuSVR_of_measure_eq_zero`).

---

### Note 4: Missing Homoskedasticity, Translation-Equivariance, i.i.d., and Uniform-Integrability Hypotheses in SVR Estimation

* **Source location**: `main.tex:968-987`
  (Property 4.1, Eqs. `(4.15)–(4.17)`) and
  `main.tex:1003-1013` (Lemma 4.7, Eqs. `(4.19)–(4.20)`).
* **Printed statement vs. discrepancy**:
  1. Property 4.1 introduces an empirical dataset `X^l` (`main.tex:969`) and asserts
     `lim_{l → ∞} E[(w*_l, b*_l)] = (w*, b*)` as `λ → 0` (Eqs. `(4.15)–(4.16)`) without stating
     the data-generating law (pairwise i.i.d. sampling `(X_i, Y_i)`) or the uniform-integrability
     condition on `(w*_l, b*_l)` needed to pass from almost-sure convergence of empirical
     minimizers to convergence of expectations (by contrast, for fixed-population `stochNuSVRObj`
     with random `λ_k(ω) → 0`, minimizers are automatically uniformly bounded).
  2. Property 4.1 further claims for general `(X, Y)` that the unregularized linear `ν`-SVR
     minimizer `(w*, b*)` satisfies `⟪w*, X⟫ + b* ∈ S_α(Y | X)` (and `S_α*(Y | X)`) asymptotically
     (Eqs. `(4.16)–(4.17)`), and Lemma 4.7 claims for an arbitrary statistic `S` that if
     `0 ∈ S(Z*)` (Eq. `(4.20)`) then `S(Y | X) ∩ S_α(Y | X) ≠ ∅` a.e. (Eq. `(4.19)`). Without
     homoskedastic independence between covariates `X` and the optimal residual
     `Z* = Y - ⟪w*, X⟫ - b*` (and translation equivariance of `S` in Lemma 4.7), an unregularized
     linear fit can minimize expected unconditional residual error while strictly missing
     conditional quantile statistics on sets of positive probability.
* **Compiled counterexample**: `Papers.arxiv_2212_09178.errata_4_heteroskedastic_counterexample`
  (`Papers/arxiv_2212_09178/EstimationErrata.lean`) provides two explicit finite heteroskedastic
  counterexamples with unique global unregularized minimizer `(0, 0)`:
  1. On uniform `Fin 16` with two fibers of size `8` at `ε = 1`, `α = 3 / 8`, `lam = 0`: `(0, 0)`
     uniquely minimizes both `ε`-SVR and `ν`-SVR and satisfies conditional Vapnik optimality a.e.,
     yet misses `cvarNormStatistic` at `α = 3 / 8` on both fibers (`1 / 2 ≠ 0` and `-17 / 4 ≠ 0`),
     and **no single global `α* ∈ [0, 1)`** puts `0` in `cvarNormStatistic` simultaneously on both
     fibers (`∀ α* ∈ [0, 1), ¬ ∀ᵐ x ∂(P₁₆.map X₁₆), 0 ∈ cvarNormStatistic (condDistrib Y₁₆ X₁₆ P₁₆ x) α* id`).
  2. On uniform `Fin 6` with two fibers of size `3` at `α = 0`, `lam = 0`: `(0, 0)` uniquely
     minimizes `ν`-SVR and `Z* = Y` has mean `0`, yet the conditional mean and conditional
     `0`-CVaR-norm statistic are disjoint on each fiber (`S_mean ∩ cvarNormStatistic = ∅`).
* **Formalization**:
  * Fixed-population vanishing-regularization convergence (`svr_estimation_vanishing_reg_tendsto`,
    and `svr_estimation_vanishing_reg_tendsto_integral` for random `λ_k(ω) → 0` on fixed `P`);
  * Empirical i.i.d. vanishing-regularization consistency over `empiricalSampleMeasure` as
    `l → ∞` (`svr_estimation_empirical_iid_tendsto_ae` for almost-sure convergence via the Strong
    Law of Large Numbers, and `svr_estimation_empirical_iid_tendsto_integral` for
    `lim_{l → ∞} E[(w*_l, b*_l)] = (w*, b*)` under explicit pairwise i.i.d. sampling and
    `UniformIntegrable p 1 P`);
  * Homoskedastic CVaR-norm optimality (`homoskedastic_cvarNorm_optimal`,
    `homoskedastic_affine_stochNuSVRObj_optimal`), homoskedastic Property 4.1
    (`svr_estimation_asymptotic_unbiased`), combined empirical i.i.d. + homoskedastic Property 4.1
    (`svr_estimation_empirical_iid_property_4_1`), and Lemma 4.7 (`lemma_4_13_statistic_estimation`)
    under explicit residual independence `IndepFun X Z* P` and translation equivariance of `S`.

---

### Note 5: Empirical DRR Regularization Scaling and `Q_α` / `Q_k` Integrality

* **Source location**: `main.tex:1030-1057`
  (Section 4.4, Eqs. `(4.22)–(4.26)`).
* **Printed statement vs. discrepancy**:
  1. Equations `(4.22)` (`main.tex:1031`) and `(4.23)` (`main.tex:1037`) rewrite the stochastic
     `ν`-SVR objective (`(1 - α) q̄_α(|Z|) + (λ / 2) ‖w‖²`) via the CVaR dual over `Q_α`, but
     drop both the `(1 - α)` prefactor on the supremum and the `1 / (2 * (1 - α))` rescaling of
     the quadratic penalty, writing `λ ‖w‖₂²` instead of `(λ / (2 * (1 - α))) ‖w‖²` over `Q_α`
     (and `((l * λ) / 2) ‖w‖²` after scaling `Q_α` to `Q_k` with `k = l (1 - α)`).
  2. Equations `(4.24)–(4.25)` identify the `α`-CVaR uncertainty set `Q_α` (bounds `0 ≤ q_i ≤ (l(1-α))⁻¹`)
     with the top-`k` stable-regression simplex `Q_k` (bounds `0 ≤ q_i ≤ 1`, where `k` represents
     `l(1 - α)`), which requires `l (1 - α) = k ∈ ℕ` (`stableRegressionWeightSet` vs
     `empiricalCVaRWeightSet`). When `l (1 - α) ∉ ℕ`, replacing `l (1 - α)` by `⌊l (1 - α)⌋` yields
     strictly different maximum values.
* **Compiled counterexample**: `Papers.arxiv_2212_09178.errata_5_stable_regression_counterexample`
  (`Papers/arxiv_2212_09178/DROAndLaplace.lean`) exhibits `l = 3`, `α = 1 / 2` (`k = ⌊3(1 - 1/2)⌋ = 1`),
  and `z = ![0, 1, 2]`: `(1 - α) * empiricalScaledCVaRNorm α z = 5 / 6` whereas
  `(3 : ℝ)⁻¹ * ⨆ q ∈ stableRegressionWeightSet 3 1, ∑ i, q i * |z i| = 2 / 3`, and evaluates the
  unrescaled `stochNuSVRObj` value `1 / 2 ≠ 1` against Eq. `(4.23)`'s printed expression at
  `(w₀, b) = (e₀, 0)` with `lam = 1` (at `α = 1 / 2`, `λ / (2 * (1 - α)) = λ`, so minimizers
  coincide while objective values differ by `1 - α = 1 / 2`; for `α ≠ 1 / 2` minimizers also
  differ).
* **Formalization**: Prove exact rescaling `(λ / (2 * (1 - α))) ‖w‖²` in
  `stochNuSVRObj_rescaled_eq_sSup_cvarDualMeasureSet` and `stochNuSVRObj_rescaled_eq_scaled_cvar`,
  and exact `Q_α`/`Q_k` equivalence with `((l * λ) / 2) ‖w‖²` under `(k : ℝ) = (l : ℝ) * (1 - α)` in
  `stable_regression_weight_equivalence`.

---

### Note 6: Printed Laplace Density Normalization Factor in Section 5

* **Source location**: `main.tex:1205` (Section 5,
  definition of the Laplace noise density `f(x)`).
* **Printed statement vs. discrepancy**: The text displays the Laplace density with location `a`
  and scale `d` as `(1 / (2d)) exp(-|x - a| / (2d))` (having `2d` in both the prefactor and the
  exponent denominator). That function integrates to `2 ≠ 1` over `ℝ`, whereas the standard
  `Laplace(0, 1)` distribution (`laplacePDFReal a d x = (2d)⁻¹ exp(-|x - a| / d)`) integrates to
  `1` and yields the analytical `4 / 5`-quantile `log(5 / 2) ≈ 0.91629` matching Table 1 (`ε ≈ 0.9148`
  at `l = 1000`, `α = 0.6`).
* **Compiled counterexample**: `Papers.arxiv_2212_09178.errata_6_laplace_density_integral_eq_two`
  (`Papers/arxiv_2212_09178/DROAndLaplace.lean`) proves for all `a : ℝ` and `0 < d` that
  `∫ x, (2 * d)⁻¹ * Real.exp (-|x - a| / (2 * d)) = 2 ≠ 1`, while
  `∫ x, laplacePDFReal a d x = 1` and `(laplaceMeasure 0 2).quantile (4 / 5) = 2 * log (5 / 2) ≠
  (laplaceMeasure 0 1).quantile (4 / 5)`.
* **Formalization**: Section 5 (`section_5_laplace_homoskedastic_regression`,
  `laplaceMeasure_zero_one_quantileInterval_four_fifths`, `laplaceMeasure_zero_one_vapnik_connection`)
  is formalized using canonical `laplaceMeasure 0 1` (`TauCeti.Probability.Distributions.Laplace`),
  matching both the analytical quantile `Real.log (5 / 2)` and Table 1.

---

### Note 7: Absolute Continuity Alone Does Not Force Singleton Quantiles (Remark 3)

* **Source location**: `main.tex:699-701` (Remark 3).
* **Printed statement vs. discrepancy**: Remark 3 states that for any absolutely continuous random
  variable `X`, the left and right quantiles coincide (`q_α^+(X) = q_α^-(X)`), so `A_ε(X)` is a
  singleton and the Quantile Symmetric Average Quadrangle statistic coincides with the CVaR Norm
  Quadrangle statistic. However, an absolutely continuous distribution with a gap in its support has
  a flat CDF plateau where `q_α^-(X) < q_α^+(X)`.
* **Compiled counterexample**: `Papers.arxiv_2212_09178.errata_remark3_ac_plateau_counterexample`
  (`Papers/arxiv_2212_09178/ErrataCounterexamples.lean`) constructs the absolutely continuous
  probability measure `μ = (1 / 2) volume|_{[0, 1]} + (1 / 2) volume|_{[2, 3]}` on `ℝ`, proving
  `μ ≪ volume`, `Continuous (cdf μ)`, `q_{1/2}^-(id) < q_{1/2}^+(id)` (with `q_{1/2}(id) = [1, 2]`),
  `2 * (1 / 4) < essSup - essInf`, `0 ∈ vapnikAlphaSet μ (1 / 4) id`, and
  `1 ∈ cvarNormStatistic μ 0 id`, yet `1 ∉ vapnikStatistic μ (1 / 4) (hMem.toLp id)`.
* **Formalization**: Assume `cdf (P.map X)` is both continuous and strictly increasing on the support
  interval (`vapnikAlphaSet_eq_singleton_and_statistic_eq` in `Papers/arxiv_2212_09178/Quadrangles.lean`).

---

### Note 8: Strict Residual-Span Inequality in Remark 5 (Eq. `(4.6)`)

* **Source location**: `main.tex:834-835` (Remark 5,
  Eq. `(4.6)`).
* **Printed statement vs. discrepancy**: Remark 5 writes the strict inequality
  `0 ≤ ε < (1 / 2) (essSup Z(w*_ε, b*_ε) - essInf Z(w*_ε, b*_ε))` for an `ε`-SVR minimizer
  `(w*_ε, b*_ε)` whenever `0 ≤ ε < (1 / 2) (essSup Y - essInf Y)`. Even under the strict `Y`-span
  bound and positive regularization `λ > 0`, the optimal slope `w*_ε` can reduce the residual span
  to exact equality `essSup Z̄(w*_ε) - essInf Z̄(w*_ε) = 2 ε`.
* **Compiled counterexample**: `Papers.arxiv_2212_09178.errata_remark5_eq4_6_counterexample`
  (`Papers/arxiv_2212_09178/ErrataCounterexamples.lean`) takes the uniform two-point sample
  `X = ![0, 1] e₀`, `Y = ![0, 2]`, `ε = 1 / 2`, `λ = 1 / 10`: `2 ε = 1 < 2 = essSup Y - essInf Y`,
  `(e₀, 1 / 2)` minimizes `stochEpsSVRObj`, and `essSup Z̄(e₀) - essInf Z̄(e₀) = 1 = 2 ε`.
* **Formalization**: Formulate the choice-of-`ε` criterion via `2 * ε < essSup Y - essInf Y` for
  non-degeneracy (`epsSVR_eq_zero_iff_essSup_sub_essInf_le` and
  `epsSVR_decomposition_of_mem_alphaSet` in `Papers/arxiv_2212_09178/Decomposition.lean`).

---

### Note 9: Centering and Boundary Atoms in Section 4.4 Optimal `α` Selection (Step 4)

* **Source location**: `main.tex:1064-1070` (Section 4.4,
  Step 4, `main.tex:1068`).
* **Printed statement vs. discrepancy**: Given `μ = E[ε_i]`, `α` with
  `q_{(1+α)/2}(ε_i) + q_{(1-α)/2}(ε_i) = 2 μ`, and `x = (q_{(1+α)/2}(ε_i) - q_{(1-α)/2}(ε_i)) / 2`,
  Step 4 sets `α* = P(|ε_i| ≤ x)`. Without centering `ε_i - μ` (or assuming `μ = 0`), `P(|ε_i| ≤ x)`
  measures the unshifted interval `[-x, x]` rather than `[μ - x, μ + x]`; moreover, even when `μ = 0`,
  atoms at `±x` can push `P(|ε_i| ≤ x)` strictly above `α` (up to `1`).
* **Compiled counterexample**: `Papers.arxiv_2212_09178.errata_step4_optimal_alpha_counterexample`
  (`Papers/arxiv_2212_09178/ErrataCounterexamples.lean`) exhibits:
  1. Uniform `Fin 4` with `ξ₄ = ![8, 10, 10, 16]` (`μ = 11`, `α = 1 / 2`, `x = 2`, atomless
     endpoints `9, 13`): centered `P(|ξ₄ - 11| ≤ 2) = 1 / 2`, whereas uncentered `P(|ξ₄| ≤ 2) = 0`
     and `11 ∉ cvarNormStatistic P₄ 0 ξ₄`.
  2. Uniform `Fin 2` with `ξ₂ = ![-1, 1]` (`μ = 0`, `α = 1 / 2`, `x = 1`): endpoint atoms yield
     `P(|ξ₂| ≤ 1) = 1 ≠ 1 / 2`.
* **Formalization**: Center at `μ` and require zero boundary mass at `μ ± x` (`P(|ξ - μ| = x) = 0`),
  as proved in `optimal_alpha_selection_steps_homoskedastic`
  (`Papers/arxiv_2212_09178/DROAndLaplace.lean`).

---

### Note 10: Regularization Factor `λ = 1 / (2 C l)` in Section 5.2 Primal-Dual Equivalence

* **Source location**: `main.tex:1213, 1225-1232` (Section 5.2,
  Eq. `(5.2)`).
* **Printed statement vs. discrepancy**: Section 5.2 asserts that substituting `C ↦ C l` in the dual
  formulation (`max_μ μᵀ y - (1 / 2) μᵀ X̂ X̂ᵀ μ` subject to `‖μ‖_1 ≤ C l (1 - α)`, `μᵀ 1 = 0`,
  `-C ≤ μ_i ≤ C`) makes it equivalent to the primal empirical `ν`-SVR problem with
  `λ = 1 / (2 C l)`. Because the primal quadratic penalty is `(λ / 2) ‖w‖²`, matching the dual
  term `-(1 / 2) ‖X̂ᵀ μ‖²` under `w* = X̂ᵀ μ*` requires `λ = 1 / (C l)` rather than `1 / (2 C l)`.
* **Compiled counterexample**: `Papers.arxiv_2212_09178.errata_sec5_primal_dual_lambda_counterexample`
  (`Papers/arxiv_2212_09178/ErrataCounterexamples.lean`) constructs the two-point sample
  `X̂ = ![1, -1]`, `y = ![1, -1]` with `C = 1 / 10`, `α = 0`, `C' = C l = 1 / 5`, showing that the
  dual maximizer `μ* = ![1 / 10, -1 / 10]` recovers `w* = X̂ᵀ μ* = (1 / 5) e₀` such that `(w*, 0)`
  minimizes `stochNuSVRObj` at `λ = 1 / (C l) = 5` but strictly fails to minimize `stochNuSVRObj`
  at the printed `λ = 1 / (2 C l) = 5 / 2`.
* **Formalization**: State Section 5.2 primal-dual rescaling with `λ = 1 / (C l)` in
  `dualSVRFeasibleSet_mul_card` and `primalMatrixSVRObj_mul_card_eq_stochNuSVRObj`
  (`Papers/arxiv_2212_09178/DualAndKernel.lean`), and `section_5_primal_dual_kernel_correspondence`
  (`Papers/arxiv_2212_09178/DROAndLaplace.lean`).

## Source & Attribution

* **Title**: *Support Vector Regression: Risk Quadrangle Framework*
* **Author(s)**: Anton Malandii, Stan Uryasev
* **Retained Copyright Notice**: Copyright © 2022 Anton Malandii, Stan Uryasev
* **Source**: [`https://arxiv.org/abs/2212.09178`](https://arxiv.org/abs/2212.09178)
  (`arXiv:2212.09178v6`, `stat.ML` / `cs.LG` / `math.ST` / `stat.TH`, December 2022)
* **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/),
  legal code at
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
* **Disclaimer of Warranties**: Provided without warranties as set forth in Section 5 of the
  `CC BY 4.0` license
  ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
* **Modifications / Adaptation Notice**: This Lean 4 formalization and the accompanying
  `README.md`, and source-aligned reusable modules are an AI-generated adaptation
  translating the definitions, theorems, proofs, and case studies of the preprint into Lean 4.
  No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, propositions, theorems, corollaries, dual representations, kernel
reformulations, distributionally robust characterizations, and analytical `Laplace(0, 1)` case
studies compiled in `main.tex` (`arXiv:2212.09178v6`, lines
1–1682 up to `\end{document}`) are formalized and verified under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) only. Ten compiled-source discrepancies discovered
during formalization are documented with compiling Lean counterexamples and proved adjusted formulations in
[Formalization Notes](#formalization-notes). Un-`\input`ed draft fragments, `\begin{comment}` blocks (Remark at
`main.tex:789`, Counterexample at `main.tex:997`, Equation `dual SVR formulation l2 kernel
equivalent` at `main.tex:1126`, and Proposition `dual l2 equivalence` at `main.tex:1144`), and
empirical Table 1 floating-point solver outputs on random finite samples (`l = 1000`) lie outside
the formal theorem statements; Section 5's primal-dual rescaling (`(5.2)`) and exact
`Laplace(0, 1)` analytical quantiles/statistics (`α = 0.6`, `ν = 0.4`, `ε = log(5 / 2) ≈ 0.91629`)
are formally proved.

## Module Map

### Paper Modules (`Papers/arxiv_2212_09178/`)
* [Defs.lean](Papers/arxiv_2212_09178/Defs.lean) — extended-real quantile intervals, extended-real CVaR, scaled/non-scaled
  CVaR norms, CVaR Norm Quadrangle and Vapnik error functionals, empirical/stochastic `ε`-SVR and
  `ν`-SVR objectives, empirical DRO weight sets, and primal-dual / LIBSVM matrix objectives.
* [Quadrangles.lean](Papers/arxiv_2212_09178/Quadrangles.lean) — quantile calculus, Rockafellar–Uryasev minimizer and dual
  CVaR identities (Sec. 3.1, Thms. 3.1–3.2), Quadrangle Theorem Parts (a)–(e) (App. A.1, Thm. A.1),
  CVaR Norm Quadrangle (Prop. 3.3), Quantile Symmetric Average Quadrangle via Sion's minimax theorem
  (Prop. 3.4, Remarks 1–3, App. A.2), and Formalization notes 1–2 counterexamples.
* [FormulationsAndExistence.lean](Papers/arxiv_2212_09178/FormulationsAndExistence.lean) — empirical-to-stochastic SVR
  identities, inner `ε`-minimization of the non-scaled CVaR norm (Sec. 2), continuity, coercivity,
  and existence of global minimizers for stochastic `ε`-SVR and `ν`-SVR (App. A.3).
* [Equivalence.lean](Papers/arxiv_2212_09178/Equivalence.lean) — nonlinear and linear `ν`-SVR ↔ `ε`-SVR equivalence
  (Prop. 4.1, Remark 4, App. A.3), Sion minimax saddle-point theorem, repaired closed-interval/
  range-condition equivalence, atomless zero-boundary specialization, and the Note 3
  lower-endpoint counterexample.
* [Decomposition.lean](Papers/arxiv_2212_09178/Decomposition.lean) — error-shaping regression decomposition (Thm. 4.3) and linear regression corollary (Cor. 4.4), choice-of-`ε` degeneracy
  vs. strict-positivity characterizations (Remark 5), `ν`-SVR and `ε`-SVR decompositions (Cor. 4.5), and a non-trivial `Fin 3` witness (`w* ≠ 0`).
* [EstimationAndDRO.lean](Papers/arxiv_2212_09178/EstimationAndDRO.lean) — Regression Theorem (Thm. 4.6), Least Squares and Quantile Regression examples (Exs. 4.1–4.2),
  Vapnik conditional-statistic optimality (Sec. 4.3, Eq. `(4.14)`), fixed-population and empirical
  i.i.d. vanishing-regularization consistency, homoskedastic asymptotic unbiasedness (Property 4.1,
  Eqs. `(4.15)–(4.17)`), and general statistic estimation (Lemma 4.7, Eqs. `(4.19)–(4.20)`).
* [EstimationErrata.lean](Papers/arxiv_2212_09178/EstimationErrata.lean) — Note 4 heteroskedastic `Fin 16` and `Fin 6`
  counterexamples for Property 4.1 and Lemma 4.7.
* [DualNormAndConjugate.lean](Papers/arxiv_2212_09178/DualNormAndConjugate.lean) — dual CVaR norm
  `⟪μ⟫_{α*}^S = max(‖μ‖_1, l (1 - α) ‖μ‖_∞)` on `Fin l → ℝ` and Legendre–Fenchel conjugate
  identities (App. A.4).
* [DualStrongDuality.lean](Papers/arxiv_2212_09178/DualStrongDuality.lean) — matrix primal-dual weak duality, strong
  duality via Sion's minimax theorem, Lagrangian saddle point, and KKT weight recovery
  `w* = X̂ᵀ μ*` (Sec. 4.5, Prop. 4.8, Eqs. `(4.28)–(4.29)`, App. A.4).
* [DualAndKernel.lean](Papers/arxiv_2212_09178/DualAndKernel.lean) — kernelized SVR dual `(4.30)`, two-variable LIBSVM
  dual equivalence `(4.31)`, Section 5.2 dual rescaling `(5.2)`, and a non-degenerate `l = 3, n = 2`
  primal-dual witness.
* [DROAndLaplace.lean](Papers/arxiv_2212_09178/DROAndLaplace.lean) — stochastic and empirical distributionally robust
  regression `(4.22)–(4.23)`, sparse worst-case weights `(4.26)`, `Q_α` / `Q_k` stable-regression
  equivalence `(4.24)–(4.25)` and Note 5 counterexample, optimal `α` selection Steps 1–6
  (following Eq. `(4.27)`) for MSE recovery, Section 5 `Laplace(0, 1)` case studies (`α = 0.6`,
  `ε = log(5 / 2)`), and the Note 6 density-normalization check.
* [ErrataCounterexamples.lean](Papers/arxiv_2212_09178/ErrataCounterexamples.lean) — Formalization notes 7–10 counterexamples for
  Remark 3 (absolutely continuous CDF plateau), Remark 5 (Eq. `(4.6)` residual span), Section 4.4
  Step 4 (optimal `α` centering and endpoint atoms), and Section 5.2 (`λ = 1 / (2 C l)`).

### Shared Reusable Foundations (`PaperLib/Probability/Decision/`)
* [SuperquantileDuality.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Decision/SuperquantileDuality.lean) —
  set-valued extended-real quantile intervals (`erealQuantileInterval`), Rockafellar–Uryasev
  minimizers, concave tail Expected Shortfall, dual stop-loss representation, and dual
  Radon–Nikodym CVaR envelope (`cvarDualMeasureSet`, `cvarWorstCaseDensity`).
* [RiskQuadrangle.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Decision/RiskQuadrangle.lean) — fundamental
  risk quadrangle functionals on `Lp ℝ 2 P` (`IsRegularRiskMeasure`, `IsRegularDeviationMeasure`,
  `IsRegularRegretMeasure`, `IsRegularErrorMeasure`, `IsRegularRiskQuadrangle`) and expectation-shift
  bijections.
* [QuadrangleRegression.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Decision/QuadrangleRegression.lean) —
  uniform `L²`-ball coercivity, quadrangle projection theorem Parts (c)–(e), `L²` error-shaping
  decomposition, kernel-disintegration conditional regression optimality, and `L²`-mean witness.
