# Transcendental solution to linear coefficient non-homogeneous second order recurrence relation with constant non-homogenity (`arXiv:2204.12136v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All citations below refer to the compiled LaTeX source of Jens Walter Fischer, *Transcendental solution to linear coefficient non-homogeneous second order recurrence relation with constant non-homogenity* (`arXiv:2204.12136v3`, submitted `2022-04-26`, updated `2022-08-17`, `Publication_transcendental_positive_sol_Recurrence_order_2.tex`). Each boundary refinement is accompanied by a compiling counterexample on parameters satisfying the standing assumptions of the paper inside `namespace Papers.arxiv_2204_12136`.

### 1. Location of the Larger Characteristic Root (Section 2, Theorem 2.2)

- **Source statement** (`Publication_transcendental_positive_sol_Recurrence_order_2.tex:185–195`): Theorem 2.2 writes: "Denote by $\underline{a}, \overline{a} \in (0, 1)$ with $\underline{a} < \overline{a}$ the real zeros of the polynomial $X \mapsto \mu X^2 - (\lambda + \mu + \gamma)X + \lambda$."
- **Note**: Under the standing assumption $\gamma, \lambda, \mu > 0$, evaluating the polynomial at $X = 0$ gives $\lambda > 0$ and at $X = 1$ gives $-\gamma < 0$, while the leading coefficient is $\mu > 0$. By the intermediate value theorem, the smaller root satisfies $\underline{a} \in (0, 1)$, whereas the larger root satisfies $\overline{a} > 1$ (indeed, the proof of Theorem 2.3 in Section 3, line `413`, uses $\overline{a} > 1$).
- **Counterexample and formalization**:
  - `Papers.arxiv_2204_12136.no_two_charRoots_in_Ioo_zero_one` (`MinimalSolution.lean`) proves that for every $\gamma, \lambda, \mu > 0$, there do not exist two distinct real roots of $\mu X^2 - (\lambda + \mu + \gamma)X + \lambda$ in $(0, 1)$.
  - `lowerCharRoot_pos`, `lowerCharRoot_lt_one`, and `one_lt_upperCharRoot` (`Recurrence.lean`) establish $0 < \underline{a} < 1 < \overline{a}$, under which `explicit_form_any_solution` (`MinimalSolution.lean`) proves the closed-form solution identity.

### 2. Strict Positivity $\xi > 0$ (and Rationality of $\xi$) for the Minimal Positive Solution, Positive Threshold, and Rationality Exclusion (Sections 1–4, Assumption 1.2, Theorem 2.1, Theorem 2.3, Lemma 3.4)

- **Source statement** (`Publication_transcendental_positive_sol_Recurrence_order_2.tex:166–183`, `197–203`, `267–273`, `446–463`): Assumption 1.2 permits $\xi \ge 0$. Theorem 2.1, Theorem 2.3, and Lemma 3.4 (asserting $\hat{a} > 0$) are stated under Assumption 1.2 without explicitly requiring $\xi > 0$ (and Theorem 2.1 omits $\xi \in \mathbb{Q}$, while its proof in Section 4, line `460`, drops the factor $\xi$ in $\lambda \hat{a} = \sum_{i=1}^{\infty} (\underline{a})^i / (i + \mathfrak{n})$).
- **Note**:
  1. When $\xi = 0$, every solution with $a_1 > 0$ is strictly positive and diverges to $+\infty$ (`monotone_and_tendsto_atTop_of_xi_zero`), so replacing $a_1$ by $a_1 / 2$ gives a strictly smaller positive solution; hence no minimal positive solution exists, no positive threshold $\hat{a} > 0$ separates divergence to $-\infty$ from $+\infty$, and $\hat{a} = 0 \in \mathbb{Q}$ even when $\gamma, \lambda, \mu \in \mathbb{Q}$.
  2. When $\xi > 0$ is allowed to be irrational, $\hat{a} = \frac{\xi}{\lambda}(\Phi_{\mathfrak{n}}(\underline{a}) - \mathfrak{n}^{-1})$ can be rational simultaneously with $\gamma, \lambda, \mu \in \mathbb{Q}$.
  3. Furthermore, Theorem 2.1 (`182`) states "either $\gamma, \lambda, \mu \in \mathbb{Q}$ or $\hat{a} \in \mathbb{Q}$ but not both", whereas its proof in Section 4 (`446–463`) establishes only mutual exclusion ("not both"): for $\mathfrak{n} = 1$, $\gamma = \sqrt{2}$, $\lambda = \mu = \xi = 1$, neither $(\gamma, \lambda, \mu) \in \mathbb{Q}^3$ nor $\hat{a} \in \mathbb{Q}$ holds.
- **Counterexample and formalization**:
  - `not_exists_minimalPositiveMainSol_xi_zero` and `not_exists_pos_threshold_xi_zero` (`MinimalSolution.lean`) prove that at $\xi = 0$ (for any $\mathfrak{n} \ge 1$ and $\gamma, \lambda, \mu > 0$) neither a minimal positive solution nor a positive threshold $\hat{a} > 0$ exists (while the non-negative threshold $\hat{a} = 0$ holds via `behavior_above_below_threshold_nonneg`).
  - `rat_criticalInit_at_xi_zero` and `rat_criticalInit_with_irrational_xi` (`ParameterTranscendence.lean`) exhibit standing-assumption-compliant parameter tuples with $\gamma = \lambda = \mu = 1 \in \mathbb{Q}$ and $\hat{a} \in \mathbb{Q}$ when $\xi = 0$ or $\xi = (\Phi_1(\underline{a}) - 1)^{-1} > 0$.
  - `neither_rat_params_nor_rat_criticalInit` (`ParameterTranscendence.lean`) certifies at $\mathfrak{n} = 1$, $\gamma = \sqrt{2}$, $\lambda = \mu = \xi = 1$ that neither $(\gamma, \lambda, \mu) \in \mathbb{Q}^3$ nor $\hat{a} \in \mathbb{Q}$ holds.
  - `minimal_solution_result`, `behavior_above_below_threshold` (`MinimalSolution.lean`), `transcendental_rat_criticalInit`, `not_rat_criticalInit_of_rat`, `exclusion_rational_of_both`, and `exclusion_rational_of_both_minimalPositiveMainSol` (`ParameterTranscendence.lean`) state and prove the sharp results with $\xi > 0$ (and $\xi$ algebraic/rational over $\mathbb{Q}$).

### 3. Removable Singularity of the Generating-Function Quotient Formula at $z = \underline{a}$ for the Minimal Positive Solution (Section 3, Lemma 3.5)

- **Source statement** (`Publication_transcendental_positive_sol_Recurrence_order_2.tex:297–303`): Lemma 3.5 states that $\mathcal{E}(z) = \frac{z\lambda x - z\xi\sum_{k=1}^{\infty} \frac{z^k}{k+\mathfrak{n}}}{\lambda + \mu z^2 - q z}$ holds within its radius of convergence $R \in [0, \infty)$.
- **Note**: For $a_1 \ne \hat{a}$, the power series $\mathcal{E}(z)$ has radius of convergence $R = \underline{a}$, on which $\lambda + \mu z^2 - q z \ne 0$. At the critical initial value $a_1 = \hat{a}$, however, $a_i = \mathcal{O}(i^{-1})$ so $\mathcal{E}(z)$ converges on the open unit disk ($R = 1 > \underline{a}$), while $z = \underline{a} \in (0, 1)$ is a zero of the denominator $\lambda + \mu z^2 - q z = 0$ at which both numerator and denominator vanish ($0/0$ removable singularity, with $\mathcal{E}(\underline{a}) > 0$).
- **Counterexample and formalization**:
  - `genFun_criticalInit_removable_singularity` (`MinimalSolution.lean`) proves at $\mathfrak{n} = 1$, $\gamma = \lambda = \mu = \xi = 1$, and $a_1 = \hat{a}$ that $\mathcal{E}(z)$ converges for all $|z| < 1$ (and diverges at $z = 1$), $|\underline{a}| < 1$, $\mathcal{E}(\underline{a}) > 0$, and $1 + \underline{a}^2 - 3\underline{a} = 0$.
  - `charPoly_mul_genFun_eq` (`MinimalSolution.lean`) proves the cleared-denominator functional identity on all $|z| < 1$, and `explicit_generating_function_form` / `explicit_generating_function_form_of_abs_lt_lowerCharRoot` prove the quotient formula on $|z| < 1$ wherever $\lambda + \mu z^2 - q z \ne 0$ (in particular, on $|z| < \underline{a}$).

### 4. Algebraic Numbers Definition and Totalization Domain Guards for Logarithms (Section 1, Definition 1.1; Section 4, Theorem 4.2)

- **Source statements**:
  - Definition 1.1 (`Publication_transcendental_positive_sol_Recurrence_order_2.tex:155–157`) defines $z \in \mathbb{C}$ to be algebraic if it is a "non-zero root of some rational polynomial".
  - Theorem 4.2 (`Publication_transcendental_positive_sol_Recurrence_order_2.tex:442–444`) states: "Let $z \neq 1$ be an algebraic complex number. Then $\log(z)$ is transcendental."
- **Note**:
  1. In Definition 1.1, the intended standard definition (used in Lemma 4.1(a) at $p = 0$) is a root of a *non-zero* rational polynomial, so that $0$ is algebraic; the formalization uses Mathlib's `IsAlgebraic ℚ` and `Transcendental ℚ`.
  2. In Theorem 4.2, $z \neq 0$ is tacitly required because $\log(0)$ is undefined. In Lean, Mathlib totalizes `Complex.log 0 = 0` and `Real.log x = Real.log |x|` (so `Real.log (-1) = 0`), both of which are algebraic over $\mathbb{Q}$.
- **Sharpness witnesses and formalization**:
  - `logarithm_algebraic_transcendent` (`LerchTranscendence.lean`) includes the domain guard `z ≠ 0`, and `real_logarithm_algebraic_transcendent` includes `0 < x`.
  - `isAlgebraic_complex_log_zero` and `isAlgebraic_real_log_neg_one` (`LerchTranscendence.lean`) certify that `Complex.log 0` and `Real.log (-1)` are algebraic over $\mathbb{Q}$.

## Source & Attribution

- **Title**: *Transcendental solution to linear coefficient non-homogeneous second order recurrence relation with constant non-homogenity*
- **Author(s)**: Jens Walter Fischer
- **Copyright**: Copyright © 2022 Jens Walter Fischer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.12136v3 (`arXiv:2204.12136v3`, submitted `2022-04-26`, updated `2022-08-17`); arXiv math.CO, math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, theorems, propositions, lemmas, numerical simulation enclosures, and outlook extensions of `arXiv:2204.12136v3` (`Publication_transcendental_positive_sol_Recurrence_order_2.tex` and `Expected_value_recurrence_simulation_attempts.tex`), using canonical shared carriers (`Real.lerchPhi` from `PaperLib.Analysis.SpecialFunctions.LerchTranscendent`, `Complex.transcendental_rat_log_of_isAlgebraic` and `Real.transcendental_rat_log_of_isAlgebraic` from `PaperLib.NumberTheory.Transcendental.ElementaryValues`, and Mathlib's `Polynomial`, `IsAlgebraic`, `Transcendental`, `Bornology.IsBounded`, and `Asymptotics.IsBigO`).

All declarations are isolated inside `namespace Papers.arxiv_2204_12136` across five concrete modules under [`Papers/arxiv_2204_12136/`](Papers/arxiv_2204_12136/). Minor statement boundary refinements identified during formalization (such as $\overline{a} > 1$ for the larger characteristic root, $\xi > 0$ and $\xi \in \mathbb{Q}$ plus the "not both" vs. exclusive-or formulation for rationality exclusion, the removable singularity of the generating-function quotient at $z = \underline{a}$ when $a_1 = \hat{a}$, and the nonzero/positivity domain guards for totalized logarithms) are documented with compiling witnesses on standing-assumption-compliant parameters in `## Formalization Notes`.

## Module Overview

- **[`Recurrence.lean`](Papers/arxiv_2204_12136/Recurrence.lean)**:
  - General and main ($a_0 = 0$) second-order recurrence predicates (`IsGeneralRecurrenceSol`, `IsMainRecurrenceSol`) and minimal positive solution definitions (`IsMinimalPositiveGeneralSol`, `IsMinimalPositiveMainSol`).
  - Affine coefficient rates (`affineRate`), constructive solution sequences (`mainRecSeq`, `varNonhomRecSeq`), affine decomposition (`mainRecSeq_affine_decomp`), and characteristic quadratic roots (`charPoly`, `charDiscriminant`, `lowerCharRoot`, `upperCharRoot`, `charConst`).
  - Homogeneous ($\xi = 0$) monotonicity, geometric divergence (`monotone_and_tendsto_atTop_of_xi_zero`, `monotone_and_tendsto_atTop_of_inf_ratio_pos`), and ratio convergence $a_i / a_{i+1} \to \underline{a}$ (`tendsto_ratio_lowerCharRoot_of_xi_zero`).
  - Uniqueness of bounded solutions (`eq_of_isBounded_solutions`), strict monotonicity in $a_1$ (`mainRecSeq_strictMono_of_pos`), and divergence to $-\infty$ or $+\infty$ (`tendsto_atBot_of_exists_neg`, `tendsto_atTop_of_pos_unbounded`).
- **[`LerchTranscendence.lean`](Papers/arxiv_2204_12136/LerchTranscendence.lean)**:
  - Canonical Lerch transcendent specialization `lerchPhi n z = Real.lerchPhi z 1 (n : ℝ)` (`lerchPhi`, `lerchPhi_eq_tsum`), summability and continuity on $(-1, 1)$ (`continuousOn_lerchPhi`), logarithmic identity $z\,\Phi_1(z) = -\log(1 - z)$ (`mul_lerchPhi_one_eq_neg_log`), and index-shift identity (`mul_lerchPhi_sub_inv_shift`).
  - Explicit rational enclosure for $\Phi_5(z) - 5^{-1}$ on $[0.223916, 0.223967]$ (`lerchPhi_five_sub_inv_bounds`).
  - Algebraic/transcendental closure properties (`lemma_structure_algebraic_numbers`), transcendence of complex and real logarithms at algebraic arguments (`logarithm_algebraic_transcendent`, `real_logarithm_algebraic_transcendent`, with boundary witnesses `isAlgebraic_complex_log_zero`, `isAlgebraic_real_log_neg_one`), and transcendence of $\Phi_n(r) - n^{-1}$ for every $n \ge 1$ and algebraic $r \in (0, 1)$ (`transcendental_rat_lerchPhi_sub_inv`).
- **[`MinimalSolution.lean`](Papers/arxiv_2204_12136/MinimalSolution.lean)**:
  - Power-series generating function (`genFun`), variable-non-homogeneity Lerch series (`lerchPsi`), and critical initial value $\hat{a} = \frac{\xi}{\lambda}(\Phi_{\mathfrak{n}}(\underline{a}) - \mathfrak{n}^{-1})$ (`criticalInit`).
  - Explicit closed-form solution formulas for variable and constant non-homogeneity (`explicit_form_varNonhom`, `explicit_form_any_solution`).
  - Generating function convergence on $|z| < \underline{a}$ (`minimal_radius_of_convergence`) and rational-Lerch generating function formulas (`charPoly_mul_genFun_eq`, `explicit_generating_function_form`, `explicit_generating_function_form_of_abs_lt_lowerCharRoot`).
  - Tail decomposition (`criticalInit_sol_tail_decomp`), $\mathcal{O}(i^{-1})$ decay (`isBigO_inv_of_criticalInit`), threshold dichotomy (`behavior_above_below_threshold`, `behavior_above_below_threshold_nonneg`), existence and characterization of the minimal positive solution (`minimal_solution_result`), and boundedness equivalence (`isBounded_iff_eq_criticalInit`).
  - Section 2–3 formalization notes counterexamples (`no_two_charRoots_in_Ioo_zero_one`, `not_exists_minimalPositiveMainSol_xi_zero`, `not_exists_pos_threshold_xi_zero`, `genFun_criticalInit_removable_singularity`).
- **[`SimulationTrajectories.lean`](Papers/arxiv_2204_12136/SimulationTrajectories.lean)**:
  - Algebraicity preservation (`isAlgebraic_mainRecSeq`) and transcendence propagation from a transcendental initial value (`transcendental_rat_mainRecSeq_of_transcendental_init`).
  - Certified rational enclosures for the simulation benchmark ($\mathfrak{n} = 5$, $\gamma = 0.15$, $\lambda = 0.05$, $\mu = 0.03$, $\xi = 1$) showing $\hat{a} \in (0.924, 0.925)$ (`fig1LowerCharRoot_bounds`, `fig1Threshold_bounds`), subcritical/supercritical trajectory divergence (`fig1Subcritical_tendsto_atBot`, `fig1Supercritical_tendsto_atTop`), and step-9 excursions beyond $\pm 1500$ (`fig1LowestCurve_step9_lt_neg1500`, `fig1HighestCurve_step9_gt_1500`).
- **[`ParameterTranscendence.lean`](Papers/arxiv_2204_12136/ParameterTranscendence.lean)**:
  - Transcendence over $\mathbb{Q}$ of $\hat{a}$ for positive algebraic parameters (`transcendental_rat_criticalInit`, `not_rat_criticalInit_of_rat`) and mutual exclusion between simultaneous rationality of $(\gamma, \lambda, \mu, \xi)$ and rationality of $\hat{a}$ (`exclusion_rational_of_both`, `exclusion_rational_of_both_minimalPositiveMainSol`).
  - Transcendence over $\mathbb{Q}$ of every positive-index term $a_i$ ($i \ge 1$) of the minimal positive solution (`transcendental_rat_minimal_solution_terms`, `transcendental_rat_minimalPositiveMainSol`) and joint benchmark verification (`fig1CriticalInit_transcendental`).
  - Section 2 and Section 4 formalization notes counterexamples (`rat_criticalInit_at_xi_zero`, `rat_criticalInit_with_irrational_xi`, `neither_rat_params_nor_rat_criticalInit`).

## Source-to-Lean Correspondence

| Compiled Source Item (`arXiv:2204.12136v3`) | Lean Declaration(s) in `Papers.arxiv_2204_12136` |
|:--- |:--- |
| Eq. (1.1), general recurrence & minimal positive solution | `IsGeneralRecurrenceSol`, `IsMinimalPositiveGeneralSol` (`Recurrence.lean`) |
| Definition 1.1, algebraic & transcendental numbers | `IsAlgebraic ℚ`, `Transcendental ℚ` (`LerchTranscendence.lean`, `ParameterTranscendence.lean`) |
| Eq. (1.2), main recurrence ($a_0 = 0$) & minimal positive solution | `IsMainRecurrenceSol`, `IsMinimalPositiveMainSol`, `isMainRecurrenceSol_iff_general` (`Recurrence.lean`) |
| Assumption 1.2, affine rates | `affineRate`, `mainRecSeq`, `mainRecSeq_isMainRecurrenceSol` (`Recurrence.lean`) |
| Theorem 2.1 & Abstract, exclusion of simultaneous rationality and transcendence of all $a_i$ ($i \ge 1$) | `transcendental_rat_lerchPhi_sub_inv` (`LerchTranscendence.lean`), `isAlgebraic_mainRecSeq`, `transcendental_rat_mainRecSeq_of_transcendental_init` (`SimulationTrajectories.lean`), `transcendental_rat_criticalInit`, `not_rat_criticalInit_of_rat`, `exclusion_rational_of_both`, `exclusion_rational_of_both_minimalPositiveMainSol`, `transcendental_rat_minimal_solution_terms`, `transcendental_rat_minimalPositiveMainSol`, `fig1CriticalInit_transcendental` (`ParameterTranscendence.lean`) |
| Theorem 2.2, explicit closed-form solution for any $x$ | `explicit_form_any_solution`, `explicit_form_varNonhom` (`MinimalSolution.lean`) |
| Theorem 2.3, explicit minimal positive solution & $\mathcal{O}(i^{-1})$ decay | `criticalInit`, `minimal_solution_result`, `isBigO_inv_of_criticalInit`, `isBounded_iff_eq_criticalInit` (`MinimalSolution.lean`) |
| Proposition 3.1, monotonicity & $\lim a_i = \infty$ for $\xi = 0$ | `monotone_and_tendsto_atTop_of_xi_zero`, `monotone_and_tendsto_atTop_of_inf_ratio_pos` (`Recurrence.lean`) |
| Proposition 3.2, convergence speed $a_i / a_{i+1} \to \underline{a}$ for $\xi = 0$ | `tendsto_ratio_lowerCharRoot_of_xi_zero` (`Recurrence.lean`) |
| Proposition 3.3, uniqueness of bounded solution | `eq_of_isBounded_solutions`, `eq_of_abs_le_solutions` (`Recurrence.lean`) |
| Lemma 3.4, dichotomy above and below threshold $\hat{a}$ | `behavior_above_below_threshold`, `behavior_above_below_threshold_nonneg` (`MinimalSolution.lean`) |
| Lemma 3.5, explicit generating function $\mathcal{E}(z)$ | `genFun`, `charPoly_mul_genFun_eq`, `explicit_generating_function_form` (`MinimalSolution.lean`) |
| Lemma 3.6, positive radius of convergence of $\mathcal{E}(z)$ | `summable_genFun_of_abs_lt_lowerCharRoot`, `minimal_radius_of_convergence` (`MinimalSolution.lean`) |
| Eq. (3.6), Lerch-type series $\Phi_n(z)$ | `lerchPhi`, `continuousOn_lerchPhi`, `mul_lerchPhi_one_eq_neg_log`, `mul_lerchPhi_sub_inv_shift` (`LerchTranscendence.lean`) |
| Lemma 3.7, divergence to $-\infty$ for $a_1 < \hat{a}$ | `tendsto_atBot_of_lt_criticalInit`, `tendsto_atTop_of_gt_criticalInit` (`MinimalSolution.lean`) |
| Lemma 4.1, closure of algebraic & transcendental numbers | `lemma_structure_algebraic_numbers` (`LerchTranscendence.lean`) |
| Theorem 4.2, transcendence of $\log(z)$ for algebraic $z \notin \{0, 1\}$ | `logarithm_algebraic_transcendent`, `real_logarithm_algebraic_transcendent`, `isAlgebraic_complex_log_zero`, `isAlgebraic_real_log_neg_one` (`LerchTranscendence.lean`) |
| Section 4, Figure 1 trajectory simulations ($\mathfrak{n}=5, \mu=0.03, \gamma=0.15, \lambda=0.05, \xi=1$) | `fig1LowerCharRoot_bounds`, `fig1Threshold_bounds`, `fig1Subcritical_tendsto_atBot`, `fig1Supercritical_tendsto_atTop`, `fig1LowestCurve_step9_lt_neg1500`, `fig1HighestCurve_step9_gt_1500` (`SimulationTrajectories.lean`) |
| Section 5 (Outlook), variable non-homogeneity $(\xi_i)_{i \in \mathbb{N}}$ | `IsVarNonhomRecurrenceSol`, `varNonhomRecSeq` (`Recurrence.lean`), `lerchPsi`, `explicit_form_varNonhom` (`MinimalSolution.lean`) |
