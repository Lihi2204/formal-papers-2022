# A Sensitivity Analysis of a Gonorrhoea Dynamics and Control Model

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of:

- **Authors**: Louis Omenyi, Aloysius Ezaka, Henry O. Adagba, Gerald Ozoigbo, Kafayat Elebute
- **Title**: *A sensitivity analysis of a gonorrhoea dynamics and control model*
- **Source**: `arXiv:2209.15419v1` (https://arxiv.org/abs/2209.15419)

## Formalization Notes

### 1. Disease-Free Equilibrium Existence and Stability Condition (`k₂ = 1`)

- **Source location**: Section 3, Lemma 3.3 (lines 473–481 of `Sensitivity_analysis_of_gono_paper.tex`, `arXiv:2209.15419v1`) and Theorems 3.5 and 3.7 (lines 728–770 and 796–853), referencing systems (2.1) (lines 362–372) and (2.2) (lines 374–386).
- **Printed Statement**: Setting the right-hand side of (2.2) to zero with $L = I = R = T = 0$ is stated to yield disease-free equilibria unconditionally, and the proof of Theorem 3.7 (line 829) writes $\frac{dI}{dt} = \beta L - (\alpha + \mu + \gamma)I$.
- **Note**: In the controlled system (2.2), the infectious equation is $\frac{dI}{dt} = \beta L + \theta S (1 - k_2) - (\mu + \gamma + \alpha(1 + k_2))I$ (and in the uncontrolled system (2.1), $\frac{dI}{dt} = \beta L + \theta S - (\mu + \gamma + \alpha)I$). At $L = I = R = T = 0$, the susceptible coordinate is $S_0 = \frac{\sigma(\mu + \upsilon - \mu f)}{\mu(\mu + \upsilon)} > 0$, leaving $\frac{dI}{dt} = \theta S_0 (1 - k_2)$ and $\frac{dS}{dt} = -\theta S_0 (1 - k_2)$. Under positive biological parameters ($\theta > 0$), $E_0 = (Q_0, S_0, 0, 0, 0, 0)$ is an equilibrium of (2.2) if and only if $k_2 = 1$ (and is never an equilibrium of the uncontrolled system (2.1), where $k_2 = 0$). In particular, at the baseline Table 1 parameters ($k_2 = 0.8$), $E_0$ is not a zero of `controlledField`.
- **Formal Counterexamples and Amended Statements**:
  - `Papers.arxiv_2209_15419.controlledField_diseaseFreeEquilibrium` (`Papers/arxiv_2209_15419/Defs.lean`): proves `controlledField p (diseaseFreeEquilibrium p) = mkState 0 (-p.θ * dfeSusceptible p * (1 - p.k₂)) 0 (p.θ * dfeSusceptible p * (1 - p.k₂)) 0 0`.
  - `Papers.arxiv_2209_15419.uncontrolledField_diseaseFreeEquilibrium_ne_zero` (`Papers/arxiv_2209_15419/Defs.lean`): proves `uncontrolledField p (diseaseFreeEquilibrium p) ≠ 0` for all `IsBiologicalParams p`.
  - `Papers.arxiv_2209_15419.controlledField_diseaseFreeEquilibrium_eq_zero_iff` (`Papers/arxiv_2209_15419/Defs.lean`) and `Papers.arxiv_2209_15419.existsUnique_diseaseFreeEquilibrium_of_k2_eq_one` (`Papers/arxiv_2209_15419/EquilibriaAndNGM.lean`): prove `controlledField p (diseaseFreeEquilibrium p) = 0 ↔ p.k₂ = 1` and uniqueness of $E_0$ when $k_2 = 1$, instantiated on `subthresholdDFEParams` (`subthresholdDFEParams_dfe_eq`).

---

### 2. Endemic Equilibrium Formula and Bifurcation Classification

- **Source location**: Section 3, Lemma 3.3 (lines 473–505 of `Sensitivity_analysis_of_gono_paper.tex`, `arXiv:2209.15419v1`).
- **Printed Statement**: Lines 485–504 state closed-form expressions for $(Q^*, S^*, L^*, I^*, R^*, T^*)$ as the endemic equilibrium state of (2.2).
- **Note**: The printed expressions omit the control parameters $k_1, k_2$, omit the infection outflow terms in $S^*$ and $L^*$, and omit the factor $I^*$ in $R^* = \frac{\omega(\alpha + \eta) I^*}{(\mu + \delta)(\mu + \omega)}$ and $T^* = \frac{(\alpha + \eta) I^*}{\mu + \omega}$. Substituting $\lambda = \theta I^*$ and solving the linear relation for $I^*$ yields a candidate state (`paperEndemicCandidate`) that fails to annihilate either `controlledField` or `uncontrolledField` at the baseline Table 1 parameters. Moreover, the true endemic equilibrium structure depends on $k_2$: when $k_2 = 1$, a positive endemic equilibrium exists (and is unique) if and only if $R_e(E_0) > 1$ (and $f > 0$); when $k_2 < 1$ (and $f > 0$), a unique positive endemic equilibrium exists for all positive biological parameters as the unique positive root of a quadratic equation in $I^*$.
- **Formal Counterexamples and Amended Statements** (`Papers/arxiv_2209_15419/EquilibriaAndNGM.lean`):
  - `Papers.arxiv_2209_15419.paperEndemicCandidate` and `Papers.arxiv_2209_15419.paperEndemicCandidate_three_eq`: formalize the paper's candidate state.
  - `Papers.arxiv_2209_15419.table1_paperEndemicCandidate_controlled_ne_zero` and `Papers.arxiv_2209_15419.table1_paperEndemicCandidate_uncontrolled_ne_zero`: prove that `paperEndemicCandidate table1Params` is not an equilibrium of either `controlledField` or `uncontrolledField`.
  - `Papers.arxiv_2209_15419.not_exists_endemicEquilibrium_of_k2_eq_one_of_re_le_one`, `Papers.arxiv_2209_15419.existsUnique_endemicEquilibrium_of_k2_eq_one`, `Papers.arxiv_2209_15419.existsUnique_endemicEquilibrium_of_k2_lt_one`, and `Papers.arxiv_2209_15419.table1Params_existsUnique_endemicEquilibrium`: prove the complete threshold and sub-threshold existence and uniqueness theorems.

---

### 3. Next-Generation Matrix Inverse `V⁻¹`, Parenthesization in (3.1), and Table 1 Reproduction Numbers

- **Source location**: Section 3, Theorem 3.4 (lines 518–720 of `Sensitivity_analysis_of_gono_paper.tex`, `arXiv:2209.15419v1`): uncontrolled $V^{-1}$ (lines 571–581), equation (3.1) (lines 604–609), controlled cofactors matrix (lines 673–687), and Table 1 evaluations (lines 634–635 and 709–719).
- **Note**:
  1. In the uncontrolled transition inverse $V^{-1}$ (lines 571–581), the `(2, 0)` entry is written $\frac{\alpha\beta + \eta(\mu + \alpha + \gamma)}{(\mu + \alpha + \gamma)(\mu + \omega)}$, omitting the factor $(\beta + \mu + \eta)$ in the denominator; hence $V \cdot V_{\text{paper}}^{-1} \neq I_3$. (In the controlled cofactors matrix on lines 673–687, the `(0, 1)` and `(1, 2)` entries also appear with minus signs instead of plus signs.)
  2. In equation (3.1) (lines 607–608), the numerator is printed as $\sigma \beta \theta(\mu + \upsilon) - \mu f)$ with a missing opening parenthesis; without the grouping $(\mu + \upsilon - \mu f)$, the expression evaluates to $-45200 / 3813 < 0$ at `table1Params`. (Lines 711–713 also print the formula for $R_0$ on the left-hand side of $R_e$.)
  3. At the baseline parameter values of Table 1, the exact rational values of the basic and effective reproduction numbers are $R_0(E_0) = \frac{209}{3813} \approx 0.05481248$ and $R_e(E_0) = \frac{209}{6156} \approx 0.03395062$, rather than the printed values $0.1566070960$ and $0.09700176367$.
- **Formal Counterexamples and Amended Statements** (`Papers/arxiv_2209_15419/EquilibriaAndNGM.lean`):
  - `Papers.arxiv_2209_15419.paperVInv` and `Papers.arxiv_2209_15419.table1_paperVInv_not_right_inv`: prove `ngmTransition (withoutControl table1Params) * paperVInv (withoutControl table1Params) ≠ 1`.
  - `Papers.arxiv_2209_15419.table1_paper31_unparenthesized_ne`: proves the unparenthesized formula in (3.1) differs from `basicReproductionNumberDFE table1Params`.
  - `Papers.arxiv_2209_15419.table1_basicReproductionNumberDFE_ne_paper` and `Papers.arxiv_2209_15419.table1_effectiveReproductionNumberDFE_ne_paper`: prove `basicReproductionNumberDFE table1Params ≠ 1566070960 / 10 ^ 10` and `effectiveReproductionNumberDFE table1Params ≠ 9700176367 / 10 ^ 11`.
  - `Papers.arxiv_2209_15419.ngmTransitionInv`, `Papers.arxiv_2209_15419.ngmTransition_mul_inv`, `Papers.arxiv_2209_15419.ngmTransitionInv_mul`, `Papers.arxiv_2209_15419.charpoly_ngm_controlled`, `Papers.arxiv_2209_15419.charpoly_ngm_uncontrolled`, `Papers.arxiv_2209_15419.table1_basicReproductionNumberDFE_eq` (`= 209 / 3813`), and `Papers.arxiv_2209_15419.table1_effectiveReproductionNumberDFE_eq` (`= 209 / 6156`): establish the exact inverse, characteristic polynomials, and rational evaluations.

---

### 4. Disease-Free Jacobian Characteristic Polynomial and Eigenvalues in Theorem 3.5

- **Source location**: Section 3, Theorem 3.5 and its proof (lines 728–770 of `Sensitivity_analysis_of_gono_paper.tex`, `arXiv:2209.15419v1`).
- **Printed Statement**: The proof factors $\det(J|_{(\text{DFE})} - \lambda I) = 0$ into six linear terms with eigenvalues $\lambda_1 = -(\mu + \upsilon)$, $\lambda_2 = -(\mu + \theta(1 - k_2))$, $\lambda_3 = -(\beta + \eta(1 + k_1) + \mu)$, $\lambda_4 = -(\gamma + \alpha(1 + k_2) + \mu)$ (written $-\alpha(1 + k_2) + \gamma + \mu - \lambda$ in lines 752–753), $\lambda_5 = -(\mu + \delta)$, and $\lambda_6 = -(\mu + \omega)$.
- **Note**: In `controlledJacobian p E₀`, the `(2, 3)` entry $\frac{\partial \dot{L}}{\partial I}(E_0) = \theta S_0$ and `(3, 2)` entry $\frac{\partial \dot{I}}{\partial L}(E_0) = \beta$ are both strictly positive. Therefore, the $(L, I)$ diagonal block is not triangular and contributes the coupled quadratic factor $\lambda^2 + (A + B)\lambda + (AB - \beta\theta S_0)$, where $A = \beta + \mu + \eta(1 + k_1)$ and $B = \mu + \gamma + \alpha(1 + k_2)$. Because $\beta\theta S_0 > 0$, neither $-(\gamma + \alpha(1 + k_2) + \mu)$ nor $-(\mu + \gamma - \alpha(1 + k_2))$ is an eigenvalue of $J|_{(\text{DFE})}$, and by the Routh–Hurwitz criterion all eigenvalues have strictly negative real parts (when $k_2 = 1$) if and only if $R_e(E_0) < 1$.
- **Formal Counterexamples and Amended Statements** (`Papers/arxiv_2209_15419/Stability.lean`):
  - `Papers.arxiv_2209_15419.paper_dfe_eigenvalue4_ne_root_subthreshold` and `Papers.arxiv_2209_15419.paper_dfe_eigenvalue4_ne_root_table1`: prove that neither candidate fourth eigenvalue is a root of `(controlledJacobian p (diseaseFreeEquilibrium p)).charpoly` at `subthresholdDFEParams` or `table1Params`.
  - `Papers.arxiv_2209_15419.charpoly_controlledJacobian_dfe`, `Papers.arxiv_2209_15419.isHurwitzStable_controlledJacobian_dfe_iff`, and `Papers.arxiv_2209_15419.dfe_localExpStability`: prove the exact factored characteristic polynomial, Hurwitz equivalence `effectiveReproductionNumberDFE p < 1`, and local exponential stability.

---

### 5. Sensitivity Index Formulas and Table 2 Numerical Values (`δ`, `μ`, `k₂`)

- **Source location**: Section 3, proof of Theorem 3.8 (lines 873–892 and Table 2, lines 894–929 of `Sensitivity_analysis_of_gono_paper.tex`, `arXiv:2209.15419v1`).
- **Printed Statement**: Lines 884–891 state a nonzero formula for $\gamma_{R_e}(\delta)$ and report $\gamma_{R_e}(\delta) = +1.000000000$ at $\delta = 0.4$. Table 2 reports $\gamma_{R_e}(\mu) = -2.176703880$ (line 914) and $\gamma_{R_e}(k_2) = -0.4280701754$ (line 922) at Table 1 parameters.
- **Note**:
  1. Since $R_e(E_0) = \frac{\sigma\beta\theta(\mu + \upsilon - \mu f)}{\mu(\mu + \alpha(1 + k_2) + \gamma)(\mu + \beta + \eta(1 + k_1))(\mu + \upsilon)}$ does not depend on the recovered-to-susceptible rate $\delta$, $\gamma_{R_e}(\delta) = 0$ identically for every parameter configuration.
  2. Evaluating the exact partial derivatives at `table1Params` yields $\gamma_{R_e}(\mu) = -\frac{4132}{1881} \approx -2.196703881$ and $\gamma_{R_e}(k_2) = -\frac{16}{57} \approx -0.2807017544$, differing from the printed values $-2.176703880$ and $-0.4280701754$.
- **Formal Counterexamples and Amended Statements** (`Papers/arxiv_2209_15419/Sensitivity.lean`):
  - `Papers.arxiv_2209_15419.sensitivityIndex_reDFE_δ_ne_one`, `Papers.arxiv_2209_15419.paperDeltaWitness_sens_δ_ne_one`, `Papers.arxiv_2209_15419.table1_sens_μ_ne_paper`, and `Papers.arxiv_2209_15419.table1_sens_k₂_ne_paper`: formally refute the printed values for $\delta$, $\mu$, and $k_2$.
  - `Papers.arxiv_2209_15419.sensitivityIndex_reDFE_δ` (`= 0`), `Papers.arxiv_2209_15419.sensitivityIndex_reDFE_μ`, `Papers.arxiv_2209_15419.table1_sens_μ` (`= -(4132 / 1881)`), `Papers.arxiv_2209_15419.sensitivityIndex_reDFE_k₂`, and `Papers.arxiv_2209_15419.table1_sens_k₂` (`= -(16 / 57)`): prove the exact closed-form expressions and baseline rational values.

---

### 6. Boundary Non-Negativity in Lemma 3.1 and Carrying-Capacity Limit in Proposition 3.2

- **Source location**: Section 3, Lemma 3.1 (lines 399–428) and Proposition 3.2 (lines 433–471, specifically lines 459–463, of `Sensitivity_analysis_of_gono_paper.tex`, `arXiv:2209.15419v1`).
- **Printed Statement**: The proof of Lemma 3.1 integrates each equation in (2.2) treating the remaining compartments as constants and writes strict positivity $> 0$ for all six compartments. The proof of Proposition 3.2 (lines 459–463) states that $0 < N \le \frac{\sigma}{\mu} \Rightarrow N \to \frac{\sigma}{\mu}$ as $t \to \infty$.
- **Note**:
  1. Solutions starting in $\mathbb{R}_{\ge 0}^6$ remain non-negative (`≥ 0`), and $Q(t), S(t) > 0$ for $t > 0$ when $f \in (0, 1)$, while strict positivity of all six compartments holds when all six initial coordinates are strictly positive. A trajectory starting on the boundary $L(0) = I(0) = R(0) = T(0) = 0$ with $k_2 = 1$ (such as the constant solution at $E_0$) keeps $L(t) = I(t) = R(t) = T(t) = 0$ for all $t \ge 0$.
  2. Because $\frac{dN}{dt} = \sigma - \mu N - \gamma I$ with $\gamma > 0$, a feasible trajectory approaching a positive endemic equilibrium $E^*$ ($I^* > 0$) satisfies $0 < N(t) \le \frac{\sigma}{\mu}$ for all $t \ge 0$, yet $N(t) \to \frac{\sigma - \gamma I^*}{\mu} < \frac{\sigma}{\mu}$ rather than $\frac{\sigma}{\mu}$ (and the constant trajectory $x(t) \equiv E^*$ has constant total population strictly below $\frac{\sigma}{\mu}$). Convergence $N(t) \to \frac{\sigma}{\mu}$ holds whenever $I(t) \to 0$ (in particular, globally on $D$ when $k_2 = 1$ and $R_e(E_0) < 1$).
- **Formal Counterexamples and Amended Statements** (`Papers/arxiv_2209_15419/Dynamics.lean`):
  - `Papers.arxiv_2209_15419.subthresholdDFEParams_const_sol_nonneg_not_all_pos` and `Papers.arxiv_2209_15419.exists_table1_feasible_sol_totalPop_not_tendsto_capacity`: provide explicit global trajectories witnessing both boundary vanishing and sub-capacity total population.
  - `Papers.arxiv_2209_15419.nonnegOrthant_invariant_Ici`, `Papers.arxiv_2209_15419.pos_of_pos_initial_Ici`, `Papers.arxiv_2209_15419.pos_immune_and_susceptible_of_pos_time`, `Papers.arxiv_2209_15419.totalPop_le_exp_bound`, and `Papers.arxiv_2209_15419.feasibleRegion_invariant`: prove the sharp non-negativity, strict positivity, and carrying-capacity invariance theorems.

## Source & Attribution

- **Title**: *A sensitivity analysis of a gonorrhoea dynamics and control model*
- **Author(s)**: Louis Omenyi, Aloysius Ezaka, Henry O. Adagba, Gerald Ozoigbo, Kafayat Elebute
- **Copyright**: Copyright © 2022 Louis Omenyi, Aloysius Ezaka, Henry O. Adagba, Gerald Ozoigbo, Kafayat Elebute (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.15419 (`arXiv:2209.15419v1`); arXiv q-bio.PE (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview and Mathematical Scope

This directory contains a Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`) of the six-compartment gonorrhoea transmission and control ODE model, positivity and invariant-region analysis, disease-free and endemic equilibrium classification, next-generation matrix reproduction numbers, local and global asymptotic stability theorems, and normalized forward sensitivity analysis of `arXiv:2209.15419v1`.

All compiled definitions, differential equations, lemmas, propositions, and theorems in Sections 2 and 3 of `arXiv:2209.15419v1` are formalized in Lean 4 under standard Lean axioms. For the numerical trajectory plots in Figures 3–7, the formalization establishes the exact analytical theorems governing each regime—namely the closed-form passive-immune trajectory and waning-rate monotonicity (`immune_eq_explicit`, `immune_lt_of_waning_lt`), reproduction-number reduction and global disease extinction under treatment/control interventions (`effectiveReproductionNumberDFE_lt_basicReproductionNumberDFE`, `fig4ControlParams_re_lt`, `globalAsymptoticStability_dfe_on_feasibleRegion`), and convergence to the disease-free state as direct contact vanishes (`tendsto_effectiveReproductionNumberDFE_nhds_zero`, `tendsto_dfe_of_contact_zero`)—together with exact rational evaluations for all entries of Tables 1 and 2.

---

## Section-to-Module Mapping

| Paper Section / Item | Compiled References | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| **Section 2**: Six-Compartment Model with & without Control | Figures 1–2, (2.1), (2.2) | `Papers/arxiv_2209_15419/Defs.lean` | `mkState`, `totalPop`, `GonorrhoeaParams`, `withoutControl`, `IsBiologicalParams`, `IsPositiveParams`, `controlledField`, `uncontrolledField`, `totalPop_controlledField`, `continuous_controlledField` |
| **Section 3, Lemma 3.1**: Non-Negativity & Positivity of Solutions | Lemma 3.1 | `Papers/arxiv_2209_15419/Dynamics.lean` | `IsNonnegContactParams`, `controlledField_inward`, `nonnegOrthant_invariant_Icc`, `nonnegOrthant_invariant_Ici`, `pos_of_pos_initial_Ici`, `pos_immune_and_susceptible_of_pos_time`, `subthresholdDFEParams_const_sol_nonneg_not_all_pos` |
| **Section 3, Proposition 3.2**: Feasible Invariant Region & Global Well-Posedness | Proposition 3.2 | `Papers/arxiv_2209_15419/Defs.lean`, `Papers/arxiv_2209_15419/Dynamics.lean` | `feasibleRegion`, `isCompact_feasibleRegion`, `totalPop_le_exp_bound`, `feasibleRegion_invariant`, `existsUnique_globalForward_nonnegOrthant`, `existsUnique_globalForward_feasibleRegion`, `existsUnique_globalForward_uncontrolled_feasibleRegion`, `table1State_div_globalForward`, `exists_table1_feasible_sol_totalPop_not_tendsto_capacity` |
| **Section 3, Lemma 3.3**: Disease-Free & Endemic Equilibria | Lemma 3.3 | `Papers/arxiv_2209_15419/Defs.lean`, `Papers/arxiv_2209_15419/EquilibriaAndNGM.lean` | `diseaseFreeEquilibrium`, `controlledField_diseaseFreeEquilibrium_eq_zero_iff`, `uncontrolledField_diseaseFreeEquilibrium_ne_zero`, `eq_diseaseFreeEquilibrium_of_infected_zero`, `existsUnique_diseaseFreeEquilibrium_of_k2_eq_one`, `IsEndemicEquilibrium`, `not_exists_endemicEquilibrium_of_k2_eq_one_of_re_le_one`, `existsUnique_endemicEquilibrium_of_k2_eq_one`, `existsUnique_endemicEquilibrium_of_k2_lt_one`, `table1Params_existsUnique_endemicEquilibrium`, `paperEndemicCandidate`, `table1_paperEndemicCandidate_controlled_ne_zero`, `table1_paperEndemicCandidate_uncontrolled_ne_zero` |
| **Section 3, Theorem 3.4**: Next-Generation Matrices & Reproduction Numbers | Theorem 3.4, Table 1, (3.1), (3.2) | `Papers/arxiv_2209_15419/Defs.lean`, `Papers/arxiv_2209_15419/EquilibriaAndNGM.lean` | `ngmNewInfections`, `ngmTransition`, `ngmTransitionInv`, `ngmTransition_mul_inv`, `ngmTransitionInv_mul`, `ngmTransition_inv_eq`, `charpoly_ngm_controlled`, `charpoly_ngm_uncontrolled`, `basicReproductionNumber`, `effectiveReproductionNumber`, `basicReproductionNumberDFE_eq`, `effectiveReproductionNumberDFE_eq`, `effectiveReproductionNumber_le_basicReproductionNumber`, `effectiveReproductionNumber_lt_basicReproductionNumber`, `table1_basicReproductionNumberDFE_eq`, `table1_effectiveReproductionNumberDFE_eq`, `table1_paper31_unparenthesized_ne`, `table1_paperVInv_not_right_inv` |
| **Section 3, Theorem 3.5**: Local Stability of the Disease-Free Equilibrium | Theorem 3.5 | `Papers/arxiv_2209_15419/Stability.lean` | `controlledJacobian`, `hasFDerivAt_controlledField`, `charpoly_controlledJacobian_dfe`, `isHurwitzStable_controlledJacobian_dfe_iff`, `dfe_localExpStability`, `subthresholdDFEParams_isHurwitzStable`, `subthresholdDFEParams_localExpStability`, `paper_dfe_eigenvalue4_ne_root_subthreshold`, `paper_dfe_eigenvalue4_ne_root_table1` |
| **Section 3, Theorem 3.6**: Lyapunov Direct Method on Open Subsets of $\mathbb{R}^6$ | Theorem 3.6 | `Papers/arxiv_2209_15419/Stability.lean` | `lyapunov_asymptotic_stability` |
| **Section 3, Theorem 3.7**: Global Asymptotic Stability of the Disease-Free Equilibrium | Theorem 3.7, (3.3) | `Papers/arxiv_2209_15419/Stability.lean` | `lyapunovReduced`, `lyapunovReduced_exp_decay_of_immune_ge`, `globalAsymptoticStability_dfe_on_feasibleRegion`, `subthresholdDFEParams_globalAsymptoticStability` |
| **Section 3, Theorem 3.8**: Sensitivity Analysis, Table 2 & Trajectory Qualitative Laws | Theorem 3.8, (3.4), Table 2, Figures 3–7 | `Papers/arxiv_2209_15419/Sensitivity.lean`, `Papers/arxiv_2209_15419/Dynamics.lean`, `Papers/arxiv_2209_15419/EquilibriaAndNGM.lean` | `sensitivityIndex`, `sensitivityIndex_re_θ`–`sensitivityIndex_re_δ`, `sensitivityIndex_reDFE_θ`–`sensitivityIndex_reDFE_δ`, `sensitivity_monotone_classification`, `table1_sens_θ`–`table1_sens_k₂`, `table1_sens_δ`, `table1_sens_μ_ne_paper`, `table1_sens_k₂_ne_paper`, `paperDeltaWitness_sens_δ_ne_one`, `fig4ControlParams_re_lt`, `immune_eq_explicit`, `tendsto_immune_atTop`, `immune_strictAnti_of_dfeImmune_lt`, `immune_lt_of_waning_lt`, `tendsto_effectiveReproductionNumberDFE_nhds_zero`, `tendsto_basicReproductionNumberDFE_nhds_zero`, `tendsto_dfe_of_contact_zero` |

---

## Highlighted Mathematical Results

1. **Equilibria & Threshold Bifurcation (`Defs.lean`, `EquilibriaAndNGM.lean`)**:
   - The disease-free state $E_0 = \left(\frac{f\sigma}{\mu + \upsilon}, \frac{\sigma(\mu + \upsilon - \mu f)}{\mu(\mu + \upsilon)}, 0, 0, 0, 0\right)$ is an equilibrium of the controlled system (2.2) if and only if the infectious control parameter satisfies $k_2 = 1$ (`controlledField_diseaseFreeEquilibrium_eq_zero_iff`), because at $L = I = 0$ the infectious inflow from direct contact is $\theta S_0 (1 - k_2)$.
   - When $k_2 = 1$ and $f > 0$, a positive endemic equilibrium exists (and is unique) if and only if $R_e(E_0) > 1$ (`not_exists_endemicEquilibrium_of_k2_eq_one_of_re_le_one`, `existsUnique_endemicEquilibrium_of_k2_eq_one`); when $k_2 < 1$ and $f > 0$, a unique positive endemic equilibrium exists for all positive biological parameters via the unique positive root of a quadratic equation (`existsUnique_endemicEquilibrium_of_k2_lt_one`, instantiated at baseline parameters in `table1Params_existsUnique_endemicEquilibrium`).

2. **Next-Generation Matrix Spectrum & Control Comparison (`EquilibriaAndNGM.lean`)**:
   - Constructing the exact lower-triangular inverse `ngmTransitionInv p` of the infected-compartment transition matrix `ngmTransition p` (`ngmTransition_mul_inv`, `ngmTransitionInv_mul`), the characteristic polynomial of the next-generation matrix $F_e V_e^{-1}$ is proved to be $X^2 (X - R_e(p, S))$ (`charpoly_ngm_controlled`), and similarly $X^2 (X - R_0(p, S))$ in the uncontrolled case (`charpoly_ngm_uncontrolled`).
   - Whenever $k_1 > 0$ or $k_2 > 0$, the effective reproduction number is strictly smaller than the basic reproduction number (`effectiveReproductionNumber_lt_basicReproductionNumber`, `effectiveReproductionNumberDFE_lt_basicReproductionNumberDFE`).

3. **Local and Global Asymptotic Stability of $E_0$ (`Stability.lean`)**:
   - Linearizing `controlledField p` via Fréchet derivatives (`hasFDerivAt_controlledField`), when $k_2 = 1$ the characteristic polynomial of `controlledJacobian p E₀` factors into four negative real linear factors and the coupled $(L, I)$ quadratic $X^2 + (A + B)X + (AB - \beta\theta S_0)$ (`charpoly_controlledJacobian_dfe`). By the Routh–Hurwitz criterion, `controlledJacobian p E₀` is Hurwitz stable if and only if $R_e(E_0) < 1$ (`isHurwitzStable_controlledJacobian_dfe_iff`), yielding local exponential stability (`dfe_localExpStability`).
   - Using the reduced Lyapunov functional $V(x) = L + w I$ with $w = \frac{\mu_1(1 + R_e(E_0))}{2\beta}$ together with the exponential decay of $Q(t) \to Q_0$ and linear inhomogeneous decay estimates across all six compartments, `globalAsymptoticStability_dfe_on_feasibleRegion` proves that every forward trajectory in `feasibleRegion p` converges to `diseaseFreeEquilibrium p` as $t \to \infty$ whenever $k_2 = 1$ and $R_e(E_0) < 1$.

4. **Normalized Forward Sensitivity Analysis & Trajectory Dynamics (`Sensitivity.lean`, `Dynamics.lean`)**:
   - Exact derivatives via `HasDerivAt` yield closed-form sensitivity indices $\gamma_{R_e}(q) = \frac{\partial R_e}{\partial q}\frac{q}{R_e}$ across all parameters (`sensitivityIndex_reDFE_θ` through `sensitivityIndex_reDFE_δ`), proving strict positivity for $\theta, \sigma, \beta, \upsilon$, strict negativity for $\gamma, k_1, \mu, \eta, \alpha, f, k_2$, and identically zero sensitivity for $\delta$ (`sensitivity_monotone_classification`).
   - Integrating the $Q$-equation explicitly (`immune_eq_explicit`) establishes exponential decay toward $Q_0$ (`tendsto_immune_atTop`) and strict pointwise ordering $Q_2(t) < Q_1(t)$ for $t > 0$ when $\upsilon_1 < \upsilon_2$ (`immune_lt_of_waning_lt`), while `tendsto_dfe_of_contact_zero` proves global convergence of all compartments to $E_0$ when $\theta = 0$.
