# Risk Filtering and Risk-Averse Control of Markovian Systems Subject to Model Uncertainty

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Risk Filtering and Risk-Averse Control of Markovian Systems Subject to Model Uncertainty* by Tomasz R. Bielecki, Igor Cialenco, and Andrzej Ruszczyński (`arXiv:2206.09235v1`), developed in `namespace Papers.arxiv_2206_09235` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Risk Filtering and Risk-Averse Control of Markovian Systems Subject to Model Uncertainty*
- **Author(s)**: Tomasz R. Bielecki, Igor Cialenco, Andrzej Ruszczyński
- **Copyright**: Copyright © 2022 Tomasz R. Bielecki, Igor Cialenco, Andrzej Ruszczyński (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.09235 (`arXiv:2206.09235v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

- **Mathematical scope**: The formalization covers Sections 2–5 of `arXiv:2206.09235v1`:
  - **Uncertain MDPs and Bayesian belief dynamics (Sections 2 and 5.1)**: 1-based path and history spaces, reduction of full-information policies to state-history policies (`reduceInfoPolicy`), conditional and Bayesian path laws, disintegration lemmas (Lemmas 2.1, 2.2, and 2.4, Remark 2.3, Eq. (2.14), and Example 3.6), Bayes belief operator `bayesUpdate`, and recursive posterior dynamics `recBelief` (Lemma 5.2).
  - **Conditional and dynamic risk filters (Section 3)**: regularity axioms (`IsNormalizedFilter`, `IsMonotonicFilter`, `IsTranslationInvariantFilter`, `HasSupportPropertyFilter`), parameter consistency and disintegration (Theorem 3.9, Proposition 3.10), time consistency (Lemma 3.13), the sharp structure characterization `dynamicRiskFilter_structure_iff` (Theorem 3.14), additive expectation filters (Examples 3.15 and 3.16), and entropic risk-sensitive filters (Example 3.17 via `ProbabilityTheory.entropicRisk`).
  - **Recursive risk filters (Section 4)**: policy risk evaluation `mdpPolicyValue`, conditional continuation values `condContinuationValue`, `IsRecursiveWithOperators`, `IsRecursiveDynamicFilter`, additive recursiveness (Lemma 4.2), and analysis of the entropic risk-sensitive filter (recursive under $\theta$-independent running costs; non-recursive in general when running costs depend on $\theta$).
  - **Risk-averse optimal control and verification (Section 5)**: quasi-Markov policies (Section 5.1, global `IsQuasiMarkovPolicy` via `globalQMPPolicy`), additive expectation Bellman recursion and verification (Theorem 5.3) together with the optimal investment–consumption formulation (Example 5.4: `invConsKernel`, `invConsCost`, `invCons_optimal_control`, and `invCons_nonvacuous_witness`), risk-sensitive multiplicative Bellman verification under $\theta$-independent running costs and general cost-tilted Bayes verification `isLeast_mdpPolicyValue_entropic_tiltedBellmanW` (Section 5.3, Theorem 5.5), and general recursive risk-averse dynamic programming verification (Theorem 5.6, with standalone non-vacuity witness `nonvacuous_exists_bellman_solution_of_isRecursiveDynamicFilter`).
- **Source discrepancies and sharp repairs**: Three claims in `arXiv:2206.09235v1` require sharper hypotheses or modified recursions; each is documented with concrete Lean counterexamples and repaired theorems under `## Formalization Notes` below.

## Formalization Notes

Three statements in `arXiv:2206.09235v1` do not hold verbatim under the paper's standing hypotheses and are formalized with explicit standard-Lean-axioms counterexamples together with sharp repaired theorems (with all downstream results proved):

1. **Structure Theorem for Dynamic Risk Filters (Theorem 3.14 and Eqs. (3.18)–(3.19), Section 3.3, `arXiv:2206.09235v1`)**:
   - The statement asserts that every normalized, monotonic, translation-invariant, support-preserving, parameter-consistent, and time-consistent dynamic risk filter $\rho = \{\rho_t\}_{t=1,\dots,T}$ admits transition risk mappings $\sigma_t : \mathcal{Z}^{\mathcal{X}}_1 \times \mathcal{P}(\mathcal{X}) \to \mathbb{R}$ that are independent of $\theta \in \boldsymbol{\Theta}$ and satisfy translation invariance in addition to normalization, monotonicity, and the support property.
   - *Counterexamples*:
     - **Parameter dependence**: Lemma 3.13 fixes $\theta$ in $\delta_\theta \circledast P_{t+1,T\mid\Theta}$, allowing $\sigma_{t,\theta}$ to depend genuinely on $\theta$. `Papers.arxiv_2206_09235.exists_regularFilter_no_thetaIndep_transitionRiskMap` (`Papers/arxiv_2206_09235/RiskFilters.lean`) constructs a two-stage regular parameter- and time-consistent filter on `Fin 2` whose stage-1 transition mapping uses entropic risk with $\gamma(0) = 1$ and $\gamma(1) = 2$, admitting no $\theta$-independent representation.
     - **Failure of translation invariance**: Translation invariance of $\rho_t$ acts only on the stage-$t$ cost (`addInitConst`), whereas $\sigma_{t,\theta}$ acts on future stage-$t+1$ costs (`liftNextCost`). `Papers.arxiv_2206_09235.exists_regularFilter_not_translationInvariant_transitionRiskMap` (`Papers/arxiv_2206_09235/RiskFilters.lean`) constructs a regular parameter- and time-consistent filter with $\sigma_0(v; \nu) = \frac{1}{2} \int v \, d\nu$, which satisfies normalization, monotonicity, and the support property yet violates translation invariance.
   - *Sharp repair*: `Papers.arxiv_2206_09235.dynamicRiskFilter_structure_iff` (`Papers/arxiv_2206_09235/RiskFilters.lean`) proves the exact if-and-only-if characterization with parameter-indexed transition risk mappings `σ : Set.Ico 1 T → Θ → TransitionRiskMap X` satisfying `IsNormalizedMap`, `IsMonotonicMap`, and `HasSupportPropertyMap`.

2. **Recursiveness of the Entropic Dynamic Risk Filter (Section 4.1, referring to Example 3.17 and Lemma 4.2, `arXiv:2206.09235v1`)**:
   - Following Lemma 4.2, Section 4.1 asserts that the entropic dynamic risk filter of Example 3.17 is recursive in an analogous way (Definition 4.1, using the un-tilted Bayes posterior `posteriorBelief`). When running stage costs $c_t$ ($t < T$) depend on $\theta$, the exponential weight $e^{\kappa c_t(x, u, \theta)}$ tilts the conditional law of $\Theta$ given $X_{t+1}$, so the un-tilted posterior recursion fails.
   - *Counterexamples*: `Papers.arxiv_2206_09235.not_isRecursive_entropicDynamicRiskFilter_clinicalTrials` and `Papers.arxiv_2206_09235.not_isRecursiveDynamicFilter_entropicDynamicRiskFilter_clinicalTrials` (`Papers/arxiv_2206_09235/ExamplesAndRecursive.lean`) exhibit a two-stage clinical-trials instance (`T = 2`, `κ = 1`, uniform prior, recovery probabilities $1/4$ and $3/4$, strictly positive history probabilities, and dose-mismatch cost $c_t = \mathbf{1}_{\{\theta = \mathrm{true}\}}$) in which the exact stage-1 value $\ln((1 + e^2)/2)$ strictly exceeds the recursive evaluation $\ln((5 + 6e + 5e^2)/16)$.
   - *Sharp repair*: `Papers.arxiv_2206_09235.isRecursiveWithOperators_entropicDynamicRiskFilter_of_thetaIndepRunning` and `Papers.arxiv_2206_09235.isRecursiveDynamicFilter_entropicDynamicRiskFilter_of_thetaIndepRunning` (`Papers/arxiv_2206_09235/ExamplesAndRecursive.lean`) prove exact recursiveness whenever running costs $c_1, \dots, c_{T-1}$ are independent of $\theta$ (allowing arbitrary $\theta$-dependence in the terminal cost $c_T$).

3. **Risk-Sensitive Bellman Verification Theorem (Theorem 5.5 and Eq. (5.25), Section 5.3, `arXiv:2206.09235v1`)**:
   - Section 5.3 formulates the multiplicative dynamic programming recursion Eq. (5.25) with the un-tilted Bayes update of Section 5.1 (Lemma 5.2) and states in Theorem 5.5 that $\min_{\pi \in \Pi} v_1^\pi(h_1) = v_1^{\pi^*}(h_1) = \frac{1}{\kappa}\ln W_1(x_1, \xi_1)$. For $\theta$-dependent running costs, un-tilted Bayes propagation yields a strictly smaller Bellman value.
   - *Counterexamples*: `Papers.arxiv_2206_09235.multBellmanW_lt_optValue_clinicalTrials` and `Papers.arxiv_2206_09235.not_multOptPolicy_eq_multBellmanW_clinicalTrials` (`Papers/arxiv_2206_09235/RiskSensitiveWitnesses.lean`) prove on the two-stage clinical-trials model (with strictly positive initial-state-consistent history probabilities) that $\kappa^{-1} \ln W_1(x_1, \xi_1) < v_1^{\pi^*}(h_1)$.
   - *Sharp repairs*:
     - **Parameter-independent running costs**: `Papers.arxiv_2206_09235.isLeast_mdpPolicyValue_entropic_of_thetaIndepRunning` and `Papers.arxiv_2206_09235.isLeast_mdpPolicyValue_entropic_qmp_of_thetaIndepRunning` (`Papers/arxiv_2206_09235/RiskSensitiveControl.lean`) establish the exact un-tilted verification identity for `multBellmanW`, `multOptPolicy`, and globally quasi-Markov `multGlobalOptPolicy` whenever $c_1, \dots, c_{T-1}$ do not depend on $\theta$ (with arbitrary $\theta$-dependence in $c_T$), witnessed on a multi-action clinical-trials model by `Papers.arxiv_2206_09235.strictSubopt_multOptPolicy_clinicalTrials` (`Papers/arxiv_2206_09235/RiskSensitiveWitnesses.lean`).
     - **General parameter-dependent stage costs via exponentially cost-tilted Bayes updates**: Using `tiltedBayesUpdate` with weights proportional to $e^{\kappa c_t(x, u, \theta)} K_\theta(\{x'\} \mid x, u)$, `Papers.arxiv_2206_09235.isLeast_mdpPolicyValue_entropic_tiltedBellmanW` (`Papers/arxiv_2206_09235/RiskSensitiveControl.lean`) establishes unconditional Bellman optimality of `tiltedBellmanW` and `tiltedOptPolicy` for arbitrary stage cost functions, witnessed by `Papers.arxiv_2206_09235.strictSubopt_tiltedOptPolicy_clinicalTrials` (`Papers/arxiv_2206_09235/RiskSensitiveWitnesses.lean`).

## Module Map

- `Papers/arxiv_2206_09235/Defs.lean`: 1-based path, history, tail-path, and conditional cost-sequence spaces.
- `Papers/arxiv_2206_09235/Disintegration.lean`: tail-parameter joint probability laws, countable parameter disintegration (`countableCondKernel`), semidirect products, atomic supports, and slice probability laws.
- `Papers/arxiv_2206_09235/UncertainMDP.lean`: policy reduction, path/tail laws, posterior parameter beliefs, Lemmas 2.1, 2.2, and 2.4, Remark 2.3, Eq. (2.14), Example 3.6, Bayes update operator, and Lemma 5.2.
- `Papers/arxiv_2206_09235/RiskFilters.lean`: conditional/dynamic risk filters, parameter and time consistency, disintegration and structure characterization, and structure-theorem counterexamples.
- `Papers/arxiv_2206_09235/FilterModels.lean`: additive and entropic risk filters, clinical-trials Bernoulli kernel, policy values, and recursive filter predicates.
- `Papers/arxiv_2206_09235/ExamplesAndRecursive.lean`: additive and entropic MDP value formulas, continuation values, additive recursiveness, entropic recursiveness under $\theta$-independent running costs, and clinical-trials counterexamples.
- `Papers/arxiv_2206_09235/OptimalControl.lean`: global and reachable quasi-Markov policies (`globalQMPPolicy`, `optGlobalPolicy`) and general recursive risk-averse Bellman verification (Theorem 5.6).
- `Papers/arxiv_2206_09235/AdditiveControl.lean`: additive Bellman verification (Theorem 5.3 via `addGlobalOptPolicy`), the optimal investment–consumption example (Example 5.4), and standalone non-vacuity witnesses for both Example 5.4 and Theorem 5.6.
- `Papers/arxiv_2206_09235/RiskSensitiveControl.lean`: multiplicative criterion, un-tilted (`multGlobalOptPolicy`) and cost-tilted risk-sensitive Bellman recursions, and verification theorems.
- `Papers/arxiv_2206_09235/RiskSensitiveWitnesses.lean`: clinical-trials counterexamples to the un-tilted Section 5.3 recursion and multi-action non-vacuity witnesses.

## Reused Upstream Libraries

- `Mathlib`: `MeasureTheory.ProbabilityMeasure`, `ProbabilityTheory.Kernel`, `ProbabilityTheory.IsMarkovKernel`, `WithDensity`, and Bochner/Lebesgue integration.
- `TauCeti.Probability.Kernel.Disintegration.Countable`: `MeasureTheory.Measure.countableCondKernel`.
- `PaperLib.Probability.Decision.RiskMeasure`: `ProbabilityTheory.entropicRisk` and supporting monotonicity, translation-invariance, and support-locality results.
