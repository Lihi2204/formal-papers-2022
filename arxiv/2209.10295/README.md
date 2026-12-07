# Hidden Symmetries and Model Reduction in Markov Decision Processes (`arXiv:2209.10295`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Hidden Symmetries and Model Reduction in Markov Decision Processes: Explained and Applied to the Multi-period Newsvendor Problem*
- **Author(s)**: Tobias Joosten, Karl-Heinz Küfer
- **Copyright**: Copyright © 2022 Tobias Joosten, Karl-Heinz Küfer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.10295 (`arXiv:2209.10295v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, lemmas, propositions, theorems, worked examples, and the 5-day periodic variant in `sn-article.tex` (`arXiv:2209.10295`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on countable-state Markov decision process foundations in `PaperLib`:

- `PaperLib.Probability.Decision.MarkovDecisionProcess.Countable`: countable-state MDPs (`ProbabilityTheory.CountableMDP`), Ionescu–Tulcea trajectory measures, discounted returns, value functions, and one-step Bellman evaluation.
- `PaperLib.Probability.Decision.MarkovDecisionProcess.CountableBellman`: Bellman evaluation and optimality operators on $\ell^\infty(S)$, Banach contraction fixed points, verification principles, and existence of deterministic stationary optimal policies.
- `PaperLib.Probability.Decision.MarkovDecisionProcess.Relabeling`: same-transition-structure predicates, policy-invariant reward shaping, bijective state--action relabelings, and optimal policy transport.
- `PaperLib.Probability.Decision.MarkovDecisionProcess.VisibleSymmetry`: visible symmetries on states and admissible state--action pairs, identification multiplicities $N_\Psi(s, a)$, quotient MDPs $\mathcal{M}/\!\sim$, simple quotient MDPs, and the Ravindran–Barto optimal policy pullback theorem.

## Module Map

- `Papers/arxiv_2209_10295.lean`: root module importing all formalization components.
- `Papers/arxiv_2209_10295/HiddenSymmetry.lean`: Section 3, formalizing state--action pair relabelings without reward invariance (`StateActionRelabeling`), four-case MDP equivalence (`MdpEquivalence`), hidden symmetries (`HiddenSymmetry`), optimal policy bijection across equivalent MDPs (`MdpEquivalence.optimalPolicyEquiv`), and optimal policy pullback and injectivity from quotient MDPs (`HiddenSymmetry.isOptimalPolicy_pullbackPolicy`, `HiddenSymmetry.pullbackOptimalPolicy_injective`, `HiddenSymmetry.isOptimalPolicy_simplePullbackPolicy`).
- `Papers/arxiv_2209_10295/NewsvendorModel.lean`: Section 4.1, formalizing the multi-period newsvendor parameter bundle (`NewsvendorParams`), daily profit and general shift-invariant reward functions (`dailyProfitReward`, `HasRewardShiftCondition`), countable-state MDP realization (`newsvendorMDP`), zero-discount policy evaluation (`newsvendorMDP_valueFn_zero_discount`), and absence of visible symmetries in general (`visibleSymmetry_implies_forecast_eq`, `exists_newsvendorMDP_no_nontrivial_visibleSymmetry`).
- `Papers/arxiv_2209_10295/NewsvendorReduction.lean`: Section 4.2, formalizing the six-step model-reduction procedure at $\gamma = 0$: deterministic-case optimal policy $d^*_{\mathrm{det}}(s_t) = F_t$, policy-invariant reward shaping (`shapedNewsvendorMDP`, `isOptimalPolicy_shapedNewsvendorMDP_iff`), action relabeling (`relabeledNewsvendorMDP`, `newsvendorActionRelabeling`), shift invariance of $p''$ (`relabeledNewsvendorMDP_dyn_shift_invariant`), simple visible symmetry and hidden symmetry (`newsvendorHiddenSymmetry`), single-state quotient MDP (`newsvendorQuotientMDP`, `newsvendorQuotientStateEquiv`), injective pullback $\Lambda$ (`newsvendorPullbackPolicy`, `isOptimalPolicy_newsvendorPullbackPolicy`, `exists_optimalPolicy_newsvendorMDP`), and the worked three-day example (`exampleNewsvendorParams`).
- `Papers/arxiv_2209_10295/PeriodicNewsvendor.lean`: Section 4.3, formalizing $P$-day and 5-day cyclic demand deviations (`IsPeriodicDeviations`, `IsFiveDayPeriodicDeviations`), $5\mathbb{N}_0$ transition shift invariance (`fiveDayPeriodicRelabeledMDP_dyn_shift_invariant`), 5-state quotient MDP reduction (`fiveDayVisibleSymmetry`, `fiveDayHiddenSymmetry`, `fiveDayQuotientStateEquiv`), policy pullback (`fiveDayPullbackPolicy`, `isOptimalPolicy_fiveDayPullbackPolicy`), and a concrete 5-day periodic witness (`exists_fiveDayNewsvendor_hiddenSymmetry_witness`).

## Source-to-Lean Correspondence

| Paper Reference (`sn-article.tex`) | Lean Declaration(s) (`Papers.arxiv_2209_10295`) |
|:--- |:--- |
| Section 2.1–2.4 (lines 322–521) | `ProbabilityTheory.CountableMDP`, `VisibleSymmetry`, `IsPolicyInvariantShaping`, `Relabeling` (in `PaperLib`) |
| Definition 3.1 (`\label{definition - equivalente MDPs}`, lines 530–556) | `StateActionRelabeling`, `MdpEquivalence`, `MdpEquivalence.toStateActionRelabeling` |
| Definition 3.2 (lines 560–563) | `HiddenSymmetry` |
| Lemma 3.3 (`\label{lemma - equivalent MDPs have relabbeling...}`, lines 567–598) | `MdpEquivalence.isOptimalPolicy_pullbackPolicy_iff`, `MdpEquivalence.optimalPolicyEquiv` |
| Theorem 3.4 (`\label{thm - hidden symmetry pullback of optimal policy}`, lines 604–627) | `HiddenSymmetry.pullbackPolicy`, `HiddenSymmetry.isOptimalPolicy_pullbackPolicy`, `HiddenSymmetry.pullbackOptimalPolicy_injective`, `HiddenSymmetry.isOptimalPolicy_simplePullbackPolicy` |
| Section 4.1 & Remark (lines 648–746) | `NewsvendorParams`, `NewsvendorParams.dailyProfitReward`, `NewsvendorParams.HasRewardShiftCondition`, `newsvendorMDP`, `newsvendorMDP_valueFn_zero_discount` |
| Proposition 4.2 (lines 748–756) | `visibleSymmetry_stateRel_shift`, `visibleSymmetry_implies_forecast_eq`, `exists_newsvendorMDP_no_nontrivial_visibleSymmetry` |
| Section 4.2 Step 1 (lines 783–796) | `NewsvendorParams.deterministicOptSelector`, `NewsvendorParams.deterministicOptPolicy`, `NewsvendorParams.isOptimalPolicy_deterministicOptPolicy_of_deterministic` |
| Section 4.2 Step 2 & Lemma (lines 797–852) | `NewsvendorParams.shapedNewsvendorReward`, `shapedNewsvendorMDP`, `isOptimalPolicy_shapedNewsvendorMDP_iff`, `isPolicyInvariantShaping_shapedNewsvendorMDP` |
| Section 4.2 Step 3 (lines 880–909) | `relabeledNewsvendorMDP`, `newsvendorActionRelabeling`, `mdpEquivalence_relabeledNewsvendorMDP` |
| Section 4.2 Step 4 & Lemma (`\label{lemma -- p'' ist immer gleich...}`, lines 924–976) | `relabeledNewsvendorMDP_dyn_shift_invariant`, `relabeledNewsvendorVisibleSymmetry`, `newsvendorHiddenSymmetry` |
| Section 4.2 Steps 5–6 (lines 978–1024) | `newsvendorQuotientMDP`, `newsvendorQuotientStateEquiv`, `newsvendorPullbackPolicy`, `isOptimalPolicy_newsvendorPullbackPolicy`, `newsvendorPullbackPolicy_injOn`, `exists_optimalPolicy_newsvendorMDP` |
| Examples 4.3–4.5 (lines 854–877, 910–919, 992–1001) | `exampleNewsvendorParams`, `exampleNewsvendorParams_shapedReward_values`, `exampleNewsvendorParams_quotient_optimal`, `exampleNewsvendorParams_pullback_optimal` |
| Section 4.3 (`\label{subsection - 5day newsvendor}`, lines 1037–1085) | `IsPeriodicDeviations`, `IsFiveDayPeriodicDeviations`, `fiveDayPeriodicRelabeledMDP_dyn_shift_invariant`, `fiveDayVisibleSymmetry`, `fiveDayHiddenSymmetry`, `fiveDayQuotientStateEquiv`, `fiveDayPullbackPolicy`, `isOptimalPolicy_fiveDayPullbackPolicy`, `exists_fiveDayNewsvendor_hiddenSymmetry_witness` |
