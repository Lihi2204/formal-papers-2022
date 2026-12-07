# Worst-Case Adaptive Submodular Cover (`arXiv:2210.13694`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Worst-Case Adaptive Submodular Cover*
- **Author(s)**: Jing Yuan, Shaojie Tang
- **Copyright**: Copyright © 2022 Jing Yuan, Shaojie Tang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.13694 (`arXiv:2210.13694`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes Jing Yuan and Shaojie Tang, *Worst-Case Adaptive Submodular Cover* (`arXiv:2210.13694`), in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

All declarations live in `namespace Papers.arxiv_2210_13694` and reuse `Mathlib` together with `CslibFrontier.Algorithms.Lean.Submodular.Basic` (`Cslib.Algorithms.Lean.Submodular.IsSubmodular`, `marginalGain`, `modularSum`, `weightedCoverage`, `IsSubmodular.min_const`). Every compiled definition, lemma, algorithm, theorem, corollary, and motivating example in `main.tex` is formalized. Two statements in the source preprint (Theorem 3 for unrestricted levels $L \in \mathbb{Z}^+$ and the valuation orientation in Section 3.1) require minor sharpening; both are documented with compiling disproof theorems and sharp repaired theorems in [Formalization Notes](#formalization-notes) below.

## Modules

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2210_13694.Defs` | Partial realizations, realizability, conditional expectation, worst-case marginal benefit, Definitions 1–2, pointwise submodularity |
| `Papers.arxiv_2210_13694.Policy` | Adaptive policies, deterministic execution traces, worst-case utility and cost, optimal cover cost $c^*$ and budgeted utility $f_{wc}(\pi^*)$ |
| `Papers.arxiv_2210_13694.Truncation` | Utility truncation (Lemmas 1–2), level-$l$ truncation (Definition 3, Eq. (3), Lemma 3), adversarial simulation and exponential recurrence |
| `Papers.arxiv_2210_13694.Cover` | Algorithm 1 (`alg:LPP3`), Theorems 1–2 (`thm:2`, `thm:21`), and Section 3.1 (`sec:doesnot`) pointwise submodular counterexample and unbounded-ratio construction |
| `Papers.arxiv_2210_13694.Maximization` | Algorithm 2 (`alg:LPP4`), sharpened Theorem 3 (`thm:2-1`) and unrestricted-$L$ counterexample, Corollary 1 (`cor:2`), and Theorem 4 (`thm:22`) |
| `Papers.arxiv_2210_13694.Examples` | Deterministic submodular embedding, pool-based active learning / medical diagnosis, and joint stochastic non-vacuity witness |
| `Papers.arxiv_2210_13694` | Public umbrella re-exporting all six submodules |

## Formalized Results

All declarations below reside in `namespace Papers.arxiv_2210_13694`.

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Partial realizations, consistency, realizability, $f(\psi)$, $\Delta(e \mid \psi)$ (§2) | `PartialRealization`, `Realizable`, `condExpectedUtility`, `possibleStates`, `worstCaseMarginal` | `Defs` |
| Definition 1 (`def:332`, `def:11`): Worst-case submodularity & monotonicity | `WorstCaseSubmodular`, `WorstCaseMonotone` | `Defs` |
| Definition 2 (`main.tex:175–177`): Minimal dependency | `MinimalDependent`, `minimalDependent_iff_eq_on_agree` | `Defs` |
| Adaptive policies, $f_{wc}(\pi)$, $c_{wc}(\pi)$, $c^*$, $f_{wc}(\pi^*)$ (§2, §4) | `Policy`, `selectedList`, `selectedSet`, `worstCaseUtility`, `worstCaseCost`, `optimalCoverCost`, `optimalBudgetUtility` | `Policy` |
| Lemma 2 (`lem:end`, Appendix `main.tex:519–527`) | `min_sub_min_ge_min_sub_min` | `Truncation` |
| Lemma 1 (`lem:aaa`, `main.tex:188–191`) | `truncatedUtility`, `truncatedUtility_preserves_properties` | `Truncation` |
| Definition 3 & Eq. (3) (`eq:cold`, `main.tex:250–261`): Level-$l$ truncation | `levelTruncationSlotCount`, `levelTruncationPMF`, `levelTruncationUtility`, `levelTruncationUtility_eq_expected` | `Truncation` |
| Lemma 3 (`lem:museum`, `main.tex:267–273`) | `levelTruncationUtility_sub_pred` | `Truncation` |
| Algorithm 1 (`alg:LPP3`, `main.tex:222–238`): Worst-case adaptive greedy cover | `coverGreedyPolicy`, `IsCoverGreedyPolicy`, `coverGreedyPolicy_isCoverGreedy`, `isCoverGreedy_achieves_goal` | `Cover` |
| Theorem 1 (`thm:2`, `main.tex:300–307`) | `coverGreedy_levelTruncation_lower_bound`, `coverGreedy_levelTruncation_lower_bound_optimal` | `Cover` |
| Theorem 2 (`thm:21`, `main.tex:348–352`) | `coverGreedy_worstCaseCost_le`, `coverGreedy_worstCaseCost_le_optimal`, `exists_largest_goalGap` | `Cover` |
| Section 3.1 (`sec:doesnot`, `main.tex:389–399`): Pointwise submodular unbounded ratio | `PointwiseSubmodular`, `pointwiseSubmodular_literal_valuation_fails_cover`, `pointwiseSubmodular_unbounded_ratio`, `pointwiseSubmodular_arbitrarily_large_ratio` | `Defs`, `Cover` |
| Algorithm 2 (`alg:LPP4`, `main.tex:407–439`): Worst-case adaptive greedy maximization | `budgetGreedyPolicy`, `relaxedBudgetGreedyPolicy`, `IsRelaxedBudgetGreedyPolicy`, `IsBudgetGreedyPair`, `bestSingletonPolicy`, `budgetMaxPolicy`, `budgetMaxPolicy_cost_le` | `Maximization` |
| Theorem 3 (`thm:2-1`, `main.tex:441–448`) | `relaxedBudgetGreedy_levelTruncation_lower_bound`, `relaxedBudgetGreedy_unrestricted_levelTruncation_counterexample` | `Maximization` |
| Corollary 1 (`cor:2`, `main.tex:467–474`) | `relaxedBudgetGreedy_worstCaseUtility_ge` | `Maximization` |
| Theorem 4 (`thm:22`, `main.tex:477–480`) | `budgetGreedy_add_bestSingleton_ge_relaxed`, `budgetGreedyPair_max_worstCaseUtility_ge`, `budgetMaxPolicy_worstCaseUtility_ge`, `budgetMaxPolicy_worstCaseUtility_ge_optimal` | `Maximization` |
| Deterministic submodular special case (`main.tex:386, 514`) | `deterministicUtility`, `deterministicUtility_properties` | `Examples` |
| Pool-based active learning / medical diagnosis (`main.tex:107–113`) | `versionSpace`, `activeLearningUtility`, `activeLearningUtility_properties`, `medicalDiagnosis_joint_witness` | `Examples` |

## Formalization Notes

1. **Theorem 3 (`thm:2-1`, `main.tex:441-448`, `arXiv:2210.13694`) — level bound for `π^{g+}`:**
   The paper states that for *any* positive integer $L \in \mathbb{Z}^+$ and any realization $\phi'$, $h(\pi^{g+}_L \mid \phi') \ge (1 - e^{-L/B}) f_{wc}(\pi^*)$. However, $\pi^{g+}$ terminates as soon as its accumulated cost strictly exceeds $B$, so for $L > c(E(\pi^{g+}, \phi'))$ the level-$L$ truncation utility plateaus at $f(E(\pi^{g+}, \phi'), \phi')$, which can be strictly smaller than $(1 - e^{-L/B}) f_{wc}(\pi^*)$ when $L$ is large.
   - **Disproof theorem:** `Papers.arxiv_2210_13694.relaxedBudgetGreedy_unrestricted_levelTruncation_counterexample` (`Maximization.lean`) constructs a 4-item monotone submodular weighted-coverage instance (`Cslib.Algorithms.Lean.Submodular.weightedCoverage`) on `Fin 5` with costs `(3, 4, 3, 3)`, budget $B = 6$, and $L = 18$, satisfying all hypotheses of Theorem 3, where $f_{wc}(\pi^*) = 38$, $\pi^{g+}$ selects $\{0, 1\}$ with cost $7$ and utility $33$, and $h(\pi^{g+}_{18} \mid \phi') = 33 < (1 - e^{-3}) \cdot 38$.
   - **Sharp repair:** `Papers.arxiv_2210_13694.relaxedBudgetGreedy_levelTruncation_lower_bound` proves the exact bound $h(\pi^{g+}_L \mid \phi') \ge (1 - e^{-L/B}) f_{wc}(\pi^*)$ for every $L \le \max(B, c(E(\pi^{g+}, \phi')))$ (and in particular every $L \le B$). Corollary 1 (`cor:2`, evaluated at $L = B$) and Theorem 4 (`thm:22`) follow without modification.

2. **Section 3.1 (`sec:doesnot`, `main.tex:395-398`, `arXiv:2210.13694`) — valuation orientation in the pointwise submodular example:**
   In `main.tex:395`, the two realizations are $\phi_1 = ((e_1, o_1), (e_2, o_1), (e_3, o_2))$ and $\phi_2 = ((e_1, o_1), (e_2, o_2), (e_3, o_1))$, while `main.tex:397` assigns $v_{e_2, o_1} = v_{e_3, o_2} = Q$ and $v_{e_2, o_2} = v_{e_3, o_1} = 0$. Under this literal assignment, $\{e_2, e_3\}$ attains utility $0$ (rather than $Q$) under $\phi_2$ and $2Q$ under $\phi_1$.
   - **Disproof theorem:** `Papers.arxiv_2210_13694.pointwiseSubmodular_literal_valuation_fails_cover` (`Cover.lean`) verifies that under the literal assignment of `main.tex:395-397`, `f({e₂, e₃}, ϕ₂) = 0 < Q`, so `{e₂, e₃}` fails to cover `ϕ₂`.
   - **Sharp repair:** Swapping the state values of $e_3$ to $v_{e_3, o_1} = Q$, $v_{e_3, o_2} = 0$ (matching $e_2$) and capping subset sums at $Q$ preserves pointwise submodularity (`Cslib.Algorithms.Lean.Submodular.IsSubmodular.min_const`), worst-case monotonicity, minimal dependency, $f(E, \phi) = Q$, and $\eta = Q$ ($Q/\eta = 1$), while failing worst-case submodularity and forcing the greedy policy to pay $\epsilon_a = (\epsilon_a / (2\epsilon_b)) c^*$. This is formalized in `Papers.arxiv_2210_13694.pointwiseSubmodular_unbounded_ratio` and `Papers.arxiv_2210_13694.pointwiseSubmodular_arbitrarily_large_ratio` (`Cover.lean`).
