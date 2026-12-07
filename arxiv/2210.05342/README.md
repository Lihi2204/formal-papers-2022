# Formalizing May's Theorem (`arXiv:2210.05342`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Kwing Hei Li's *"Formalizing May's Theorem"* (`arXiv:2210.05342v1`), establishing Kenneth May's 1952 characterization of simple majority voting for two candidates on any finite electorate under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Formalizing May's Theorem*
- **Author(s)**: Kwing Hei Li
- **Copyright**: Copyright © 2022 Kwing Hei Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.05342 (`arXiv:2210.05342v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License**: The Lean 4 formalization code in this repository is licensed under the Apache License, Version 2.0 (`Apache-2.0`, https://www.apache.org/licenses/LICENSE-2.0).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

The paper formalizes May's theorem in Coq over a finite voter type equipped with decidable equality (`Finite voter` in `coq-std++`), representing two-candidate preferences and election outcomes as `Option Bool` (`some true` for candidate `x`, `some false` for candidate `y`, `none` for indifference or tie). Every definition, helper lemma, and proof step presented in `main.tex` (Sections 1, 3, 4, 5, and 6.4) is formalized in `namespace Papers.arxiv_2210_05342` using Mathlib's canonical `[Fintype V] [DecidableEq V]` carrier:

- **Function-equality theorem (`mays_thm`, Section 3):**
  `IsAnonymous scf ∧ IsNeutral scf ∧ IsMonotone scf ↔ scf = majorityElection`.
- **Pointwise theorem (`mays_thm2`, Section 6.4):**
  `IsAnonymous scf ∧ IsNeutral scf ∧ IsMonotone scf ↔ ∀ p, scf p = majorityElection p`, avoiding function extensionality on `SocialChoiceFunction V`.
- **Bridge to `CslibFrontier.GameTheory.SocialChoice.May`:** `CslibBridge.lean` constructs the canonical bijection `Candidate ≃ Cslib.GameTheory.SocialChoice.WeakRanking Bool`, proves exact equivalence of anonymity, neutrality, monotonicity/positive responsiveness (under neutrality), and simple majority rule (`twoAltMajority`), and recalls the upstream two-alternative May's theorem `WeakSocialWelfareFunction.isAnonymous_and_isNeutral_and_isPositivelyResponsive_iff`.
- **Non-vacuity and axiom independence (`Main.lean`):** explicit three-voter (`Fin 3`) witnesses establish joint satisfiability and show that dropping any single hypothesis (`IsAnonymous`, `IsNeutral`, or `IsMonotone`) breaks uniqueness.

## Module Structure

- `Papers/arxiv_2210_05342/Defs.lean`: Two-candidate preference model (`Candidate`, `Preferences`, `SocialChoiceFunction`), `swap`, `IsAnonymous`, `flip`, `flipVote`, `IsNeutral`, `update`, `IsMonotone`, `isSomeTrue`, `isSomeFalse`, `countHelper`, `count`, `majorityElection`, and Section 5 constructive helpers (`upgradeVoteList`, `swaps`, `leftTrueRightFalse`, `leftFalseRightTrue`, `countTrueSameSwapListHelper`).
- `Papers/arxiv_2210_05342/IfDirection.lean`: Section 1 (`two_elements_exist`) and Section 4 proofs that `majorityElection` is anonymous, neutral, and monotone (`swap_not_in_list`, `swap_invariant_count`, `flip_reverse_count1`, `flip_reverse_count2`, `upgrade_not_in_list`, `update_count_lemma_1`, `anonymous_majorityElection`, `neutral_majorityElection`, `monotone_majorityElection`).
- `Papers/arxiv_2210_05342/OnlyIfDirection.lean`: Section 5 constructive flip-upgrade-swap proof (`upgrade_vote_list_monotone`, `upgrade_vote_list_monotone_weak`, `count_true_difference_relation`, `same_true_num_implies_swappable`, `only_if_case1`, `only_if_case2`, `only_if_case3`, `apply_eq_majorityElection`).
- `Papers/arxiv_2210_05342/CslibBridge.lean`: Equivalence with `CslibFrontier.GameTheory.SocialChoice.May` (`candidateEquivWeakRanking`, `preferencesEquivWeakProfile`, `scfEquivWeakSWF`, `isAnonymous_iff_cslib`, `isNeutral_iff_cslib`, `isMonotone_iff_cslib_of_isNeutral`, `scfEquivWeakSWF_majorityElection`, `mays_thm_weakSocialWelfareFunction`).
- `Papers/arxiv_2210_05342/Main.lean`: Headline theorems `mays_thm` and `mays_thm2`, plus three-voter non-vacuity and axiom-independence witnesses.
- `Papers/arxiv_2210_05342.lean`: Root export module for `Papers.arxiv_2210_05342`.

## Correspondence with Source (`main.tex`)

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2210_05342`) | Notes |
| :--- | :--- | :--- |
| `two_elements_exist` (§1, L50) | `two_elements_exist` | Generalizes by omitting unused `Nodup` premise |
| `candidate`, `preferences`, `social_choice_function` (§3, L86–90) | `Candidate`, `Preferences`, `SocialChoiceFunction` | Universe-polymorphic in voter type `V` |
| `swap`, `anonymous` (§3, L94–100) | `swap`, `IsAnonymous` | Over `[Fintype V] [DecidableEq V]` |
| `flip`, `flip_vote`, `neutral` (§3, L105–113) | `flip`, `flipVote`, `IsNeutral` | Exact match |
| `update`, `monotone` (§3, L118–125) | `update`, `IsMonotone` | Exact match |
| `count_helper`, `count`, `majority_election` (§3, L127–134) | `countHelper`, `count`, `majorityElection` | `count` via `Finset.univ.filter` |
| `mays_thm` (§3, L139–140) | `mays_thm` | Exact match |
| `swap_invariant_count` (§4.1, L157–158) | `swap_invariant_count` | Exact match |
| `swap_not_in_list` (§4.1, L163–164) | `swap_not_in_list` | Exact match |
| `swap_same` (§4.1, L168) | `swap_same` | Exact match |
| `flip_reverse_count1`, `flip_reverse_count2` (§4.2, L175–179) | `flip_reverse_count1`, `flip_reverse_count2` | Exact match |
| `update_count_lemma_1` (§4.3, L184–187) | `update_count_lemma_1` | Exact match |
| `upgrade_not_in_list` (§4.3, L192–193) | `upgrade_not_in_list` | Exact match |
| `upgrade_vote_list`, `upgrade_vote_list_monotone` (§5.1, L240–257) | `upgradeVoteList`, `upgrade_vote_list_monotone` | Exact match |
| `swaps`, `same_true_num_implies_swappable` (§5.1, L263–271) | `swaps`, `same_true_num_implies_swappable` | Exact match |
| `count_true_same_swap_list_helper` (§5.1, L276–279) | `countTrueSameSwapListHelper` | Exact match |
| `count_true_difference_relation` (§5.1, L284–288) | `count_true_difference_relation` | Generalizes by omitting unused `Nodup` premise |
| `upgrade_vote_list_monotone_weak` (§5.2, L296–299) | `upgrade_vote_list_monotone_weak` | Exact match |
| Cases 1, 2, 3 & Only-if (§5.1–5.3, L195–303) | `only_if_case1`, `only_if_case2`, `only_if_case3`, `apply_eq_majorityElection` | Exact match |
| `mays_thm2` (§6.4, L337–338) | `mays_thm2` | Pointwise equivalence |
