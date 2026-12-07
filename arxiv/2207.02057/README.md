# Online 2-stage Stable Matching (`arXiv:2207.02057`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Evripidis Bampis, Bruno Escoffier, and Paul Youssef,
*Online 2-stage Stable Matching* (`arXiv:2207.02057`, 2022). Every compiled definition,
structural property, lemma, theorem, corollary, quantitative remark, and polynomial-time
algorithmic construction of the paper is proved unconditionally under standard Lean axioms inside
`namespace Papers.arxiv_2207_02057`.

## Source & Attribution

- **Title**: *Online 2-stage Stable Matching*
- **Author(s)**: Evripidis Bampis, Bruno Escoffier, Paul Youssef
- **Copyright**: Copyright © 2022 Evripidis Bampis, Bruno Escoffier, Paul Youssef (source preprint
  contains an unfilled `\Copyright{$ $}` template macro; rights retained by the authors under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2207.02057 (`arXiv:2207.02057v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Overview & Upstream Reuse

The formalization builds directly on Mathlib, TauCeti, CSLib, and `cslib-frontier` carriers:

- **One-to-one stable matching, Gale–Shapley, Rural Hospitals, and Conway–Knuth lattice**:
  `Cslib.Algorithms.Lean.StableMatching.PartialMatching`, `IncompleteInstance`,
  `IncompleteInstance.deferredAcceptance`, `IncompleteInstance.receiverDeferredAcceptance`,
  `IncompleteInstance.matchedProposers_eq_of_isStable`,
  `IncompleteInstance.matchedReceivers_eq_of_isStable`,
  `IncompleteInstance.recvRank_le_of_propRank_le`, and `IncompleteInstance.Stable`
  (`DistribLattice` and `BoundedOrder`).
- **Many-to-one university admissions (Section 4.1)**:
  `Cslib.Algorithms.Lean.StableMatching.ManyToOneInstance` and `ManyToOneMatching`.
- **Maximum Weight Stable Matching (MWSM) flow solver**:
  `Cslib.Algorithms.Lean.MaxFlow.Network`, `edmondsKarpDense`, and `edmondsKarpDense_correct`,
  combined with a self-contained Birkhoff join-irreducible poset construction via truncated Deferred
  Acceptance and Picard's minimum-cut reduction.
- **Lexicographic seat-block ordering**: `finSigmaFinEquiv` (Mathlib) and
  `TauCeti.finSigmaFinEquiv_lt_finSigmaFinEquiv_iff` (TauCeti).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2207_02057.lean` | Root export module for `Papers.arxiv_2207_02057`. |
| `Papers/arxiv_2207_02057/Defs.lean` | Section 2 definitions: `CompleteInstance`, stability, valid partners, men/women-optimal matchings, Rural Hospitals recall, `divorceCount`, `MenDominates`, `2-A-SMP`, `2-L-SMP`, `2-LA-SMP`, `T-A-SMP`, and prefix restriction (`restrictWomen`, `castWomen`). |
| `Papers/arxiv_2207_02057/DifferenceGraph.lean` | Section 3.1 difference graph `G(M, M')`, Property 2 (`matched_man_persists`, `unmatched_woman_persists`), and Lemma 2 (`differenceGraph_structure`). |
| `Papers/arxiv_2207_02057/Dominance.lean` | Section 3.1–3.2 combined matching `combinedMatching`, Lemma 3 (`divorceCount_combinedMatching_le`), Lemma 4 (`isStage2Stable_combinedMatching`), Property 1 (`dominance_property`, `dominance_property_strong`), and Lemma 1 (`dominance_of_regular_reduction`, `dominanceProperty_iff_regular`). |
| `Papers/arxiv_2207_02057/MaxWeight.lean` | Computable polynomial-time MWSM solver (`maxWeightStableMatching`) via truncated Deferred Acceptance, Birkhoff join-irreducibles (`joinIrredList`), modularity weight decomposition (`matchingWeight_sup_lowerSet`), Picard's network (`picardNetwork`), and `edmondsKarpDense` (`≤ (m * n + 2)^3` augmentations). |
| `Papers/arxiv_2207_02057/OptTwoStage.lean` | Algorithm `Opt-2-Stage` (`opt2StageStage1`, `opt2StageStage2`), type-enforced online model `OnlineTwoStageArrivalAlg`, Theorem 1 (`opt2Stage_isOptimal`, `opt2StageOnlineAlg_isOptimal`), complexity bounds, and `2 × 3` witness. |
| `Papers/arxiv_2207_02057/UniversityAdmission.lean` | Section 4.1 capacitated university-admission extension (`TwoStageUnivAdmissionInstance`), seat-cloning stability bijection (`projectClone`, `liftClone`), University-Admission Dominance Property (`univAdmission_dominance`), generalized `Opt-2-Stage` optimality (`opt2StageUniv_isOptimal`), and `cap = (2, 1)` witness. |
| `Papers/arxiv_2207_02057/MenLeaving.lean` | Section 4.2 men-leaving reduction (`laToArrival`, `unionBar`, `restrictLA`), Lemma 5 (`isStage2Stable_la_iff_unionBar`, `isStage2Stable_leaving_iff_unionBar`), Theorem 2 (`opt2StageLA_isOptimal`, `opt2StageLeaving_isOptimal`, `opt2StageLAOnlineAlg_isOptimal`), and `3 × 3` witness. |
| `Papers/arxiv_2207_02057/MultiStage.lean` | Section 4.3 type-enforced 3-stage online model (`OnlineThreeStageArrivalAlg`), cyclic adversarial construction, quantitative Remark (`no_competitive_threeStage_fixed_n`), and Theorem 3 (`no_competitive_threeStage`). |
| `Papers/arxiv_2207_02057/MultiStageDominance.lean` | Section 4.3 nested-subset dominance (`dominance_property_strong_subset`), Lemma 6 (`multiStage_dominance`), Corollary 1 (`exists_optimal_multiStage_menOptimal_stage1`), and 3-stage witness. |

## Paper-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2207_02057.*`) |
| :--- | :--- |
| Definition: blocking pair & stable matching (§2.1, L183–194) | `CompleteInstance.IsBlockingPair`, `CompleteInstance.IsStable` |
| Definition: (best) valid partners & Gale–Shapley / Rural Hospitals (§2.1, L196–217) | `CompleteInstance.IsValidPartnerForMan`, `CompleteInstance.IsBestValidPartnerForMan`, `CompleteInstance.menOptimal`, `CompleteInstance.womenOptimal`, `CompleteInstance.matchedMen_eq_of_isStable`, `CompleteInstance.matchedWomen_eq_of_isStable` |
| Maximum Weight Stable Matching (§2.1, L219–225) | `matchingWeight`, `maxWeightStableMatching`, `isStable_maxWeightStableMatching`, `matchingWeight_le_maxWeightStableMatching`, `maxWeightStableMatching_augmentations_le` |
| Problem definitions `2-A-SMP`, `2-L-SMP`, `2-LA-SMP`, `T-A-SMP` & objective equivalences (§2.2, L230–253) | `TwoStageArrivalInstance`, `TwoStageLeavingInstance`, `TwoStageLAInstance`, `MultiStageArrivalInstance`, `divorceCount`, `divorceCount_le_iff_card_sharedPairs_ge`, `divorceCount_le_iff_rev_le` |
| Definition: men-dominance (§3, L267–269) | `MenDominates` |
| Property 1: Dominance property (, §3, L272–274) | `DominancePropertyFor`, `dominance_property`, `dominance_property_strong` |
| Algorithm `Opt-2-Stage` & Theorem 1 (§3, L278–296) | `opt2StageStage1`, `opt2StageStage2`, `opt2StageOnlineAlg`, `opt2Stage_isOptimal`, `opt2StageOnlineAlg_isOptimal`, `opt2Stage_stage1_rejections_le`, `opt2Stage_stage2_complexity_le` |
| Definition: Difference graph (§3, L300–302) | `differenceGraph`, `differenceGraph_degree_le_two` |
| Property 2 (, §3.1.1, L311–321) | `matched_man_persists`, `unmatched_woman_persists` |
| Lemma 1: Reduction to regular instances (§3.1.2, L325–352) | `TwoStageArrivalInstance.IsRegular`, `dominance_of_regular_reduction`, `dominanceProperty_iff_regular` |
| Lemma 2 (, §3.1.3, L358–385) | `IsCycleComponent`, `IsPathComponent`, `IsTypeIComponent`, `IsTypeIIComponent`, `cycle_or_path_of_nonisolated`, `differenceGraph_structure` |
| Construction of $M'_2$, Lemma 3, Lemma 4 (§3.2, L391–438) | `combinedMatching`, `divorcedMen_combinedMatching_subset`, `divorceCount_combinedMatching_le`, `isStage2Stable_combinedMatching`, `menDominates_combinedMatching`, `combinedMatching_woman_divorce_pref` |
| University-admission extension (§4.1, L443–471) | `TwoStageUnivAdmissionInstance`, `projectClone`, `liftClone`, `isStage1Stable_projectClone`, `isStage2Stable_projectClone`, `isStage1Stable_liftClone`, `isStage2Stable_liftClone`, `univAdmission_dominance`, `opt2StageUnivStage1`, `opt2StageUnivStage2`, `opt2StageUniv_isOptimal`, `opt2StageUniv_complexity_le` |
| Lemma 5: Men-leaving reduction (§4.2, L486–495) | `laToArrival`, `unionBar`, `restrictLA`, `isStage2Stable_la_iff_unionBar`, `isStage2Stable_leaving_iff_unionBar`, `divorceCount_unionBar`, `dominance_property_la` |
| Theorem 2: Optimality of `Opt-2-Stage` for `2-LA-SMP` & `2-L-SMP` (§4.2, L497–499) | `opt2StageLA_isOptimal`, `opt2StageLeaving_isOptimal`, `OnlineTwoStageLAAlg`, `opt2StageLAOnlineAlg_isOptimal`, `opt2StageLA_complexity_le` |
| Theorem 3 & Remark: No $(n - 1 - \varepsilon)$-competitive online algorithm for `3-A-SMP` (§4.3, L508–558) | `OnlineThreeStageArrivalAlg`, `no_competitive_threeStage_fixed_n`, `no_competitive_threeStage`, `onlineThreeStageArrivalAlg_nonempty` |
| Lemma 6: Multi-stage dominance for `T-A-SMP` (§4.3, L562–568) | `dominance_property_strong_subset`, `multiStage_dominance` |
| Corollary 1: Optimal `T`-stage solution with men-optimal stage 1 (§4.3, L573–575) | `exists_optimal_multiStage_menOptimal_stage1` |

## Formalization Notes

- **Polynomial-time complexity certificates**: Both stages of `Opt-2-Stage` (`OptTwoStage.lean`,
  `UniversityAdmission.lean`, `MenLeaving.lean`) are implemented as total computable Lean 4
  algorithms backed by explicit polynomial operation bounds: stage 1 executes at most `m * |W₁| ≤ m * n`
  Gale–Shapley rejections (`IncompleteInstance.sum_finalState_le`), and stage 2 builds at most
  `m * n` Birkhoff join-irreducible generators and solves Picard's min-cut network via
  `Cslib.Algorithms.Lean.MaxFlow.edmondsKarpDense` in at most `(m * n + 2) ^ 3` shortest-path
  augmentations (`maxWeightStableMatching_augmentations_le`; `(totalCap * n + 2) ^ 3` in the
  university-admission extension). A bit-level Turing-machine cost model is not formalized.
- **Constructive proof of Lemma 1 (`Dominance.lean`)**: Lemma 1 (`main.tex:327-329`) is true as
  stated, and `dominance_of_regular_reduction` establishes it constructively for all `(m, n)`.
  When `m < n`, our proof adds `n - m` dummy men ranked last by all women (handling both
  `|U| < |W₁|` and `|W₁| ≤ |U| < |W₂|` uniformly without deleting unmatched stage-1 women), and
  when `n < m`, our proof adds `m - n` dummy women ranked last by all men (with each unmatched
  man ranking his paired dummy woman first among the dummy women) so that the stage-1 and stage-2
  sets of stable matchings remain in exact bijection with identical divorce counts.
- **Capacities in Section 4.1 (`UniversityAdmission.lean`)**: `TwoStageUnivAdmissionInstance`
  allows arbitrary capacities `cap : Fin m → ℕ`, generalizing the paper's positive integer
  capacities (`main.tex:445`).
- **Online causality**: `OnlineTwoStageArrivalAlg`, `OnlineTwoStageLAAlg`, and
  `OnlineThreeStageArrivalAlg` enforce online causality structurally through their Lean types:
  stage 1 receives only the standalone stage-1 `CompleteInstance m n₁`, with no access to future
  arrivals or departures.
