# Age of Information in Reservation Multi-Access Networks with Stochastic Arrivals (`arXiv:2206.00874v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Age of Information in Reservation Multi-Access Networks with Stochastic Arrivals*
- **Author(s)**: Qian Wang, He Chen
- **Copyright**: Copyright © 2022 Qian Wang, He Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.00874 (`arXiv:2206.00874v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization of the analytical model, lemmas, corollaries, renewal-reward sample-path evolution, and closed-form Average Age of Information (AAoI) results of Qian Wang and He Chen (`arXiv:2206.00874v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All declarations reside in `namespace Papers.arxiv_2206_00874` and are re-exported by `Papers/arxiv_2206_00874.lean`.

## Formalization Notes

None.

## Module Structure

| Module | Paper Section / Equations | Key Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2206_00874/Occupancy.lean` | Section III.A (mini-slot contention combinatorics & Szpankowski occupancy law) | `singletonBins`, `singletonCount`, `miniSlotRankOf`, `winsRank`, `winsTopK`, `szpankowskiProb`, `card_singletonCount_eq`, `sum_szpankowskiProb`, `card_winsRank`, `card_winsTopK` |
| `Papers/arxiv_2206_00874/Renewal.lean` | Section III (discrete hitting-time renewal blocks & 1-dependent strong law) | `infinitelyOften`, `firstHitFrom`, `hitTime`, `renewalGap`, `renewalBlock`, `cycleMeasure`, `ae_infinitelyOften`, `hasLaw_renewalBlock`, `iIndepFun_renewalBlock`, `strong_law_one_dependent_ae` |
| `Papers/arxiv_2206_00874/FrameModel.lean` | Section II.A, Section III.A (`Lemma 1` , `Corollary 1` ) | `FrameOutcome`, `frameMeasure`, `hasPacket`, `reserves`, `singletonMiniSlots`, `miniSlotRank`, `succeeds`, `transmissionOffset`, `generationAge`, `serviceTime`, `packetAvailProb`, `successProbFormula`, `dataSlotProbFormula`, `prob_hasPacket`, `prob_reserves`, `prob_generationAge`, `prob_succeeds`, `lemma1_successProb`, `corollary1_dataSlotProb`, `sum_dataSlotProb_eq_successProb`, `successProbFormula_pos` |
| `Papers/arxiv_2206_00874/ServiceTime.lean` | Section III.A, Eqs. (9)–(10) | `expected_generationAge_cond_hasPacket`, `expected_generationAge_cond_succeeds`, `expected_transmissionOffset_cond_succeeds`, `expected_serviceTime_cond_succeeds`, `indepFun_generationAge_transmissionOffset_cond_succeeds` |
| `Papers/arxiv_2206_00874/Moments.lean` | Section III, Eqs. (1)–(2), Eqs. (13)–(17) | `shiftAfter`, `IsStoppingTime`, `IsAEStoppingTime`, `indepFun_stopping_shiftAfter`, `NetworkOmega`, `networkMeasure`, `succFrame`, `frameEnd`, `waitingTime`, `activeTime`, `interFrameTime`, `identDistrib_cycle_triple`, `prob_waitingTime`, `expected_waitingTime`, `expected_waitingTime_sq`, `indepFun_waitingTime_activeTime`, `expected_activeTime_recursion`, `expected_activeTime`, `expected_interFrameTime`, `expected_activeTime_sq_recursion`, `expected_interFrameTime_sq` |
| `Papers/arxiv_2206_00874/SystemModel.lean` | Section II, Section III opening Eqs. (1)–(8) | `slotConfigProb`, `frameArrivalProb`, `slotArrivalMeasure`, `frameReserveProb`, `dataSlotCount`, `assignedUsers`, `wastedDataSlots`, `instantaneousAoI`, `packetServiceTime`, `nextAoI`, `aoiTrajectory`, `polygonArea`, `sum_aoiTrajectory_eq_polygonArea`, `waitingTimePMF`, `expectedWaitingTime`, `expectedWaitingTimeSq`, `sampleAvgAoI_factorization`, `tendsto_sampleAvgAoI_eq_div`, `aaoiFromDepartureMoments`, `aaoiFromFrameMoments`, `integral_polygonArea_decomposed_div_eq_of_indepFun` |
| `Papers/arxiv_2206_00874/SamplePathAoI.lean` | Section II.B, Section III Eq. (4) | `rxOffset`, `genAgeCycle`, `serviceTimeCycle`, `rxSlot`, `receivesAtSlot`, `localAgeAtSlot`, `slotAoI`, `interDeparture`, `cycleArea`, `interDeparture_eq_decomposed`, `cycleArea_eq_polygonArea`, `sum_slotAoI_Icc_rxSlot_eq` |
| `Papers/arxiv_2206_00874/AoI.lean` | Section III Eqs. (3), (5)–(8), (18) | `expected_interDeparture_sq`, `expected_serviceTime_mul_interDeparture`, `expected_cyclePolygonArea_div_eq`, `tendsto_slotAoI_cesaro_ae`, `exists_networkMeasure_ergodic_witness`, `variance_rxOffset_pos_witness` |
| `Papers/arxiv_2206_00874/AverageAoI.lean` | Section III.B, Eqs. (11)–(18) | `expectedTransInterval`, `expectedFrameInterDeparture`, `expectedTransIntervalSq`, `expectedFrameInterDepartureSq`, `averageAoI`, `aaoiFromFrameMoments_eq_averageAoI`, `aaoiFromNetworkMoments_eq_averageAoI`, `tendsto_slotAoI_cesaro_ae_averageAoI` |
| `Papers/arxiv_2206_00874/NumericalResults.lean` | Section IV (, Figure 3 , Table I ) | `averageAoI_one_user`, `averageAoI_one_user_strictAntiOn_gamma`, `averageAoI_tendsto_atTop_nhdsWithin_zero`, `two_user_averageAoI_interior_lt_one`, `averageAoI_two_user_strictAnti_V`, `averageAoI_le_one_miniSlot`, `lower_bound_le_averageAoI`, `fig3_benchmark_averageAoI_eq`, `two_user_benchmark_averageAoI_eq` |
