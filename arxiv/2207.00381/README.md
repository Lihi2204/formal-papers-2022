# Combining Predicted and Live Traffic with Time-Dependent A\* Potentials

## Source & Attribution

- **Title**: *Combining Predicted and Live Traffic with Time-Dependent A* Potentials*
- **Author(s)**: Nils Werner, Tim Zeitz
- **Copyright**: \Copyright{Nils Werner and Tim Zeitz}
- **Source**: https://arxiv.org/abs/2207.00381 (`arXiv:2207.00381`); DOI: https://doi.org/10.4230/LIPIcs.ESA.2022.89
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes in Lean 4 (`v4.36.0`) all mathematical definitions, algorithms, and
proofs from Sections 2–3 and Appendices A–C of `arXiv:2207.00381` unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), reusing canonical digraph and
shortest-path carriers from `Mathlib` (`Mathlib.Combinatorics.Digraph.Basic`), `TauCeti`
(`TauCeti.Combinatorics.Digraph.ArrowWalk`), and `CslibFrontier`
(`CslibFrontier.Algorithms.Dijkstra.Defs`).

Section 4 (*Evaluation*) and Appendix D (*Parallelization of Compression*) report empirical
experiments on proprietary road-network datasets (PTV Europe and OSM Germany) without mathematical
theorems and are outside the scope of formal proof.

## Module Structure

| Module | Paper sections | Contents |
| :--- | :--- | :--- |
| `Papers.arxiv_2207_00381.Defs` | §2, §2.1, App. A | FIFO time-dependent digraphs, shortest-path arrival/travel times, prefix-optimal simple walks, `Cslib.Algorithms.Dijkstra` bridge, combined predicted + live + blocked traffic model |
| `Papers.arxiv_2207_00381.Potentials` | §3, App. B | Time-dependent potentials, Strong FIFO, feasibility, lower bounds, modified arrival-time weights $\hat{w}'$, path telescoping, no negative cycles |
| `Papers.arxiv_2207_00381.AStar` | §2.2, §3, App. B | Time-dependent A\* with reopening, bisimulation with Dijkstra on $\hat{w}'$, target optimality, $\le |V|$ settled-vertex bound under feasibility, finite-graph termination, sharpness counterexamples |
| `Papers.arxiv_2207_00381.ContractionHierarchy` | §2.2, App. C.1 | CCH topology, valley-elimination up-down decomposition, Algorithm 1 (Lazy RPHAST and reverse Lazy RPHAST), Appendix C.1 perfect customization ($G^*$) |
| `Papers.arxiv_2207_00381.MMP` | §3.1, App. C.1, App. C.2 | Multi-Metric Potentials (MMP), shared-topology perfect customization, nested and memoized metric switching, sharpness counterexamples |
| `Papers.arxiv_2207_00381.IMPAndCompression` | §3.2, §3.3, App. C.1, App. C.2 | Piecewise-constant bucketization, CATCHUp lower-bound spec, AILR, IMP on $G^+$ and $G^*$, weight compression and resumable early-stopping squared-difference sums, evaluation-time tightening |
| `Papers.arxiv_2207_00381.Witnesses` | — | Joint non-degenerate 4-vertex road-network witness and strict $w^+_{\min} < b^+_{\min}$ gap witness |
| `Papers.arxiv_2207_00381` | All | Public umbrella module re-exporting all submodules |

## Key Formalized Results

| Paper claim (`main.tex`) | Lean 4 declaration (`Papers.arxiv_2207_00381.*`) |
| :--- | :--- |
| §2 FIFO & shortest paths (`main.tex:189-195`) | `travelTime_single_comp`, `exists_simple_prefixOptimal_walk`, `staticDist_eq_dijkstra_dist` |
| §2.1 & App. A Combined & blocked traffic (`main.tex:244-245, 859-861`) | `combinedTravelTime_coe_eq`, `pred_le_combinedWeight`, `isFIFO_combinedWeight`, `tdDist_pred_le_combined`, `blockedCombinedTravelTime_eq_wait_of_le`, `isFIFO_blockedCombinedTravelTime` |
| §2.2 CH/CCH & Algorithm 1 Lazy RPHAST (`main.tex:291-331`) | `exists_upDown_shortcutRefines`, `upDownDist_eq_staticDist`, `lazyRPHAST_eq_staticDist`, `lazyRPHASTMemo_correct`, `reverseLazyRPHAST_eq_upDownDist` |
| §3 & App. B Modified weights $\hat{w}'$ (`main.tex:890-946`) | `modifiedArrivalEdge_apply`, `modifiedArrivalWalk_eq`, `modifiedArrivalWalk_le_iff`, `modifiedArrivalEdge_ge_iff_isFeasibleAt`, `modifiedCycle_nonneg` |
| §3 & App. B Time-dependent A\* (`main.tex:335-355, 915-955`) | `astarStep_bisim_modifiedDijkstra`, `astar_target_exact_of_isLowerBoundFrom`, `astar_feasible_optimal_and_nodup`, `astar_feasible_pop_count_le_card`, `astar_interval_feasible_optimal_and_nodup`, `astar_terminates_finite` |
| §3.1 Multi-Metric Potentials (`main.tex:371-410`) | `tdArrival_le_mmpUpperBound`, `mmpPotential_strongFIFO`, `mmpPotential_feasibleOnInterval`, `mmpPotential_astar_exact_and_no_reopen`, `mmpPotential_combined_astar_exact`, `counterexample_mmp_out_of_window` |
| §3.2 Bucketization, AILR & IMP (`main.tex:430-471`) | `bucketMinWeight_isValidTDLowerCH`, `staticDistLower_min_le_iInf_tdDistLower`, `ailrInterval_mem_optimal`, `impPotential_strongFIFO`, `impPotential_lowerBound_along_walk`, `impPotential_astar_exact`, `counterexample_imp_not_feasible` |
| §3.3 Compression & early stopping (`main.tex:478-494`) | `upDownDist_merge_le_min`, `compressedMMP_astar_exact`, `compressedIMP_astar_exact`, `sqDiffPartialSum_early_stop_sound`, `sqDiffPartialSum_resume_eq` |
| App. C.1 Perfect customization (`main.tex:965-991`) | `td_perfect_customization_preserves_refinement`, `static_perfect_customization_exact`, `mmp_perfect_customization_exact`, `mmpReducedPotential_eq_mmpPotential`, `ailrReducedInterval_mem_optimal`, `impReducedPotential_astar_exact` |
| App. C.2 Metric switching & IMP tightening (`main.tex:995-1018`) | `idealMetricSwitchPotential_strongFIFO`, `idealMetricSwitchPotential_feasibleOnInterval`, `memoSwitchEval_le_upDownDist`, `counterexample_memoized_metricSwitch_not_feasible`, `impTightenedPotential_ge_standard`, `impTightenedPotential_strongFIFO`, `impTightenedPotential_astar_exact`, `impBucketMemo_reuse_sound` |

## Formalization Notes

Three minor formulation subtleties in `arXiv:2207.00381` required slight clarifications to obtain
sound statements in Lean 4; each is accompanied by a compiling counterexample to the literal
wording and a proof of the repaired theorem under standard Lean axioms:

1. **Arrival-time vs. travel-time threshold and weak inequality in localized feasibility/lower
   bounds (`main.tex:342, 345, 350, 953–955`, `arXiv:2207.00381`)**: Section 2 (`main.tex:191`)
   defines $\mathcal{D}_w(s, v, \tau^{\mathrm{dep}})$ as shortest *travel time*, while Section 2.2
   (`main.tex:268`) initializes $\mathtt{D}[s] \leftarrow \tau^{\mathrm{dep}}$ (*arrival time*).
   Lines 350 and 955 state the localized lower-bound requirement at $\tau = \mathcal{D}_w(s, v,
   \tau^{\mathrm{dep}})$, which is insufficient when $\tau^{\mathrm{dep}} > 0$ (witnessed by
   `Papers.arxiv_2207_00381.counterexample_travelTime_threshold_unsound`). Likewise, lines 342
   and 345 write strict inequality $\tau > \mathcal{D}_w(s, u, \tau^{\mathrm{dep}})$ rather than
   $\tau \ge \hat{\mathcal{D}}_w(s, u, \tau^{\mathrm{dep}})$ (as used in `main.tex:954`); strict
   inequality alone permits suboptimal target settlement (witnessed by
   `Papers.arxiv_2207_00381.counterexample_strict_gt_feasibility_unsound`). Using the optimal
   arrival time `tdArrival G w s v tdep` with weak inequality `≥` (`IsLowerBoundFrom`,
   `IsFeasibleFrom`) yields the full correctness and $\le |V|$ no-reopening theorems
   (`astar_target_exact_of_isLowerBoundFrom`, `astar_feasible_optimal_and_nodup`).

2. **Nested interval assumption in MMP metric switching (`main.tex:996, 1005–1006`,
   `arXiv:2207.00381`)**: Line 996 allows selecting arbitrary sub-intervals
   $[\tau_j', \tau_j''] \subset [\tau_i', \tau_i'']$ with $\tau_j'' \ge \tau^{\max}$ and
   evaluating the shortest interval containing $\tau$. If two selected sub-intervals are not
   nested (e.g., $[0, 10]$ and $[3, 12]$ inside $[0, 14]$ with $\tau^{\max} = 10$), switching to a
   shorter interval with a larger right endpoint can cause a downward jump in $\pi_t(v, \tau)$,
   violating both Strong FIFO and the monotonicity claim at `main.tex:1005–1006` (witnessed by
   `Papers.arxiv_2207_00381.counterexample_nonNested_metricSwitch_not_FIFO`). Restricting to a
   nested chain (`NestedIntervalChain`) restores Strong FIFO
   (`idealMetricSwitchPotential_strongFIFO`), unmemoized interval feasibility
   (`idealMetricSwitchPotential_feasibleOnInterval`), and memoized lower-bound soundness
   (`memoSwitchEval_le_upDownDist`), while confirming that memoized reuse breaks feasibility
   (`counterexample_memoized_metricSwitch_not_feasible`, matching `main.tex:1007`).

3. **Bucket-reuse inequality direction in IMP evaluation-time tightening (`main.tex:1015–1017`,
   `arXiv:2207.00381`)**: Line 1016 describes checking whether the bucket of $\tau$ is smaller
   than $\mathtt{B}[v]$ to decide if the memoized distance can be reused, whereas the following
   sentence (`main.tex:1017`) notes that reevaluation is needed when additional earlier buckets
   must be included. Reusing a cached value from a strictly later bucket
   `bucketIndex β τNew < bucketIndex β τOld` can overestimate the true travel time (witnessed by
   `Papers.arxiv_2207_00381.counterexample_impBucketMemo_smaller_bucket_unsound`). The sound
   reuse condition `bucketIndex β τOld ≤ bucketIndex β τNew` (reevaluating precisely when the new
   bucket is strictly smaller than $\mathtt{B}[v]$) is proved in `impBucketMemo_reuse_sound`.
