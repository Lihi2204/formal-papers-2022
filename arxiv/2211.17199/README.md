# Resource Sharing Through Multi-Round Matchings (`arXiv:2211.17199v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of all mathematical results in Yohai Trabelsi, Abhijin Adiga, Sarit Kraus, S. S. Ravi, and Daniel J. Rosenkrantz, *"Resource Sharing Through Multi-Round Matchings"* (`arXiv:2211.17199v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2211_17199`.

## Source & Attribution

- **Title**: *Resource Sharing Through Multi-Round Matchings*
- **Author(s)**: Yohai Trabelsi, Abhijin Adiga, Sarit Kraus, S. S. Ravi, Daniel J. Rosenkrantz
- **Copyright**: Copyright © 2022 Yohai Trabelsi, Abhijin Adiga, Sarit Kraus, S. S. Ravi, Daniel J. Rosenkrantz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.17199v1 (`arXiv:2211.17199v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Upstream Reuse

All declarations live in `namespace Papers.arxiv_2211_17199` under [`Papers/arxiv_2211_17199/`](Papers/arxiv_2211_17199/). The formalization builds directly on Mathlib and Cslib / CslibFrontier:

- **Weighted bipartite matching & Word-RAM Hungarian algorithm**: `Cslib.Algorithms.Lean.MaxFlow.WeightedMatching`, `Cslib.Algorithms.WordRAM.Hungarian.assignmentProgram`, and `Cslib.WordRAM.Program.ComputesListInTime.turingComputableInPolyTime_of_width` (for `MaxTotalBenefit`, `HungarianBridge`, and `RawlsianPolyTime`).
- **Multi-tape Turing-machine complexity (`P`, `NP`, `NPComplete`, `PolyTimeReducible`)**: `Cslib.Complexity.P`, `Cslib.Complexity.NP`, `Cslib.Complexity.NPHard`, `Cslib.Complexity.NPComplete`, `Cslib.Complexity.PolyTimeReducible`, `Cslib.Complexity.BipartitePerfectMatching.mem_P`, `Cslib.Complexity.VertexCover_npComplete`, `Cslib.Complexity.SetCover`, `Cslib.Complexity.SetCover_mem_NP`, and `Turing.MultiTapeTM.ComputableInPolyTime` (for `MRMPolyTime`, `RawlsianPolyTime`, `CubicVertexCover`, `MaxSAMRMNP`, `MaxSAHardness`, `AdviceNP`, `SetCoverNP`, and `AdviceHardness`).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | Core structures `MRMInstance`, `KRoundMatching`, `BenefitFamily`, `IsValidBenefit` (`P1`–`P4`), `IsOptimalMaxTB`, `AGInstance`, `IsValidAdvice`, `inducedMRM`, `IsAGMRMSolvable`, `HasAGMaxSASolution`. |
| `MaxTotalBenefit.lean` | Auxiliary bipartite graph `G'` (Figure 2), Lemmas 4.3–4.6, Theorem 4.1 (`algMaxTBMRM_correct`), Section 4.2 utilitarian welfare, and `literal_lambda_counterexample`. |
| `AuxGraphBounds.lean` | Exact vertex and edge counts of `G'`, sharp bound `\|E'\| ≤ k\|E\| + k²n`, and `literal_edge_bound_counterexample` / `literal_runtime_bound_counterexample`. |
| `GeneralUtilitarian.lean` | Appendix D `ModifySol` transformation, termination/monotone-assignment/strict-benefit lemmas, and Theorem `thm:total`. |
| `Rawlsian.lean` | Farey set `fareySet`, descending rank `descRank`, Rawlsian benefit functions, `literal_lem_cost_counterexample`, repaired Lemma `lem:cost`, and Theorem `thm:rawlsian` (optimality). |
| `MRMPolyTime.lean` | Multi-tape TM encoding `RawMRMInstance`, `MRMLang`, reduction `mrmToBPM`, and Proposition 4.8 (`MRMLang_mem_P`). |
| `HungarianBridge.lean` | Balanced `N × N` (`N = (n + m)k`) Hungarian encoding and repaired Proposition 4.7 (`algMaxTBMRM_wordRAM_time`, `O(k³(n + m)³)` Word-RAM instructions). |
| `RawlsianPolyTime.lean` | Executable Farey enumeration, polynomial word-width bound, and multi-tape TM polynomial-time computability of Rawlsian optimal matchings (Theorem `thm:rawlsian`, complexity part). |
| `CubicVertexCoverGraph.lean` | Cubic graphs (`IsCubicGraph`), `MVCCubic`, `NP` membership, and the degree-reducing `P_{2n-1}` + `J₅` gadget graph `toCubicGraph`. |
| `CubicVertexCover.lean` | Unconditional polynomial-time reduction `VertexCover ≤_p MVCCubic` (`MVCCubic_npHard`, `MVCCubic_npComplete`). |
| `MaxSAMRMNP.lean` | Step benefit function (`stepBenefit`, `stepBenefit_not_valid`), `MaxSAMRMLang`, `MaxSAMRM3Lang`, and `NP` membership. |
| `MaxSAHardness.lean` | Claim 1 (`claim1_modify_all_simple_satisfied`) and Theorem `thm:max_sat_agents_npc` (`MVCCubic ≤_p MaxSAMRM3Lang`, `MaxSAMRM3Lang_npComplete`, `MaxSAMRMLang_npComplete`). |
| `ILP.lean` | Exact feasibility and objective equivalence of Appendix B.2 `ILP-AG-MaxSA-MRM` (`ilp_agMaxSAMRM_iff`, `ilp_agMRM_iff`). |
| `AdviceNP.lean` | Encodable `RawAGInstance`, `AGMRMLang`, `AGMRMOneGtOneLang`, `AGMaxSAMRMLang`, `NP` membership, and `polyTimeReducible_AGMRM_AGMaxSAMRM`. |
| `SetCoverNP.lean` | Unconditional polynomial-time reduction `VertexCover ≤_p SetCover` (`vcToSetCover`, `SetCover_npHard`, `SetCover_npComplete`). |
| `AdviceHardness.lean` | Theorem `thm:hardness` (`SetCover ≤_p AGMRMOneGtOneLang`, `AGMRMOneGtOneLang_npComplete`, `AGMRMLang_npComplete`), and Corollary `cor:agmaxsa-mrm-hard` (`AGMaxSAMRMLang_npComplete`). |
| `Witnesses.lean` | Concrete non-degenerate (`n ≥ 2`, `m ≥ 2`, `k ≥ 2`, `K₄`) joint-hypothesis witnesses for all main structures and decision languages. |

## Formalized Results (1:1 Source Mapping)

All line references are to `main.tex` (`arXiv:2211.17199v1`).

| Source Claim (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2211_17199.*`) |
| :--- | :--- |
| Section 3 definitions (`main.tex:716-909`) | `MRMInstance`, `KRoundMatching`, `BenefitFamily`, `IsValidBenefit`, `IsOptimalMaxTB`, `AGInstance`, `IsValidAdvice`, `AGInstance.inducedMRM`, `AGInstance.IsAGMRMSolvable`, `AGInstance.HasAGMaxSASolution` (`Defs.lean`) |
| Figure 2 & saturated matching definition (`main.tex:969-1029`) | `AuxLeft`, `AuxRight`, `auxEdge`, `auxWeight`, `IsSaturated`, `lambdaOffset`, `extractMatching` (`MaxTotalBenefit.lean`) |
| Lemma 4.3 (`lem:saturated_matching`, `main.tex:1031-1035, 1959-2025`) | `exists_saturated_of_isMaxWeightMatching` (`MaxTotalBenefit.lean`) |
| Lemma 4.4 (`lem:matching-to-benefit`, `main.tex:1066-1118`) | `saturated_maxWeight_benefit_eq` (`MaxTotalBenefit.lean`) |
| Lemma 4.5 (`lem:benefit-to-matching`, `main.tex:1121-1124, 2030-2080`) | `exists_saturated_matching_of_solution` (`MaxTotalBenefit.lean`) |
| Lemma 4.6 (`lem:opt-benefit-matching`, `main.tex:1137-1141, 2087-2109`) | `optimal_benefit_iff_maxWeight_saturated` (`MaxTotalBenefit.lean`) |
| Theorem 4.1 (`thm:alg-correctness`, `main.tex:1015-1019`) | `algMaxTBMRM_correct` (`MaxTotalBenefit.lean`) |
| Proposition 4.7 (`pro:time-algmaxtbmrm`, `main.tex:1164-1170, 2116-2154`) | Repaired bounds `card_auxVertices_le`, `auxEdgeCount_eq`, `auxEdgeCount_le` (`AuxGraphBounds.lean`) and `algMaxTBMRM_wordRAM_time` (`HungarianBridge.lean`); see Formalization Note 2 (`literal_edge_bound_counterexample`, `literal_runtime_bound_counterexample`) |
| Section 4.2 Utilitarian Welfare & Proposition 4.8 (`pro:mrm_solution`, `main.tex:1178-1236`) | `utilitarianBenefit`, `utilitarian_opt_eq_sum_req_iff_mrm_solvable` (`MaxTotalBenefit.lean`), `polyTimeReducible_MRM_BPM`, `MRMLang_mem_P` (`MRMPolyTime.lean`) |
| Lemma 4.10 / A.1 on monotonicity of Rawlsian `δ_i` (`main.tex:1294-1304, 2205-2215`) | `rawlsianDelta_antitone`, `isValidBenefit_rawlsian`, `isStrictlyIncreasingBenefit_rawlsian` (`Rawlsian.lean`) |
| Lemma A.2 (`lem:cost`, `main.tex:2233-2251`) | Repaired `rawlsian_incremental_dominance` (`Rawlsian.lean`); see Formalization Note 3 (`literal_lem_cost_counterexample`) |
| Theorem 4.9 (`thm:rawlsian`, `main.tex:1260-1269, 2159-2336`) | `rawlsian_opt_maximizes_minSatRatio` (`Rawlsian.lean`), `rawlsianOptimalAssignment_correct`, `computableInPolyTime_rawlsianOptimalAssignment` (`RawlsianPolyTime.lean`) |
| Section 4.4 step benefit (`main.tex:1324-1331`) | `stepBenefit`, `stepBenefit_totalBenefit_eq_satCount`, `stepBenefit_not_valid` (`MaxSAMRMNP.lean`) |
| Claim 1 (`main.tex:2447-2494`) | `claim1_modify_all_simple_satisfied` (`MaxSAHardness.lean`) |
| Theorem 4.11 (`thm:max_sat_agents_npc`, `main.tex:1335-1337, 2341-2495`) | `MVCCubic_npComplete` (`CubicVertexCover.lean`), `MaxSAMRM3Lang_mem_NP` (`MaxSAMRMNP.lean`), `polyTimeReducible_MVCCubic_MaxSAMRM3`, `MaxSAMRM3Lang_npHard`, `MaxSAMRM3Lang_npComplete`, `MaxSAMRMLang_npHard`, `MaxSAMRMLang_npComplete` (`MaxSAHardness.lean`) |
| Theorem 5.1 (`thm:hardness`, `main.tex:1373-1382, 2506-2582`) | `SetCover_npComplete` (`SetCoverNP.lean`), `polyTimeReducible_SetCover_AGMRMOne`, `AGMRMOneGtOneLang_npHard`, `AGMRMOneGtOneLang_npComplete`, `AGMRMLang_npHard`, `AGMRMLang_npComplete` (`AdviceHardness.lean`) |
| Corollary 5.2 (`cor:agmaxsa-mrm-hard`, `main.tex:1401-1403`) | `polyTimeReducible_AGMRM_AGMaxSAMRM` (`AdviceNP.lean`), `AGMaxSAMRMLang_npHard`, `AGMaxSAMRMLang_npComplete` (`AdviceHardness.lean`) |
| Appendix B.2 `ILP-AG-MaxSA-MRM` & Eq. (1) (`main.tex:2587-2796`) | `ILPAssignment`, `ILPFeasible`, `ilp_sat_constraint_iff`, `ilp_agMaxSAMRM_iff`, `ilp_agMRM_iff` (`ILP.lean`) |
| Appendix D `ModifySol` Lemmas D.2–D.4 & Theorem D.1 (`thm:total`, `main.tex:2975-3060`) | `modifyStep_exists`, `modifySol_terminates`, `modifySol_benefit_gt`, `strictlyIncreasing_opt_maximizes_utilitarian` (`GeneralUtilitarian.lean`) |

## Formalization Notes

During formalization of `arXiv:2211.17199v1`, three localized discrepancies in the compiled LaTeX source were identified, witnessed by compiling counterexamples under standard Lean axioms, and repaired so that every main theorem in the paper holds unconditionally:

1. **Weight offset `λ` (`main.tex:1056` vs. Figure 2, `main.tex:996`)**: In Figure 2 (`main.tex:996`), type-3 edges between agent-round copies and dummy nodes `d^r_{i,j}` are assigned weight `k + 1`. The subsequent definition of the weight offset `λ` (`main.tex:1056`) writes coefficient `k` instead of `k + 1` in the first sum `∑_i k (|K_i| - ρ_i)`. On an instance with `|K_i| > ρ_i`, the literal `k` coefficient shifts the extracted benefit away from `W - λ`, as witnessed by `Papers.arxiv_2211_17199.literal_lambda_counterexample` (`MaxTotalBenefit.lean`). Using the matching coefficient `k + 1` in `Papers.arxiv_2211_17199.lambdaOffset` restores Lemmas 4.4–4.6 and Theorem 4.1 (`algMaxTBMRM_correct`).

2. **Auxiliary edge count and runtime bound in Proposition 4.7 (`pro:time-algmaxtbmrm`, `main.tex:1164-1170, 2116-2154`)**: The proof of Proposition 4.7 bounds the auxiliary edge set by `|E'| ≤ k|E| + 2kn` (`main.tex:2145`) and cites an unweighted `O(q √p)` bipartite matching bound (`main.tex:2149`) to conclude `O(k^{3/2}(n + |E|) √(n + m))` (`main.tex:1166`). Because each agent `x_i` has `|K_i|` copies in `X'` connected by a complete bipartite graph to its `|K_i|` dummy nodes in `Y'`, the exact edge count is `|E'| = ∑_i (|K_i|^2 + |K_i| deg_G(x_i)) ≤ k|E| + k^2 n` (`Papers.arxiv_2211_17199.auxEdgeCount_eq`, `auxEdgeCount_le`). Both the literal `k|E| + 2kn` edge bound and the asymptotic `O(k^{3/2}(n + |E|) √(n + m))` time bound fail when `E = ∅` and `k` grows, as proved in `Papers.arxiv_2211_17199.literal_edge_bound_counterexample` and `Papers.arxiv_2211_17199.literal_runtime_bound_counterexample` (`AuxGraphBounds.lean`). We prove the sharp edge bound `|E'| ≤ k|E| + k^2 n` together with a verified `O(k^3(n + m)^3)` Word-RAM Hungarian bound in `Papers.arxiv_2211_17199.algMaxTBMRM_wordRAM_time` (`HungarianBridge.lean`).

3. **Index and shift in Lemma `lem:cost` (`main.tex:2233-2237`)**: The statement of Lemma `lem:cost` compares `δ_i(ℓ) = ξ((ℓ - 1) / ρ_i)` against the sum of `δ_{i'}(ℓ') = ξ((ℓ' - 1) / ρ_{i'})` over `i' = i` (a typo for `i' ≠ i`) and over `F^>_{i'}(ℓ / ρ_i)` (`ℓ' / ρ_{i'} > ℓ / ρ_i`). Because `δ_i(ℓ)` evaluates `ξ` at `(ℓ - 1) / ρ_i`, an index `ℓ'` can satisfy `ℓ' / ρ_{i'} > ℓ / ρ_i` while `(ℓ' - 1) / ρ_{i'} = (ℓ - 1) / ρ_i` (for instance `ρ_1 = 2, ρ_2 = 1, ℓ = 1, ℓ' = 1`), making `δ_2(1) = δ_1(1)` and refuting the literal strict inequality (`Papers.arxiv_2211_17199.literal_lem_cost_counterexample` in `Rawlsian.lean`). Replacing the threshold with the shifted condition `(ℓ' - 1) / ρ_{i'} > (ℓ - 1) / ρ_i` (`shiftedFg`) yields the repaired dominance lemma `Papers.arxiv_2211_17199.rawlsian_incremental_dominance` and completes the proof of Theorem `thm:rawlsian` (`rawlsian_opt_maximizes_minSatRatio`) without modification to the theorem statement.

4. **Implicit domain & discrete encoding conventions**: In `Defs.lean` and `ILP.lean`, `AGInstance` and `ILP-AG-MaxSA-MRM` allow arbitrary positive real label removal costs `ψ_i^t > 0` and real budgets `β_i`, while `RawAGInstance` (`AdviceNP.lean`) uses binary-encoded natural-number costs and budgets for Turing-machine `NP`-completeness. In `Rawlsian.lean` and `ILP.lean`, the implicit non-degeneracy assumptions `1 ≤ n`, `1 ≤ k`, and `∀ i, 1 ≤ ρ_i` are stated explicitly so that satisfaction ratios `γ_i / ρ_i` and Equation (1) (`η_i - ρ_i + 1 ≤ k s_i ≤ η_i - ρ_i + k`) are well-defined and exact. Likewise, `algMaxTBMRM_correct` holds for arbitrary real valid benefit functions, while the Word-RAM Hungarian runtime theorem `algMaxTBMRM_wordRAM_time` (`HungarianBridge.lean`) assumes an integer-scaled rational representation (`IsIntegerScaled`).
