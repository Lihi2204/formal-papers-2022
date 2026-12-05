# Subquadratic Weighted Matroid Intersection Under Rank Oracles

Lean 4 (`v4.36.0`) formalization of Ta-Wei Tu, *Subquadratic Weighted Matroid Intersection Under
Rank Oracles* (`arXiv:2212.00508`, ISAAC 2022). Every compiled definition, lemma, claim,
reduction, and theorem in `main.tex`—including the self-contained
`O(n √r log n)` rank-oracle unweighted matroid intersection subroutine used in the Section 2
padding reduction—is proved with zero `sorry`s under standard Lean axioms.

## Source & Attribution

- **Title**: *Subquadratic Weighted Matroid Intersection Under Rank Oracles*
- **Author(s)**: Ta-Wei Tu
- **Copyright**: Copyright © 2022 Ta-Wei Tu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.00508 (`arXiv:2212.00508`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Oracle Complexity Model

- **Matroids and intersection primitives**: Built directly on `Mathlib.Combinatorics.Matroid.*`
  and `CslibFrontier.Algorithms.Lean.Matroid.Intersection` (`IsCommonIndep`, `IsMaxCommonIndep`,
  unweighted exchange graphs `IsExchArc`/`IsExchWalk`/`IsExchAugWalk`/`IsShortestExchAugWalk`,
  and Edmonds's matroid intersection min-max theorem `exists_commonIndep_card_eq_eRk_add_eRk`).
- **Rank-oracle query complexity**: Algorithms are executable free-monad programs in `Cslib.FreeM`
  over `RankQuery` / `RankPairQuery`, evaluated with `FreeM.eval` and metered via
  `FreeM.countQueries` from `CslibFrontier.Algorithms.Lean.Time.Query`. Every query-complexity
  bound in the paper is proved with explicit universal constants on `FreeM.countQueries` (the
  formalization proves rank-oracle query complexity rather than RAM/balanced-BST wall-clock time).
- **Non-vacuity**: `weighted_matroid_intersection_nonvacuity` (`Algorithm.lean`) constructs two
  distinct rank-2 partition matroids `M₁ ≠ M₂` on `Fin 4` with weights `w = ![5, 3, 2, 7]` and
  verifies that `weightedMatroidIntersectionProg` returns the unique optimal common independent set
  `{0, 3}` of weight `12`.

## Module Overview

All public declarations live in `namespace Papers.arxiv_2212_00508` and are re-exported by
`Papers/arxiv-2212.00508.lean`.

| Module | Contents |
| --- | --- |
| `Defs.lean` | `RankQuery`, `RankPairQuery`, `IsMaxWeightBasis`, `IsEpsSplitting`, `IsEpsPartialSolution`, `IsEpsSolution`, exchange graph (`ExchEdge`, `IsExchEdge`), walks, shortest paths, distance potentials |
| `MatroidExchanges.lean` | Unweighted-to-weighted exchange path lifting (`lemma_has_path_unweighted`, `claim_still_edge`, `claim_extend`, `lemma_has_path`), chordless augmentation (`lemma_can_augment`), repaired `lemma_new_edges`, and counterexample |
| `WalkStructure.lean` | Walk indexing, cycle deletion, existence/simplicity of shortest walks, potential tightness along shortest paths, and Section 3.3 weight bounds |
| `Augmentation.lean` | `claim_intersection_increases`, `claim_keep_independence`, `claim_keep_maximum`, and `lemma_augment` |
| `RankOracles.lean` | Binary-search exchange oracles (`lemma_find_exchange_in`, `lemma_find_exchange_out`), greedy maximum-weight basis (`lemma_greedy`), and buffered relaxation (`lemma_relax₁`, `lemma_relax₂`) |
| `WeightAdjustment.lean` | Weight-adjustment procedure (`lemma_weight_adjustment`), sharp `3r` bound (`lemma_large_intersection`), and constructive disproof of the intermediate `2r` bound |
| `DijkstraRelax.lean` | Priority selection (`pickMinVertex`), batch and short-buffer relaxation phases (`dijkstraPhase₁`, `dijkstraPhase₂`), and parent-pointer path reconstruction (`reconstructPath`) |
| `Dijkstra.lean` | Two-buffer Dijkstra algorithm (`bufferedDijkstraProg`) and `lemma_dijkstra` (`≤ 8 n (√r + 1) (⌊log₂ n⌋ + 1)` queries) |
| `UnweightedBFS.lean` | Rank-oracle BFS (`unweightedBfsProg_spec`, `≤ 4 n (⌊log₂ n⌋ + 1)` queries) and Cunningham's gap bound (`cunningham_gap_bound`) |
| `UnweightedLayers.lean` | Layered distance potentials (`LayerPot`, `IsLayeredAugPath`) and preservation under shortest augmenting-path augmentation (`augment_preserves_layerPot`) |
| `UnweightedRankMI.lean` | Blocking-flow DFS (`blockingFlowProg_spec`) and `O(n √r log n)` rank-oracle unweighted matroid intersection (`unweighted_matroid_intersection_spec`) |
| `Algorithm.lean` | Scaling phase (`thm_main`, `thm_main_nat`), Section 2 padding reduction (`paddedMatroid`, `padQueryHandler`), exact weighted matroid intersection (`thm_weighted_matroid_intersection`, `thm_result`), and non-vacuity witness |

## Theorem Correspondence

| Paper Result (`main.tex`) | Lean Declaration (`Papers.arxiv_2212_00508`) | Module |
| --- | --- | --- |
| Theorem 1.1 (`thm:result`, L208) | `thm_result` | `Algorithm.lean` |
| Section 2 Padding Reduction (L288–309) | `paddedMatroid`, `paddedMatroid_isBase_iff`, `paddedMatroid_eRk_toNat`, `padQueryHandler`, `restrictQueryHandler` | `Algorithm.lean` |
| Section 2 Unweighted Rank-Oracle MI (L288–294) | `unweighted_matroid_intersection_spec`, `blockingFlowProg_spec`, `unweightedBfsProg_spec`, `cunningham_gap_bound` | `UnweightedRankMI.lean`, `UnweightedBFS.lean` |
| Section 2 Weight-Splitting & `ε`-Solutions (L311–329) | `IsMaxWeightBasis`, `IsEpsSplitting`, `IsEpsPartialSolution`, `IsEpsSolution`, `IsEpsSolution.isMaxWeightCommonBasis_of_mul_lt_one` | `Defs.lean` |
| Lemma 2.1 (`lemma:find_exchange`, L337–349) | `lemma_find_exchange_in`, `lemma_find_exchange_out` | `RankOracles.lean` |
| Lemma 2.2 (`lemma:greedy`, L362–367) | `lemma_greedy` | `RankOracles.lean` |
| Theorem 2.3 (`thm:main`, L373–378) | `thm_main`, `thm_main_nat` | `Algorithm.lean` |
| Theorem 2.4 (`thm:weighted_matroid_intersection`, L385–391) | `thm_weighted_matroid_intersection` | `Algorithm.lean` |
| Lemma 3.1 (`lemma:weight_adjustment`, L426–433) | `lemma_weight_adjustment` | `WeightAdjustment.lean` |
| Section 3.2 Exchange Graph (L488–505) | `ExchEdge`, `IsExchEdge`, `exchEdgeWeight`, `IsValidWalk`, `IsSTPath`, `IsShortestSTPath`, `IsValidDistPotential` | `Defs.lean` |
| Lemma 3.2 (`lemma:has_path`, L526–529) | `lemma_has_path` | `MatroidExchanges.lean` |
| Lemma 3.3 (`lemma:augment`, L536–549) | `lemma_augment` | `Augmentation.lean` |
| Lemma 3.4 (`lemma:dijkstra`, L558–563) | `lemma_dijkstra` | `Dijkstra.lean` |
| Lemma 3.5 (`lemma:relax`, L764–771) | `lemma_relax₁`, `lemma_relax₂` | `RankOracles.lean` |
| Section 3.3 Weight Growth Bounds (`eq:abs_bound_1`, `eq:abs_bound_2`, L816–832) | `augment_weight_bound_e1`, `augment_weight_bound_e2` | `WalkStructure.lean` |
| Lemma A.1 (`lemma:large_intersection`, L879–884) | `lemma_large_intersection` | `WeightAdjustment.lean` |
| Lemma A.2 (`lemma:has_path_unweighted`, L957–960) | `lemma_has_path_unweighted` | `MatroidExchanges.lean` |
| Claim A.3 (`claim:still_edge`, L967–974) | `claim_still_edge` | `MatroidExchanges.lean` |
| Claim A.4 (`claim:extend`, L985–993) | `claim_extend` | `MatroidExchanges.lean` |
| Lemma A.5 (`lemma:can_augment`, L1040–1055) | `lemma_can_augment` | `MatroidExchanges.lean` |
| Lemma A.6 (`lemma:new_edges`, L1057–1069) | `lemma_new_edges` | `MatroidExchanges.lean` |
| Claim A.7 (L1078–1080) | `claim_intersection_increases` | `Augmentation.lean` |
| Claim A.8 (`claim:keep_independence`, L1134–1137) | `claim_keep_independence` | `Augmentation.lean` |
| Claim A.9 (`claim:keep_maximum`, L1169–1172) | `claim_keep_maximum` | `Augmentation.lean` |

## Formalization Notes

During formalization of `arXiv:2212.00508`, two minor discrepancies in the compiled source text
were identified, verified via explicit Lean counterexamples under standard Lean axioms, and
repaired without affecting any headline theorem:

1. **Lemma A.6 (`lemma:new_edges`, `main.tex:1057–1069`,
   `arXiv:2212.00508`)**: The stated conclusion asks for `1 ≤ ℓ ≤ k ≤ p` with
   `(S \ {x}) ∪ {a_k} ∈ I` and either `b_ℓ = y` or `(S \ {b_ℓ}) ∪ {y} ∈ I`. When `x = a_k` lies
   among the newly inserted elements `{a₁, …, a_p}` (so `x ∉ S`), the set `(S \ {x}) ∪ {a_k}`
   equals `S ∪ {a_k}`, which need not be independent.
   - **Counterexample**: `Papers.arxiv_2212_00508.lemma_new_edges_literal_counterexample`
     (`MatroidExchanges.lean`) exhibits a rank-1 uniform matroid `U_{1,3}` on `Fin 3` with
     `S = {1}`, `p = 1`, `a 0 = 0`, `b 0 = 1`, `x = 0`, `y = 2`, satisfying all hypotheses of
     Lemma A.6 while `(S \ {x}) ∪ {a 0} = {1, 0} ∉ I`.
   - **Repair**: `Papers.arxiv_2212_00508.lemma_new_edges` (`MatroidExchanges.lean`) proves the
     sharp symmetric conclusion with `ℓ ≤ k`, `(a k = x ∨ (S \ {x}) ∪ {a k} ∈ I)`, and
     `(b ℓ = y ∨ (S \ {b ℓ}) ∪ {y} ∈ I)`. This directly supports Claim A.9
     (`claim_keep_maximum`) and Lemma 3.3 (`lemma_augment`), since in both branches
     `ŵ₁(x) ≥ ŵ₁(a_k)` holds immediately.

2. **Intermediate bound in the proof of Lemma A.1 (`lemma:large_intersection`,
   `main.tex:896, 920, 926`, `arXiv:2212.00508`)**: With the
   algorithm's initial splitting `w^ε_2(x) = w(x) - w^{2ε}_1(x) + ε` (`main.tex:444`), after `p(x)`
   adjustments to `w^ε_2(x)` one has `p(x) · ε = w^ε_2(x) - (w(x) - w^{2ε}_1(x) + ε)`, which
   differs by `ε` from the unshifted expression on `main.tex:896`. Summing over `S₂` contributes an
   additional `r · ε`, so the intermediate inequalities `p(S₁ \ S₂) ≤ 2r` and `|S₁ \ S₂| ≤ 2r / k`
   (`main.tex:920, 926`) do not hold universally.
   - **Counterexample**:
     `Papers.arxiv_2212_00508.lemma_large_intersection_two_r_counterexample`
     (`WeightAdjustment.lean`) constructs a rank-1 uniform matroid pair (`r = 1`, `k = 3`) and an
     explicit 11-step valid execution trace of the Section 3.1 weight-adjustment loop terminating
     with `p(S₁ \ S₂) = 3 > 2r`.
   - **Repair**: `Papers.arxiv_2212_00508.lemma_large_intersection` (`WeightAdjustment.lean`)
     proves the sharp bounds `p(S₁ \ S₂) ≤ 3r`, `|S₁ \ S₂| ≤ 3r / k`, and
     `|S₁ ∩ S₂| ≥ r - 3r / k`. Because Lemma A.1 and Lemma 3.1 only state
     `|S₁ ∩ S₂| ≥ (1 - O(1)/k) r`, the headline statements of Lemma A.1, Lemma 3.1, Theorem 2.3,
     Theorem 2.4, and Theorem 1.1 remain completely valid.
