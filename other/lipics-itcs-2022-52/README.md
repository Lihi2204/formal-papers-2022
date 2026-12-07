# Lower Bounds for Symmetric Circuits for the Determinant (`lipics-itcs-2022-52`)

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.ITCS.2022.52`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, unconditional Lean 4 (`v4.36.0`) formalization of *Lower Bounds for Symmetric Circuits for the Determinant* (LIPIcs ITCS 2022, article 52). All definitions, intermediate lemmas, structural theorems, and exponential lower bounds for both the determinant (Theorem 19) and the permanent (Theorem 29) are proved with zero `sorry`, zero custom axioms, and zero `native_decide`.

## Source & Attribution

- **Title**: *Lower Bounds for Symmetric Circuits for the Determinant*
- **Author(s)**: Anuj Dawar and Gregory Wilsenach
- **Copyright**: Copyright © Anuj Dawar and Gregory Wilsenach (retained under CC BY 4.0).
- **Source**: `lipics-itcs-2022-52`; DOI: https://doi.org/10.4230/LIPIcs.ITCS.2022.52; LIPIcs ITCS 2022
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture & Theorem Index

All declarations live in `namespace Papers.lipics_itcs_2022_52` and are re-exported by [`Papers/lipics_itcs_2022_52.lean`](Papers/lipics_itcs_2022_52/).

| Module | Paper Coverage | Headline Declarations |
| :--- | :--- | :--- |
| [`SymmetricCircuits.lean`](Papers/lipics_itcs_2022_52/SymmetricCircuits.lean) | Section 2: Definitions 1–5, Example 3, Proposition 6, rigidification | `IsSymmetricFun`, `detSubgroup`, `altProdSubgroup`, `det_isSymmetricFun_detSubgroup`, `perm_isSymmetricFun_matrix`, `Circuit`, `MultiCircuit`, `Circuit.IsSymmetric`, `Circuit.isSymmetricFun_eval`, `Circuit.exists_rigid_equiv` |
| [`PermutationSupport.lean`](Papers/lipics_itcs_2022_52/PermutationSupport.lean) | Section 3: Definition 11, Lemma 13, Bochert's Theorem, Theorem 15 (Dixon–Mortimer 5.2B) | `pointwiseStab`, `IsSubgroupSupport`, `isSymSupport_inter`, `unique_min_symSupport`, `bochert_index_ge`, `dixon_mortimer_5_2B` |
| [`CFIGadget.lean`](Papers/lipics_itcs_2022_52/CFIGadget.lean) | Section 4: 3-regular bipartite graphs, CFI gadget `Γ̂`, biadjacency matrix `M_Γ`, Lemma 20 | `CubicBipartiteGraph`, `CfiV`, `cfiAdj`, `cfiMatrixFin`, `det_cfiMatrixFin`, `det_cfiMatrix_eq_sum_uniform` |
| [`BijectionGames.lean`](Papers/lipics_itcs_2022_52/BijectionGames.lean) | Section 3: Definitions 7–12, Theorems 14, 16, 18, Corollary 17 | `IndexedSet`, `DuplicatorStrategy`, `canonicalWin`, `eval_eq_of_duplicatorWins`, `maxSupp_isLittleO_of_maxOrbit_alt`, `maxSupp_isLittleO_of_maxOrbit_altProd`, `no_subexp_altProd_circuits_of_bijectionGame` |
| [`CFIDeterminant.lean`](Papers/lipics_itcs_2022_52/CFIDeterminant.lean) | Section 4: Lemmas 21–23 | `uniMatchFiber_card_and_sign`, `sign_eq_of_same_twoFactor`, `det_cfiMatrix_eq_mul_sum_twoFactors`, `det_cfiMatrix_ne_zero` |
| [`ExpanderModel.lean`](Papers/lipics_itcs_2022_52/ExpanderModel.lean) | Section 5: `α`-expanders, balanced separators, disjoint 3-matching model, Lemma 26 | `IsAlphaExpander`, `IsBalancedSeparator`, `IsWellConnected`, `isWellConnected_of_isAlphaExpander`, `disjointTripleFinset`, `card_highRank_triples_ge_half`, `random_triple_rank_prob_ge_half` |
| [`RandomCubicBipartite.lean`](Papers/lipics_itcs_2022_52/RandomCubicBipartite.lean) | Section 5: Probabilistic expansion bound (Lemma 25) | `card_nonExpander_triples_le`, `card_expander_triples_gt_half`, `random_triple_expander_prob_tendsto` |
| [`RankSwitching.lean`](Papers/lipics_itcs_2022_52/RankSwitching.lean) | Section 5: `𝔽₂`-rank switching (Lemma 27) and Theorem 24 | `f2Rank_eq_full_iff_odd_perfectMatchings`, `isWellConnected_switch`, `exists_switch_rank_gt`, `exists_wellConnected_odd_matchings` |
| [`DeterminantLowerBound.lean`](Papers/lipics_itcs_2022_52/DeterminantLowerBound.lean) | Section 4: Cycle automorphisms, Lemma 28, Theorem 19 | `exists_simple_cycle_of_isWellConnected`, `exists_cycleAut`, `duplicatorStrategy_cfi_det`, `no_subexp_altProd_circuits_det`, `no_subexp_detSubgroup_circuits_det` |
| [`PermanentGadget.lean`](Papers/lipics_itcs_2022_52/PermanentGadget.lean) | Section 6: Permanent gadgets `X(Γ)` and `X̃(Γ)`, local Fourier decomposition, permanent difference | `PermL`, `PermR`, `permAdj`, `permAdjTwist`, `permMatrixFin`, `permMatrixTwistFin`, `perm_diff_eq_pow_two`, `perm_permMatrixFin_ne_permMatrixTwistFin`, `connected_of_isAlphaExpander` |
| [`PermanentPathShift.lean`](Papers/lipics_itcs_2022_52/PermanentPathShift.lean) | Section 6: Support lifting, giant 2-connected core `Core(Q)`, path-shift even isomorphisms | `mem_lift_alt_imp`, `inGiant`, `inCore`, `exists_left_two_core_nbrs`, `exists_pathShift` |
| [`PermanentLowerBound.lean`](Papers/lipics_itcs_2022_52/PermanentLowerBound.lean) | Section 6: Duplicator strategy and Theorem 29 | `duplicatorStrategy_perm`, `no_subexp_altProd_circuits_perm`, `no_subexp_symProd_circuits_perm`, `no_subexp_detSubgroup_circuits_perm` |

## Formalization Notes

1. **Partial-Isomorphism Condition in Definition 9 and Theorem 14 (`BijectionGames.lean`)**:
   In the printed wording of Definition 9, the partial-isomorphism condition (`InducesLiteralPartialIso`) only requires the existence of *some* bijection `f` between the restricted indexed sets mapping one input to the other, rather than requiring `f` to be induced by the group action of `G` via Duplicator's chosen permutation `γ`. Under this literal existential condition (`literalWin`), Theorem 14 can fail on directed graphs: even in a 4-pebble game where Duplicator plays the identity `γ = 1 ∈ Sym_3`, the transpose bijection `f(i, j) = (j, i)` (which is not induced by the action of `G = Sym_3`) satisfies `InducesLiteralPartialIso` between a directed graph and its converse, yet a `Sym_3`-symmetric circuit can distinguish them. This is witnessed directly by the compiling theorem `Papers.lipics_itcs_2022_52.counterexample_literal_def9_directed_graph` in [`BijectionGames.lean`](Papers/lipics_itcs_2022_52/BijectionGames.lean). Our formalization models the bijection game via `DuplicatorStrategy` using the intended action-induced winning condition `canonicalWin` (and proves `literalWin_of_canonicalWin` showing that `canonicalWin` is strictly stronger than `literalWin`), so that both Theorem 14 (`eval_eq_of_duplicatorWins`) and the lower-bound strategies (Lemma 28 and Theorem 29) compose seamlessly.

2. **Small-Graph Threshold in Theorem 24 (`RankSwitching.lean`)**:
   Theorem 24 establishes the existence of well-connected 3-regular bipartite graphs on `(n, n)` vertices having an odd number of perfect matchings for all sufficiently large `n` (in particular for `n ≥ 4`, as well as arbitrary well-connectedness parameter `k` for `n` large enough). Notice that for `n ≤ 3` no simple 3-regular bipartite graph on `(n, n)` vertices has an odd number of perfect matchings (`n = 1, 2` have no simple 3-regular bipartite graph at all, and for `n = 3` the unique simple 3-regular bipartite graph is `K_{3,3}`, which has `3! = 6` perfect matchings). This boundary observation is recorded as the compiling theorem `Papers.lipics_itcs_2022_52.no_cubicBipartite_odd_matchings_small` in [`RankSwitching.lean`](Papers/lipics_itcs_2022_52/RankSwitching.lean), while `exists_wellConnected_odd_matchings` provides the full asymptotic family for all `k` and sufficiently large `n`.

3. **Ring-Generality of Theorem 19 and Theorem 29**:
   - Theorem 19 (`no_subexp_altProd_circuits_det`, `no_subexp_detSubgroup_circuits_det`) holds over any commutative ring `K` of characteristic `0` (`[CommRing K] [CharZero K]`), using `det_cfiMatrix_ne_zero` (`det(M_Γ) = ±2^(3m) ≠ 0` when `Γ` has an odd number of perfect matchings).
   - Theorem 29 (`no_subexp_altProd_circuits_perm`, `no_subexp_symProd_circuits_perm`, `no_subexp_detSubgroup_circuits_perm`) holds over any commutative ring `K` with no zero divisors and `2 ≠ 0` (`[CommRing K] [NoZeroDivisors K] (h2 : (2 : K) ≠ 0)`), directly matching the characteristic `≠ 2` hypothesis of Section 6 via `perm_diff_eq_pow_two` (`perm(X(Γ)) - perm(X̃(Γ)) = (-1)^(3m) * 2^(3m + 1)`).
