# Optimal General Factor Problem and Jump System Intersection

Lean 4 formalization of Yusuke Kobayashi, *Optimal General Factor Problem and Jump System Intersection* (`arXiv:2209.00779`), proving every compiled definition, example, lemma, claim, observation, remark, corollary, and theorem of the paper under standard Lean axioms.

## Source & Attribution

- **Title**: *Optimal General Factor Problem and Jump System Intersection*
- **Author(s)**: Yusuke Kobayashi
- **Copyright**: Copyright © 2022 Yusuke Kobayashi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.00779 (`arXiv:2209.00779`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Layout

All formalization declarations live in `namespace Papers.arxiv_2209_00779` and are exported through the umbrella module `Papers/arxiv_2209_00779.lean`:

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2209_00779/Defs.lean` | Characteristic vectors `charVec`, `ℓ₁`-norm `l1Norm`, inner product `dotInt`, `(x, y)`-steps `IsStep`, jump systems `IsJumpSystem`, constant parity `IsConstantParity`, gap characterizations (`HasGapOfLength`, `NoGapGtOne`), `2`-step decompositions `IsTwoStepDecomp`, `(SBO-JUMP)` (`IsSBOJumpSystem`), `(SBO-M-JUMP)` (`IsSBOMJump`), and `(M-JUMP)` (`IsMJump`, Remark 5.4). |
| `Papers/arxiv_2209_00779/Boxes.lean` | Parity intervals `ParityInterval`, finite no-gap-`> 1` boxes `JumpBox`, maximal parity interval partitions (`existsUnique_isMaximalParityInterval`), coordinate and box distances (`distCoord`, `JumpBox.dist`), defect counts, sign flips, and Lemma 2.1 (`JumpBox.parity_lemma`). |
| `Papers/arxiv_2209_00779/PhiReachable.lean` | Local-improvement solution predicate `IsLocalImproveSol`, Remark 3.2 (`localImproveSol_compl`), sign-flip invariance, potential-pair transitions, and Claim 4.5 (`claim_reachable_from_good`). |
| `Papers/arxiv_2209_00779/MinimalCounterexample.lean` | `MinimalCounterexample` structure for Section 4.1 together with Claims 4.1–4.3 (`claim_support_subset_U`, `claim_no_double_on_dist_one`, `claim_eq_weight_of_eq_vec`) and Observation 4.4 (`obs_pos_ne_nonpos`). |
| `Papers/arxiv_2209_00779/LocalImprove.lean` | Full case analysis for Sections 4.2 (`|U| = 4`), 4.3 (`|U| = 3`), and 4.4 (`|U| ≤ 2`), proving `MinimalCounterexample.contradiction` and Lemma 3.1 (`local_improve`). |
| `Papers/arxiv_2209_00779/ReachableAndRatio.lean` | Lemma 3.3 (`exists_reachable_chain`), Lemma 5.2 (`update_ratio_valuated`), Lemma 3.4 (`update_ratio_linear`), Corollary 5.3 (`optimal_iff_local_optimal_valuated`), and Corollary 3.5 (`optimal_iff_local_optimal_linear`). |
| `Papers/arxiv_2209_00779/Algorithms.lean` | Computable local-search oracle programs (`alg1Query`, `alg2Query` in `Cslib.FreeM`) and cost-instrumented runners (`alg1Time`, `alg2Time` in `Cslib.Algorithms.Lean.TimeM`) proving Theorem 5.1 (`theorem_valuated_jump_system_intersection`) and Theorem 1.4 (`theorem_jump_system_intersection`). |
| `Papers/arxiv_2209_00779/MatroidExamples.lean` | Example 1.1 (`isSBOJumpSystem_baseIndicatorSet_iff` on Mathlib `Matroid`), strict separation witness `M(K₄)` (`exists_constantParity_jumpSystem_not_isSBOJumpSystem`), and Example 1.2 (`isSBOJumpSystem_partitionBaseSet`). |
| `Papers/arxiv_2209_00779/GraphExamples.lean` | Alternating path/cycle decomposition (`exists_alternating_path_cycle_decomp`) and Example 1.3 (`isSBOJumpSystem_degreeSeqSet`, `isSBOJumpSystem_simpleGraph_degreeSeqSet`). |
| `Papers/arxiv_2209_00779/WeightedGeneralFactor.lean` | Self-loop parity reduction (`mem_parityProdSet_iff_exists_bFactor`), `(SBO-M-JUMP)` for maximum degree-sequence weights (`isSBOMJump_maxDegreeWeight`), Theorem 6.1 (`theorem_weighted_general_factor`), unweighted optimal general factor specialization (`theorem_optimal_general_factor`), and unconditional non-vacuity witnesses (`exhaustiveGFOracle`, `nonvacuity_witness_diamond`, `nonvacuity_witness_linear_diamond`, `nonvacuity_witness_unif24`). |

### Upstream Declarations Reused

- **Mathlib**: `Matroid` and `Matroid.IsBase` (`Mathlib.Combinatorics.Matroid.Basic`); `SimpleGraph` (`Mathlib.Combinatorics.SimpleGraph.Basic`).
- **PaperLib**: `PaperLib.Combinatorics.Multigraph`, `edgeIncidenceCount`, and `ofSimpleGraph` (`PaperLib.Combinatorics.SimpleGraph.Multigraph.Basic`).
- **Cslib**: `Cslib.FreeM` (`eval`, `countQueries`, `cost`, `liftM` in `Cslib.Algorithms.Lean.Query.FreeM`) and `Cslib.Algorithms.Lean.TimeM` (`Cslib.Algorithms.Lean.TimeM`).

## Source-to-Lean Correspondence

Every compiled item in `main.tex` (`arXiv:2209.00779`) maps 1-to-1 to declarations in `namespace Papers.arxiv_2209_00779`:

| Source Item (`main.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Self-loop parity reduction (`main.tex:113`) | `ParityLoopEdge`, `addParitySelfLoops`, `extendWeightZero`, `mem_parityProdSet_iff_exists_bFactor` | `WeightedGeneralFactor.lean` |
| 1D jump systems & direct products (`main.tex:160-162`) | `isJumpSystem_oneDim_iff_noGapGtOne`, `isJumpSystem_pi` | `Defs.lean` |
| Problem 1: Jump System Intersection (`main.tex:167-171`) | `IsJumpSystem`, `JumpBox`, `dotInt`, `theorem_jump_system_intersection` | `Defs.lean`, `Boxes.lean`, `Algorithms.lean` |
| `(SBO-JUMP)` implies `(JUMP)` and constant parity (`main.tex:191-206`) | `IsSBOJumpSystem`, `IsSBOJumpSystem.isJumpSystem`, `IsSBOJumpSystem.isConstantParity` | `Defs.lean` |
| Example 1.1 (`ex:01`, `main.tex:211-220`) | `IsStronglyBaseOrderable`, `baseIndicatorSet`, `isConstantParity_baseIndicatorSet`, `isJumpSystem_baseIndicatorSet`, `isSBOJumpSystem_baseIndicatorSet_iff`, `matroidK4`, `not_isStronglyBaseOrderable_matroidK4`, `exists_constantParity_jumpSystem_not_isSBOJumpSystem` | `MatroidExamples.lean` |
| Example 1.2 (`ex:01'`, `main.tex:225-231`) | `partitionBaseSet`, `isSBOJumpSystem_partitionBaseSet` | `MatroidExamples.lean` |
| Example 1.3 (`ex:02`, `main.tex:235-245`) | `degreeVec`, `degreeSeqSet`, `exists_alternating_path_cycle_decomp`, `isSBOJumpSystem_degreeSeqSet`, `isSBOJumpSystem_simpleGraph_degreeSeqSet` | `GraphExamples.lean` |
| Theorem 1.4 (`thm:main`, `main.tex:256-270`) & Algorithm 1 (`alg:01`, `main.tex:383-393`) | `LinearBoxQuery`, `IsLinearBoxOracle`, `alg1Query`, `alg1Time`, `linearBitSize`, `theorem_jump_system_intersection` | `Algorithms.lean` |
| Maximal parity interval partition (`main.tex:324-325`) | `ParityInterval`, `IsMaximalParityInterval`, `parityIntervalAt`, `existsUnique_isMaximalParityInterval` | `Boxes.lean` |
| Lemma 2.1 (`lem:parity`, `main.tex:350-352`) | `JumpBox.parity_lemma` | `Boxes.lean` |
| Lemma 3.1 (`prop:localimprove`, `main.tex:399-407`) | `IsLocalImproveSol`, `local_improve` | `PhiReachable.lean`, `LocalImprove.lean` |
| Remark 3.2 (`rem:symmetry`, `main.tex:413-426`) | `localImproveSol_compl`, `localImproveSol_flip` | `PhiReachable.lean` |
| Lemma 3.3 (`lem:reachable`, `main.tex:433-439`) | `exists_reachable_chain` | `ReachableAndRatio.lean` |
| Lemma 3.4 (`lem:updateratio`, `main.tex:489-496`) | `update_ratio_linear` | `ReachableAndRatio.lean` |
| Corollary 3.5 (`cor:optimality`, `main.tex:554-559`) | `optimal_iff_local_optimal_linear` | `ReachableAndRatio.lean` |
| `ℓ₁`-diameter bound (`main.tex:584`) | `JumpBox.l1Norm_le_two_mul_size` | `Boxes.lean` |
| Claim 4.1 (`clm:03`, `main.tex:619-622`) | `MinimalCounterexample.claim_support_subset_U` | `MinimalCounterexample.lean` |
| Claim 4.2 (`clm:04`, `main.tex:654-656`) | `MinimalCounterexample.claim_no_double_on_dist_one` | `MinimalCounterexample.lean` |
| Claim 4.3 (`clm:01`, `main.tex:708-710`) | `MinimalCounterexample.claim_eq_weight_of_eq_vec` | `MinimalCounterexample.lean` |
| Observation 4.4 (`obs:01`, `main.tex:731-735`) | `MinimalCounterexample.obs_pos_ne_nonpos` | `MinimalCounterexample.lean` |
| Claim 4.5 (`clm:02`, `main.tex:755-761`) | `IsGoodPhi`, `claim_reachable_from_good` | `PhiReachable.lean` |
| Section 4.2–4.4 case analysis (`main.tex:765-1025`) | `MinimalCounterexample.contradiction` | `LocalImprove.lean` |
| Problem 2: Valuated Jump System Intersection (`main.tex:1033-1037`) & `(SBO-M-JUMP)` (`main.tex:1045-1057`) | `IsSBOMJump`, `IsSBOMJump.isSBOJumpSystem`, `IsSBOJumpSystem.isSBOMJump_dotInt` | `Defs.lean` |
| Theorem 5.1 (`thm:mainweighted`, `main.tex:1061-1075`) & Algorithm 2 (`alg:02`, `main.tex:1083-1093`) | `ValuatedBoxQuery`, `IsValuatedBoxOracle`, `alg2Query`, `alg2Time`, `valuatedBitSize`, `theorem_valuated_jump_system_intersection` | `Algorithms.lean` |
| Lemma 5.2 (`lem:updateratioweighted`, `main.tex:1096-1103`) | `update_ratio_valuated` | `ReachableAndRatio.lean` |
| Corollary 5.3 (`cor:weightlocalopt`, `main.tex:1119-1124`) | `optimal_iff_local_optimal_valuated` | `ReachableAndRatio.lean` |
| Remark 5.4 (`rem:mjump`, `main.tex:1137-1160`) | `IsMJump`, `IsSBOMJump.isMJump` | `Defs.lean` |
| Theorem 6.1 (Dudycz–Paluch reduction, `main.tex:1177-1209`) | `IsBFactor`, `edgeWeight`, `maxDegreeWeight`, `isSBOMJump_maxDegreeWeight`, `weightedGeneralFactor_optimal_iff_local`, `WeightedGFQuery`, `IsWeightedGFOracle`, `weightedGFQuery`, `weightedGFTime`, `theorem_weighted_general_factor`, `theorem_optimal_general_factor` | `WeightedGeneralFactor.lean` |

## Modeling Notes & Non-Vacuity Witnesses

- **Oracle complexity model**: Theorems 1.4, 5.1, and 6.1 are formalized as computable oracle programs (`alg1Query`, `alg2Query`, `weightedGFQuery`) in `Cslib.FreeM` paired with cost-instrumented computations (`alg1Time`, `alg2Time`, `weightedGFTime`) in `Cslib.Algorithms.Lean.TimeM`. Each theorem proves both global optimality of the returned solution and explicit polynomial upper bounds on the query count (`Cslib.FreeM.countQueries`) and instrumented work (`Cslib.Algorithms.Lean.TimeM.time`) in terms of the box size `B.size = ∑ v, |B(v)|` and bit-size bounds (`linearBitSize`, `valuatedBitSize`, `weightedGFBitSize`).
- **Condition `(C3')` / `(C3)` box queries**: The parity-interval subproblem in Algorithms 1 and 2 is modeled via `LinearBoxQuery` / `ValuatedBoxQuery` (and in Section 6 via `WeightedGFQuery` for weighted `(a, b)`-parity factors). In `WeightedGeneralFactor.lean`, `mem_parityProdSet_iff_exists_bFactor` proves the self-loop reduction (`main.tex:113`) reducing parity-interval constraints to ordinary `b`-factors on `addParitySelfLoops G B'`, and `theorem_weighted_general_factor` proves the polynomial-time oracle reduction from Section 6 (with unweighted specialization `theorem_optimal_general_factor`).
- **Unconditional non-vacuity witnesses**: `WeightedGeneralFactor.lean` proves concrete, non-degenerate joint-hypothesis satisfiability theorems on intended-domain objects:
  - `isWeightedGFOracle_exhaustive` constructs a concrete `IsWeightedGFOracle` on arbitrary finite multigraphs.
  - `nonvacuity_witness_diamond` and `nonvacuity_witness_linear_diamond` instantiate Theorems 6.1, 5.1, and 1.4 on the non-bipartite 4-vertex, 5-edge diamond graph (`K₄ - e`) with signed edge weights and a gap-1 constraint box `diamondBox`, verifying optimality and exact objective values.
  - `nonvacuity_witness_unif24` instantiates Examples 1.1 and 1.2 on the rank-2 uniform matroid `U_{2, 4}` (`unif24`).
  - `exists_constantParity_jumpSystem_not_isSBOJumpSystem` in `MatroidExamples.lean` certifies via the graphic matroid `M(K₄)` (`matroidK4`) that constant-parity jump systems strictly contain `(SBO-JUMP)` systems.
