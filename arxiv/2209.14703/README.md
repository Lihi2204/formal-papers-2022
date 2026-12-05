# Formalization of *Fully Lattice Linear Algorithms* (`arXiv:2209.14703`)

## Source & Attribution

- **Title**: *Fully Lattice Linear Algorithms*
- **Author(s)**: Arya Tanmay Gupta, Sandeep S Kulkarni
- **Copyright**: Copyright © 2022 Arya Tanmay Gupta, Sandeep S Kulkarni (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.14703v1 (`arXiv:2209.14703v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes Arya Tanmay Gupta and Sandeep S Kulkarni, *Fully Lattice Linear Algorithms* (`arXiv:2209.14703`), in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on `Mathlib`, `Cslib.LTS`, `Cslib.Distributed.SelfStabilization.SelfStabilizing`, `SimpleGraph.IsDominatingSet`, and `Cslib.Algorithms.Lean.StableMatching`.

- **Proved results**: Definitions 1–4 (`<`-lattices, forbidden nodes, lattice linear predicates, minimal dominating sets), Algorithm 1, Lemma 1 (`lemma:ds-no-step-back`, for both single-node and concurrent moves), the self-stabilization claim of Theorem 1 (`theorem:ds-ll`), Theorem 2 (`theorem:general-convergence-time`), Corollary 1 (`corollary:convergence-time-ll-multivariable`), Corollary 2 (`n`-move convergence of Algorithm 1), and Examples 1–4 (stable man-optimal marriage and the four-lattice partition on `G₄ = K₂ ⊔ K₂`).
- **Refuted claim**: The `(fully) lattice linear` conjunct of Theorem 1 (`theorem:ds-ll`, `main.tex:327-329`), together with the `State-Value-DS` and `Rank-DS` monotonicity claims in its proof (`main.tex:309-311, 333-336`), does not hold in general. Counterexamples are formally proved under standard Lean axioms on `P₄`, `C₆` (for every injective identifier assignment), and `P₉`.

## Refuted Key Results

- **Theorem 1 (`theorem:ds-ll`, `main.tex:327-329`, `arXiv:2209.14703`) — `(fully) lattice linear` conjunct** (and `State-Value-DS` / `Rank-DS` monotonicity at `main.tex:309-311, 333-336`): refuted by `Papers.arxiv_2209_14703.theorem_ds_ll_not_fully_lattice_linear_path4`, `Papers.arxiv_2209_14703.mdsLTS_path4_two_distinct_terminals`, `Papers.arxiv_2209_14703.theorem_ds_ll_forbiddenDS_not_garg_forbidden_path4`, `Papers.arxiv_2209_14703.theorem_ds_ll_stateValueDS_increases_path4`, `Papers.arxiv_2209_14703.theorem_ds_ll_not_fully_lattice_linear_cycle6`, and `Papers.arxiv_2209_14703.theorem_ds_ll_rankDS_strictly_increases_path9` (with standing-hypothesis non-vacuity witness `Papers.arxiv_2209_14703.path4_standing_hypotheses`). Downstream results not formalized (depend on refuted Theorem 1): None (the self-stabilization half of Theorem 1 is proved as `Papers.arxiv_2209_14703.theorem_ds_ll_selfStabilizing`, and Corollary 2 at `main.tex:418-420` holds unconditionally via Lemma 1 and the pigeonhole convergence argument, proved as `Papers.arxiv_2209_14703.corollary_ds_ll_converges_in_n_moves`).

## Modules & Statement Correspondence

| Source item (`main.tex`) | Lean 4 declaration(s) | Status |
| :--- | :--- | :--- |
| Definition 1 (`definition:<-lattice`, L86–95) | `IsLtLatticeWith`, `FormsLtLattice`, `IsFullyLatticeLinear` (`LatticeLinear.lean`) | Formalized |
| Definition 2 (`definition:forbidden-node`, L103–104) | `IsForbiddenNode`, `IsForbiddenNodeIn` (`LatticeLinear.lean`) | Formalized |
| Definition 3 (`definition:llp`, L108–110) | `IsLatticeLinearPred`, `IsLatticeLinearPredIn`, `isLatticeLinearPred_of_inf_closed` (`LatticeLinear.lean`) | Formalized |
| Examples 1–3 (`example:mom-definition`, L118–256) | `smpProposal`, `smpPred`, `smpForbidden`, `smpStablePred`, `smpStablePred_isLatticeLinear`, `smpExampleInstance`, `smpExample_optimal_state`, `smpExample_exhausted_312`, `smpExample_state_123_and_nonoptimal` (`ExamplesAndRefutation.lean`) | Formalized (see notes) |
| Definition 4 (`definition:mds`, L269–271) | `MDSState`, `domSetOfState`, `IsMinimalDominatingSet` (`MinimalDominatingSet.lean`) | Formalized |
| Algorithm 1 (`algorithm:ds-ll`, L275–291) | `twoHopNeighbors`, `removableDS`, `addableDS`, `unsatisfiedDS`, `forbiddenDS`, `mdsLTS`, `mdsConcurrentLTS`, `mdsStutteringLTS`, `stateValueDS`, `rankDS` (`MinimalDominatingSet.lean`) | Formalized |
| Lemma 1 (`lemma:ds-no-step-back`, L313–325) | `lemma_ds_no_step_back`, `mdsConcurrentLTS_no_revisit`, `mdsLTS_node_moves_at_most_once` (`MinimalDominatingSet.lean`) | Proved |
| Theorem 1 (`theorem:ds-ll`, L327–339) — self-stabilizing | `theorem_ds_ll_selfStabilizing` (`MinimalDominatingSet.lean`) | Proved |
| Theorem 1 (`theorem:ds-ll`, L327–339) — (fully) lattice linear | `theorem_ds_ll_not_fully_lattice_linear_path4`, `theorem_ds_ll_not_fully_lattice_linear_cycle6`, `theorem_ds_ll_forbiddenDS_not_garg_forbidden_path4`, `theorem_ds_ll_stateValueDS_increases_path4`, `theorem_ds_ll_rankDS_strictly_increases_path9` (`ExamplesAndRefutation.lean`) | Refuted |
| Example 4 (`example:fullylatticelinear`, Figure 2, L341–397) | `graphG4`, `example_g4_isFullyLatticeLinear` (`ExamplesAndRefutation.lean`) | Proved |
| Theorem 2 (`theorem:general-convergence-time`, L403–409) | `theorem_general_convergence_time`, `theorem_general_convergence_time_boundedUpTo`, `theorem_general_convergence_time_reaches_supremum`, `grid2x3LTS_witness` (`ConvergenceTime.lean`, `ExamplesAndRefutation.lean`) | Proved |
| Corollary 1 (`corollary:convergence-time-ll-multivariable`, L411–416) | `MultiVarState`, `IsIndependentMultiVarLLTS`, `corollary_convergence_time_multivariable`, `corollary_convergence_time_multivariable_boundedUpTo` (`ConvergenceTime.lean`) | Proved |
| Corollary 2 (L418–420) | `corollary_ds_ll_converges_in_n_moves`, `mdsLTS_boundedUpTo_card`, `mdsConcurrentLTS_boundedUpTo_card` (`MinimalDominatingSet.lean`) | Proved |

## Formalization Notes

1. **Theorem 1 (`theorem:ds-ll`, `main.tex:327-339`, `arXiv:2209.14703`) — full lattice linearity and `State-Value-DS`/`Rank-DS` monotonicity**:
   - The self-stabilization half of Theorem 1 holds for every finite simple graph with injective linearly ordered identifiers (`theorem_ds_ll_selfStabilizing`).
   - However, the claim that Algorithm 1 is `(fully) lattice linear` (partitioning the state space into transition-closed `<`-lattices, each with a unique optimal supremum) does not hold in general. On the 4-vertex path `P₄ = SimpleGraph.pathGraph 4` with canonical identifiers `id(vᵢ) = i`, starting from `(IN, IN, OUT, OUT)`, nodes `v₁` and `v₄` are at distance `3 > 2` and are both `Forbidden-DS`. Executing `v₁` then `v₄` terminates at the minimal dominating set `(OUT, IN, OUT, IN)`, whereas executing `v₄` makes `v₂` removable (raising `State-Value-DS(v₂)` from `0` to `1` while keeping `Rank-DS = 2`, proved in `theorem_ds_ll_stateValueDS_increases_path4`) and then executing `v₂` terminates at the distinct minimal dominating set `(IN, OUT, OUT, IN)` (`mdsLTS_path4_two_distinct_terminals`). Because two distinct terminal states are reachable from one initial state, no partition into transition-closed `<`-lattices (nor any transition-closed partition into posets satisfying Definition 1(2)) exists (`theorem_ds_ll_not_fully_lattice_linear_path4`), and node `v₁` does not satisfy Garg's forbidden-node condition (Definition 2) under any transition-compatible partial order (`theorem_ds_ll_forbiddenDS_not_garg_forbidden_path4`).
   - This failure is independent of the choice of distinct identifiers: on `C₆ = SimpleGraph.cycleGraph 6`, for *every* injective `id : Fin 6 → ι`, Algorithm 1 reaches two terminal minimal dominating sets of different cardinalities (`3` vs `2`) from a common initial state (`theorem_ds_ll_not_fully_lattice_linear_cycle6`).
   - Moreover, on `P₉ = SimpleGraph.pathGraph 9` in state `(OUT, IN, IN, OUT, OUT, OUT, IN, IN, OUT)`, vertex `4` is the unique unsatisfied (and unique forbidden) node for every identifier assignment, and its sole enabled move strictly increases `Rank-DS` from `1` to `2` (`theorem_ds_ll_rankDS_strictly_increases_path9`).
   - By contrast, on `G₄ = K₂ ⊔ K₂` (Example 4, Figure 2, `main.tex:341-397`), where every connected component has diameter at most `1`, the 16 global states do partition into the four `<`-lattices of Figure 2(a)–(d) (`example_g4_isFullyLatticeLinear`).

2. **Corollary 2 (`main.tex:418-420`, `arXiv:2209.14703`)**:
   - Although the source text cites Theorem 1 alongside Theorem 2, the `n`-move convergence bound holds unconditionally without full lattice linearity: Lemma 1 (`lemma_ds_no_step_back`) ensures no vertex revisits an earlier local state, and combining this with the pigeonhole bound (`length_le_sum_card_sub_one_of_no_revisit`, the core argument of Theorem 2) and `|MDSState| = 2` directly yields convergence to a minimal dominating set in at most `n` moves (`corollary_ds_ll_converges_in_n_moves`), for both single-node and concurrent moves.

3. **Stable Man-Optimal Marriage Examples 1 and 3 (`main.tex:118-132, 251-256`, `arXiv:2209.14703`)**:
   - In Example 1 (`main.tex:123`), the informal summary `P_SMP` states only that all men propose to distinct women (`smpPred`), omitting the stability condition from Garg (2020); `smpPred` alone is not closed under meet, whereas the full stability predicate `smpStablePred` is a lattice linear predicate (`smpStablePred_isLatticeLinear`) for which `smpForbidden` implies `IsForbiddenNode` (`smpForbidden_implies_isForbiddenNode`).
   - In Example 3 (`main.tex:251-256`), starting from `(1, 1, 1)` reaches the optimal matching `(1, 2, 2)` (`smpExample_optimal_state`) and starting from `(3, 1, 2)` exhausts man `A`'s choices (`smpExample_exhausted_312`). In choice-index coordinates, `(1, 2, 3)` assigns `(Z, K, Z)` so man `T` is forbidden at his final choice, whereas `(2, 1, 2)` (corresponding to woman-ID vector `(K, Z, M) = (1, 2, 3)`) satisfies `smpPred` with no forbidden man and terminates at a non-optimal state (`smpExample_state_123_and_nonoptimal`).
