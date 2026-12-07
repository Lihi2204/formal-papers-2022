# Lean 4 Formalization of `arXiv:2202.01660v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This package formalizes the results in *"Computational Aspects of Conditional Minisum Approval Voting in Elections with Interdependent Issues"* (`arXiv:2202.01660v1`, the 2022 revised version of the IJCAI 2020 manuscript) by **Evangelos Markakis** and **Georgios Papasotiropoulos** in Lean 4 (`v4.36.0`) under `namespace Papers.arxiv_2202_01660`.

All formalized theorems, algorithms, polynomial-time bounds, and non-degenerate intended-domain witnesses are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms. Scope and precision notes are documented in [Formalization Notes](#formalization-notes) below: this formalization targets `arXiv:2202.01660v1` (rather than later extended arXiv revisions adding strategic control), the external Avidor–Zwick (2005) `1.1037` semidefinite-programming algorithm for `MIN 2-SAT` cited in the second sentence of Theorem 1 is kept as a parameter to the general `α(1 + ρ)` reduction (complemented by an unconditional deterministic polynomial-time `2(1 + ρ)` instantiation via a full formalization of Marathe–Ravi's 1996 `MIN SAT` 2-approximation), and the literal first sentence of Claim 2 is clarified with a compiling counterexample and its sharp optimal-cost repair.

## Source & Attribution

- **Title**: *Computational Aspects of Conditional Minisum Approval Voting in Elections with Interdependent Issues*
- **Author(s)**: Evangelos Markakis, Georgios Papasotiropoulos
- **Copyright**: Copyright © 2022 Evangelos Markakis, Georgios Papasotiropoulos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.01660v1 (`arXiv:2202.01660v1`, 2022 revised version of the IJCAI 2020 manuscript)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Summary |
| :--- | :--- |
| `Papers.arxiv_2202_01660.Defs` | Conditional approval ballots (`IssueBallot`), profiles (`Profile`), `WellFormed`, `InDegreeLe`, dissatisfaction `δ_i(s)` (`voterDissat`, `Profile.totalDissat`), optimal cost `OPT(P)` (`Profile.optCost`), global dependency graph `G` (`Profile.globalDepAdj`) and undirected version `Ḡ` (`Profile.globalUndirGraph`), multi-tape Turing encodings (`encProfile`), and full verification of **Example 1**. |
| `Papers.arxiv_2202_01660.MinSat` | `MIN SAT` and `MIN k-SAT` objectives (`satCount`, `minSatOpt`), deterministic and randomized approximation predicates (`IsMinKSatApprox`, `IsMinSatApprox`, `IsRandMinKSatApprox`), and a self-contained deterministic polynomial-time **Marathe–Ravi (1996) 2-approximation** (`minSatTwoApprox`, `isMinSatApprox_minSatTwoApprox`, `computableInPolyTime_minSatTwoApprox`). |
| `Papers.arxiv_2202_01660.Approx` | Section 3 approximation framework: **Claim 1**, **Lemma 1** and its bounded in-degree generalization, **Equation (1)** (`profileToCNF`), **Algorithm 1** (`cmsApproxFromMinSat`), **Lemma 2**, **Theorem 1** (deterministic, randomized, polytime-preserving, and unconditional `2(1 + ρ)`), in-degree-`≤ 2` remark, and **Theorem 2**. |
| `Papers.arxiv_2202_01660.Elimination` | Graph-minor and treewidth reduction lemmas (`exists_degree_le_treewidth`, `isMinor_of_elimVertex_le_two`, `treewidth_elimVertex_le`), cost decomposition `c(y_b)` (`uncondCost`) and `c(x_a, y_b)` (`edgeCost`), `undirNeighbors`, and the Section 4 **Remark** on `|N(y)| = 3`. |
| `Papers.arxiv_2202_01660.Lemma3` | Section 4 single-vertex elimination: **Lemma 3**, **Claim 2**, preservation of `WellFormed`, `InDegreeLe 1`, minor/treewidth monotonicity, `≤ 21 * n` voter bound, and polynomial-time computability (`computableInPolyTime_elimProfile`). |
| `Papers.arxiv_2202_01660.TreewidthAlgo` | Compact binary-weighted degree-`≤ 2` elimination algorithm (`solveTreewidthTwo`) and its unconditional deterministic polynomial-time proof (`theorem3_opt_polyTime`). |
| `Papers.arxiv_2202_01660.OptimalTreewidth` | **Theorem 3**: exact optimality (`theorem3_opt_correct`) and combined polynomial-time optimality (`theorem3_cor_opt`) when `Δ_i ≤ 1` and `treewidth(Ḡ) ≤ 2`. |
| `Papers.arxiv_2202_01660.Witnesses` | Non-degenerate intended-domain joint-hypothesis witnesses for Theorems 1, 2, 3 (including a frustrated 4-cycle `cycle4Profile` with exact `treewidth = 2`), Lemma 3, Claim 2, and the counterexample for the literal first sentence of Claim 2 (`claim2_literal_same_cost_counterexample`). |
| `Papers.arxiv_2202_01660` | Top-level entry point re-exporting all submodules. |

## Paper-to-Lean Correspondence

All Lean declarations below live in `namespace Papers.arxiv_2202_01660`.

| Paper item (`arXiv:2202.01660v1`) | Lean declaration(s) |
| :--- | :--- |
| **Definition 1** — Conditional approval ballot, `Δ_i`, profile (Section 2) | `IssueBallot`, `Profile`, `Profile.WellFormed`, `Profile.InDegreeLe` |
| **Example 1** (Section 2) | `example1Profile`, `example1Profile_wellFormed_and_inDegree`, `example1_dissat_table`, `example1_optCost_and_unique_winner` |
| **Definition 2** — Dissatisfaction `δ_i(s)` & Conditional Minisum `CMS` (Section 2) | `IssueBallot.isSatisfied`, `IssueBallot.isDissatisfied`, `voterDissat`, `Profile.totalDissat`, `Profile.totalDissatList`, `Profile.optCost` |
| **Claim 1** — DNF dissatisfaction encoding `C_{ij}` (Section 3) | `issueDissatDNF`, `claim1_dissat_iff_dnf_eval` |
| **Lemma 1** & general `Δ_i ≤ k` (Section 3) | `issueDissatCNFExact`, `issueDissatCNFBounded`, `lemma1_dnf_to_cnf`, `lemma1_dnf_to_cnf_bounded` |
| **Equation (1)** (Section 3) | `profileToCNF`, `profileToCNF_clause_length_le`, `computableInPolyTime_profileToCNF` |
| **Algorithm 1** (Section 3) | `cmsApproxFromMinSat`, `length_cmsApproxFromMinSat`, `computableInPolyTime_cmsApproxFromMinSat` |
| **Lemma 2** & general `k` (Section 3) | `lemma2_opt_le`, `opt_profileToCNF_le` |
| **Theorem 1** (Section 3) | `theorem1_approx_msat`, `theorem1_approx_msat_polyTime`, `theorem1_approx_msat_randomized`, `theorem1_approx_msat_unconditional_two` |
| **In-degree `≤ 2` remark** (Section 3) | `approx_inDegree_le_two` |
| **Theorem 2** (Section 3) | `cmsBoundedDegreeApprox`, `theorem2_cmboundeddegree_ratio`, `theorem2_cmboundeddegree_polyTime` |
| **Definition 3** — Global dependency graph `G` & undirected version `Ḡ` (Section 4) | `Profile.globalDepAdj`, `Profile.globalUndirGraph` |
| **Lemma 3** (Section 4) | `uncondCost`, `edgeCost`, `elimProfile`, `elimProfile_numIssues`, `elimProfile_wellFormed`, `elimProfile_inDegreeLe_one`, `elimProfile_numVoters_le`, `elimProfile_undirGraph_isMinor`, `elimProfile_treewidth_le`, `elimProfile_case1_cost_and_opt`, `computableInPolyTime_elimProfile` |
| **Claim 2** (Section 4) | `claim2_sameopt`, `claim2_literal_same_cost_counterexample` |
| **Remark (`|N(y)| = 3`)** (Section 4) | `remark1Profile`, `remark1_degree_three_not_inDegree_one` |
| **Theorem 3** (Section 4) | `solveTreewidthTwo`, `theorem3_opt_polyTime`, `theorem3_opt_correct`, `theorem3_cor_opt` |

## Upstream Libraries Reused

- **`CslibFrontier`**:
  - `CslibFrontier.Logics.Propositional.CNF` & `DNF` (`CNF`, `Clause`, `Literal`, `DNF`, `eval`) and `CNF.PolyTime` (`encClause`, `encLiteral`, polytime CNF builders).
  - `CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime` (`ComputableInPolyTime`) together with `Encodings.{Bool,List,Nat.Bits,Pair,Unary}`, `Complexity.PolyTime.*`, and `CslibFrontier.Tactic.PolyTime` for formal polynomial-time complexity proofs on multi-tape Turing machines.
- **`PaperLib`**:
  - `PaperLib.Combinatorics.GraphMinor.Treewidth` (`SimpleGraph.treewidth`, `SimpleGraph.HasTreewidthLe`, `SimpleGraph.treewidth_le_iff`, `SimpleGraph.HasTreewidthLe.of_isMinor`, `SimpleGraph.treewidth_cycleGraph_four`).
  - `PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination` (`SimpleGraph.exists_simplicial`, used to prove `exists_degree_le_treewidth` directly from tree decompositions).
  - `PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor` (`SimpleGraph.IsMinor`).
- **`Mathlib`**:
  - `Mathlib.Combinatorics.SimpleGraph.*` (`SimpleGraph`, `cycleGraph`, `Iso`), `Mathlib.Probability.ProbabilityMassFunction.*` (`PMF`), `Mathlib.Data.Finset.*`, `Mathlib.Data.Real.Basic`, and standard algebra/order libraries.

## Formalization Notes

1. **Manuscript version and scope (`arXiv:2202.01660v1`)**: This formalization covers all compiled theorems, lemmas, and claims in `arXiv:2202.01660v1` (2022), titled *"Computational Aspects of Conditional Minisum Approval Voting in Elections with Interdependent Issues"* (the revised version of the IJCAI 2020 manuscript). Later arXiv revisions of `2202.01660` (2025, titled *"On the Complexity of Winner Determination and Strategic Control in Conditional Approval Voting"*) expand the paper with strategic control results that are outside the scope of `v1` and this formalization. (Source-attribution header comments inside the Lean files reference the later arXiv metadata title; the formalized mathematical content corresponds to `arXiv:2202.01660v1`.)
2. **External SDP constant in Theorem 1 (Section 3)**: The first sentence of Theorem 1 (that any deterministic or randomized `α`-approximation for `MIN 2-SAT` yields an `α(1 + ρ)`-approximation for `CMS` on profiles with `Δ_i ≤ 1` and `OPT(P) ≥ n m / ρ`, preserving polynomial-time computability) is proved unconditionally in `theorem1_approx_msat`, `theorem1_approx_msat_polyTime`, and `theorem1_approx_msat_randomized`. The second sentence cites the external `1.1037`-approximation SDP rounding algorithm of Avidor and Zwick (2005) for `MIN 2-SAT`. Rather than introducing an axiom for Avidor–Zwick, we prove Marathe and Ravi's (1996) deterministic polynomial-time `2`-approximation for `MIN SAT` from scratch (`minSatTwoApprox`, `isMinSatApprox_minSatTwoApprox`, `computableInPolyTime_minSatTwoApprox`), yielding both an unconditional polynomial-time `2(1 + ρ)`-approximation for Theorem 1 (`theorem1_approx_msat_unconditional_two`) and the complete unconditional proof of Theorem 2 (`theorem2_cmboundeddegree_ratio`, `theorem2_cmboundeddegree_polyTime`). Instantiating `theorem1_approx_msat` or `theorem1_approx_msat_randomized` with any `1.1037`-approximation immediately gives the `1.1037(1 + ρ)` bound.
3. **Solution correspondence in Claim 2 (Section 4)**: The literal first sentence of Claim 2 in `arXiv:2202.01660v1` (Section 4) states that *"every solution of $P$ corresponds to a solution of $P'$ with the same cost and vice versa."* Because the reduced profile $P'$ folds the optimal choice `c*` for the eliminated variable $y$ into the costs on $N(y)$, an arbitrary suboptimal assignment $s$ of $P$ can incur strictly higher cost than any assignment of $P'$. Specifically, `Papers.arxiv_2202_01660.claim2_literal_same_cost_counterexample` exhibits a well-formed 2-issue, 1-voter profile (`claim2CounterexampleProfile`, satisfying `Δ_i ≤ 1` and `|N(1)| = 1`) together with an assignment of cost `1` in $P$ while every assignment of $P'$ has cost `0`. The exact correspondence established in `Papers.arxiv_2202_01660.claim2_sameopt` is that every assignment $s'$ of $P'$ lifts via `liftAssign` to an assignment of $P$ with identical cost, every assignment $s$ of $P$ restricts via `restrictAssign` to an assignment of $P'$ of cost at most `P.totalDissat s` (with equality on optimal solutions), and consequently `OPT(P') = OPT(P)`. All downstream results (Lemma 3 and Theorem 3) hold without modification.
4. **Compact weighted elimination for Theorem 3 (Section 4)**: Whereas Lemma 3 (`elimProfile`) represents the accumulated penalties $c^*$ by creating up to `21 * n` explicit voters in a single elimination step (which could grow exponentially in $m$ if materialized literally across $m$ successive steps), `solveTreewidthTwo` maintains compact binary-encoded unary and pairwise cost tables (`ElimState` in `TreewidthAlgo.lean`), keeping intermediate bit-lengths polynomial in `m` and `n` and establishing unconditional polynomial-time computability (`theorem3_opt_polyTime`) alongside exact optimality (`theorem3_opt_correct`, `theorem3_cor_opt`).
