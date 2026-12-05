# Assignment Markets with Budget Constraints (`arXiv:2205.06132`)

This package is a Lean 4 formalization of Eleni Batziou, Martin Bichler, and Maximilian Fichtl,
*"Assignment Markets with Budget Constraints"* (`arXiv:2205.06132`, manuscript title
*"Core-Stability in Assignment Markets with Financially Constrained Buyers"*), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s and zero external axioms.

Every compiled definition, lemma, proposition, corollary, theorem, algorithm, and example in
`main.tex` is formalized in `namespace Papers.arxiv_2205_06132`
and exported via `Papers/arxiv_2205_06132.lean`. The complexity-theoretic proof of Theorem 3
(`thm:mbsbm-compl`) builds directly on `Cslib.Complexity` (`NP`, `NPHard`, `NPComplete`,
`PolyTimeReducible`, `IndependentSet`, `IndependentSet_npHard`) and `CslibFrontier` multi-tape
polynomial-time encoding primitives (`CslibFrontier.Computability.Machines.Turing.MultiTape.*`).

## Source & Attribution

- **Title**: *Assignment Markets with Budget Constraints*
- **Author(s)**: Eleni Batziou, Martin Bichler, Maximilian Fichtl
- **Copyright**: Copyright © 2022 Eleni Batziou, Martin Bichler, Maximilian Fichtl (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.06132 (`arXiv:2205.06132`); arXiv:2205.06132
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- `Papers/arxiv_2205_06132.lean` — root re-export module importing all leaf modules below.
- `Papers/arxiv_2205_06132/Defs.lean` — assignment markets with integer valuations, positive
  budgets, and reserve prices (`AssignmentMarket`), core outcomes and blocking coalitions
  (Definition 1), competitive equilibria (Definition 2), general position (Definition 3) with
  dummy-node analysis (`not_isGeneralPositionWithDummy`, `isGeneralPosition_nonempty_witness`),
  restricted demand sets, and over-/underdemanded sets (Definition 4).
- `Papers/arxiv_2205_06132/Preliminaries.lean` — Assignment LP (1) primal/dual feasibility and
  weak duality, Proposition 1 (unbinding-budget equivalences), and Examples 1–4.
- `Papers/arxiv_2205_06132/IterativeAuction.lean` — Lemma 1, Proposition 2, Lemma 2, Algorithm 1
  (`AuctionState`, `AuctionTrace`, `Step3Policy`, `Step4Policy`, `runState`), Lemma 3,
  Proposition 3, Proposition 4 (finite termination and core-stability of Algorithm 1), and
  unconditional existence of core outcomes (`exists_coreOutcome`).
- `Papers/arxiv_2205_06132/EconomicProperties.lean` — Lemma 6, Proposition 5, Corollary 1,
  Proposition 6, Proposition 7, Theorem 1 (existence and Algorithm 1 reachability of a
  welfare-maximizing core outcome), and Theorem 2 (impossibility of incentive-compatible
  core-selecting mechanisms).
- `Papers/arxiv_2205_06132/PaperGadgets.lean` — Section 5.2 fixed-budget matching model
  (`IsFixedBudgetStable`), vertex and edge gadgets from Tables 1–2 (`paperEdgeGadgetMarket`,
  `paperReducedMarket`), Lemma 7 (`lem:match-conditions`), Lemma 4 (`lem:match-welfare`), and the
  fixed-budget cubic-MIS reduction equivalence (`paperFixedBudget_reduction_iff`).
- `Papers/arxiv_2205_06132/Lemma5Disproof.lean` — unconditional counterexamples to Lemma 5
  (`lem:generality`) under Definition 1's variable-price model on Table 1's edge gadget
  (`disproof_generality_edgeGadget`) and on the full Section 5.2 reduced market for `K_4`
  (`disproof_generality_K4`).
- `Papers/arxiv_2205_06132/RigidBudget.lean` — sharp repair of Lemma 5 (Rigid-Budget Equivalence
  Lemma: `exists_corePrice_iff_isBudgetStable`, `isCoreOutcome_budgetPrice_iff`) and the
  Difference-Constraint Integrality Theorem for core prices (`exists_int_coreOutcome_of_real`).
- `Papers/arxiv_2205_06132/ComplexityNP.lean` — formal decision languages `MBSBM` and balanced
  zero-reserve `MBSBMZeroReserve`, binary-framed encoding `encMBSBM`, polynomial-time verifier
  `mbsbmCheck`, and membership proofs `mbsbm_mem_NP` and `mbsbmZeroReserve_mem_NP`.
- `Papers/arxiv_2205_06132/ComplexityReduction.lean` — polynomial-time rigid-budget reduction
  `independentSetToMBSBM` from `Cslib.Complexity.IndependentSet`, exact valuation/budget
  evaluations, and verification of the rigid-budget hypotheses (`reducedMarket_rigid_hyps`).
- `Papers/arxiv_2205_06132/ComplexitySound.lean` — soundness of `independentSetToMBSBM`
  (`reduced_sound`: `independentSetToMBSBM x ∈ MBSBM → x ∈ IndependentSet`).
- `Papers/arxiv_2205_06132/Complexity.lean` — completeness of `independentSetToMBSBM`, reduction
  equivalences, NP-hardness, Theorem 3 (`mbsbm_npComplete`, `mbsbmZeroReserve_npComplete`), and
  concrete non-degenerate YES/NO witnesses (`mbsbm_yes_witness`, `mbsbm_no_witness`).

## Paper-to-Lean Correspondence

All declarations live under `namespace Papers.arxiv_2205_06132`.

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Definition 1 (`L280–282`, Core outcome) | `AssignmentMarket.IsCoreOutcome`, `isCoreOutcome_iff_no_blockingCoalition` | `Defs.lean` |
| Definition 2 (`L296–298`, `def:ce`) | `AssignmentMarket.demandSet`, `AssignmentMarket.IsCompetitiveEquilibrium` | `Defs.lean` |
| Proposition 1 (`L300–308`, `prop:unbinding_equivalences`) | `AssignmentMarket.unbinding_equivalences_tfae` | `Preliminaries.lean` |
| Example 1 (`L311–313`) | `example1_core_not_ce_and_different_welfare` | `Preliminaries.lean` |
| Definition 3 (`L355–364`, `def:genpos`) | `AssignmentMarket.IsGeneralPosition`, `not_isGeneralPositionWithDummy`, `isGeneralPosition_nonempty_witness` | `Defs.lean` |
| Example 2 (`L366–368`) | `example2_equal_budgets_not_genpos` | `Preliminaries.lean` |
| Definition 4 (`L389–396`) | `AssignmentMarket.restrictedDemandSet`, `IsOverdemanded`, `IsUnderdemanded`, `IsMinimallyOverdemanded`, `IsMinimallyUnderdemanded` | `Defs.lean` |
| Lemma 1 (`L401–408`, `lem:resticted_ce`) | `AssignmentMarket.isCoreOutcome_iff_exists_restricted` | `IterativeAuction.lean` |
| Proposition 2 (`L414–417`, `prop:oudem_assignment`) | `AssignmentMarket.exists_assignment_of_no_over_underdemanded` | `IterativeAuction.lean` |
| Algorithm 1 (`L419–432`, `alg:auction`) | `AuctionState`, `AuctionTrace`, `Step3Policy`, `Step4Policy`, `runStep`, `runState` | `IterativeAuction.lean` |
| Lemma 2 (`L435–441`, `lem:overdem_not_underdem`) | `AssignmentMarket.overdemanded_not_underdemanded`, `not_isUnderdemanded_of_subset_minimallyOverdemanded` | `IterativeAuction.lean` |
| Lemma 3 (`L443–448`, `lem:restr_nonempty`) | `AuctionTrace.strictBudgetSet_subset_restr`, `none_mem_restr`, `restr_nonempty` | `IterativeAuction.lean` |
| Proposition 3 (`L450–472`, `prop:underdem_implies_3`) | `AuctionTrace.underdemanded_implies_step3`, `no_underdemanded_after_step3`, `no_underdemanded_of_isTerminal` | `IterativeAuction.lean` |
| Proposition 4 (`L475–480`, `prop:alg_correctness`) | `AssignmentMarket.auction_terminates`, `auction_correctness`, `exists_coreOutcome` | `IterativeAuction.lean` |
| Example 3 (`L483–510`) | `example3_auction_trace` | `Preliminaries.lean` |
| Example 4 (`L514–529`) | `example4_step3_two_outcomes` | `Preliminaries.lean` |
| Proposition 5 (`L535–537`, `prop:reachable_alloc`) | `AssignmentMarket.reachable_coreOutcome_dominates` | `EconomicProperties.lean` |
| Corollary 1 (`L545–551`) | `AssignmentMarket.bidderOptimal_of_unique_step3` | `EconomicProperties.lean` |
| Proposition 6 (`L555–557`, `prop:genpos_expost`) | `AssignmentMarket.card_step3Bidders_eq_one_of_isGeneralPosition` | `EconomicProperties.lean` |
| Proposition 7 (`L563–568`, `prop:welfmax_among_pareto`) | `AssignmentMarket.socialWelfare_ge_of_utility_ge` | `EconomicProperties.lean` |
| Theorem 1 (`L574–578`) | `AssignmentMarket.exists_welfareMaxCoreOutcome`, `auction_reaches_welfareMaxCoreOutcome`, `welfareMaxCoreOutcome_of_unique_step3` | `EconomicProperties.lean` |
| Theorem 2 (`L609–623`, `thm:ic`) | `no_ic_core_mechanism`, `no_ic_core_mechanism_3x2` | `EconomicProperties.lean` |
| Lemma 4 (`L877–880`, `lem:match-welfare`) | `paperEdgeGadget_welfare_le`, `paperEdgeGadget_welfare_lt_of_unsatisfied` | `PaperGadgets.lean` |
| Lemma 5 (`L888–891`, `lem:generality`) | Disproved under variable prices (`disproof_generality_edgeGadget`, `disproof_generality_K4`); repaired via `exists_corePrice_iff_isBudgetStable`, `isCoreOutcome_budgetPrice_iff` | `Lemma5Disproof.lean`, `RigidBudget.lean` |
| Theorem 3 (`L896–899`, `thm:mbsbm-compl`) | `mbsbm_npComplete`, `mbsbmZeroReserve_npComplete` | `Complexity.lean` |
| Lemma 6 (`L1412–1414`, `lem:aux_overdem`) | `AssignmentMarket.aux_overdemanded`, `aux_overdemanded_ssubset` | `EconomicProperties.lean` |
| Lemma 7 (`L1539–1556`, `lem:match-conditions`) | `paperEdgeGadget_solid_no_blocking`, `paperEdgeGadget_dashed_no_blocking` | `PaperGadgets.lean` |

## Formalization Notes

During formalization of `arXiv:2205.06132`, four technical subtleties in the compiled source
(`main.tex`) were analyzed and resolved:

1. **General position and the dummy item (Definition 3, `def:genpos`, `main.tex:355–364`)**:
   In the stated alternating-walk graph over `B ∪ S ∪ {0}`, allowing forward/backward edges
   incident to the dummy item `0` (`v_i(0) = 0`) makes the non-zero weight condition impossible for
   every market with at least two bidders: for any two distinct bidders `i ≠ i'`, the 4-edge walk
   `0 → i → 0 → i' → 0` has weight `0` (proved in
   `Papers.arxiv_2205_06132.AssignmentMarket.not_isGeneralPositionWithDummy`). Following
   Aggarwal et al. (2009), restricting forward, backward, and max-price edges to real items `S`
   (while retaining the zero-valuation starting/ending budget edges `0 → i` / `i → 0`) yields a
   non-vacuous condition (`Papers.arxiv_2205_06132.isGeneralPosition_nonempty_witness`)
   under which Example 2 and Proposition 6 hold verbatim.

2. **Algorithm 1 Step 5 inclusion direction (`main.tex:431`)**:
   Step 5 prints `μ(B) ⊆ {j : p^t(j) > 0}`, whereas the core condition (Definition 1) and the
   existence claim in Proposition 4 require the reverse inclusion `{j : p^t(j) > 0} ⊆ μ(B)` (every
   item priced above its reserve price must be sold). The formalization uses this intended
   direction in `AuctionTrace.exists_step5_coreOutcome` and `auction_correctness`.

3. **Section 5.2 valuation table and proof notation (`main.tex:839–840, 863, 1616, 1620, 1627`)**:
   In Table 1 (`main.tex:839–840`), the entries `(ε_u, α^u_e) = 3` and `(ε_{u'}, α^{u'}_e) = 7`
   record fixed-budget seller payoffs `b^i - r_j` rather than the valuations `|V| + 16` stated in
   Table 2 (`main.tex:863`) and used throughout the welfare calculation (`main.tex:1616, 1627`).
   Additionally, Appendix line 1620 writes `|μ(ε_u) = λ_u|` where `|μ(ε_u) = ξ_u|` is intended
   (as corrected at line 1625). `PaperGadgets.lean` follows Table 2's valuations `|V| + 16` and
   verifies Lemma 4, Lemma 7, and the fixed-budget cubic-MIS reduction equivalence
   (`paperFixedBudget_reduction_iff`).

4. **Budget-equal pricing under variable prices (Lemma 5, `lem:generality`, `main.tex:888–891`)
   and unconditional proof of Theorem 3 (`thm:mbsbm-compl`, `main.tex:896–899`)**:
   Lemma 5 asserts that restricting every assigned buyer to pay a price equal to their budget does
   not affect the generality of the Section 5.2 reduction for `MBSBM`. Under Definition 1's
   variable-price core model, however, strictly lower variable prices can stabilize strictly higher
   social welfare on the Section 5.2 gadgets:
   - On Table 1's standalone edge gadget `G'_e`, the solid matching achieves maximum welfare
     `6|E|^2 + 27` and is core-stable at variable prices `(6, 8, 7)`, yet fails core-stability at
     budget-equal prices `(9, 9, 7)` (`Papers.arxiv_2205_06132.disproof_generality_edgeGadget`).
   - On the full Section 5.2 reduced market for the cubic graph `K_4` (`α(K_4) = 1`), every
     fixed-budget stable assignment achieves welfare at most `1611`, whereas a variable-price core
     outcome achieves welfare `1614`, so no welfare-maximizing core outcome is fixed-budget stable
     (`Papers.arxiv_2205_06132.disproof_generality_K4`).

   To establish Theorem 3 (`thm:mbsbm-compl`) unconditionally under Definition 1's true
   variable-price core model, `RigidBudget.lean` proves a sharp **Rigid-Budget Equivalence Lemma**
   (`Papers.arxiv_2205_06132.AssignmentMarket.exists_corePrice_iff_isBudgetStable` and
   `isCoreOutcome_budgetPrice_iff`): whenever reserve prices vanish and valuations are pairwise
   distinct multiples of a step `K > max_i b^i`, variable-price core-stability of an assignment `μ`
   is strictly equivalent to combinatorial budget-stability and to core-stability at budget-equal
   prices `M.budgetPrice μ`. Combined with the **Difference-Constraint Integrality Theorem**
   (`exists_int_coreOutcome_of_real`, establishing `MBSBM ∈ NP` with bounded integer certificates)
   and a polynomial-time rigid-budget reduction from `Cslib.Complexity.IndependentSet` (`K = 10`,
   `independentSetToMBSBM`), `Complexity.lean` proves both general `MBSBM` and balanced
   zero-reserve `MBSBMZeroReserve` are `Cslib.Complexity.NPComplete` (`mbsbm_npComplete`,
   `mbsbmZeroReserve_npComplete`) unconditionally under standard Lean axioms.
