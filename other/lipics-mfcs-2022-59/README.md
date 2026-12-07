# Automating OBDD Proofs Is NP-Hard

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.MFCS.2022.59`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dmitry Itsykson and Artur Riazanov's MFCS 2022 paper establishing that
automating $\mathrm{OBDD}(\land, \text{weakening})$ proofs is NP-hard, proved unconditionally
under standard Lean axioms.

## Source & Attribution

- **Title**: *Automating OBDD proofs is NP-hard*
- **Author(s)**: Dmitry Itsykson, Artur Riazanov
- **Copyright**: Copyright © Dmitry Itsykson, Artur Riazanov (retained under CC BY 4.0).
- **Source**: `lipics-mfcs-2022-59`; DOI: https://doi.org/10.4230/LIPIcs.MFCS.2022.59; LIPIcs MFCS 2022
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Results

All public declarations live in `namespace Papers.lipics_mfcs_2022_59` and are exported via
`Papers/lipics_mfcs_2022_59.lean`.

| Paper item | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| **Theorem 1** | `theorem1_hard_obdd_gap`, `theorem1_sat_resolution`, `theorem1_sat_obddProofSystem`, `theorem1_unsat_obdd_lower_bound`, `theorem1_unsat_obddProofSystem_lower_bound` | `MainTheorem.lean` |
| **Proposition 2** | `proposition2_obdd_simulates_resolution`, `obddProofSystem_of_resolution` | `OBDD.lean`, `OBDDProofSystem.lean` |
| **Definition 3** | `DecisionDag`, `BoxDag`, `FDag` | `Prelims.lean` |
| **Proposition 4** | `proposition4_resolution_iff_decisionDag` | `Prelims.lean` |
| **Remark 5** | `remark5_obddRefutation_to_fDag` | `Prelims.lean` |
| **Theorem 6** | `encodeAM`, `theorem6_blockWidth_hardness` | `BlockWidthLowerBound.lean` |
| **Definition 7** | `cnfComposeInd`, `indNumVars` | `StructuredRectangles.lean` |
| **Theorem 8** | `theorem8_composeInd_resolution` | `StructuredRectangles.lean` |
| **Theorem 9** | `theorem9_boxDag_to_decisionDag`, `theorem9_boxDag_lifting`, `obdd_lifting_fixed_order` | `BoxLifting.lean` |
| **Definitions 10–12** | `IsGoodRect`, `rect_row_structure`, `rect_partitionable`, `rect_largeness` | `StructuredRectangles.lean` |
| **Theorem 13** | `theorem13_structured_rectangles` | `StructuredRectangles.lean` |
| **Definition 14** | `IsGoodBox` | `BoxLifting.lean` |
| **Lemma 15** | `lemma15_structuredBox_fullRange` | `BoxLifting.lean` |
| **Lemma 16** | `lemma16_structuredBox_largeness` | `BoxLifting.lean` |
| **Lemma 17** | `lemma17_box_partition` | `BoxLifting.lean` |
| **Lemma 18** | `lemma18_fDag_to_boxDag` | `BoxFromOBDD.lean` |
| **Theorem 19** | `theorem19_obddRefutation_to_boxDag`, `theorem19_obddRefutation_to_boxDag_pow` | `BoxFromOBDD.lean` |
| **Lemma 20** | `lemma20_obdd_to_nihProtocol` | `BoxFromOBDD.lean` |
| **Theorem 21** | `segerlindTransform`, `theorem21_segerlind_obdd`, `theorem21_segerlind_resolution` | `AllOrdersHard.lean` |
| **Lemma 22** | `dualRail`, `lemma22_dualRail_resolution`, `lemma22_dualRail_obdd` | `DualRail.lean` |
| **Corollary 23** | `allOrdersTransform`, `corollary23_obdd`, `corollary23_resolution` | `AllOrdersHard.lean` |
| **Corollary 24** | `ProofSystem.Automatable`, `corollary24_automating_obdd_np_hard` | `OBDDProofSystem.lean`, `MainTheorem.lean` |

## Architecture & Upstream Reuse

The formalization builds directly on upstream carriers and theorems from `Cslib` and
`CslibFrontier` (in addition to `Mathlib`):

- **Propositional logic & resolution** (`Cslib.Logic.PL.CNF`, `CNF.IsProof`, `CNF.compact`,
  `CNF.satisfiable_compact`, `CslibFrontier.Logics.Propositional.CNF.PolyTime`).
- **Branching programs** (`Cslib.BranchingPrograms.BranchingProgram`, extended with variable-order
  predicates `IsOBDD` and proof-system derivations `IsOBDDProof` / `IsOBDDRefutation`).
- **Cook–Reckhow proof systems & complexity classes** (`Cslib.Complexity.ProofSystem`, `P`, `NP`,
  `SAT`, `ThreeSAT`, `UNSAT`, `CookLevin.SAT_npComplete`, `ThreeSAT_npComplete`,
  `NPComplete.P_eq_NP_of_mem_P`).
- **Multi-tape Turing machine polynomial-time computability & clocked universal simulation**
  (`Turing.MultiTapeTM.ComputableInPolyTime`, `Universal.runWord`,
  `Universal.computableInPolyTime_runWord`, `Universal.runWord_mono`,
  `Universal.length_le_of_runWord_eq_some`, `unary_decide_prime`).

## Formalization Notes

- **Explicit Cook–Reckhow proof system**: Rather than leaving the $\mathrm{OBDD}(\land,
  \text{weakening})$ proof system abstract, `RawOBDD.lean`, `OBDDVerifier.lean`, and
  `OBDDProofSystem.lean` construct a concrete polynomial-time verifiable Cook–Reckhow proof system
  `obddProofSystem : ProofSystem encCNF UNSAT` whose semantic soundness bridge
  (`obddProofSystem_sound_to_isOBDDRefutation`) recovers an `IsOBDDRefutation` of size at most the
  bit-length of the proof word, while `obddProofSystem_of_resolution` embeds any resolution
  refutation into a polynomial-length proof word.
- **Effective explicit polynomial and exponential parameters**: In Theorem 1, the reduction
  `obddHardReduction` uses `cleanCNF` (which preserves satisfiability and ensures `amN (cleanCNF φ)
  ≥ 2` and normalized clause count `≤ amN (cleanCNF φ)`), with explicit polynomial upper bounds
  `2 ^ 940 * n ^ 594` (resolution size) and `2 ^ 2728 * n ^ 1674` (`obddProofSystem` bit-length)
  for satisfiable inputs and an explicit exponential lower bound `2 ^ (n / 10)` across all
  injective variable orderings for unsatisfiable inputs. In Corollary 24, padding by `padCNF N₀`
  (adding satisfiability-preserving tautological clauses) lifts the threshold `N₀` determined by
  any candidate automating polynomial so that `SAT ∈ P encCNF`, `ThreeSAT ∈ P encCNF`, and
  `P enc = NP enc` for every encoding `enc`.
- **Self-contained prime selection in Segerlind's transformation**: `segerlindPrime` uses an
  explicit Bertrand-postulate search (`Nat.exists_prime_lt_and_le_two_mul`) over the range
  `(4 * max n 1 ^ 3, 8 * max n 1 ^ 3]`, proved polynomial-time computable using `unary_decide_prime`
  from `CslibFrontier`.
