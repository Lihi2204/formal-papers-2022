# On Hardness Assumptions Needed for "Extreme High-End" PRGs and Fast Derandomization

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.ITCS.2022.116`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On Hardness Assumptions Needed for "Extreme High-End" PRGs and Fast
Derandomization* (LIPIcs ITCS 2022) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *On Hardness Assumptions Needed for "Extreme High-End" PRGs and Fast Derandomization*
- **Author(s)**: Ronen Shaltiel and Emanuele Viola
- **Copyright**: Copyright © Ronen Shaltiel and Emanuele Viola (retained under CC BY 4.0).
- **Source**: `lipics-itcs-2022-116`; DOI: https://doi.org/10.4230/LIPIcs.ITCS.2022.116; LIPIcs ITCS 2022
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Declaration Map

All formalized definitions, theorems, counterexamples, and joint non-vacuity witnesses live in
`namespace Papers.lipics_itcs_2022_116` and are re-exported by `Papers/lipics_itcs_2022_116.lean`.
Upstream `Cslib` and `CslibFrontier` carriers (`Cslib.BitString`, `Cslib.BooleanFunction`,
`Cslib.DecisionTree`, `Cslib.Crypto.PRG.Generator`, and `Cslib.Circuits.Boolean.inlineOracle`) are
used directly.

| Source Item | Module | Lean Declaration(s) |
| :--- | :--- | :--- |
| Definition 1 (PRGs, default PRG) | `Definitions.lean` | `uniformAcceptProb`, `prgAcceptProb`, `IsEpsPRGFor`, `IsEpsPRG`, `CircuitClass`, `IsDefaultPRG`, `isEpsPRGFor_iff_advantage_le` |
| Proposition 2 (Derandomization via PRGs) | `Definitions.lean` | `prgMajorityDecider`, `proposition2_derandomization_correct`, `proposition2_derandomization_time` |
| Definition 3 (Extreme high-end PRGs) | `Definitions.lean` | `IsExtremeHighEndPRG` |
| Definition 6 (Breaking PRGs & hard functions) | `Definitions.lean` | `EpsPRGBreaks`, `agreementProb`, `RhoHardFnBreaks`, `HardFnBreaks`, `IsRhoHardFnFor`, `hardFnBreaks_iff_eq` |
| Definition 7 & Footnote 10 (Black-box proofs) | `Definitions.lean` | `BlackBoxHardFnToPRGProof`, `BlackBoxHardFnToHardFnProof`, `BlackBoxHardFnToPEGProof`, `MakesAtMostQueries` |
| Proposition 8 (Oracle-circuit hardness loss) | `Definitions.lean` | `baseGateWeight`, `proposition8_oracle_circuit_hardness_loss` |
| Definition 10 (Fixing cost `Fix_j(Con)`) | `Definitions.lean` | `imageSet`, `imageIndicator`, `fixProb`, `CanFixWithCost`, `fixCost`, `fixCost_le_of_canFixWithCost` |
| Definition 13 (Pseudo-entropy generators) | `Definitions.lean` | `IsPEGFor`, `PEGBreaks` |
| Theorem 11 (PRG & PEG fixing-cost bounds) | `FixingCost.lean` | `theorem11Nu`, `card_agree_ge_le_hoeffding`, `theorem11_core`, `theorem11_prg`, `theorem11_peg` |
| Theorem 12 (Random construction `Fix_j` lower bound & no black-box PRG reduction) | `FixingCost.lean` | `card_image_superset_le`, `theorem12_random_con_fixCost`, `theorem12_random_con_no_prg_reduction` |
| Theorem 14 (PEG seed-length lower bound) | `FixingCost.lean` | `theorem14_peg_seed_lower_bound` |
| Lemma 17 / Theorem 19 in the ECCC full version [30] (Coin problem for CNFs & decision trees; supporting Theorem 15 in the ITCS 2022 proceedings) | `CoinProblem.lean` | `bernoulliWeight`, `bernoulliProb`, `bernoulliProb_decisionTree_le`, `ClauseSpec`, `ClauseSatisfied`, `CNFSatisfied`, `bernoulliProb_cnf_le`, `dtToCNF`, `decisionTree_to_cnf` |
| Theorem 15 (Extreme high-end hardness amplification query lower bound) | `HardnessAmplification.lean` | `bernoulliProb_hammingWeight_ge_three_eighths`, `shiftQueries`, `andTrees`, `theorem15_hardness_amplification_query_lower_bound` |
| Joint non-vacuity witnesses | `Witnesses.lean` | `witness_proposition2`, `witness_proposition8`, `witness_theorem11_prg`, `witness_theorem11_peg`, `witness_theorem12_fixCost`, `witness_theorem12_no_prg_reduction`, `witness_theorem14`, `witness_theorem15` |

## Formalization Notes

1. **Sharp boundary refinement (`ε < 1 - 2^(r - m)`) in Theorems 11 and 14.**
   In the source text, Theorems 11 and 14 state the PRG/PEG error upper bound as the non-strict
   inequality `ε ≤ 1 - 2^(r - m)`. At the exact boundary `ε = 1 - 2^(r - m)` with `r = 0`, `m = 1`,
   `ε = 1/2`, every `1`-bit test `D` satisfies `|Pr[D(G(U_0)) = 1] - Pr[D(U_1) = 1]| ≤ 1/2 = ε`
   (since the image of `G` is a singleton and `Pr[D(U_1) = 1] ∈ {0, 1/2, 1}`), so no `D`
   `ε`-PRG-breaks or `(k, ε)`-PEG-breaks `G`. Consequently, a constant construction `Con` together
   with a `0`-query, `0`-advice reduction vacuously satisfies Definition 7, yet `Fix_j(Con) = ⊤` for
   all `j ≥ 2` and `r = 0` violates `r ≥ ℓ - log₂ ℓ - O(1)` for large `ℓ`.
   - Compiling boundary witnesses: `theorem11_boundary_counterexample` and
     `theorem14_boundary_counterexample` in `Papers/lipics_itcs_2022_116/FixingCost.lean`.
   - Sharp repair: strengthening the single inequality to strict `ε < 1 - 2^(r - m)` ensures that
     the image-indicator distinguisher `imageIndicator (Con f)` strictly exceeds error `ε`
     (`imageIndicator_prgBreaks`, `imageIndicator_pegBreaks`), after which Theorems 11, 12, and 14
     all hold unconditionally.

2. **Explicit numerical constants for asymptotic `O(·)` / `Ω(·)` statements.**
   Every asymptotic constant in the source theorems is formalized with explicit verified numerical
   values:
   - In Theorems 11, 12, and 14: `ν = 10⁻⁶` (`theorem11Nu`), `Fix_j(Con) ≤ a + j · (log₂ q + 9)`
     (Theorem 11), `h + 4 ≤ (m - r) · j` (Theorem 12), and `r ≥ ℓ - log₂ ℓ - 21` (Theorem 14).
   - In Lemma 17 / Theorem 19 of the cited ECCC full version [30] (`bernoulliProb_cnf_le`,
     supporting Theorem 15 in the ITCS 2022 proceedings text, which ends at Theorem 15): for
     `p ∈ [1/2, 7/10]` and width-`q` CNFs, `Pr_{Ber(p)}[Φ] ≤ (Pr_{Ber(1/2)}[Φ])^{8^{-q}}` (using
     Hölder's inequality on independent clause blocks, matching the paper's `2^{-O(q)}` exponent
     with base `8 = 2^3`).
   - In Theorem 15 (`theorem15_hardness_amplification_query_lower_bound`): under `0 < ε ≤ 1/10`,
     `ℓ' ≥ log₂(1/ε) + 2`, and `a ≤ 2^ℓ / 10`, the reduction makes at least
     `q ≥ max(1 / (24 · ε), (1 / 4) · (ℓ - log₂(2 · a)))` queries.
