# Depth-First Grover Search Algorithm on Hybrid Quantum-Classical Computer (`arXiv:2210.04664`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Haoxiang Guo, *Depth-First Grover Search Algorithm on Hybrid Quantum-Classical Computer* (`arXiv:2210.04664`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using `Mathlib` and the `Cslib.Quantum` quantum circuit and query-complexity libraries in `CslibFrontier`.

## Source & Attribution

- **Title**: *Depth-First Grover Search Algorithm on Hybrid Quantum-Classical Computer*
- **Author(s)**: Haoxiang Guo
- **Copyright**: Copyright © 2022 Haoxiang Guo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.04664 (`arXiv:2210.04664v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2210_04664` and are re-exported by [`Papers/arxiv_2210_04664.lean`](Papers/arxiv_2210_04664/):

- [`HybridArchitecture.lean`](Papers/arxiv_2210_04664/HybridArchitecture.lean) — Section 2 (`INITIALIZER`, classical `ENCODER`, Figure 1) and Section 3.2 modified `ENCODER` (Figure 5, Equations (3)–(4)) constructed explicitly as `Cslib.Quantum.Circuit` circuits on `Cslib.Quantum.Qubits n`.
- [`AmplitudeInterception.lean`](Papers/arxiv_2210_04664/AmplitudeInterception.lean) — Section 3.1 amplitude interception gate `U_I` (Equation (1)), phase kickback on `|x⟩|−⟩`, combined oracle `U_f ∘ U_I` (Figure 3), exact residual Grover dynamics via `Cslib.Quantum.run_grover_of_weight` and `Cslib.Quantum.sum_regProb_run_grover`, exhaustion stationarity, unknown-multiplicity search via `Cslib.Quantum.randomGrover_search`, and sharpness of the hypothesis `S ⊆ f⁻¹(1)`.
- [`DFGSAlgorithm.lean`](Papers/arxiv_2210_04664/DFGSAlgorithm.lean) — Section 3.2 bitwise prefix extension (`ans << ℓ | address`), exact `2^ℓ`-way disjoint sub-interval partition (Figure 4), recursive Depth-First Grover Search (`dfgs`, Algorithm lines 1–18), unconditional soundness, ideal-oracle completeness with zero repetitions, and the Section 3.3.2 failure-tolerant variant (`dfgsWithTolerance`).
- [`ComplexityAnalysis.lean`](Papers/arxiv_2210_04664/ComplexityAnalysis.lean) — Section 3.3 recursion depth identity (Equation (5)), general query-complexity sum and extremal single-solution (`√N`) and all-solutions (`Θ(√p · N)`, strictly better than naive `N√N`) analyses (Equation (6)), finite probability-space occupancy expectation over `uniformPMF` (`PMF.ofFintype`, Equation (7)), Bernoulli-inequality average-case upper bound `≤ m√N` (Equations (8)–(9)) with `Asymptotics.IsBigO` statements, and Section 3.3.2 failure-tolerance complexity `≤ (m + ν)√N` and premature-termination probability reduction.

## Source Correspondence

| Source Reference (`main.tex`) | Formalized Lean Declarations (`Papers.arxiv_2210_04664.*`) |
| :--- | :--- |
| Section 2, `INITIALIZER` (`main.tex:93`) | `initializerCircuit`, `ketMinus`, `run_initializerCircuit_zero`, `norm_ketMinus` |
| Section 2, Figure 1 `ENCODER` (`main.tex:94-109`) | `classicalEncoderCircuit`, `run_classicalEncoderCircuit_zero` |
| Section 3.1, Equation (1) (`main.tex:133-139`) | `interceptionGate`, `interceptionGate_ket`, `interceptionGate_involutive` |
| Section 3.1, Phase Kickback & Figure 3 (`main.tex:140-153`) | `ketMinusAncilla`, `interceptionGate_phaseKickback`, `bitOracle_interceptionGate_phaseKickback`, `phaseOracle_comp_interception`, `runInterceptedGrover`, `runInterceptedGrover_eq_run_grover`, `runInterceptedGrover_amplitudes`, `interceptedGrover_found_eq_nonSolution_amplitude`, `interceptedGrover_undiscovered_prob`, `interceptedGrover_allFound_stationary`, `interceptedRandomGrover_search` |
| Section 3.2, Figure 5 & Equations (3)–(4) (`main.tex:178-198`) | `modifiedEncoderCircuit`, `run_modifiedEncoderCircuit_zero`, `run_modifiedEncoderCircuit_zero_apply`, `prefixSuperposition`, `run_modifiedEncoderCircuit_prefix`, `modifiedEncoder_example_0110` |
| Section 3.2, Figure 4 & Algorithm (`main.tex:160-233`) | `extendPrefix`, `extendPrefix_eq`, `subInterval`, `subInterval_partition`, `card_subInterval`, `dfgs`, `dfgs_sound`, `dfgs_complete`, `dfgs_root_complete`, `dfgs_disjoint_found` |
| Section 3.3.1, Equation (5) (`main.tex:241-243`) | `recursionDepth_iff`, `recursionDepth_nat` |
| Section 3.3.1, Equation (6) & Extremal Cases (`main.tex:244-248`) | `partialGroverCost`, `dfgsQueryCost`, `sum_partialGroverCost`, `dfgsQueryCost_singleSolution`, `dfgsQueryCost_allSolutions_eq`, `dfgsQueryCost_allSolutions_le`, `dfgsAllSolutionsLeafCost`, `dfgsAllSolutionsLeafCost_bounds`, `dfgsAllSolutionsLeafCost_lt_naiveGrover` |
| Section 3.3.1, Equation (7) (`main.tex:249-261`) | `uniformPMF`, `uniformExpectation`, `uniformExpectation_eq_pmf_sum`, `emptyBlockIndicator`, `numEmptyBlocks`, `numOccupiedBlocks`, `expected_numEmptyBlocks_eq_sum`, `expected_emptyBlockIndicator`, `expected_numEmptyBlocks`, `expected_numOccupiedBlocks`, `card_occupiedBlocks_subset_le` |
| Section 3.3.1, Equations (8)–(9) (`main.tex:262-272`) | `expectedOccupied`, `dfgsAvgQueryCost`, `bernoulli_occupied_bound`, `dfgsAvgQueryCost_le_eq9`, `dfgsAvgQueryCost_le`, `dfgsAvgQueryCost_allSolutions_bounds`, `dfgsAvgQueryCost_isBigO`, `dfgsAllSolutions_isBigO` |
| Section 3.3.2, Correctness & `q_k` (`main.tex:277-283`) | `dfgsWithTolerance`, `dfgsWithTolerance_sound`, `layerFailureLimit`, `layerFailureLimit_le`, `layerFailureLimit_antitone`, `adjustedLayerCostCoeff`, `adjustedLayerCostCoeff_le`, `dfgsModifiedAvgQueryCost`, `dfgsModifiedAvgQueryCost_le`, `dfgsModifiedAvgQueryCost_isBigO`, `prematureTerminationProb_le` |

## Formalization Notes

- **Sequential oracle composition (Section 3.1, `main.tex:144, 152`):** Figure 3 applies `U_I` followed sequentially by `U_f` on the same quantum wires (although prose line 152 writes `U_I ⊗ U_f`). The formalization models the sequential composition `U_f ∘ U_I` matching Figure 3 and explicitly includes the paper's stated hypothesis that `S` consists of already-found solutions (`∀ x ∈ S, f x = true`); `bitOracle_interceptionGate_sharp_nonSolution` records that placing a non-solution in `S` would invert its phase.
- **Modified `ENCODER` classical control arrays (Section 3.2, `main.tex:181-198`):** The caption of Figure 5 specifies that array `c` stores classical bit values and array `d` stores determination flags activating the second Hadamard gate (the `quantikz` diagram swaps the `{c}` and `{d}` wire labels). The circuit `modifiedEncoderCircuit` follows the caption semantics (`X^{c_i} H^{d_i} H |0⟩`), which prepares `|c_0 … c_{r-1}⟩ ⊗ |+⟩^{⊗(n-r)}` regardless of `c_i` on undetermined positions (since `X|+⟩ = |+⟩`). In Equations (3)–(4), the direct-sum notation with `n - r + 1` indices represents the `(n - r)`-qubit tensor product `|+⟩^{⊗(n-r)}`.
- **Complexity summation conventions (Section 3.3, `main.tex:244-281`):**
  - In Equation (6), the leaf term written `α_{k+1} √(N / p^λ)` outside `∑_{k=0}^{λ-1}` is formalized with `α λ` (evaluating `k + 1` at the upper index `k = λ - 1`), and `α_k` is allowed up to the total layer block count `p^k` (matching `α_k = p^k` on line 248 and `α_k = p^k (1 − (1 − p^{-k})^m)` on line 261). Both the pure Equation (6) all-solutions sum (`dfgsQueryCost_allSolutions_eq`) and the Equation (8) leaf-extraction sum at `m = N` (`dfgsAllSolutionsLeafCost_bounds`, `dfgsAvgQueryCost_allSolutions_bounds`) are proved to satisfy the stated `O(√p · N)` bound.
  - In Equation (7), the expectation sum is indexed over the `p^k` blocks (`Fin (p ^ k)`), matching the surrounding text ("there are `p^k` blocks in total" and `E(X) = p^k (1 − p^{-k})^m`). The exact formula `E(x_i) = (1 − p^{-k})^m` is proved under independent uniform placement (`Fin m → Fin N`), and `card_occupiedBlocks_subset_le` confirms that in the without-replacement subset model the number of occupied blocks is deterministically at most `m`.
  - In Section 3.3.2, the failure-tolerance parameter `ν` (a manually chosen failure count bounded by `p`) is typed as `ν : ℕ`, under which `⌈ν / (k + 1)⌉ ≤ ν` holds unconditionally for every layer `k : ℕ`.
