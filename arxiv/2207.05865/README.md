# Universal Expressiveness of Variational Quantum Classifiers and Quantum Kernels for Support Vector Machines (`arXiv:2207.05865`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jonas Jäger and Roman V. Krems, *"Universal expressiveness of variational
quantum classifiers and quantum kernels for support vector machines"* (`arXiv:2207.05865`,
DOI `10.1038/s41467-023-36144-5`).

All definitions, theorems, and proofs live in `namespace Papers.arxiv_2207_05865` and are
verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *Universal expressiveness of variational quantum classifiers and quantum kernels for support vector machines*
- **Author(s)**: Jonas Jäger, Roman V. Krems
- **Copyright**: Copyright © 2022 Jonas Jäger, Roman V. Krems (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.05865v2 (`arXiv:2207.05865v2`); DOI: https://doi.org/10.1038/s41467-023-36144-5
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all mathematical definitions, constructions, and theorems of
`arXiv:2207.05865` on canonical `Mathlib` and `Cslib`/`CslibFrontier` carriers (`Qubits`,
`unitaryGroup`, `Circuit`, `UniformCircuitFamily`, `PromiseProblem`, `BQP`,
`ComputableInPolyTime`):

- **`k`-Forrelation and `odd-k`-Forrelation (`Defs.lean`)**: the real Forrelation quantity `Φ`,
  quantum circuit unitary `U_F`, multi-hot monomial encoding (`MultiHotInstance`, `encMultiHot`),
  promise problems `kForrelationPromise`, `explicitKForrelation`, `explicitOddKForrelation`, and
  the complexity class `PromiseBQP` (`PromiseBQPComplete`, `ofSet_mem_PromiseBQP_iff`).
- **Quantum Circuit Gadgets & Training Data (`Gadgets.lean`, `TrainingData.lean`)**: diagonal
  `Z`/`CZ`/`CCZ` unitaries, the two-qubit gadget `H^{⊗2} CZ H^{⊗2} CZ H^{⊗2} CZ H^{⊗2} = SWAP · H^{⊗2}`,
  even-`n` odd-`k` padding, ancilla-padding analysis for odd `n` and even `k`, explicit `x⁺` and
  `x⁻_j` training samples, and the `3 × 3` running example.
- **VQC, QSVM, and Fixed Polynomial-Size Ansatz (`Classifiers.lean`, `FixedAnsatz.lean`)**: VQC
  classification of `k`-Forrelation and `odd-k`-Forrelation, quantum kernel positive
  semidefiniteness, SVM dual optimality, counterexamples to the `m = 2` QSVM reduction step, the
  repaired `m = 3` QSVM proof, and exact realization of `U_{F(x)}` by a fixed ansatz of at most
  `k * n ^ 3` multi-controlled phase gates.
- **Unconditional `PromiseBQP`-Completeness & Universal Expressiveness (`CircuitUncompute.lean`,
  `HardnessCompilation.lean`, `ForrelationEvalCircuit.lean`, `PromiseBQPCompleteness.lean`)**:
  exact polynomial-time compilation of arbitrary `Cslib.Quantum` circuits into restricted
  `odd-k`-Forrelation instances (`phi = acceptProb`), polynomial-time uniform evaluation circuit
  family (`forrelationEvalFamily`, `acceptProb = phi ^ 2`), Theorems 1 and 2
  (`explicitOddKForrelation_promiseBQPComplete`, `explicitKForrelation_promiseBQPComplete`), and
  universal expressiveness of VQC and the repaired `m = 3` QSVM for all `BQP` decision problems.

## Source-to-Lean Mapping

| Source Location (`main.tex`) | Mathematical Statement | Lean Declaration(s) |
| :--- | :--- | :--- |
| `main.tex:276-295, 533-560` | `2`-Forrelation, `k`-Forrelation `Φ`, circuit `U_F`, multi-hot encoding, `k`-Forrelation promise problem | `forrelation₂`, `forrelation`, `forrelationUnitary`, `forrelationUnitary_apply_zero`, `MultiHotInstance`, `encMultiHot`, `kForrelationPromise`, `explicitKForrelation`, `explicitOddKForrelation`, `exampleMultiHot3x3_flatBits` |
| `main.tex:303-306, 578-581` | **Theorem 1 (`odd-k`-Forrelation)**: explicit restricted `k`-Forrelation remains `PromiseBQP`-complete for odd `k ≥ 3` | `explicitOddKForrelation_promiseBQPComplete` (`PromiseBQPCompleteness.lean`) |
| `main.tex:564-569` | **Theorem 2 (`PromiseBQP`-completeness)**: explicit restricted `k`-Forrelation is `PromiseBQP`-complete | `explicitKForrelation_promiseBQPComplete` (`PromiseBQPCompleteness.lean`) |
| `main.tex:319-328` | Explicit training samples `x⁺` (`U_{F(x⁺)} |0^n⟩ = |0^n⟩`) and `x⁻_j` (`U_{F(x⁻_j)} |0^n⟩ = |e_j⟩`) | `posTrainingSample_featureState`, `posTrainingSample_mem_yes`, `negTrainingSample_featureState`, `negTrainingSample_mem_no`, `negTrainingSample_inner_eq_zero` |
| `main.tex:336-381` | Universal expressiveness of VQC (`W = I`, `M_{+1} = |0^n⟩⟨0^n|`, `b ∈ (7/25, 4999/5000)`) | `vqcProb_forrelation`, `vqc_solves_kForrelation`, `vqc_solves_explicitKForrelation`, `vqc_solves_explicitOddKForrelation`, `vqc_universal_expressiveness_BQP` |
| `main.tex:384-446` | Universal expressiveness of QSVM (repaired `m = 3` training set; `m = 2` counterexamples noted below) | `quantumKernel_posSemidef`, `qsvm_three_sample_kernel_matrix`, `qsvm_three_sample_dual_unique_opt`, `qsvm_three_sample_solves_explicitOddKForrelation`, `qsvm_universal_expressiveness_BQP` |
| `main.tex:449-464` | Fixed ansatz with `C(n, 1) + C(n, 2) + C(n, 3) ≤ n^3` gates per layer (`O(k n^3)` total) | `ansatzAngle_eq_ite`, `card_fixedAnsatzSubsets`, `fixedAnsatz_gateCount_le`, `fixedAnsatzCircuit_eq_unitary` |
| `main.tex:589-597` | Two-qubit `H-CZ-H-CZ-H-CZ-H = SWAP · H^{⊗2}` gadget & even-`n` odd-`k` padding | `hadamard_cz_gadget_eq_swap_hadamard`, `hadamard_cz_gadget_two_qubits`, `evenQubitOddKPad_phi` |
| `main.tex:203, 471, 541` | `BQP ⊆ PromiseBQP` and joint non-vacuity witnesses | `ofSet_mem_PromiseBQP_iff`, `vqc_solves_witness`, `qsvm_three_sample_witness`, `universal_expressiveness_BQP_witness` |

## Formalization Notes

During formalization of `arXiv:2207.05865` (`main.tex`), three
mathematical discrepancies in intermediate proof steps or conventions were identified. All three
are repairable without altering the main theorems; each is documented with compiling counterexample
theorems and repaired proofs under standard Lean axioms:

1. **QSVM `m = 2` reduction step (`main.tex:407-446`) and `m = 3` repair (`Classifiers.lean`,
   `PromiseBQPCompleteness.lean`)**:
   In the QSVM proof (`main.tex:437`), from `|⟨0^n | U_{F(s)} | 0^n⟩|² ≤ 1 / 10000` the text infers
   `|⟨z | U_{F(s)} | 0^n⟩|² ≥ 9999 / 10000` for the single fixed training basis vector `z ≠ 0^n`.
   On `n ≥ 3` qubits, probability mass off `|0^n⟩` can concentrate on another basis state `z' ≠ z`,
   yielding `|⟨z | U_{F(s)} | 0^n⟩|² = 0` on a negative instance
   (`Papers.arxiv_2207_05865.qsvm_two_sample_line437_counterexample`). Moreover, on `n = 3` qubits
   with `k = 7`, for every wire choice `j : Fin 3` of the negative sample `x⁻_j`, no parameters
   `(α, b) ∈ ℝ²` linearly separate `explicitOddKForrelation` using only `{x⁺, x⁻_j}`
   (`Papers.arxiv_2207_05865.qsvm_two_sample_no_separator`).
   **Repair**: Adding one additional negative training sample (`m = 3`, using
   `{(x⁺, +1), (x⁻_0, -1), (x⁻_1, -1)}` with orthogonal basis states `|0^n⟩, |e_0⟩, |e_1⟩`) gives
   identity kernel matrix `K = I₃` (`qsvm_three_sample_kernel_matrix`), unique SVM dual optimum
   `α* = (s*, s*/2, s*/2)` with `s* = min (4/3) C` (`qsvm_three_sample_dual_unique_opt`), and exact
   classification of `explicitKForrelation` and `explicitOddKForrelation` for every `C > 0` and
   every bias `b ∈ (-s*/25, -s*/10000)` (`qsvm_three_sample_solves_explicitKForrelation`,
   `qsvm_three_sample_solves_explicitOddKForrelation`, `qsvm_universal_expressiveness_BQP`,
   witnessed by `qsvm_three_sample_witness`).

2. **Theorem 1 proof for odd `n` and even `k` (`main.tex:584, 587, 597`) (`TrainingData.lean`,
   `HardnessCompilation.lean`, `PromiseBQPCompleteness.lean`)**:
   For even `n = 2m`, appending `4 m - 1` functions via the pairwise `H-CZ-H-CZ-H-CZ-H` gadget
   preserves `Φ` identically (`Papers.arxiv_2207_05865.evenQubitOddKPad_phi`). However, for odd
   `n = 2m - 1` and even `k`, introducing an ancilla qubit initialized in `|0⟩` and applying the
   circuit to `n + 1 = 2m` qubits introduces `k + 1` (odd) Hadamard gates on the ancilla before
   the final gadget, leaving the ancilla in `|+⟩` rather than `|0⟩` and scaling `Φ` by `1 / √2`
   (`Papers.arxiv_2207_05865.ancillaOddKPad_phi`). On `n = 3, k = 4`, this sends a yes-instance
   with `Φ = 1 / √2 ≥ 3 / 5` to `1 / 2 < 3 / 5`
   (`Papers.arxiv_2207_05865.oddN_evenK_ancilla_counterexample`), and in general no odd-`k'`
   instance can preserve an irrational nonzero `Φ` of an odd-`n`, even-`k` instance because the
   former is dyadic rational while the latter is an odd-integer multiple of `1 / √2`
   (`Papers.arxiv_2207_05865.forrelation_odd_n_even_k_ne_odd_k`).
   **Repair**: Theorem 1 itself (`PromiseBQP`-completeness of `explicitOddKForrelation`) is
   unconditionally true and is proved directly by compiling any amplified `PromiseBQP` quantum
   circuit into a restricted `odd-k`-Forrelation instance with `Φ = acceptProb`
   (`CircuitUncompute.lean`, `HardnessCompilation.lean`, `PromiseBQPCompleteness.lean`).

3. **VQC intermediate threshold sign (`main.tex:367`) and fixed-ansatz phase gate (`main.tex:454`)
   (`Classifiers.lean`, `FixedAnsatz.lean`)**:
   - At `main.tex:367`, the intermediate bound reads `b > -7/25`, whereas `9/25 > (1 - b)/2` is
     equivalent to `b > 7/25` (`Papers.arxiv_2207_05865.vqc_line367_threshold_iff`,
     `vqc_line367_counterexample`); the final interval `b ∈ (7/25, 4999/5000)` at `main.tex:377`
     is unaffected and verified in `vqc_solves_kForrelation`.
   - At `main.tex:454`, the symmetric controlled `Z`-axis gate equal to `I` at `λ = 0` and
     `(controlled-)Z` at `λ = π` is the diagonal phase-shift gate `P(λ) = diag(1, e^{iλ})`
     (`multiControlledPhase`), rather than the Bloch rotation `exp(-i λ Z / 2)` whose controlled
     version at `λ = π` introduces a `-i` phase on `|10⟩`
     (`Papers.arxiv_2207_05865.blochControlledRz_pi_ne_diagCZ`).

## Module Index

- [`Papers/arxiv_2207_05865.lean`](Papers/arxiv_2207_05865/) — top-level re-export umbrella
- [`Papers/arxiv_2207_05865/Defs.lean`](Papers/arxiv_2207_05865/Defs.lean) — Forrelation, multi-hot instances, `PromiseBQP`
- [`Papers/arxiv_2207_05865/Gadgets.lean`](Papers/arxiv_2207_05865/Gadgets.lean) — `Z`/`CZ`/`CCZ`, `SWAP`, `H-CZ` gadget
- [`Papers/arxiv_2207_05865/TrainingData.lean`](Papers/arxiv_2207_05865/TrainingData.lean) — padding, `x⁺`/`x⁻_j` samples, counterexamples
- [`Papers/arxiv_2207_05865/Classifiers.lean`](Papers/arxiv_2207_05865/Classifiers.lean) — VQC, QSVM, `m = 2` counterexamples, `m = 3` repair
- [`Papers/arxiv_2207_05865/FixedAnsatz.lean`](Papers/arxiv_2207_05865/FixedAnsatz.lean) — polynomial-size fixed ansatz circuit
- [`Papers/arxiv_2207_05865/CircuitUncompute.lean`](Papers/arxiv_2207_05865/CircuitUncompute.lean) — reverse-circuit adjoint & uncomputation
- [`Papers/arxiv_2207_05865/HardnessCompilation.lean`](Papers/arxiv_2207_05865/HardnessCompilation.lean) — circuit-to-`odd-k`-Forrelation compiler
- [`Papers/arxiv_2207_05865/ForrelationEvalCircuit.lean`](Papers/arxiv_2207_05865/ForrelationEvalCircuit.lean) — uniform Forrelation evaluation circuit
- [`Papers/arxiv_2207_05865/PromiseBQPCompleteness.lean`](Papers/arxiv_2207_05865/PromiseBQPCompleteness.lean) — Theorems 1–2 & BQP universal expressiveness
