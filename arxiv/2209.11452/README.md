# Formalization of *From String Detection to Orthogonal Vector Problem* (`arXiv:2209.11452`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yunhao Wang, Tianyuan Zheng, and Lior Horesh, *From String Detection to Orthogonal Vector Problem* (`arXiv:2209.11452`), verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *From String Detection to Orthogonal Vector Problem*
- **Author(s)**: Yunhao Wang, Tianyuan Zheng, Lior Horesh
- **Copyright**: Copyright © 2022 Yunhao Wang, Tianyuan Zheng, Lior Horesh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.11452 (`arXiv:2209.11452v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Upstream Carriers

All quantum states, gates, circuits, Born-rule measurements, Grover search bounds, and no-cloning results are built directly on canonical upstream definitions from `Mathlib` and `CslibFrontier`:

- `CslibFrontier.Computability.Circuit.Quantum.Basic` (`Cslib.Quantum.Qubits`, `Gate`, `PlacedGate`, `Circuit`, `Circuit.eval`, `Circuit.run`, `Gate.hadamard`, `Gate.not`, `Gate.ofInvolutive`)
- `CslibFrontier.Foundations.Quantum.Measurement` (`Cslib.Quantum.ket`, `measureProb`, `measure`)
- `CslibFrontier.Computability.QueryComplexity.Quantum.Grover` (`Cslib.Quantum.grover_success`, `run_grover_of_weight`)
- `CslibFrontier.Foundations.Quantum.NoCloning` (`Cslib.Quantum.not_exists_matrix_clone`, `inner_eq_zero_or_eq_of_unitary_clone`)
- `Mathlib.LinearAlgebra.UnitaryGroup` (`Matrix.unitaryGroup`)

Every compiled mathematical definition (Definitions 1–5), theorem (Theorem 1), step-by-step circuit derivation (Equations (1)–(16)), constant-depth proof, `k`-copy extension, superposition extension, and no-cloning obstruction in `main.tex` is formalized in `namespace Papers.arxiv_2209_11452` and re-exported by `Papers/arxiv_2209_11452.lean`. Figures 1(b), 2, 3, and 4(b) display empirical shot-noise simulator histograms; all exact analytical quantum states and theoretical Born-rule measurement probabilities underlying those experiments are proved formally. In Theorem 1, the cardinality hypothesis `|W| = |S \ W| = N / 4` (with `N = 2^n`) is stated in exact integer arithmetic (`4 * W.card = 2 ^ n`, `4 * (S \ W).card = 2 ^ n`), and the `{0, 2/N}` probability dichotomy is proved for all `T : ℕ` (generalizing `T ≥ 2`).

## Modules

- `Papers/arxiv_2209_11452/Defs.lean`: Phase/controlled-Z/multi-controlled-Z/`c-SWAP` gates, global `X^{\otimes n}` and `H^{\otimes n}` evaluation formulas, Grover diffuser circuit identity (`H^{\otimes n} X^{\otimes n} C^{n-1}Z X^{\otimes n} H^{\otimes n} = -(2|s⟩⟨s| - I)`), parallel circuit depth (`IsParallelLayer`, `HasDepth`, wire-count lower bound), and Definitions 1–5.
- `Papers/arxiv_2209_11452/StringDetection.lean`: Upstream Grover search guarantees (§2), general 1-iteration multi-winner Grover amplitudes, naive 4-qubit `CZ` failure analysis (Fig. 1), exact verification of Equations (1)–(6) for 4-qubit 2-winner String Detection (`0110`, `1101`), 3- and 4-winner cases (Fig. 2), and 5-qubit `MCMT` ancilla phase kickback (Fig. 5).
- `Papers/arxiv_2209_11452/ModifiedGSA.lean`: `c-SWAP` matrix (Eq. (7)), SWAP test output state (Eq. (8)) and control-qubit measurement probability `(1 - |⟨ψ|φ⟩|²)/2`, 2-qubit OVP under GSA derivation (Eqs. (9)–(13)), non-unitarity and impossibility of single-qubit amplification `U_f`, 6-iteration Modified GSA cycle and Ventura–Martinez invariance (§4.2.2), **Main Theorem 1**, and an unconditional non-degenerate `n = 3` joint-hypothesis witness.
- `Papers/arxiv_2209_11452/OnesComplement.lean`: `2n`-qubit constant-depth Quantum One's Complement circuit (`oneCompCircuit`), deterministic correctness, exact constant parallel depth `3` (upper and lower bounds independent of `n`), 3-qubit step-by-step Equations (14)–(16), `k`-copy extension of depth `k + 2`, arbitrary reference-register superposition probabilities (including the 50/50 Fig. 4 case), and Wootters–Zurek no-cloning obstructions (§5).
- `Papers/arxiv_2209_11452.lean`: Public re-export umbrella for the paper.

## Correspondence with `main.tex`

| Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2209_11452.*`) |
| :--- | :--- |
| Definition 1 (`def:search_prob`, L64–66) & §2 GSA (L68–70) | `IsUnstructuredSearchWinner`, `phaseOracleOp`, `grover_unstructured_search_success`, `grover_multi_winner_amplitudes` |
| Definition 2 (`def:sdp`, L77–80) & multi-winner extension (L82) | `IsTopMeasurement`, `IsStrictTopMeasurement`, `SolvesStringDetection`, `SolvesMultiStringDetection`, `groverOneStepCircuit_solvesStringDetection`, `groverOneStepCircuit_solvesMultiStringDetection` |
| Definition 3 (`def:ovp_1`, L89–91) | `binDot`, `AreOrthogonalBinVec`, `encodeTwoBitQubit`, `inner_encodeTwoBitQubit_eq_zero_iff`, `IsBasicOVPSolution` |
| §4.1 Naive 4-qubit SDP circuit (L106–125, Fig. 1) | `naive4QubitSDPCircuit`, `naive4QubitSDP_eval`, `naive4QubitSDP_measureProb`, `not_solvesStringDetection_naive4QubitSDP` |
| §4.1 4-qubit 2-winner circuit, Eqs. (1)–(6) (L156–212) | `sdp4Stage0_eq`–`sdp4Stage6_eq`, `sdp4TwoWinnerCircuit_run_eq`, `sdp4TwoWinnerCircuit_measureProb`, `sdp4TwoWinnerCircuit_solves`, `sdp4SingleWinner_witness`, `sdp4ThreeAndFourWinners_solves` |
| §4.1 5-qubit `MCMT` + ancilla kickback (L127, Fig. 5 L454–459) | `mcmtOracleGate`, `placedMcmtOracle`, `mcmt_ancilla_kickback` |
| §4.2.1 `c-SWAP` & SWAP test, Eqs. (7)–(8) (L217–238) | `cswap`, `cswap_matrix_apply`, `swapTestCircuit`, `swapTest_eval`, `swapTest_control_one_prob`, `swapTest_control_one_prob_orthogonal`, `swapTest_control_one_prob_eq` |
| §4.2.1 2-qubit OVP under GSA, Eqs. (9)–(13) (L256–288) | `ovp2Stage2_eq`–`ovp2Stage5_eq`, `ovp2Diffuser_eq_groverDiffuserOp`, `ovp2Stage5_measureProb` |
| §4.2.1 Non-unitarity of `U_f` (L290–320) | `unnormalized_amplification_unique`, `ufMatrix_not_unitary`, `unnormalized_amplification_ketPlus_ne`, `normalized_amplification_unique`, `ufNormalizedMatrix_not_unitary`, `not_exists_unitary_ketPlus_to_ketOne` |
| §4.2.2 6-iteration example & Ventura–Martinez (L325–348) | `modifiedGSA_example_cycle`, `venturaMartinez_step_fixes_iter1` |
| Definition 4 (`modified_gsa`, L350–365) | `modifiedGSAStep`, `modifiedGSA`, `modifiedGSAStep_apply_mem`, `modifiedGSAStep_apply_notMem`, `modifiedGSAStep_eq_diffuser_oracle`, `norm_modifiedGSA` |
| **Theorem 1** (L368–374) | `modifiedGSA_marked_prob_eq_zero_or_two_div_pow`, `modifiedGSA_total_marked_prob_eq_zero_or_half`, `modifiedGSA_symState_mod6`, `modifiedGSA_symState_periodic6`, `modifiedGSA_theorem_nonvacuity` |
| Definition 5 (`def:one_comp`, L380–382) | `onesComplement`, `areOrthogonalBinVec_onesComplement`, `SolvesQuantumOnesComplement` |
| §4.2.3 Constant-depth circuit & Eqs. (14)–(16) (L386–411, Fig. 7) | `oneCompCircuit`, `oneCompCircuit_run_eq`, `oneCompCircuit_solves`, `oneCompCircuit_hasDepth_three`, `oneCompCircuit_depth_ge_three`, `oneComp3_stage1_eq`–`oneComp3_stage3_eq` |
| §4.2.3 `k`-copy extension (L411) | `oneCompCopiesCircuit`, `oneCompCopiesCircuit_run_eq`, `oneCompCopiesCircuit_hasDepth` |
| §4.2.3 Superposition reference register (L413–417, Fig. 4) | `oneCompCircuit_eval_superposition`, `oneCompCircuit_superposition_measureProb`, `oneComp3_mixed_reference_probs` |
| §5 No-cloning obstruction (L442) | `ovp_no_universal_cloner`, `ovp_no_unitary_cloning_basis_and_superposition` |

## Formalization Notes

1. **Normalization factor in the single-qubit amplification system (`main.tex:293-320`, `arXiv:2209.11452`)**: In Section 4.2.1, the text asks for a gate `U_f` satisfying `U_f |+⟩ = |1⟩` and `U_f |0⟩ = |0⟩` (where `|+⟩ = (1/√2)(|0⟩ + |1⟩)`), while the displayed linear system omits the `1/√2` factor on `|+⟩` and solves `U_f (1, 1)^T = (0, 1)^T`, `U_f (1, 0)^T = (1, 0)^T` to obtain `U_f = [[1, -1], [0, 1]]`. As witnessed by `Papers.arxiv_2209_11452.unnormalized_amplification_ketPlus_ne`, `[[1, -1], [0, 1]]` maps the normalized state `|+⟩` to `(1/√2)|1⟩` rather than `|1⟩`, whereas the normalized system has the unique solution `[[1, -1], [0, √2]]` (`normalized_amplification_unique`). Both matrices fail to be unitary (`ufMatrix_not_unitary`, `ufNormalizedMatrix_not_unitary`), and the intended conclusion holds unconditionally for arbitrary complex phases (`not_exists_unitary_ketPlus_to_ketOne`): no `2 × 2` unitary matrix can map `|0⟩ ↦ c₀|0⟩` and `|+⟩ ↦ c₁|1⟩`.
2. **Terminology clarification on the 4-qubit 2-winner measurement probability (`main.tex:212`, `arXiv:2209.11452`)**: Equation (6) (`main.tex:206`) gives the exact amplitude `-5/8` on each winner state `|0110⟩` and `|1101⟩` (`Papers.arxiv_2209_11452.sdp4Stage6_eq`), and the prose on line 212 refers to the resulting theoretical value `≈ 0.39` as an "amplitude"; this numerical value is the Born-rule measurement probability `(-5/8)² = 25/64 = 0.390625` (`Papers.arxiv_2209_11452.sdp4TwoWinnerCircuit_measureProb`).
