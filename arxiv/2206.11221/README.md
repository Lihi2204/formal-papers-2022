# Quantum Algorithm for Learning Secret Strings (`arXiv:2206.11221`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory from *Quantum algorithm for learning secret
strings and its experimental demonstration* by Yongzhen Xu, Shihao Zhang, and Lvzhou Li,
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Quantum algorithm for learning secret strings and its experimental demonstration*
- **Author(s)**: Yongzhen Xu, Shihao Zhang, Lvzhou Li
- **Copyright**: Copyright © 2022 Yongzhen Xu, Shihao Zhang, Lvzhou Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.11221 (`arXiv:2206.11221v1`); DOI: https://doi.org/10.1016/j.physa.2022.128372
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Conventions

- **Mathematical coverage**: All mathematical definitions, algorithms, query-complexity bounds,
  quantum-circuit identities, and explicit small-instance oracle characterizations in
  `arXiv:2206.11221` (Sections 1–2 and Supplementary Material A–B) are formally proved under
  standard Lean axioms with zero `sorry`.
- **Empirical data scope**: Section 3 and the Supplementary Material also report physical
  experimental measurements on IBM Q superconducting processors (such as hardware calibration
  parameters and observed output frequencies — $85.3\%$ average success rate for $n = 2$ and
  $82.5\%$ for $n = 3$). Those physical measurements are empirical data rather than mathematical
  theorems and are outside the scope of formal proof.
- **Indexing convention**: Bit strings of length $n$ are represented by `Cslib.BitString n`
  (`Fin n → Bool`) with 0-based indices `0, ..., n - 1` corresponding to $x_1, \dots, x_n$ in
  the paper; query indices `q : Fin n` correspond to $q \in \{0, \dots, n - 1\}$, and the
  `t = Nat.clog 2 n`-qubit query register encodes integers in big-endian binary via `bitEncode`
  and `bitDecode`.

## Module Structure

- `Papers/arxiv_2206_11221.lean` — Top-level umbrella exporting all five submodules.
- `Papers/arxiv_2206_11221/Defs.lean` — Longest common prefix `lcp` ($K(s, x)$), LCP oracle
  `lcpOracle` ($f_s(q, x)$) and its natural-number extension `lcpOracleNat`, decision-tree
  learning predicates (`LearnsSecret`, `avgQueries`, `externalPathLength`, `avgLeafDepth`), and
  big-endian binary register encoding (`bitEncode`, `bitDecode`).
- `Papers/arxiv_2206_11221/Classical.lean` — Deterministic learning procedure (Algorithm 1),
  exact decision-tree implementation, Knuth's external path length lower bound, Kraft inequality
  for injective decision trees, and Theorem 1 (classical worst-case and average query complexity).
- `Papers/arxiv_2206_11221/QuantumOracle.lean` — Multi-qubit tensor states and wire embeddings,
  bit-flip oracle `bitFlipOracle` (built via `Cslib.Quantum.xorQuery`), diagonal phase oracle
  `phaseOracleGate` / `phaseOraclePlaced`, `|−⟩` ancilla and phase kickback, 2-qubit operator
  `diffuserR` ($R$), `X`-only `q`-register update circuits, and secret-independent
  `OracleProgram` circuits.
- `Papers/arxiv_2206_11221/QuantumAlgorithm.lean` — 1-query two-bit learning subroutine `M_i`
  and Lemma 1 (both phase-oracle and bit-flip-oracle models), odd-$n$ classical last-bit recovery
  (Eq. (17)), Theorem 2 (`⌈n / 2⌉` quantum queries for even, odd-hybrid,
  and unified pure-quantum models), and the 2× quantum speedup over Theorem 1.
- `Papers/arxiv_2206_11221/Circuits.lean` — Single-qubit native gates (`rotZ`, `sqrtX`), exact
  2-qubit synthesis `R = (H ⊗ I)(Z ⊗ X) CNOT (H ⊗ I)`, hardware compilation identities
  (`R_Z(π/2) √X R_Z(π/2) = e^{-iπ/4} H` and the 4-CNOT linear-chain bridge), circuit
  optimization identities (Eq. (19)), and explicit diagonal characterizations
  and noise-tolerance verification for the $n = 2$ and $n = 3$ instances (Supplementary
  Material A–B).

## Main Formalized Results

All declarations live in `namespace Papers.arxiv_2206_11221`.

| Paper Reference (`arXiv:2206.11221`) | Lean Declaration(s) |
| :--- | :--- |
| Eq. (2) ($K(s, x)$) & Eq. (1) ($f_s(q, x)$) | `lcp`, `lcpOracle`, `lcpOracleNat` (`Defs.lean`) |
| Algorithm 1 (Section 2.2) | `classicalAlgo`, `classicalLearnTree`, `classicalAlgo_correct`, `classicalLearnTree_learns`, `eval_classicalLearnTree_eq_classicalAlgo` (`Classical.lean`) |
| External Path Length bound (Section 2.2, Knuth) | `leafCount_mul_le_externalPathLength_add_pow`, `externalPathLength_ge_knuth`, `kraft_sum_le_one_of_injOn` (`Classical.lean`) |
| **Theorem 1** (Section 2.2): $n$ classical queries (worst & average) | `theorem1_upper`, `theorem1_lower_worst`, `theorem1_lower_worst_cost`, `theorem1_lower_avg`, `theorem1`, `theorem1_nonvacuous_n3` (`Classical.lean`) |
| Bit-flip oracle `O_s` (Eq. (3)), phase oracle (Eqs. (6), (18)), phase kickback | `bitFlipOracle`, `phaseOracleGate`, `phaseOraclePlaced`, `minusKet`, `bitFlipOracle_phase_kickback` (`QuantumOracle.lean`) |
| Operator $R$ (Eqs. (7), (11)–(12)) | `diffuserRMatrix`, `diffuserR`, `diffuserR_mul_self`, `diffuserR_transform` (`QuantumOracle.lean`) |
| **Lemma 1** (Section 2.3, Eq. (8)): subroutine $M_i$ learns $(s_{2i-1}, s_{2i})$ in 1 query | `subroutinePhaseCircuit`, `lemma_Mi`, `subroutineOracleProgram`, `lemma_Mi_bitFlip` (`QuantumAlgorithm.lean`) |
| Odd-$n$ final bit recovery (Eq. (17)) | `oddLastBitRecover`, `oddLastBitRecover_correct` (`QuantumAlgorithm.lean`) |
| **Theorem 2** (Section 2.3): $\lceil n / 2 \rceil$ quantum queries & 2× speedup | `quantumLearnProgram`, `theorem2_even`, `theorem2_odd_hybrid`, `theorem2`, `quantum_double_speedup`, `theorem2_nonvacuous_n2_n3` (`QuantumAlgorithm.lean`) |
| Native gates (Table 1) & synthesis $R = (H \otimes I)(Z \otimes X)\mathrm{CNOT}(H \otimes I)$ (Section 2.4, Fig. 3(b)) | `rotZ`, `sqrtX`, `sqrtX_mul_self`, `diffuserRCircuit`, `diffuserRCircuit_matrix_eq` (`Circuits.lean`) |
| Compilation & optimization identities (Section 2.4, Fig. 4(b), Eq. (19)) | `hadamard_eq_phase_rotZ_sqrtX_rotZ`, `cnot_bridge_four`, `rotZ_mul`, `cnot_mul_self`, `cnot_comm_rotZ_control`, `cnot_rotZ_target_comm` (`Circuits.lean`) |
| $n = 2$ & $n = 3$ phase-oracle diagonals & noise tolerance (Figs. 3, 6, S1, S3; Supp. A–B) | `phaseOracleDiagList`, `phaseOracle_n2_diag`, `phaseOracle_n3_indep_last_bit`, `phaseOracle_n3_diag`, `suppB_n3_noise_tolerant` (`Circuits.lean`) |

## Upstream Library Reuse

This formalization builds directly on canonical types and theorems from `Cslib`,
`CslibFrontier`, and `Mathlib`:

- `Cslib.Foundations.Data.BitString` (`Cslib.BitString`, `Cslib.BitString.append`,
  `Cslib.BitString.fstBits`, `Cslib.BitString.sndBits`, `Cslib.BitString.binaryValue`)
- `CslibFrontier.Computability.DecisionTree.{Basic,Cost,Leaves}` (`Cslib.DecisionTree`,
  `DecisionTree.eval`, `DecisionTree.depth`, `DecisionTree.cost`, `DecisionTree.leafCount`,
  `DecisionTree.card_image_eval_le_leafCount`, `DecisionTree.leafCount_le_two_pow_depth`)
- `CslibFrontier.Computability.Circuit.Quantum.{Basic,GateMatrix,PhaseGates,Parallel,Oracle.Basic}`
  (`Cslib.Quantum.Qubits`, `Gate`, `PlacedGate`, `Circuit`, `Circuit.eval`, `Circuit.matrix`,
  `Circuit.mapWires`, `unitaryEquiv`, `ket`, `measureProb`, `Gate.hadamard`, `Gate.not`,
  `Gate.pauliZ`, `Gate.cnot`, `xorQuery`, `AgreeOff`)
- `Mathlib` (`Matrix.unitaryGroup`, `EuclideanSpace`, `Real.logb`, `Nat.clog`, `Finset`, `List`)
