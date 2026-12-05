# Blockchain in the Quantum World (`arXiv:2202.00224`)

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, equations (Equations (1)–(5)), algorithmic theorems, and cryptographic data-structure claims appearing in *Blockchain in the Quantum World* (`arXiv:2202.00224`), proved strictly under standard Lean axioms on canonical `Mathlib` and `CslibFrontier` carriers.

## Source & Attribution

- **Title**: *Blockchain in the Quantum World*
- **Author(s)**: Arman Rasoodl Faridi, Faraz Masood, Ali Haider Thabet Shamsan, Mohammad Luqman, Monir Yahya Salmony
- **Copyright**: Copyright © 2022 Arman Rasoodl Faridi, Faraz Masood, Ali Haider Thabet Shamsan, Mohammad Luqman, Monir Yahya Salmony (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.00224 (`arXiv:2202.00224`); DOI: https://doi.org/10.14569/IJACSA.2022.0130167
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

The source article is a Systematic Literature Review (SLR) of post-quantum blockchain literature. Its narrative literature counts, database tables, and qualitative taxonomy carry no mathematical theorem claims; every formalizable mathematical definition, numbered equation (Equations (1)–(5)), quantum-gate/algorithm statement, and cryptographic data-structure property in `paper.md` is formalized inside `namespace Papers.arxiv_2202_00224` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), directly reusing canonical `Mathlib` and `CslibFrontier` carriers.

## Modules

| Module | Mathematical Content |
| :--- | :--- |
| `Papers/arxiv_2202_00224/QuantumGates.lean` | Classical NAND non-reversibility, Toffoli gate reversibility & NAND simulation (`Cslib.Quantum.Gate.toffoli`), qubit computational basis & `2^n` dimension (Eqs. (1)–(2)), Hadamard matrix outer-product identity & printed Eq. (3) sign note (`Cslib.Quantum.Gate.hadamard`), and `n`-qubit uniform superposition (`Cslib.Quantum.hadamardTransform`). |
| `Papers/arxiv_2202_00224/ShorPeriodFinding.lean` | Modular exponentiation periodicity (Eq. (4)), minimal positive period `orderOf`, sharp GCD dichotomy, Shor's nontrivial factoring theorem, concrete `Z = 15` witness, and the `≥ 1/2` Shor-good unit density lower bound via `ZMod.unitsChineseRemainder`. |
| `Papers/arxiv_2202_00224/QuantumAlgorithms.lean` | 1:1 recalls of `Cslib.Quantum.grover_success`, `Cslib.Quantum.simonAlg_spec`, and `Cslib.Quantum.simon_separation`; `𝔽₂ⁿ` orthogonal complement uniqueness for Simon's algorithm; Born-rule probabilities; Bell-state entanglement, agreement certainty, and deterministic post-measurement collapse; wave-function collapse; pure vs. mixed density matrices; and trace-preserving Kraus quantum channels. |
| `Papers/arxiv_2202_00224/PostQuantumStructures.lean` | Integer lattices in `ℝᵐ` (Eq. (5), unique coordinates, shift periodicity, discreteness, full-rank `IsZLattice ℝ`, 2D witness), Merkle-tree tamper-evidence (`Cslib.Crypto.merkleRoot`), hash-linked blockchain tamper-evidence, and finite nonempty DAG source/sink existence (`Relation.Acyclic`, `Cslib.Complexity.Graph.IsDirAcyclic`). |
| `Papers/arxiv_2202_00224.lean` | Public umbrella module re-exporting all four submodules. |

## Source Correspondence

| Source Location (`paper.md`) | Lean Declaration(s) (`Papers.arxiv_2202_00224.*`) |
| :--- | :--- |
| §I, L19 (hash-linked blockchain tamper-evidence) | `Block`, `IsValidChain`, `validChain_eq_of_headHash_eq`, `validChain_witness` |
| §III.A.2, L151 (Merkle tree integrity) | `merkleRoot_ne_of_leaf_change` |
| §III.B, L173–176 (NAND non-reversibility; Toffoli gate & NAND simulation) | `nandBit`, `nandBit_not_injective`, `toffoliBit`, `toffoliBit_involutive`, `toffoliBit_bijective`, `toffoliBit_simulates_nand`, `toffoliMod2`, `toffoliMod2_involutive`, `toffoliMod2_bijective`, `toffoliMod2_simulates_nand`, `toffoli_gate_apply_ket`, `toffoli_gate_mul_self` |
| §III.B, L176–192, Eqs. (1)–(2) (qubit basis, superposition, `2^n` dimension) | `ketZero`, `ketOne`, `ketZero_apply`, `ketOne_apply`, `qubit_decomposition`, `qubit_decomposition_unique`, `ketPlus`, `norm_ketPlus`, `measureProb_ketPlus`, `finrank_qubits` |
| §III.B, L194–202, Eq. (3) (Hadamard matrix & `H^{⊗ n}` uniform superposition) | `hadamardOuterProduct`, `printedEq3RHS`, `hadamardMatrix_eq_outerProduct`, `printedEq3RHS_eq_neg_hadamard`, `printedEq3RHS_ne_hadamard`, `hadamard_unitary`, `hadamard_hermitian`, `hadamard_involutive`, `hadamardN`, `hadamardN_ket_zero_apply`, `measureProb_hadamardN_ket_singleton` |
| §III.B, L204–215, Eq. (4) (Shor's reduction & modular periodicity) | `modPowFunc`, `gcd_factor_or_coprime`, `not_dvd_and_not_coprime_example`, `modPowFunc_add_orderOf`, `modPowFunc_eq_iff_modEq`, `orderOf_is_minimal_period`, `shor_nontrivial_factors`, `shor_witness_15`, `IsShorGoodUnit`, `shor_good_units_at_least_half` |
| §III.B, L216–220 (Simon's & Grover's algorithms) | `grover_unstructured_search`, `simon_algorithm_correctness`, `simon_exponential_separation`, `simon_orthogonal_complement_unique_nonzero` |
| §III.B.1, L221–231 (Born rule, entanglement, collapse, pure/mixed states, channels) | `born_prob_singleton`, `born_prob_sum_eq_one`, `bell_not_prodState`, `bell_correlated_measurement`, `bell_anticorrelated_zero`, `bell_postMeasure_deterministic`, `bell_joint_single_outcome_ne_one`, `collapse_repeated_measurement_eq_one`, `krausChannel`, `krausChannel_posSemidef`, `krausChannel_trace`, `krausChannel_isDensityMatrix`, `pureState_idempotent`, `bell_reduced_state_mixed` |
| §III.B.4, L234–243, Eq. (5) (integer lattices in `ℝᵐ`) | `latticeOfBasis`, `mem_latticeOfBasis_iff`, `latticeOfBasis_coords_unique`, `latticeOfBasis_periodic`, `latticeOfBasis_discreteTopology`, `latticeOfBasis_isZLattice`, `latticeOfBasis_witness_2d` |
| §III.B.6, L248 (DAG source and sink existence) | `exists_source_and_sink_of_acyclic`, `exists_source_and_sink_of_isDirAcyclic`, `infinite_dag_no_source_no_sink` |

## Formalization Notes

Five minor typographical or phrasing discrepancies in `paper.md` (`arXiv:2202.00224`) were clarified and paired with compiling witnesses under standard Lean axioms:

1. **Equation (3) outer-product sign (`paper.md:199`)**: The printed outer-product sum writes `(1/√2) ∑_{a,b ∈ {0,1}} (-1)(-1)^{ab} |a⟩⟨b|`, whose extra leading factor `(-1)` evaluates to `-H` rather than `H`. We prove both the discrepancy (`printedEq3RHS_eq_neg_hadamard`, `printedEq3RHS_ne_hadamard`) and the repaired identity `hadamardMatrix_eq_outerProduct` for `(1/√2) ∑_{a,b} (-1)^{ab} |a⟩⟨b|`.
2. **Shor's GCD trichotomy and modulus notation (`paper.md:206`)**: Line 206 writes `f^M mod N = 1` where the composite modulus is denoted `Z`, and writes that if `f < Z` is not a factor of `Z` then `gcd(f, Z) = 1`. The literal wording fails for `(f, Z) = (6, 15)` (`not_dvd_and_not_coprime_example`, where `6 ∤ 15` yet `gcd(6, 15) = 3 ≠ 1`). We formalize the sharp dichotomy `gcd_factor_or_coprime` (either `1 < gcd(f, Z) < Z` already yields a nontrivial divisor of `Z`, or `Nat.Coprime f Z`) and prove `shor_nontrivial_factors` and `shor_good_units_at_least_half` consistently modulo `Z`.
3. **Shor vs. Simon period-finding domain (`paper.md:206, 216–218`)**: The survey prose attributes integer modular period finding `g(x + M) = g(x)` in Shor's algorithm to Simon's algorithm, whereas Simon's algorithm finds a hidden XOR period in `(𝔽₂ⁿ, +)` and Shor's algorithm uses the quantum Fourier transform over `ℤ/Qℤ`. We formalize both accurately: integer modular order-finding (`modPowFunc_add_orderOf`, `orderOf_is_minimal_period`, `shor_nontrivial_factors`) and Simon's XOR-period separation and `𝔽₂ⁿ` orthogonal-complement recovery (`simon_exponential_separation`, `simon_orthogonal_complement_unique_nonzero`).
4. **Entangled measurement probability wording (`paper.md:225`)**: Line 225 informally writes that for an entangled state `∑_v A_v |ψ_k^X, ψ_k^Y⟩`, the probability that `X` sees `ψ_k^X` and `Y` sees `ψ_k^Y` equals `1`. For the Bell state `|Φ⁺⟩ = (|00⟩ + |11⟩)/√2`, each individual joint outcome has probability `1/2 ≠ 1` (`bell_joint_single_outcome_ne_one`), while the total agreement probability `P(X = Y)` equals `1` (`bell_correlated_measurement`) and the post-measurement conditional state of `Y` given `X = b` is deterministically `|b⟩` (`bell_postMeasure_deterministic`).
5. **DAG source/sink finiteness hypothesis (`paper.md:248`)**: Line 248 states that every DAG begins with a node having no parents and ends with a node having no children. This requires finiteness and nonemptiness: the infinite acyclic chain `a → a + 1` on `ℤ` has neither a source nor a sink (`infinite_dag_no_source_no_sink`). We prove existence of both a source and a sink for every finite nonempty acyclic relation (`exists_source_and_sink_of_acyclic`) and nonempty `Cslib.Complexity.Graph.Graph` (`exists_source_and_sink_of_isDirAcyclic`).

## Upstream Declarations Reused

- **`CslibFrontier`**: `Cslib.Quantum.Qubits`, `Cslib.Quantum.Gate.toffoli`, `Cslib.Quantum.Gate.hadamard`, `Cslib.Quantum.Gate.hadamardMatrix`, `Cslib.Quantum.Gate.hadamardMatrix_mem_unitaryGroup`, `Cslib.Quantum.Gate.star_hadamardMatrix`, `Cslib.Quantum.Gate.hadamard_mul_self`, `Cslib.Quantum.PlacedGate.eval_ofPerm_ket`, `Cslib.Quantum.hadamardTransform`, `Cslib.Quantum.hadamardTransform_ket`, `Cslib.Quantum.ket`, `Cslib.Quantum.measureProb`, `Cslib.Quantum.bell`, `Cslib.Quantum.prodState`, `Cslib.Quantum.condState`, `Cslib.Quantum.postMeasure`, `Cslib.Quantum.IsDensityMatrix`, `Cslib.Quantum.pureState`, `Cslib.Quantum.partialTraceLeft`, `Cslib.Quantum.pureState_mul_self_of_norm_eq_one`, `Cslib.Quantum.grover_success`, `Cslib.Quantum.simonAlg_spec`, `Cslib.Quantum.simon_separation`, `ZMod.unitsChineseRemainder`, `Cslib.Crypto.merkleRoot`, `Cslib.Crypto.merklePath`, `Cslib.Crypto.merkleRootOfPath_merklePath`, `Cslib.Crypto.isCollision_extractMerkleCollision`, `Relation.Acyclic`, `Relation.Acyclic.exists_rank`, `Cslib.Complexity.Graph.IsDirAcyclic`, `Cslib.Complexity.Graph.exists_rank_of_isDirAcyclic`.
- **`Mathlib`**: `ZMod`, `orderOf`, `ZMod.isCyclic_units_of_prime_pow`, `EuclideanSpace`, `Matrix.unitaryGroup`, `Matrix.PosSemidef`, `Matrix.rank_transpose`, `Submodule.span`, `ZSpan.span_top`, `IsZLattice`, `DiscreteTopology`.
