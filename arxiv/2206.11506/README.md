# Quantum Approximation of Normalized Schatten Norms and Applications to Learning

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Yiyou Chen, Hideyuki Miyahara, Louis-S. Bouchard, and
Vwani Roychowdhury, *Quantum Approximation of Normalized Schatten Norms and Applications to
Learning* (`arXiv:2206.11506`, DOI: `10.1103/PhysRevA.106.052409`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Quantum Approximation of Normalized Schatten Norms and Applications to Learning*
- **Author(s)**: Yiyou Chen, Hideyuki Miyahara, Louis-S. Bouchard, Vwani Roychowdhury
- **Copyright**: Copyright © 2022 Yiyou Chen, Hideyuki Miyahara, Louis-S. Bouchard, Vwani Roychowdhury (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.11506 (`arXiv:2206.11506v1`); DOI: https://doi.org/10.1103/PhysRevA.106.052409
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live in `namespace Papers.arxiv_2206_11506` and are exported through
`Papers/arxiv_2206_11506.lean`:

- **`Papers/arxiv_2206_11506/Defs.lean`**: Normalized Schatten `p`-norms (`normalizedSchattenNorm`),
  mixed quantum operations (`MixedQuantumOp`), pure-state fidelity (`pureStateFidelity`), uniform
  pure-state sphere measure (`uniformPureStateMeasure`), pure-state `(ε, δ)`-similarity
  (`IsPureStateSimilar`, `IsMixedPureStateSimilar`), `Uni[-π, π]` (`uniformPiMeasure`,
  `iidUniformPiMeasure`), and i.i.d. real/complex Chernoff-Hoeffding inequalities.
- **`Papers/arxiv_2206_11506/TraceSampling.lean`**: Lacunary trigonometric sampling vector `x(θ)`
  (`lacunaryFreq`, `samplingVecReal`, `samplingVec`), Lemma 1, classical trace estimator and
  Theorem 1, Appendix A square-root error propagation, and Theorem 2.
- **`Papers/arxiv_2206_11506/QuantumCircuits.lean`**: Canonical `Qubits n ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (2 ^ n))`
  bridge, `R_y(α)` / `S†` / controlled-`V` gates, Tables 1–3 Hadamard test circuits, Equations
  (3)–(4), depth-1 sampling circuit `S(θ)` (Equation (5), Table 4), and Table 5 measurement
  circuit.
- **`Papers/arxiv_2206_11506/QuantumEstimation.lean`**: Hadamard-test measurement complexity
  (Lemma 2), mixed-operation measurement complexity (Lemma 3), Equation (6)
  estimator, and Theorem 3.
- **`Papers/arxiv_2206_11506/Similarity.lean`**: Chebyshev-Cantelli inequality, Lemma 4,
  Lemma 5, explicit counterexample to the literal factor-`2` concentration
  step in the proof of Theorem 4, and the sharp factor-`8` repaired Theorem 4.
- **`Papers/arxiv_2206_11506/CircuitLearning.lean`**: Algorithm 1 circuit learning objective,
  Table 6 circuit, central finite-difference gradient convergence, square-root unitary learning
  objective, and non-degenerate intended-domain joint-hypothesis witnesses.

## Upstream Carriers Reused

- **`PaperLib.LinearAlgebra.Matrix.OrderedSVD.Basic`**: `Matrix.OrderedSVD.singVal`,
  `Matrix.OrderedSVD.schattenNorm`, `Matrix.OrderedSVD.spectralOpNorm`.
- **`TauCeti.Analysis.Matrix.Normal`**: `Matrix.exists_mem_unitaryGroup_star_mul_mul_eq_diagonal`.
- **`TauCeti.Probability.Distributions.Uniform.Sphere.{Basic, Moments}`**:
  `TauCeti.Probability.uniformSphereMeasure` and
  `TauCeti.Probability.integral_inner_mul_inner_uniformSphereMeasure`.
- **`CslibFrontier.Computability.Circuit.Quantum.Basic`** &
  **`CslibFrontier.Foundations.Quantum.{Measurement, DensityMatrix, DensityMatrix.PurificationOverlap}`**:
  `Cslib.Quantum.{Qubits, Gate, PlacedGate, Circuit, Gate.hadamard, ket, measureProb, unitaryEquiv, pureState, rootFidelity, traceNorm_coefficients_cross}`.
- **`Mathlib.Probability.*`**: `SubGaussian`, `Variance`, `Bernoulli`, `ConditionalProbability`,
  and `Independence`.

## Mapping of Paper Results

| Source (`main.tex`, compiled numbering) | Lean Declaration (`Papers.arxiv_2206_11506.*`) |
| --- | --- |
| Table 1 (`main.tex:184-191`) | `preparedHadamardTestReCircuit`, `preparedHadamardTestReCircuit_one_sub_two_prob_one` |
| Tables 2–3 (`main.tex:248-262`) | `hadamardTestRe_one_sub_two_prob_one`, `hadamardTestIm_one_sub_two_prob_one` |
| Unitary diagonalizability (`main.tex:276-278`) | `IsUnitarilyDiagonalizable`, `isUnitarilyDiagonalizable_mul_conjTranspose`, `isUnitarilyDiagonalizable_unitary` |
| Definition 1 (`main.tex:283-287`) | `normalizedSchattenNorm` |
| Definition 2 (`main.tex:289-293, 565-567, 603-604`) | `IsPureStateSimilar`, `IsMixedPureStateSimilar` |
| Lemma 1 & Eq. (1) (`main.tex:335-356`) | `lemma1_expect_quadForm_eq_normalizedTrace`, `integral_exp_int_mul_I_uniformPiMeasure` |
| Eq. (2) & Theorem 1 (`main.tex:407-420`) | `traceEstimator`, `theorem1_trace_approximation_explicit`, `theorem1_trace_approximation` |
| Appendix A (`main.tex:714-741`) | `appendix_sqrt_error_of_sq_error_le`, `appendix_sqrt_error_of_sq_error_lt`, `appendix_prob_sqrt_error_of_sq_error` |
| Theorem 2 (`main.tex:425-437`) | `theorem2_schatten_two_approximation_explicit`, `theorem2_schatten_two_approximation`, `theorem2_schatten_two_approximation_zero` |
| Equations (3)–(4) (`main.tex:454-466`) | `halfSub_sqrtTwo_quadForm_eq`, `mixedQuantumOp_quadForm_eq` |
| Equation (5) & Table 4 (`main.tex:470-482`) | `samplingCircuit`, `samplingCircuit_pairwise_disjoint_wires`, `samplingCircuit_run_zero_eq_samplingVec` |
| Table 5 (`main.tex:486-504`) | `measurementCircuit`, `measurementCircuit_one_sub_two_prob_one` |
| Lemma 2 (`main.tex:505-531`) | `lemma2_hadamardTest_sample_complexity` |
| Lemma 3 (`main.tex:532-538`) | `lemma_mixed_measurement_complexity`, `lemma_mixed_measurement_complexity_total` |
| Equation (6) & Theorem 3 (`main.tex:543-554`) | `quantumSchattenTwoEstimator`, `theorem3_quantum_schatten_two_approximation`, `theorem3_quantum_schatten_two_approximation_min_form` |
| Lemma 4 (`main.tex:569-588`) | `lemma3_unitary_pureState_similar` |
| Lemma 5 (`main.tex:605-624`) | `lemma5_mixed_pureState_similar` |
| Theorem 4 (`main.tex:627-646`) | `theorem4_proof_concentration_counterexample`, `theorem4_concentration_repaired`, `theorem4_similarity_certification` |
| Algorithm 1 & Table 6 (`main.tex:653-698`) | `circuitLearningObjective`, `expect_circuitLearningObjective_eq_sq_normalizedSchattenTwo`, `learningCircuit_one_sub_two_prob_one`, `tendsto_centralDiff_deriv`, `sqrtLearningObjective_eq_zero_of_sq_eq` |
| Intended-domain non-vacuity witnesses | `nondegenerate_mixedQuantumOp_witness`, `nondegenerate_lemma3_witness`, `nondegenerate_lemma5_witness`, `nondegenerate_theorem4_witness` |

## Formalization Notes

1. **Theorem 4 concentration constant (`main.tex:637-644`, `arXiv:2206.11506`)**:
   In the proof of Theorem 4, Theorem 3 is invoked on `(1 / √2) (U₁ - U₂)` (Equation (3),
   `main.tex:454`), yielding a factor `2` inside the radicals of the concentration
   radius (`theorem4PaperRadius`, `main.tex:631, 643`). However, `(1 / √2) (U₁ - U₂)` has `ℓ₁`
   weight `|1 / √2| + |-1 / √2| = √2 > 1`, so its per-sample quadratic form ranges in `[0, 2]`
   (i.e., `[0, 4]` for `U₁ - U₂`) rather than `[0, 1]`. Consequently, the literal factor-`2`
   concentration bound in `main.tex:642-644` does not hold in full generality:
   `Papers.arxiv_2206_11506.theorem4_proof_concentration_counterexample` proves an explicit
   counterexample under standard Lean axioms with `n = 3` qubits (`N = 8`), `U₁ = I₈`,
   `U₂ = diag(1, -1, -1, -1, -1, -1, -1, -1)`, `m = 2`, and `δ̂ = 2 e^{-9} ∈ (0, 1)`.
   Applying Theorem 3 instead to the normalized mixed quantum operation `(1 / 2) (U₁ - U₂)`
   (`|1 / 2| + |-1 / 2| = 1`, per-sample range `[0, 1]`, equivalently `[0, 4]` for `U₁ - U₂`)
   replaces the constant `2` by `8` (`theorem4Radius`), under which both the concentration bound
   (`theorem4_concentration_repaired`) and the `(ε, δ)`-similarity certification
   (`theorem4_similarity_certification`, inhabited by `nondegenerate_theorem4_witness`) hold
   unconditionally.

## Implementation & Notation Notes

- **Lemma 5 proof and domain guard (`main.tex:605-624`)**: The statement
  `lemma5_mixed_pureState_similar` includes the explicit real-radicand domain guard
  `0 ≤ ε² - (1 / δ - 1) (τ - τ⁴)` required for the square root in Lemma 5 (`main.tex:607`) to be
  real-valued (rather than Lean's totalized `Real.sqrt x = 0` for `x < 0`). The expectation lower
  bound `𝔼[ℱ] ≥ τ² - τ ε̂²` is proved directly via Jensen's inequality on
  `Y(ψ) = Re⟨Ũ₁ ψ, Ũ₂ ψ⟩`, giving `𝔼[ℱ] ≥ 𝔼[Y²] ≥ (𝔼[Y])² = (τ - ε̂² / 2)² ≥ τ² - τ ε̂²` without
  invoking uncorrelatedness.
- **Explicit constants in Theorems 1–2 (`main.tex:410-437`)**: `theorem1_trace_approximation_explicit`
  and `theorem2_schatten_two_approximation_explicit` expose the explicit quadratic-form range `B`,
  bounded by `(2^{⌈log₂ N⌉} / N) ‖A‖_{op}` (resp. `‖A‖_{op}²`) in general and equal to `1` for
  mixed quantum operations on `N = 2^n` in Theorem 3. Both Lemma 1 and Theorem 1 hold for arbitrary
  square matrices `A ∈ ℂ^{N × N}`, strictly generalizing the unitarily diagonalizable case.
- **Source numbering and notation**: In compiled LaTeX, the mixed-operation measurement complexity
  lemma (`main.tex:532-538`) is numbered Lemma 3 and the unitary pure-state similarity lemma
  (`main.tex:569-588`, whose Lean identifier retains `lemma3_unitary_pureState_similar`) is
  numbered Lemma 4. Definition 2 (`main.tex:290, 565`) prints `(δ, ε)-similar` while Lemmas 4–5
  and Theorem 4 consistently write `(ε, δ)-similar` (fidelity threshold `1 - ε`, probability
  threshold `1 - δ`); our predicates follow the `(ε, δ)` ordering. In Lemma 1, `samplingVec`
  follows the displayed entry order (`main.tex:338-347`) and `S(θ)|0⟩` (`main.tex:471`).
