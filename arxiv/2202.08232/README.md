# Quantum Lazy Training (`arXiv:2202.08232`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Quantum Lazy Training** by Erfan Abedi, Salman Beigi, and Leila Taghavi
(`arXiv:2202.08232v2`, DOI `10.22331/q-2023-04-27-989`). Every mathematical definition, lemma,
theorem, remark, and Appendix A identity in the source manuscript is formalized and proved under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero
custom axioms.

## Source & Attribution

- **Title**: *Quantum Lazy Training*
- **Author(s)**: Erfan Abedi, Salman Beigi, Leila Taghavi
- **Copyright**: Copyright © 2022 Erfan Abedi, Salman Beigi, Leila Taghavi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.08232 (`arXiv:2202.08232v2`); DOI: https://doi.org/10.22331/q-2023-04-27-989
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2202_08232` and are re-exported by
`Papers/arxiv_2202_08232.lean`:

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2202_08232.lean` | Thin umbrella re-exporting all seven submodules |
| `Papers/arxiv_2202_08232/Defs.lean` | Coordinate partial derivatives, MSE loss, tangent kernel, linearized model, gradient flow dynamics (Section 2), graph neighborhoods, operator support (`SupportedOn`) |
| `Papers/arxiv_2202_08232/LightCone.lean` | Multi-qubit expectation values, `ParamGate`, `LocalLayer`, `GeometricallyLocalPQC`, Heisenberg light-cone reduction, `localModelFn`, `modelFn`, `lightCone`, `revLightCone`, `activeTriples`, `affectedTriples`, derivative bounds (Section 3) |
| `Papers/arxiv_2202_08232/Concentration.lean` | Lemma 1 (McDiarmid's inequality), bounded differences for `K_Θ(x, x')`, Theorem 1, Remark 1 (Section 4) |
| `Papers/arxiv_2202_08232/LazyTraining.lean` | Theorem 2 (parts (i)–(iv)), global gradient-flow existence for `L` and `L̄`, Remark 3 (Section 4) |
| `Papers/arxiv_2202_08232/TwoLayerCycle.lean` | `rotXGate`, `rotYGate`, `czGate`, `cycleGraph` (`m ≥ 3`), wire embeddings, and the `L = 2` cycle PQC `twoLayerCyclePQC` (Section 3, Figure 2) |
| `Papers/arxiv_2202_08232/AppendixLocalModel.lean` | Explicit light-cone reduction (Eq. (17)), Lemma 3, and Lemma 2 (Appendix A) |
| `Papers/arxiv_2202_08232/AppendixExpectation.lean` | Exact partial derivatives of `f_k`, Lemma 4, cross-term vanishing (`k ≠ k'`), closed-form `E[K_Θ(x, x')]` (Section 5 & Appendix A), and unconditional non-vacuity witnesses |

## Upstream Library Reuse

The formalization builds directly on canonical carriers and theorems from `Mathlib`, `TauCeti`,
and `CslibFrontier`:

- **Probability & concentration**: `TauCeti.Probability.McDiarmid.Independent` (McDiarmid's
  bounded-differences inequality, recalled for Lemma 1 and Theorem 1),
  `TauCeti.Probability.Distributions.Uniform.Basic` (`TauCeti.Probability.uniformMeasure` for
  `Uniform[-2π, 2π]`), and `Mathlib.Probability.Independence.{Basic,Integration}` (`iIndepFun`,
  `iIndepFun.indepFun_finset₀`, `iIndepFun.integral_prod_eq_prod_integral`).
- **Calculus & gradient flows**: `TauCeti.Analysis.Calculus.Gradient` (`gradient` on
  `EuclideanSpace ℝ (Fin p)`), `TauCeti.Analysis.Calculus.Morse.{GradientFlow,FlowExistence}`
  (`TauCeti.negativeGradientFlow`, `IsIntegralCurve.antitone_comp_neg_gradient`), and
  `Mathlib.Analysis.Normed.Algebra.MatrixExponential` (`NormedSpace.exp` for gate exponentials and
  linearized training evolution).
- **Quantum circuits**: `CslibFrontier.Computability.Circuit.Quantum.{Basic,PhaseGates}`
  (`Cslib.Quantum.Qubits`, `ket`, `Gate`, `place`, `Gate.pauliZ`, `Gate.controlled`),
  `CslibFrontier.Foundations.Quantum.Clifford` (`Cslib.Quantum.pauliX`, `pauliY`), and
  `Mathlib.Analysis.CStarAlgebra.Matrix` (`Matrix.toEuclideanCLM`).

## Formalized Definitions and Results

| Paper Reference | Lean Declaration(s) in `Papers.arxiv_2202_08232` |
| :--- | :--- |
| Section 2: MSE loss (Eq. (3)), tangent kernel, gradient-flow output ODE (Eq. (5)) | `mseLoss`, `mseLoss_eq`, `mseLoss_nonneg`, `tangentKernel`, `tangentKernel_eq_inner_gradient`, `tangentKernel_eq_sum_partialDeriv`, `tangentKernel_symm`, `tangentKernel_psd`, `IsGradientFlow`, `mseLoss_antitone_along_gradientFlow`, `hasDerivAt_model_along_gradientFlow` |
| Section 2: Linearized model (Eq. (7)) and its kernel / dynamics | `linearizedModel`, `linearizedModel_eq`, `gradient_linearizedModel`, `tangentKernel_linearizedModel`, `hasDerivAt_linearizedModel_along_gradientFlow`, `trainingDiscrepancy` |
| Section 3: Geometrically local PQC, observable, local model `f_k`, model `f` (Eqs. (8), (10)–(13)) | `zeroKet`, `obsExpectation`, `ParamGate`, `LocalLayer`, `circuitUnitary`, `circuitUnitary_conj_lightCone`, `GeometricallyLocalPQC`, `GeometricallyLocalPQC.totalObs`, `GeometricallyLocalPQC.localModelFn`, `GeometricallyLocalPQC.modelFn`, `GeometricallyLocalPQC.lightCone`, `GeometricallyLocalPQC.revLightCone`, `GeometricallyLocalPQC.activeTriples`, `GeometricallyLocalPQC.affectedTriples`, `GeometricallyLocalPQC.abs_partialDeriv_localModelFn_le`, `GeometricallyLocalPQC.abs_partialDeriv₂_localModelFn_le`, `GeometricallyLocalPQC.tangentKernel_eq_sum_activeTriples` |
| Section 3: Pauli rotations (Eq. (15)), `L = 2` cycle circuit (Figure 2, Eq. (16)), light-cone reduction (Eq. (17)) | `rotXGate`, `rotYGate`, `czGate`, `rotXGate_eq_exp`, `rotYGate_eq_exp`, `cycleGraph`, `twoLayerCyclePQC`, `twoLayerLightConeUnitary`, `twoLayerCycle_lightCone_reduction` |
| Section 4: Lemma 1 — McDiarmid's concentration inequality | `mcdiarmid_inequality`, `mcdiarmid_inequality_two_sided` |
| Section 4: Theorem 1 — Concentration of the tangent kernel (Eq. (18)) | `GeometricallyLocalPQC.abs_tangentKernel_sub_le`, `GeometricallyLocalPQC.theorem_concentration`, `GeometricallyLocalPQC.theorem_concentration_exp` |
| Section 4: Remark 1 — Exponential concentration for `p = O(m)` | `GeometricallyLocalPQC.remark_linear_params_concentration` |
| Section 4: Theorem 2 — Lazy training bounds, parts (i)–(iv) (Eqs. (21)–(22)) | `GeometricallyLocalPQC.theorem_lazy_param_deriv_bound`, `GeometricallyLocalPQC.theorem_lazy_kernel_deriv_bound`, `GeometricallyLocalPQC.abs_tangentKernel_sub_init_le`, `GeometricallyLocalPQC.theorem_lazy_discrepancy_bound`, `GeometricallyLocalPQC.theorem_lazy_loss_diff_bound`, `GeometricallyLocalPQC.exists_gradientFlow`, `GeometricallyLocalPQC.exists_linearizedGradientFlow` |
| Section 4: Remark 3 — Exponential training of the linearized model | `kernelMatrix`, `kernelMatrix_isSymm`, `remark_linearized_evolution_exp`, `remark_linearized_exponential_decay` |
| Appendix A: Lemma 3 — Single-qubit state overlaps | `ketThetaX`, `ketThetaX_eq_rotX_rotY`, `ketThetaBS`, `lemma_phi_psi_part1`, `lemma_phi_psi_part2` |
| Appendix A: Lemma 2 — Explicit formula for `f_k(Θ, x)` | `lemma_compute_fk` |
| Appendix A: Lemma 4 — Pairwise partial-derivative expectations | `uniformTwoPi`, `lemma_fk_partial_expect_neighbors`, `lemma_fk_partial_expect_center` |
| Section 5 & Appendix A: Cross-term vanishing and closed-form `E[K_Θ(x, x')]` | `expect_partial_fk_mul_partial_fk'_eq_zero`, `expect_twoLayerCycle_tangentKernel` |

## Non-Vacuity Witnesses

Two unconditional, non-degenerate joint-hypothesis witnesses are proved in
`Papers/arxiv_2202_08232/AppendixExpectation.lean` on the `3`-qubit (`6`-parameter) `L = 2` cycle
circuit `twoLayerCyclePQC 3`:

- `nonvacuity_theorem_concentration`: constructs the product probability measure of `6` i.i.d.
  `Uniform[-2π, 2π]` parameters, proves `E[K_Θ(0, 0)] = 3 / 4 > 0`, and instantiates
  `GeometricallyLocalPQC.theorem_concentration` at `ε = 1 / 4`.
- `nonvacuity_theorem_lazy`: constructs global gradient flows `Θ` and `Θbar` on a non-trivial
  `2`-point dataset (`x⁽⁰⁾ = 0, y⁽⁰⁾ = 1` and `x⁽¹⁾ = (π, π, π), y⁽¹⁾ = -1`) from `Θ₀ = (π/4, …, π/4)`,
  verifies `L(Θ₀) > 0`, `∇L(Θ₀) ≠ 0`, and `K_{Θ₀}(x⁽⁰⁾, x⁽⁰⁾) > 0`, and instantiates all four parts
  of Theorem 2 simultaneously for all `t ≥ 0`.

## Formalization Notes

- **Explicit non-asymptotic constants**: Where `arXiv:2202.08232` states `O(·)` / `Ω(·)` scaling in
  Theorems 1 and 2, the Lean statements give explicit constants (`concentrationCoeff`, `lazyParamCoeff`,
  `lazyKernelCoeff`, `lazyDiscrepancyCoeff`) in terms of the circuit locality parameters `maxDeg`,
  `maxParamsPerSite`, `coneRadius`, and `derivBound = c`.
- **Theorem 1 bounded-difference index set and prefactor**: Perturbing a coordinate `θ_{j₀}` can
  change any active triple `(k, k', j) ∈ Γ` with `j₀ ∈ 𝒩_k ∪ 𝒩_{k'}` (formalized as
  `affectedTriples j₀`), not only triples with `j = j₀`. Because `|affectedTriples j₀|` remains
  `O(1)`, Theorem 1 holds unconditionally; `theorem_concentration` states the exact McDiarmid bound
  with prefactor `2` (matching the proof of Theorem 1), and `theorem_concentration_exp` recovers the
  prefactor-free exponential form of Eq. (18) once `log 2 ≤ m² ε² / (p B² c⁴)`.
- **Theorem 2 training-time domain and regularization**: All four bounds of Theorem 2 hold for all
  forward training times `t ≥ 0` (where gradient flow is loss-monotone). The proof of part (iii)
  differentiates `g_δ(t) = √(Δ(t)² + δ²)` and takes `δ → 0⁺`, avoiding division by `Δ(t)` when
  `Δ(t) = 0`.
- **Cycle circuit size (`m ≥ 3`)**: The periodic 1D chain of Figure 2 and Appendix A is formalized
  for `m ≥ 3` so that the cyclic neighbors `k - 1`, `k`, and `k + 1` modulo `m` are pairwise
  distinct.
- **Non-theorem prose and numerical simulations**: Remark 2 is an informal scaling discussion of
  `L(Θ^{(0)}) = O(1)`, and Section 5 reports numerical PennyLane simulations; the analytical
  expectation formula displayed in Section 5 and derived in Appendix A is formally proved as
  `expect_twoLayerCycle_tangentKernel`.
