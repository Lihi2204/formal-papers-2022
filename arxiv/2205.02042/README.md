# Solution of Tensor Complementarity Problem Using Homotopy Function (`arXiv:2205.02042v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the definitions, theorems, algorithm operators, and numerical examples
from *Solution of Tensor Complementarity Problem Using Homotopy Function* (`arXiv:2205.02042v1`).
All results are proved with zero `sorry`s under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Solution of Tensor Complementarity Problem Using Homotopy Function*
- **Author(s)**: A. Dutta, Bharat Kumar, Deepmala, A. K. Das
- **Copyright**: Copyright © 2022 A. Dutta, Bharat Kumar, Deepmala, A. K. Das (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.02042 (`arXiv:2205.02042v1`); arXiv math.OC (2022-05-04)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion documentation files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Three theoretical statements (Theorems 3.2, 3.3, and 3.4) and one numerical example (Example 4.2) in `arXiv:2205.02042v1` fail as literally stated under the standing hypotheses of the paper; each is accompanied by a machine-checked counterexample under standard Lean axioms and, for the three theoretical theorems, a repaired formalization under explicit sharp hypotheses:

1. **Existential-vs-universal sequence premise in Theorem 3.2 (Section 3, `arXiv:2205.02042v1`)**:
   - *Literal statement*: Assumes there *exists* a sequence `{m^k} ⊂ Γ_v^{(0)}` with bounded `x^k` and `z₂^k` and concludes `Γ_v^{(0)}` is bounded. Because `(v^{(0)}, 1) ∈ Γ_v^{(0)}`, the constant sequence `fun _ ↦ (v^{(0)}, 1)` always satisfies this existential premise even when `Γ_v^{(0)}` is unbounded (`Papers.arxiv_2205_02042.exists_bounded_x_z2_seq_not_isBounded_homotopyCurve_counterexample` in `Boundedness.lean`).
   - *Repaired formalization*: The paper's proof (and closing remark of Theorem 3.2) uses the universal sequential property, which holds unconditionally (without even requiring regularity of `0`) in `bounded_w_of_bounded_x`, `bounded_z₁_of_bounded_x_z2`, and `bounded_of_bounded_x_z2` (`Boundedness.lean`).

2. **Missing coercivity, order, and slack-boundedness hypotheses in Theorem 3.3 (Section 3, `arXiv:2205.02042v1`)**:
   - *Literal statement*: Asserts global boundedness of `Γ_v^{(0)}` whenever `0` is a regular value of `H_{v^{(0)}}`, without structural coercivity on `A` or a bound on `z₂^k` when `x^k` stays bounded (Case 2 of the proof assumes `e^T x^k → ∞` whenever `e^T z₂^k → ∞`).
   - *Counterexamples*: For `m = 2`, `ι = Fin 1`, `A = 0`, `q = -1`, and `v₀ = (1, 1, 1, 1)`, `0` is a regular value (`isRegularValue_homotopyFun_counterexample`), yet `Γ_v^{(0)}` and `homotopyZeroSet` are unbounded as `μ → (1 / 2)⁺` (`Papers.arxiv_2205_02042.not_isBounded_homotopyCurve_counterexample`, `Papers.arxiv_2205_02042.not_isBounded_homotopyZeroSet_counterexample` in `Boundedness.lean`). Furthermore, `SlackCounterexample.lean` formalizes `m = 2`, `ι = Fin 1`, `A = -1`, `q = -1` showing that even for a regular `R₀`-tensor, `x`-coordinates can remain uniformly bounded (`≤ 2`) while `z₂ → ∞` along `Γ_v^{(0)}` (`Papers.arxiv_2205_02042.exists_regular_isR0Tensor_bounded_x_not_isBounded_homotopyCurve`), proving sharpness of the slack-boundedness hypothesis.
   - *Repaired formalization*: Global boundedness of `homotopyCurve` is proved under `2 ≤ m`, `Complementarity.IsR0Tensor A`, and slack boundedness restricted to sequences in `homotopyCurve A q v₀` (`bounded_homotopyCurve_of_isR0Tensor`), along with the corresponding theorem for `homotopyZeroSet` (`bounded_homotopyZeroSet_of_isR0Tensor`) and the joint non-vacuity witness `isBounded_homotopyZeroSet_idTensor_fin2` on `Complementarity.idTensor 2 (Fin 2)` (`GlobalBoundedness.lean`).

3. **Boundary limits in Case (iii) of Theorem 3.4 (Section 3, `arXiv:2205.02042v1`)**:
   - *Literal exclusion*: Case (iii) in the proof of Theorem 3.4 rules out limit points `(v̄, μ̄) ∈ ∂𝓕₁ × (0, 1)` by analogy with Case (ii). However, the third homotopy equation `z₂ w - μ z₂^{(0)} w^{(0)} + (1 - μ) x w = 0` allows `z₂ → 0` while `x, w, z₁ > 0` remain bounded at interior `μ ∈ (0, 1)`.
   - *Counterexamples*: `Papers.arxiv_2205_02042.exists_frontier_limitPoint_in_Ioo` (`PathClassification.lean`) and `Papers.arxiv_2205_02042.exists_regular_bounded_frontier_limitPoint_in_homotopyCurve` (`CaseThreeCounterexample.lean`) construct a regular, bounded `R₀`-tensor instance (`m = 2`, `ι = Fin 1`, `A = 1`, `q = 0`, `v₀ = (2(√5 - 1), 2, (1 + √5)/2, 1)`) whose connected homotopy path `homotopyCurve A 0 v₀` converges to `(v̄, 1 / 2) ∈ ∂𝓕₁ × (0, 1)` with `z̄₂ = 0`.
   - *Repaired formalization*: Global convergence to `μ = 0` (`homotopyCurve_approaches_zero`, `exists_limitPoint_limitSystem`, `exists_limitPoint_isTCPSolution`, `exists_limitPoint_isTCPSolution_of_isR0Tensor`, and `exists_arclength_homotopyCurve_limit_isTCPSolution`) is proved under boundedness and the uniform positive lower bound `∃ δ > 0, ∀ p ∈ homotopyCurve A q v₀, ∀ i, δ ≤ p.1.2.2.2 i` restricted to `homotopyCurve A q v₀`, with joint non-vacuity witness `exists_regular_bounded_isTCPSolution_witness` (`Convergence.lean`).

4. **Example 4.2 unsolvability and residual mismatch (Section 4, `arXiv:2205.02042v1`)**:
   - *Literal statement*: Reports `z = (1697.278, 0)ᵀ`, `w = (0, 3)ᵀ` as a solution of `TCP(q, A)` for `example2Tensor` and `q = (-2, 1)ᵀ`.
   - *Refutation*: `Papers.arxiv_2205_02042.example2_not_exists_isTCPSolution` proves no `TCP(A, q)` solution exists (`2 x₀ x₁ + x₁² - 2 ≥ 0` forces `x₁ > 0`, making `x₁ (2 x₀ x₁ + x₁² + 1) > 0`), and `Papers.arxiv_2205_02042.example2_iterate_residual` proves the residual at `(1697.278, 0)` equals `(-2, 1)` rather than `(0, 3)`. The underlying tensor is nonetheless verified to be column competent (`example2_isColumnCompetent`) and not column adequate (`example2_not_isColumnAdequate`).

5. **Minor typographical and numerical notes (Theorems 3.1 and 3.5; Section 4)**:
   - The Lean formalization uses the exact expressions where the preprint proof text contains minor typographical slips (`n₁` for `n` in the determinant product of Theorem 3.1, omitted `+ q` in `D₁`, and an omitted leading minus sign on the final line of the Theorem 3.5 predictor determinant proof) and verifies exact algebraic solutions (in place of truncated decimals, e.g., `(4√2 + 2)^{-1/3} ≈ 0.50735` vs printed `0.50706` in Example 4.4) together with tensor-class properties in `Examples.lean`.

6. **Summary of verified discrepancies and downstream coverage**: All three theoretical statements with missing premises (Theorem 3.2, Theorem 3.3, and Case (iii) of Theorem 3.4) are accompanied by standard-Lean-axiom counterexamples and repaired theorems under explicit sharp hypotheses, and Example 4.2 (`example2_not_exists_isTCPSolution`, `example2_iterate_residual`) has no downstream dependents omitted from formalization.

## Scope & Caveats

- **Algorithm 1 (Section 3)**: The formalization defines the predictor-corrector step operators (`predictorCorrectorStep`, `iteratedPredictorCorrectorStep`) using the canonical Moore-Penrose pseudoinverse `Matrix.pinv` (`pinv_eq_transpose_mul_inv_of_isUnit`, `mul_pinv_eq_one_of_isUnit`), the step and initial predictor tangent directions (`stepPredictorDirection`, `positivePredictorDirection`), and the predictor direction sign theorem (Theorem 3.5; `det_augmentedPredictorMatrix_neg`, bridged to the Fréchet derivative `fderiv` in `det_augmentedFDerivPredictorMatrix_neg` and `sign_det_augmentedFDerivPredictorMatrix_eq_neg_one`). Convergence of the finite-precision iterative stopping-criterion loop is outside scope.
- **Regularity (Theorem 3.1), global arc-length ODE (Remark 3.2, Eqs. (3.24)–(3.25)), and Section 4 classes**: `ae_isRegularValue_and_smooth_homotopyCurve` (`PathClassification.lean`) and `exists_smooth_homotopyCurve_tangent_ode` (`Convergence.lean`) construct a global `C^∞` injective unit-speed arc-length parameterization `(I, γ)` on an open interval `I ⊆ ℝ` containing `0` (`ArcLength.lean`), starting at `(v^{(0)}, 1)`, mapping `I` onto `regularHomotopyComponent` and `I ∩ Set.Ici 0` onto `homotopyCurve A q v₀`, satisfying unit Euclidean `ℓ²` speed `∑ z, (packStateMu (deriv γ s).1 (deriv γ s).2 z) ^ 2 = 1` and `DH(γ(s))(deriv γ s) = 0` everywhere on `I` with initial predictor tangent `τ^{(0)}` (`(deriv γ 0).2 < 0`), and converging to `μ = 0` (`TCP(A, q)`) at the right endpoint under Theorem 3.4 hypotheses (`exists_arclength_homotopyCurve_limit_isTCPSolution`). `Examples.lean` verifies the exact algebraic solutions, residuals, and asserted tensor classes (`IsColumnSufficientTensor`, `CubicTensor.IsColumnCompetent`, `CubicTensor.IsColumnAdequate`, `CubicTensor.IsP0Tensor`, `IsStrictlySemipositiveTensor`, `IsSemipositiveTensor`, and Jacobian matrix non-strict-semipositivity in Example 4.5) across Examples 4.1–4.6.

## Module Map

| Module | Source Section | Content |
| --- | --- | --- |
| `Papers.arxiv_2205_02042.Defs` | Section 3 (Eq. (3.1), Eq. (3.23)) | State space `StateSpace ι`, orthant domains using `Complementarity.{posOrthant,nonnegOrthant}`, homotopy map `homotopyFun`, `C^∞` regularity, zero locus `homotopyZeroSet`, limiting system `limitSystem`, and `μ ∈ {0, 1}` characterizations. |
| `Papers.arxiv_2205_02042.Regularity` | Section 2 & Section 3 (Theorem 3.1) | Connected path `homotopyCurve`, parameter Jacobian `initParamJacBlock` with determinant `μ^{4n} ∏ i, x_i^{(0)} w_i^{(0)}`, joint regularity, Parameterized Sard null/density theorems, and `1`-dimensional `C^∞` embedded level submanifold. |
| `Papers.arxiv_2205_02042.Boundedness` | Section 3 (Theorems 3.2 and 3.3) | Conditional universal sequential boundedness of `w^k` and `z₁^k` from boundedness of `x^k` and `z₂^k`, regular counterexample for `m = 2`, `A = 0`, `q = -1`, and constant-sequence refutation of the literal existential premise in Theorem 3.2. |
| `Papers.arxiv_2205_02042.GlobalBoundedness` | Section 3 (Theorem 3.3, repaired) | Global boundedness of `homotopyCurve` (`bounded_homotopyCurve_of_isR0Tensor`) and `homotopyZeroSet` (`bounded_homotopyZeroSet_of_isR0Tensor`) under `2 ≤ m`, `Complementarity.IsR0Tensor A`, and slack boundedness, with joint non-vacuity witness on `Complementarity.idTensor 2 (Fin 2)`. |
| `Papers.arxiv_2205_02042.SlackCounterexample` | Section 3 (Theorem 3.3, sharpness) | Regular `R₀`-tensor counterexample (`m = 2`, `n = 1`, `A = -1`, `q = -1`) exhibiting bounded `x`-coordinates and unbounded `z₂`-coordinates along `homotopyCurve`. |
| `Papers.arxiv_2205_02042.PredictorDirection` | Section 3 (Algorithm 1 & Theorem 3.5) | Initial Jacobian `R₁^{(0)}`, parameter derivative `R₂^{(0)}`, tangent vector `s^{(0)}`, canonical `Matrix.pinv` bridge (`J⁺ = Jᵀ (J Jᵀ)⁻¹`), three-stage predictor-corrector operators, and `det < 0` sign theorem for `augmentedPredictorMatrix`. |
| `Papers.arxiv_2205_02042.ArcLength` | Section 3 (Remark 3.2) | Global `C^∞` unit-speed arc-length integral curve construction on `1`-manifolds homeomorphic to `ℝ` and smoothly immersed into `StateSpace ι × ℝ`. |
| `Papers.arxiv_2205_02042.PathClassification` | Section 2 (Lemma 2.4) & Section 3 (Theorems 3.1 and 3.4) | Limit-point positivity for `x̄, w̄, z̄₁`, initial `R₀`-tensor boundary zero at `μ = 1 / 2` with `z̄₂ = 0`, topological one-manifold classification (`≃ₜ ℝ`, `≃ₜ Ioo 0 1`), and global `C^∞` unit-speed arc-length homotopy parameterization (`ae_isRegularValue_and_smooth_homotopyCurve`). |
| `Papers.arxiv_2205_02042.CaseThreeCounterexample` | Section 3 (Theorem 3.4, Case (iii)) | Full regular and bounded `R₀`-tensor counterexample demonstrating `(v̄, 1 / 2) ∈ ∂𝓕₁ × (0, 1)` in `closure (homotopyCurve A 0 v₀)` with `z̄₂ = 0`. |
| `Papers.arxiv_2205_02042.Convergence` | Section 3 (Theorem 3.4, Remarks 3.1–3.2, Theorem 3.5) | Approach to `μ = 0` and nonempty limit set solving `limitSystem` under `homotopyCurve`-scoped hypotheses, equivalence between `TCP(A, q)` solutions and nonnegative `limitSystem` roots, joint non-vacuity witness, global unit-speed tangent ODE (`exists_smooth_homotopyCurve_tangent_ode`, `exists_arclength_homotopyCurve_limit_isTCPSolution`), and `fderiv`-bridged `augmentedFDerivPredictorMatrix` sign theorem. |
| `Papers.arxiv_2205_02042.Examples` | Section 4 (Examples 4.1–4.6) | Exact solutions, residuals, and tensor-class verifications across Examples 4.1–4.6, together with unsolvability and residual mismatch proofs for Example 4.2. |
| `PaperLib.Optimization.Complementarity.TensorSymmetrization` | Section 2 | Tensor-matrix contraction `A x^{m - 2}`, tail partial symmetrization `Â`, contraction invariance, and Fréchet derivative `D(A x^{m - 1})(x) = (m - 1) Â x^{m - 2}`. |
| `PaperLib.Geometry.Manifold.Transversality.MeasureSard` | Section 2 (Lemma 2.2) | Measure-theoretic Thom parametric transversality and Parameterized Sard theorems (`TauCeti.IsNullSet` and density) on Lindelöf product open sets. |

## Verification

Verified under Lean `v4.36.0` by building `Papers_arxiv_2205_02042`, running `runLinter`, `axioms`, and `module-system`, and confirming zero `sorry`s and standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only across all public declarations.
