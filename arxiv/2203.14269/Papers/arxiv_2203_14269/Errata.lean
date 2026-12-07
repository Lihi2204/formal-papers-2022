module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Koegel, Mohamed Ibrahim, Christian
   Kallies, Rolf Findeisen, "Safe Hierarchical Model Predictive Control and Planning for
   Autonomous Systems", arXiv:2203.14269 (v1), https://arxiv.org/abs/2203.14269v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_14269.QuadcopterDynamics
public import Papers.arxiv_2203_14269.UpperPlanner

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Source Discrepancy Counterexamples for `arXiv:2203.14269v1`

This module formalizes compiling counterexamples on genuine carriers for the two typographical
discrepancies identified in `arXiv:2203.14269v1` (`paper.tex`):

1. **Section 3.1, Eq. (10)** (`paper.tex:394–396`):
   `paper.tex:395` writes
   `x_{\text{ref}}(k_p M + j) = A^j x_p^\star(k_p | k_p) + \sum_{m=0}^j A^{m-1} B u_p^\star`,
   which invokes `A^{-1}` at `m = 0` (undefined when `A` is singular, such as the singular plant
   `A = !![0, 1; 0, 1]`, `B = !![0; 1]`, whose fast pair `(A, B)` and multi-rate pair `(A_p, B_p)`
   at `M = 2` are both controllable) and shifts the summation range by one
   (`m = 0..j` instead of `m = 0..j-1` with `A^m`), violating both endpoint identities
   `x_{\text{ref}}(k_p M) = x_p^\star(k_p | k_p)` and
   `x_{\text{ref}}((k_p + 1) M) = A_p x_p^\star(k_p | k_p) + B_p u_p^\star(k_p | k_p)`.
2. **Appendix A, Eq. (A1)** (`paper.tex:827–838`):
   `paper.tex:831` omits the overdot on `W` in the derivative column `[dV/dt, W]^T`, which literally
   reads `I W + W × I W = T` instead of the rotational Euler equation `I dW/dt + W × I W = T`.

## Main declarations

- `eq12InvertibleLiteralSum`, `eq12_literal_sum_fails_zero_and_period`,
  `eq12_singular_double_integrator_not_isUnit`.
- `eq18_missing_overdot_counterexample`.

## Source correspondence

Corresponds to `arXiv:2203.14269v1` (`paper.tex`):
- Section 3.1, Eq. (10) (line 395): `eq12InvertibleLiteralSum`,
  `eq12_literal_sum_fails_zero_and_period`, `eq12_singular_double_integrator_not_isUnit`.
- Appendix A, Eq. (A1) (lines 828–837):
  `eq18_missing_overdot_counterexample`.

## Formalization Notes

Documents and disproves the literal typographical formulas in Eq. (10) and Eq. (A1) of
`arXiv:2203.14269v1`, contrasting them with the repaired definitions `interSampleRef` and
`newtonEulerRotEq`. Historical declaration prefixes `eq12_*` and `eq18_*` are retained for
downstream API stability.
-/

public section

open Matrix

namespace Papers.arxiv_2203_14269

/-- Literal summation formula written in Section 3.1, Eq. (10) of
`arXiv:2203.14269v1` evaluated using a matrix inverse `Ainv` (`A * Ainv = 1`) for the `m = 0`
term `A^{-1} B u_p0` and `A ^ (m - 1)` for `1 ≤ m ≤ j`. -/
def eq12InvertibleLiteralSum {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A Ainv : Matrix n n ℝ) (B : Matrix n m ℝ) (x_p0 : n → ℝ) (u_p0 : m → ℝ) (j : ℕ) :
    n → ℝ :=
  (A ^ j) *ᵥ x_p0 +
    (∑ r ∈ Finset.range (j + 1),
      (if r = 0 then Ainv else A ^ (r - 1)) * B) *ᵥ u_p0

/-- Definitional expression for `eq12InvertibleLiteralSum`. -/
theorem eq12InvertibleLiteralSum_def {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A Ainv : Matrix n n ℝ) (B : Matrix n m ℝ) (x_p0 : n → ℝ) (u_p0 : m → ℝ) (j : ℕ) :
    eq12InvertibleLiteralSum A Ainv B x_p0 u_p0 j =
      (A ^ j) *ᵥ x_p0 +
        (∑ r ∈ Finset.range (j + 1),
          (if r = 0 then Ainv else A ^ (r - 1)) * B) *ᵥ u_p0 := by rfl

/-- **Counterexample to literal Eq. (10) (`eq12_*` identifier retained):** For the 1-state
discrete-time system `A = [[1]]` (`A⁻¹ = [[1]]`), `B = [[1]]`, `x_p0 = 0`, `u_p0 = 1`, and `M = 2`,
both `(A, B)` and `(planStateMat A 2, planInputMat A B 2)` are controllable, while the literal sum
evaluates to `1 ≠ 0 = x_p0` at `j = 0` and `3 ≠ 2 = A_p x_p0 + B_p u_p0` at `j = M`; the repaired
`interSampleRef` satisfies both boundary identities. -/
theorem eq12_literal_sum_fails_zero_and_period :
    (let A : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let B : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let x0 : Fin 1 → ℝ := ![0]
    let u0 : Fin 1 → ℝ := ![1]
    Matrix.IsControllable A B ∧
    Matrix.IsControllable (planStateMat A 2) (planInputMat A B 2) ∧
    A * A = 1 ∧
    eq12InvertibleLiteralSum A A B x0 u0 0 0 ≠ x0 0 ∧
    eq12InvertibleLiteralSum A A B x0 u0 2 0 ≠
      (planStateMat A 2 *ᵥ x0 + planInputMat A B 2 *ᵥ u0) 0 ∧
    interSampleRef A B x0 u0 0 = x0 ∧
    interSampleRef A B x0 u0 2 = planStateMat A 2 *ᵥ x0 + planInputMat A B 2 *ᵥ u0) := by
  intro A B x0 u0
  have hplan : Matrix.IsControllable (planStateMat A 2) (planInputMat A B 2) := by
    rw [Matrix.isControllable_real_iff_pbh]
    intro lam v hv _ hBv
    have hv0 : v 0 = 0 := by
      have h0 := congrFun hBv 0
      simpa [planInputMat_def, A, B, Matrix.mulVec, dotProduct, Finset.sum_range_succ] using h0
    apply hv
    ext i
    fin_cases i
    exact hv0
  refine ⟨isControllable_of_isControllable_plan hplan, hplan, ?_, ?_, ?_,
    interSampleRef_zero A B x0 u0, interSampleRef_period A B x0 u0 2⟩
  · ext i j
    fin_cases i; fin_cases j
    simp [A]
  · simp [eq12InvertibleLiteralSum, A, B, x0, u0]
  · simp [eq12InvertibleLiteralSum, planStateMat_def, planInputMat_def, A, B, x0, u0,
      Finset.sum_range_succ]

/-- **Singular-plant counterexample to literal Eq. (10) (`eq12_*` identifier retained):** For the
singular 2-state plant `A = !![0, 1; 0, 1]`, `B = !![0; 1]` with `M = 2 > 1`, both `(A, B)` and the
multi-rate planning pair `(planStateMat A 2, planInputMat A B 2)` satisfy Standing Assumption 2
(controllability), while `A` has determinant `0` and is not invertible (`¬ IsUnit A`, so `A⁻¹`
does not exist at `m = 0`). Meanwhile `interSampleRef` is well-defined without matrix inversion and
reaches `[0, 1]ᵀ` at `j = 1`. -/
theorem eq12_singular_double_integrator_not_isUnit :
    (let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 1]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    let x0 : Fin 2 → ℝ := ![0, 0]
    let u0 : Fin 1 → ℝ := ![1]
    Matrix.IsControllable A B ∧
    Matrix.IsControllable (planStateMat A 2) (planInputMat A B 2) ∧
    A.det = 0 ∧
    ¬ IsUnit A ∧
    interSampleRef A B x0 u0 1 = ![0, 1]) := by
  intro A B x0 u0
  have hplan : Matrix.IsControllable (planStateMat A 2) (planInputMat A B 2) := by
    rw [Matrix.isControllable_real_iff_pbh]
    intro lam v hv hAv hBv
    have hB0 : v 0 + 2 * v 1 = 0 := by
      have h0 := congrFun hBv 0
      have h0' : v 0 + (1 + 1) * v 1 = 0 := by
        simpa [planInputMat_def, A, B, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Finset.sum_range_succ] using h0
      calc v 0 + 2 * v 1 = v 0 + (1 + 1) * v 1 := by ring
        _ = 0 := h0'
    have hA0 : lam * v 0 = 0 := by
      have h0 := congrFun hAv 0
      simpa [planStateMat_def, A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, pow_two] using h0
    have hA1 : v 0 + v 1 = lam * v 1 := by
      have h1 := congrFun hAv 1
      simpa [planStateMat_def, A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, pow_two] using h1
    have hsum : 2 * (v 0 + v 1) = 0 := by
      calc 2 * (v 0 + v 1) = 2 * (lam * v 1) := by rw [hA1]
        _ = lam * (v 0 + 2 * v 1) - lam * v 0 := by ring
        _ = 0 := by rw [hB0, hA0]; ring
    have hv1 : v 1 = 0 := by
      calc v 1 = (v 0 + 2 * v 1) - (2 * (v 0 + v 1)) / 2 := by ring
        _ = 0 := by rw [hB0, hsum]; ring
    have hv0 : v 0 = 0 := by
      calc v 0 = (v 0 + 2 * v 1) - 2 * v 1 := by ring
        _ = 0 := by rw [hB0, hv1]; ring
    apply hv
    ext i
    fin_cases i <;> assumption
  have hdet : A.det = 0 := by simp [A, Matrix.det_fin_two]
  refine ⟨isControllable_of_isControllable_plan hplan, hplan, hdet, ?_, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, hdet]
    exact not_isUnit_zero
  · ext i
    fin_cases i <;>
      simp [interSampleRef_def, planStateMat_def, planInputMat_def, A, B, x0, u0]

/-- **Counterexample to literal Eq. (A1) (`eq18_*` identifier retained):** For symmetric positive-
definite inertia `I = 1`, steady angular velocity `W = ![1, 0, 0]`, zero angular acceleration
`dW = 0`, and zero applied torque `T = 0`, the true rotational Euler equation `newtonEulerRotEq`
holds (`I *ᵥ dW + W ⨯₃ (I *ᵥ W) = 0`), whereas omitting the overdot on `W` gives
`I *ᵥ W + W ⨯₃ (I *ᵥ W) = ![1, 0, 0] ≠ 0`. -/
theorem eq18_missing_overdot_counterexample :
    (let I : Matrix (Fin 3) (Fin 3) ℝ := 1
    let W : Fin 3 → ℝ := ![1, 0, 0]
    let dW : Fin 3 → ℝ := 0
    let T : Fin 3 → ℝ := 0
    I.IsSymm ∧
    newtonEulerRotEq I W dW T ∧
    I *ᵥ W + W ⨯₃ (I *ᵥ W) ≠ T) := by
  intro I W dW T
  refine ⟨Matrix.isSymm_one, ?_, ?_⟩
  · simp [newtonEulerRotEq_iff, I, W, dW, T]
  · intro heq
    have h0 := congrFun heq 0
    simp [I, W, T] at h0

end Papers.arxiv_2203_14269
