module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Dutta, Bharat Kumar, Deepmala, A. K.
   Das, "Solution of Tensor Complementarity Problem Using Homotopy Function", arXiv:2205.02042,
   https://arxiv.org/abs/2205.02042. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02042.Defs
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.Real.Sign
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Initial Predictor Direction and Modified Homotopy Continuation Operators

Formalization of Algorithm 1 (Modified Homotopy Continuation Method) and the initial predictor
direction sign theorem from Section 3 of Dutta, Kumar, Deepmala, and Das (`arXiv:2205.02042`):

1. **Initial Jacobian blocks at `(v^{(0)}, 1)`**: the `4n × 4n` state Jacobian
   `initialJacobianV` (`R₁^{(0)} = ∂_v H(v^{(0)}, v^{(0)}, 1)`), the `4n`-vector parameter
   derivative `initialDerivativeMu` (`R₂^{(0)} = ∂_μ H(v^{(0)}, v^{(0)}, 1)`), the exact
   product formula `det_initialJacobianV_eq_prod` (`det R₁^{(0)} = ∏ i, x_i^{(0)} w_i^{(0)}`),
   and strict positivity / invertibility on `interiorDomain ι`.
2. **Algorithm 1 predictor-corrector operators**: the initial tangent vector `initialTangentVec`
   (`s^{(0)}`), unit normalization `initialPredictorNorm` (`n₀`), initial predictor direction
   `positivePredictorDirection` (`τ^{(0)}`), general step predictor direction
   `stepPredictorDirection` (`τ^{(i)}`), Moore-Penrose pseudoinverse identities
   `pinv_eq_transpose_mul_inv_of_isUnit` and `mul_pinv_eq_one_of_isUnit` (`J⁺ = Jᵀ (J Jᵀ)⁻¹`),
   and the three-stage predictor-corrector step `predictorCorrectorStep` together with its `m`-fold
   iteration `iteratedPredictorCorrectorStep`.
3. **Predictor direction sign theorem** (`det_augmentedPredictorMatrix_eq`,
   `det_augmentedPredictorMatrix_neg`, `sign_det_augmentedPredictorMatrix_eq_neg_one`): via the
   Schur complement determinant formula `Matrix.det_fromBlocks₁₁`, the augmented Jacobian matrix
   at `(v^{(0)}, 1)` has determinant `-n₀ ∏ i, x_i^{(0)} w_i^{(0)} < 0` on `interiorDomain ι`.
-/

public section

open Filter Matrix Set

namespace Papers.arxiv_2205_02042

/-! ### Part 1: Initial Jacobian Blocks at `(v^{(0)}, 1)` -/

section InitialJacobian

/-- The `4n × 4n` state Jacobian block `R₁^{(0)} = ∂_v H(v^{(0)}, v^{(0)}, 1)` indexed by
`Fin 4 × ι`, with nonzero `ι × ι` blocks `(0, 0) ↦ I`, `(1, 0) ↦ Z₁^{(0)}`,
`(1, 2) ↦ X^{(0)}`, `(2, 1) ↦ Z₂^{(0)}`, `(2, 3) ↦ W^{(0)}`, and `(3, 1) ↦ I`. -/
def initialJacobianV {ι : Type*} [DecidableEq ι] (v₀ : StateSpace ι) :
    Matrix (Fin 4 × ι) (Fin 4 × ι) ℝ :=
  Matrix.of fun p q : Fin 4 × ι ↦
    match p.1, q.1 with
    | 0, 0 => (1 : Matrix ι ι ℝ) p.2 q.2
    | 1, 0 => Matrix.diagonal v₀.2.2.1 p.2 q.2
    | 1, 2 => Matrix.diagonal v₀.1 p.2 q.2
    | 2, 1 => Matrix.diagonal v₀.2.2.2 p.2 q.2
    | 2, 3 => Matrix.diagonal v₀.2.1 p.2 q.2
    | 3, 1 => (1 : Matrix ι ι ℝ) p.2 q.2
    | _, _ => 0

/-- Definitional expansion of `initialJacobianV`. -/
theorem initialJacobianV_def {ι : Type*} [DecidableEq ι] (v₀ : StateSpace ι) :
    initialJacobianV v₀ =
      Matrix.of fun p q : Fin 4 × ι ↦
        match p.1, q.1 with
        | 0, 0 => (1 : Matrix ι ι ℝ) p.2 q.2
        | 1, 0 => Matrix.diagonal v₀.2.2.1 p.2 q.2
        | 1, 2 => Matrix.diagonal v₀.1 p.2 q.2
        | 2, 1 => Matrix.diagonal v₀.2.2.2 p.2 q.2
        | 2, 3 => Matrix.diagonal v₀.2.1 p.2 q.2
        | 3, 1 => (1 : Matrix ι ι ℝ) p.2 q.2
        | _, _ => 0 := by
  rfl

/-- Entry evaluation of `initialJacobianV`. -/
@[simp]
theorem initialJacobianV_apply {ι : Type*} [DecidableEq ι] (v₀ : StateSpace ι)
    (p q : Fin 4 × ι) :
    initialJacobianV v₀ p q =
      match p.1, q.1 with
      | 0, 0 => (1 : Matrix ι ι ℝ) p.2 q.2
      | 1, 0 => Matrix.diagonal v₀.2.2.1 p.2 q.2
      | 1, 2 => Matrix.diagonal v₀.1 p.2 q.2
      | 2, 1 => Matrix.diagonal v₀.2.2.2 p.2 q.2
      | 2, 3 => Matrix.diagonal v₀.2.1 p.2 q.2
      | 3, 1 => (1 : Matrix ι ι ℝ) p.2 q.2
      | _, _ => 0 := by
  rfl

/-- Local `4 × 4` block of `initialJacobianV v₀` at coordinate `i : ι`. -/
private def initialJacobianBlock {ι : Type*} (v₀ : StateSpace ι) (i : ι) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b : Fin 4 ↦
    match a, b with
    | 0, 0 => 1
    | 1, 0 => v₀.2.2.1 i
    | 1, 2 => v₀.1 i
    | 2, 1 => v₀.2.2.2 i
    | 2, 3 => v₀.2.1 i
    | 3, 1 => 1
    | _, _ => 0

private lemma initialJacobianV_eq_blockDiagonal {ι : Type*} [DecidableEq ι]
    (v₀ : StateSpace ι) :
    initialJacobianV v₀ = Matrix.blockDiagonal (initialJacobianBlock v₀) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [initialJacobianV_apply, Matrix.blockDiagonal_apply, initialJacobianBlock,
    Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    fin_cases a <;> fin_cases b <;> simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
    fin_cases a <;> fin_cases b <;> simp [hij]

private lemma det_initialJacobianBlock {ι : Type*} (v₀ : StateSpace ι) (i : ι) :
    (initialJacobianBlock v₀ i).det = v₀.1 i * v₀.2.1 i := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, initialJacobianBlock]

/-- The determinant of `initialJacobianV v₀` equals `∏ i : ι, v₀.1 i * v₀.2.1 i`. -/
theorem det_initialJacobianV_eq_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v₀ : StateSpace ι) :
    (initialJacobianV v₀).det = ∏ i : ι, v₀.1 i * v₀.2.1 i := by
  rw [initialJacobianV_eq_blockDiagonal, Matrix.det_blockDiagonal]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact det_initialJacobianBlock v₀ i

/-- On `interiorDomain ι`, `initialJacobianV v₀` has strictly positive determinant. -/
theorem det_initialJacobianV_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v₀ : StateSpace ι} (hv₀ : v₀ ∈ interiorDomain ι) :
    0 < (initialJacobianV v₀).det := by
  rw [det_initialJacobianV_eq_prod]
  rcases mem_interiorDomain.mp hv₀ with ⟨hx, hw, _, _⟩
  exact Finset.prod_pos fun i _ ↦ mul_pos (hx i) (hw i)

/-- On `interiorDomain ι`, the determinant of `initialJacobianV v₀` is a unit in `ℝ`. -/
theorem isUnit_det_initialJacobianV {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v₀ : StateSpace ι} (hv₀ : v₀ ∈ interiorDomain ι) :
    IsUnit (initialJacobianV v₀).det :=
  (det_initialJacobianV_pos hv₀).ne'.isUnit

/-- On `interiorDomain ι`, `initialJacobianV v₀` is nonsingular (`IsUnit`). -/
theorem isUnit_initialJacobianV {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v₀ : StateSpace ι} (hv₀ : v₀ ∈ interiorDomain ι) :
    IsUnit (initialJacobianV v₀) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_initialJacobianV hv₀)

/-- The `4n`-vector parameter derivative `R₂^{(0)} = ∂_μ H(v^{(0)}, v^{(0)}, 1)` indexed by
`Fin 4 × ι`, with blocks:
- block `0`: `-(w^{(0)} - z₁^{(0)} + (m - 1)(Â (x^{(0)})^{m - 2})ᵀ (x^{(0)} - z₂^{(0)}))`
- block `1`: `-Z₁^{(0)} x^{(0)}`
- block `2`: `-Z₂^{(0)} w^{(0)} - X^{(0)} w^{(0)}`
- block `3`: `A (x^{(0)})^{m - 1} + q - w^{(0)}`. -/
noncomputable def initialDerivativeMu {m : ℕ} {ι : Type*} [Fintype ι]
    (A : (Fin m → ι) → ℝ) (q : ι → ℝ) (v₀ : StateSpace ι) : Fin 4 × ι → ℝ :=
  fun p ↦ match p.1 with
  | 0 =>
    -(v₀.2.1 - v₀.2.2.1 +
      ((m : ℝ) - 1) •
        ((Complementarity.tensorMulMat (Complementarity.partialSymmetrize A) v₀.1)ᵀ *ᵥ
          (v₀.1 - v₀.2.2.2))) p.2
  | 1 => -(v₀.2.2.1 p.2 * v₀.1 p.2)
  | 2 => -(v₀.2.2.2 p.2 * v₀.2.1 p.2 + v₀.1 p.2 * v₀.2.1 p.2)
  | 3 => (Complementarity.tensorMulVec A v₀.1 + q - v₀.2.1) p.2

/-- Definitional expansion of `initialDerivativeMu`. -/
theorem initialDerivativeMu_def {m : ℕ} {ι : Type*} [Fintype ι]
    (A : (Fin m → ι) → ℝ) (q : ι → ℝ) (v₀ : StateSpace ι) :
    initialDerivativeMu A q v₀ =
      fun p ↦ match p.1 with
      | 0 =>
        -(v₀.2.1 - v₀.2.2.1 +
          ((m : ℝ) - 1) •
            ((Complementarity.tensorMulMat (Complementarity.partialSymmetrize A) v₀.1)ᵀ *ᵥ
              (v₀.1 - v₀.2.2.2))) p.2
      | 1 => -(v₀.2.2.1 p.2 * v₀.1 p.2)
      | 2 => -(v₀.2.2.2 p.2 * v₀.2.1 p.2 + v₀.1 p.2 * v₀.2.1 p.2)
      | 3 => (Complementarity.tensorMulVec A v₀.1 + q - v₀.2.1) p.2 := by
  rfl

/-- Coordinate evaluation of `initialDerivativeMu`. -/
@[simp]
theorem initialDerivativeMu_apply {m : ℕ} {ι : Type*} [Fintype ι]
    (A : (Fin m → ι) → ℝ) (q : ι → ℝ) (v₀ : StateSpace ι) (p : Fin 4 × ι) :
    initialDerivativeMu A q v₀ p =
      match p.1 with
      | 0 =>
        -(v₀.2.1 - v₀.2.2.1 +
          ((m : ℝ) - 1) •
            ((Complementarity.tensorMulMat (Complementarity.partialSymmetrize A) v₀.1)ᵀ *ᵥ
              (v₀.1 - v₀.2.2.2))) p.2
      | 1 => -(v₀.2.2.1 p.2 * v₀.1 p.2)
      | 2 => -(v₀.2.2.2 p.2 * v₀.2.1 p.2 + v₀.1 p.2 * v₀.2.1 p.2)
      | 3 => (Complementarity.tensorMulVec A v₀.1 + q - v₀.2.1) p.2 := by
  rfl

end InitialJacobian

/-! ### Part 2: Modified Homotopy Continuation Algorithm Operators -/

section AlgorithmOperators

/-- Initial tangent vector `s^{(0)} = (R₁^{(0)})⁻¹ R₂^{(0)}` for the homotopy predictor. -/
noncomputable def initialTangentVec {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : (Fin m → ι) → ℝ) (q : ι → ℝ) (v₀ : StateSpace ι) : Fin 4 × ι → ℝ :=
  (initialJacobianV v₀)⁻¹ *ᵥ initialDerivativeMu A q v₀

/-- Definitional expansion of `initialTangentVec`. -/
theorem initialTangentVec_def {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : (Fin m → ι) → ℝ) (q : ι → ℝ) (v₀ : StateSpace ι) :
    initialTangentVec A q v₀ = (initialJacobianV v₀)⁻¹ *ᵥ initialDerivativeMu A q v₀ := by
  rfl

/-- Coordinate evaluation of `initialTangentVec`. -/
@[simp]
theorem initialTangentVec_apply {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : (Fin m → ι) → ℝ) (q : ι → ℝ) (v₀ : StateSpace ι) (k : Fin 4 × ι) :
    initialTangentVec A q v₀ k = ((initialJacobianV v₀)⁻¹ *ᵥ initialDerivativeMu A q v₀) k := by
  rfl

/-- Euclidean normalization factor `n₀ = √(1 + ‖s^{(0)}‖₂²)` for the initial predictor. -/
noncomputable def initialPredictorNorm {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : (Fin m → ι) → ℝ) (q : ι → ℝ) (v₀ : StateSpace ι) : ℝ :=
  Real.sqrt (1 + ∑ k : Fin 4 × ι, (initialTangentVec A q v₀ k) ^ 2)

/-- Definitional expansion of `initialPredictorNorm`. -/
theorem initialPredictorNorm_def {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : (Fin m → ι) → ℝ) (q : ι → ℝ) (v₀ : StateSpace ι) :
    initialPredictorNorm A q v₀ =
      Real.sqrt (1 + ∑ k : Fin 4 × ι, (initialTangentVec A q v₀ k) ^ 2) := by
  rfl

/-- Lower bound `1 ≤ initialPredictorNorm A q v₀`. -/
theorem initialPredictorNorm_one_le {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : (Fin m → ι) → ℝ) (q : ι → ℝ) (v₀ : StateSpace ι) :
    1 ≤ initialPredictorNorm A q v₀ := by
  have hnonneg : 0 ≤ ∑ k : Fin 4 × ι, (initialTangentVec A q v₀ k) ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  calc
    (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (1 + ∑ k : Fin 4 × ι, (initialTangentVec A q v₀ k) ^ 2) :=
      Real.sqrt_le_sqrt (by linarith)

/-- Strict positivity `0 < initialPredictorNorm A q v₀`. -/
theorem initialPredictorNorm_pos {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : (Fin m → ι) → ℝ) (q : ι → ℝ) (v₀ : StateSpace ι) :
    0 < initialPredictorNorm A q v₀ :=
  lt_of_lt_of_le zero_lt_one (initialPredictorNorm_one_le A q v₀)

/-- Nonvanishing `initialPredictorNorm A q v₀ ≠ 0`. -/
theorem initialPredictorNorm_ne_zero {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : (Fin m → ι) → ℝ) (q : ι → ℝ) (v₀ : StateSpace ι) :
    initialPredictorNorm A q v₀ ≠ 0 :=
  (initialPredictorNorm_pos A q v₀).ne'

/-- Squaring `initialPredictorNorm` yields `1 + ∑ k, (s^{(0)} k)²`. -/
theorem sq_initialPredictorNorm {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : (Fin m → ι) → ℝ) (q : ι → ℝ) (v₀ : StateSpace ι) :
    (initialPredictorNorm A q v₀) ^ 2 =
      1 + ∑ k : Fin 4 × ι, (initialTangentVec A q v₀ k) ^ 2 := by
  rw [initialPredictorNorm_def]
  refine Real.sq_sqrt ?_
  have hnonneg : 0 ≤ ∑ k : Fin 4 × ι, (initialTangentVec A q v₀ k) ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  linarith

/-- Positive initial predictor direction `τ^{(0)} = (1 / n₀) [s^{(0)}; -1]` in
`(Fin 4 × ι) ⊕ Unit → ℝ`. -/
noncomputable def positivePredictorDirection {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : (Fin m → ι) → ℝ) (q : ι → ℝ) (v₀ : StateSpace ι) : (Fin 4 × ι) ⊕ Unit → ℝ :=
  Sum.elim ((initialPredictorNorm A q v₀)⁻¹ • initialTangentVec A q v₀)
    (fun _ ↦ -(initialPredictorNorm A q v₀)⁻¹)

/-- Definitional expansion of `positivePredictorDirection`. -/
theorem positivePredictorDirection_def {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : (Fin m → ι) → ℝ) (q : ι → ℝ) (v₀ : StateSpace ι) :
    positivePredictorDirection A q v₀ =
      Sum.elim ((initialPredictorNorm A q v₀)⁻¹ • initialTangentVec A q v₀)
        (fun _ ↦ -(initialPredictorNorm A q v₀)⁻¹) := by
  rfl

/-- State-block evaluation of `positivePredictorDirection`. -/
@[simp]
theorem positivePredictorDirection_inl {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : (Fin m → ι) → ℝ) (q : ι → ℝ) (v₀ : StateSpace ι) (k : Fin 4 × ι) :
    positivePredictorDirection A q v₀ (Sum.inl k) =
      (initialPredictorNorm A q v₀)⁻¹ * initialTangentVec A q v₀ k := by
  rfl

/-- Homotopy-parameter (`μ`) component of `positivePredictorDirection`. -/
@[simp]
theorem positivePredictorDirection_inr {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : (Fin m → ι) → ℝ) (q : ι → ℝ) (v₀ : StateSpace ι) (u : Unit) :
    positivePredictorDirection A q v₀ (Sum.inr u) = -(initialPredictorNorm A q v₀)⁻¹ := by
  rfl

/-- The initial `μ`-direction satisfies `τ^{(0)}_μ < 0` (`dμ/ds(0) < 0`). -/
theorem positivePredictorDirection_inr_neg {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : (Fin m → ι) → ℝ) (q : ι → ℝ) (v₀ : StateSpace ι) :
    positivePredictorDirection A q v₀ (Sum.inr ()) < 0 := by
  rw [positivePredictorDirection_inr, neg_lt_zero, inv_pos]
  exact initialPredictorNorm_pos A q v₀

/-- `positivePredictorDirection` has Euclidean norm squared equal to `1`. -/
theorem norm_sq_positivePredictorDirection {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : (Fin m → ι) → ℝ) (q : ι → ℝ) (v₀ : StateSpace ι) :
    ∑ z : (Fin 4 × ι) ⊕ Unit, (positivePredictorDirection A q v₀ z) ^ 2 = 1 := by
  rw [Fintype.sum_sum_type, Finset.univ_unique (α := Unit), Finset.sum_singleton]
  simp only [positivePredictorDirection_inl, positivePredictorDirection_inr, mul_pow, neg_sq]
  rw [← Finset.mul_sum]
  have hn := sq_initialPredictorNorm A q v₀
  have hne : (initialPredictorNorm A q v₀) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (initialPredictorNorm_ne_zero A q v₀)
  calc
    (initialPredictorNorm A q v₀)⁻¹ ^ 2 *
          ∑ i : Fin 4 × ι, (initialTangentVec A q v₀ i) ^ 2 +
        (initialPredictorNorm A q v₀)⁻¹ ^ 2
      = (initialPredictorNorm A q v₀)⁻¹ ^ 2 *
          (1 + ∑ k : Fin 4 × ι, (initialTangentVec A q v₀ k) ^ 2) := by ring
    _ = ((initialPredictorNorm A q v₀) ^ 2)⁻¹ * (initialPredictorNorm A q v₀) ^ 2 := by
        rw [inv_pow, hn]
    _ = 1 := inv_mul_cancel₀ hne

/-- The positive predictor direction `τ^{(0)}` lies in the tangent kernel of
`DH(v^{(0)}, v^{(0)}, 1)`: `R₁^{(0)} (n₀⁻¹ s^{(0)}) + (-n₀⁻¹) R₂^{(0)} = 0`. -/
theorem initialJacobian_mulVec_positivePredictorDirection_eq_zero {m : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (A : (Fin m → ι) → ℝ) (q : ι → ℝ)
    {v₀ : StateSpace ι} (hv₀ : v₀ ∈ interiorDomain ι) :
    initialJacobianV v₀ *ᵥ ((initialPredictorNorm A q v₀)⁻¹ • initialTangentVec A q v₀) +
      (-(initialPredictorNorm A q v₀)⁻¹) • initialDerivativeMu A q v₀ = 0 := by
  have hunit : IsUnit (initialJacobianV v₀).det := isUnit_det_initialJacobianV hv₀
  have hmul : initialJacobianV v₀ *ᵥ initialTangentVec A q v₀ = initialDerivativeMu A q v₀ := by
    rw [initialTangentVec_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit,
      Matrix.one_mulVec]
  rw [Matrix.mulVec_smul, hmul, ← add_smul, add_neg_cancel, zero_smul]

/-- General predictor tangent direction `τ^{(i)}` for continuation steps:
given `J_v = ∂_v H(v^{(i)}, μ_i)` and `J_μ = ∂_μ H(v^{(i)}, μ_i)`, sets
`s^{(i)} = J_v⁻¹ J_μ`, `n_i = √(1 + ‖s^{(i)}‖₂²)`, `ξ^{(i)} = n_i⁻¹ [s^{(i)}; -1]`, and chooses
`τ^{(i)} = ξ^{(i)}` if `0 < det J_v` and `τ^{(i)} = -ξ^{(i)}` otherwise. -/
noncomputable def stepPredictorDirection {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Jv : Matrix (Fin 4 × ι) (Fin 4 × ι) ℝ) (Jmu : Fin 4 × ι → ℝ) :
    (Fin 4 × ι) ⊕ Unit → ℝ :=
  let s : Fin 4 × ι → ℝ := Jv⁻¹ *ᵥ Jmu
  let n : ℝ := Real.sqrt (1 + ∑ k : Fin 4 × ι, (s k) ^ 2)
  let xi : (Fin 4 × ι) ⊕ Unit → ℝ := Sum.elim (n⁻¹ • s) (fun _ ↦ -n⁻¹)
  if 0 < Jv.det then xi else -xi

/-- Definitional expansion of `stepPredictorDirection`. -/
theorem stepPredictorDirection_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Jv : Matrix (Fin 4 × ι) (Fin 4 × ι) ℝ) (Jmu : Fin 4 × ι → ℝ) :
    stepPredictorDirection Jv Jmu =
      let s : Fin 4 × ι → ℝ := Jv⁻¹ *ᵥ Jmu
      let n : ℝ := Real.sqrt (1 + ∑ k : Fin 4 × ι, (s k) ^ 2)
      let xi : (Fin 4 × ι) ⊕ Unit → ℝ := Sum.elim (n⁻¹ • s) (fun _ ↦ -n⁻¹)
      if 0 < Jv.det then xi else -xi := by
  rfl

/-- Evaluation of `stepPredictorDirection` when `0 < Jv.det`. -/
theorem stepPredictorDirection_of_det_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Jv : Matrix (Fin 4 × ι) (Fin 4 × ι) ℝ} (Jmu : Fin 4 × ι → ℝ) (hpos : 0 < Jv.det) :
    stepPredictorDirection Jv Jmu =
      let s : Fin 4 × ι → ℝ := Jv⁻¹ *ᵥ Jmu
      let n : ℝ := Real.sqrt (1 + ∑ k : Fin 4 × ι, (s k) ^ 2)
      Sum.elim (n⁻¹ • s) (fun _ ↦ -n⁻¹) := by
  simp [stepPredictorDirection_def, hpos]

/-- Evaluation of `stepPredictorDirection` when `¬ 0 < Jv.det`. -/
theorem stepPredictorDirection_of_det_nonpos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Jv : Matrix (Fin 4 × ι) (Fin 4 × ι) ℝ} (Jmu : Fin 4 × ι → ℝ) (hnonpos : ¬ 0 < Jv.det) :
    stepPredictorDirection Jv Jmu =
      -(let s : Fin 4 × ι → ℝ := Jv⁻¹ *ᵥ Jmu
        let n : ℝ := Real.sqrt (1 + ∑ k : Fin 4 × ι, (s k) ^ 2)
        Sum.elim (n⁻¹ • s) (fun _ ↦ -n⁻¹)) := by
  simp [stepPredictorDirection_def, hnonpos]

/-- At `(v^{(0)}, 1)` with `v₀ ∈ interiorDomain ι`, `stepPredictorDirection` coincides with
`positivePredictorDirection`. -/
theorem stepPredictorDirection_initial_eq {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : (Fin m → ι) → ℝ) (q : ι → ℝ) {v₀ : StateSpace ι} (hv₀ : v₀ ∈ interiorDomain ι) :
    stepPredictorDirection (initialJacobianV v₀) (initialDerivativeMu A q v₀) =
      positivePredictorDirection A q v₀ := by
  rw [stepPredictorDirection_of_det_pos _ (det_initialJacobianV_pos hv₀)]
  rfl

/-- When `J * Jᵀ` is invertible (`IsUnit (J * Jᵀ)`), the canonical Moore-Penrose pseudoinverse
`J.pinv` of a real matrix `J : Matrix α β ℝ` equals `Jᵀ * (J * Jᵀ)⁻¹`. -/
theorem pinv_eq_transpose_mul_inv_of_isUnit {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] {J : Matrix α β ℝ} (hJ : IsUnit (J * Jᵀ)) :
    J.pinv = Jᵀ * (J * Jᵀ)⁻¹ := by
  have hJ' : IsUnit (J * Jᴴ) := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hJ
  have hinj : Function.Injective J.vecMul :=
    (Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective J).mp hJ'
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.pinv_eq_of_vecMul_injective hinj

/-- When `J * Jᵀ` is invertible (`IsUnit (J * Jᵀ)`), `J.pinv` is a right inverse of `J`:
`J * J.pinv = 1`. -/
theorem mul_pinv_eq_one_of_isUnit {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    {J : Matrix α β ℝ} (hJ : IsUnit (J * Jᵀ)) :
    J * J.pinv = 1 := by
  rw [pinv_eq_transpose_mul_inv_of_isUnit hJ, ← Matrix.mul_assoc]
  exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hJ)

/-- Pack a state-parameter pair `(v, μ) : StateSpace ι × ℝ` into `(Fin 4 × ι) ⊕ Unit → ℝ`. -/
def packStateMu {ι : Type*} (v : StateSpace ι) (μ : ℝ) : (Fin 4 × ι) ⊕ Unit → ℝ :=
  Sum.elim
    (fun p ↦ match p.1 with
      | 0 => v.1 p.2
      | 1 => v.2.1 p.2
      | 2 => v.2.2.1 p.2
      | 3 => v.2.2.2 p.2)
    (fun _ ↦ μ)

/-- Unpack a combined vector `y : (Fin 4 × ι) ⊕ Unit → ℝ` into `StateSpace ι × ℝ`. -/
def unpackStateMu {ι : Type*} (y : (Fin 4 × ι) ⊕ Unit → ℝ) : StateSpace ι × ℝ :=
  ((fun i ↦ y (Sum.inl (0, i)),
    fun i ↦ y (Sum.inl (1, i)),
    fun i ↦ y (Sum.inl (2, i)),
    fun i ↦ y (Sum.inl (3, i))),
   y (Sum.inr ()))

/-- `unpackStateMu` is a left inverse to `packStateMu`. -/
@[simp]
theorem unpackStateMu_packStateMu {ι : Type*} (v : StateSpace ι) (μ : ℝ) :
    unpackStateMu (packStateMu v μ) = (v, μ) := by
  rcases v with ⟨x, w, z₁, z₂⟩
  rfl

/-- `packStateMu` is a left inverse to `unpackStateMu`. -/
@[simp]
theorem packStateMu_unpackStateMu {ι : Type*} (y : (Fin 4 × ι) ⊕ Unit → ℝ) :
    packStateMu (unpackStateMu y).1 (unpackStateMu y).2 = y := by
  ext z
  rcases z with ⟨a, i⟩ | u
  · fin_cases a <;> rfl
  · cases u
    rfl

/-- Left-summand evaluation of `packStateMu`. -/
@[simp]
theorem packStateMu_inl {ι : Type*} (v : StateSpace ι) (μ : ℝ) (p : Fin 4 × ι) :
    packStateMu v μ (Sum.inl p) = match p.1 with
      | 0 => v.1 p.2
      | 1 => v.2.1 p.2
      | 2 => v.2.2.1 p.2
      | 3 => v.2.2.2 p.2 := by
  rfl

/-- Right-summand evaluation of `packStateMu`. -/
@[simp]
theorem packStateMu_inr {ι : Type*} (v : StateSpace ι) (μ : ℝ) (u : Unit) :
    packStateMu v μ (Sum.inr u) = μ := by
  rfl

/-- Packed homotopy residual `H(v, v^{(0)}, μ)` viewed as a map
`((Fin 4 × ι) ⊕ Unit → ℝ) → (Fin 4 × ι → ℝ)`. -/
noncomputable def packHomotopyResidual (m : ℕ) {ι : Type*} [Fintype ι]
    (A : (Fin m → ι) → ℝ) (q : ι → ℝ) (v₀ : StateSpace ι)
    (y : (Fin 4 × ι) ⊕ Unit → ℝ) : Fin 4 × ι → ℝ :=
  let p := unpackStateMu y
  fun k ↦ match k.1 with
  | 0 => homotopyFun₁ m A p.1 v₀ p.2 k.2
  | 1 => homotopyFun₂ p.1 v₀ p.2 k.2
  | 2 => homotopyFun₃ p.1 v₀ p.2 k.2
  | 3 => homotopyFun₄ m A q p.1 v₀ p.2 k.2

/-- Vanishing of `packHomotopyResidual` at `packStateMu v μ` is equivalent to
`homotopyFun m A q v v₀ μ = 0`. -/
theorem packHomotopyResidual_packStateMu_eq_zero_iff (m : ℕ) {ι : Type*} [Fintype ι]
    (A : (Fin m → ι) → ℝ) (q : ι → ℝ) (v v₀ : StateSpace ι) (μ : ℝ) :
    packHomotopyResidual m A q v₀ (packStateMu v μ) = 0 ↔ homotopyFun m A q v v₀ μ = 0 := by
  rw [homotopyFun_eq_zero_iff]
  simp only [packHomotopyResidual, unpackStateMu_packStateMu, funext_iff, Pi.zero_apply]
  constructor
  · intro h
    refine ⟨fun i ↦ h (0, i), fun i ↦ h (1, i), fun i ↦ h (2, i), fun i ↦ h (3, i)⟩
  · rintro ⟨h1, h2, h3, h4⟩ ⟨a, i⟩
    fin_cases a
    · exact h1 i
    · exact h2 i
    · exact h3 i
    · exact h4 i

/-- Euler predictor step `ỹ = y + a • τ` along tangent direction `τ` with step size `a`. -/
def eulerPredictorStep {ι : Type*} (τ : (Fin 4 × ι) ⊕ Unit → ℝ) (a : ℝ)
    (y : (Fin 4 × ι) ⊕ Unit → ℝ) : (Fin 4 × ι) ⊕ Unit → ℝ :=
  y + a • τ

/-- Definitional expansion of `eulerPredictorStep`. -/
theorem eulerPredictorStep_def {ι : Type*} (τ : (Fin 4 × ι) ⊕ Unit → ℝ) (a : ℝ)
    (y : (Fin 4 × ι) ⊕ Unit → ℝ) :
    eulerPredictorStep τ a y = y + a • τ := by
  rfl

/-- Three-stage predictor-corrector step:
1. Euler predictor: `ỹ = y + a • τ`
2. First corrector: `ȳ = ỹ - J(ỹ)⁺ H(ỹ)`
3. Second corrector: `ȳ̄ = ỹ - 2 • (J(ỹ) + J(ȳ))⁺ H(ỹ)`
4. Third corrector: `y_next = ȳ̄ - J(ȳ)⁺ H(ȳ̄)`. -/
noncomputable def predictorCorrectorStep {ι : Type*} [Fintype ι]
    (H : ((Fin 4 × ι) ⊕ Unit → ℝ) → (Fin 4 × ι → ℝ))
    (J : ((Fin 4 × ι) ⊕ Unit → ℝ) → Matrix (Fin 4 × ι) ((Fin 4 × ι) ⊕ Unit) ℝ)
    (τ : (Fin 4 × ι) ⊕ Unit → ℝ) (a : ℝ) (y : (Fin 4 × ι) ⊕ Unit → ℝ) :
    (Fin 4 × ι) ⊕ Unit → ℝ :=
  let yTilde := eulerPredictorStep τ a y
  let yBar := yTilde - (J yTilde).pinv *ᵥ H yTilde
  let yDoubleBar :=
    yTilde - (2 : ℝ) • ((J yTilde + J yBar).pinv *ᵥ H yTilde)
  yDoubleBar - (J yBar).pinv *ᵥ H yDoubleBar

/-- Definitional expansion of `predictorCorrectorStep`. -/
theorem predictorCorrectorStep_def {ι : Type*} [Fintype ι]
    (H : ((Fin 4 × ι) ⊕ Unit → ℝ) → (Fin 4 × ι → ℝ))
    (J : ((Fin 4 × ι) ⊕ Unit → ℝ) → Matrix (Fin 4 × ι) ((Fin 4 × ι) ⊕ Unit) ℝ)
    (τ : (Fin 4 × ι) ⊕ Unit → ℝ) (a : ℝ) (y : (Fin 4 × ι) ⊕ Unit → ℝ) :
    predictorCorrectorStep H J τ a y =
      let yTilde := eulerPredictorStep τ a y
      let yBar := yTilde - (J yTilde).pinv *ᵥ H yTilde
      let yDoubleBar :=
        yTilde - (2 : ℝ) • ((J yTilde + J yBar).pinv *ᵥ H yTilde)
      yDoubleBar - (J yBar).pinv *ᵥ H yDoubleBar := by
  rfl

/-- `k`-fold repeated application of the three-stage `predictorCorrectorStep`. -/
noncomputable def iteratedPredictorCorrectorStep {ι : Type*} [Fintype ι]
    (H : ((Fin 4 × ι) ⊕ Unit → ℝ) → (Fin 4 × ι → ℝ))
    (J : ((Fin 4 × ι) ⊕ Unit → ℝ) → Matrix (Fin 4 × ι) ((Fin 4 × ι) ⊕ Unit) ℝ)
    (τ : (Fin 4 × ι) ⊕ Unit → ℝ) (a : ℝ) (k : ℕ) (y : (Fin 4 × ι) ⊕ Unit → ℝ) :
    (Fin 4 × ι) ⊕ Unit → ℝ :=
  (predictorCorrectorStep H J τ a)^[k] y

/-- Definitional expansion of `iteratedPredictorCorrectorStep`. -/
theorem iteratedPredictorCorrectorStep_def {ι : Type*} [Fintype ι]
    (H : ((Fin 4 × ι) ⊕ Unit → ℝ) → (Fin 4 × ι → ℝ))
    (J : ((Fin 4 × ι) ⊕ Unit → ℝ) → Matrix (Fin 4 × ι) ((Fin 4 × ι) ⊕ Unit) ℝ)
    (τ : (Fin 4 × ι) ⊕ Unit → ℝ) (a : ℝ) (k : ℕ) (y : (Fin 4 × ι) ⊕ Unit → ℝ) :
    iteratedPredictorCorrectorStep H J τ a k y = (predictorCorrectorStep H J τ a)^[k] y := by
  rfl

/-- If `y` is a zero of `H` (`H y = 0`) and the predictor step size is zero (`a = 0`), then
`predictorCorrectorStep` leaves `y` fixed. -/
theorem predictorCorrectorStep_fixed_of_zero {ι : Type*} [Fintype ι]
    {H : ((Fin 4 × ι) ⊕ Unit → ℝ) → (Fin 4 × ι → ℝ)}
    (J : ((Fin 4 × ι) ⊕ Unit → ℝ) → Matrix (Fin 4 × ι) ((Fin 4 × ι) ⊕ Unit) ℝ)
    (τ : (Fin 4 × ι) ⊕ Unit → ℝ) {y : (Fin 4 × ι) ⊕ Unit → ℝ} (hy : H y = 0) :
    predictorCorrectorStep H J τ 0 y = y := by
  simp [predictorCorrectorStep_def, eulerPredictorStep_def, hy]

/-- Any `k`-fold iteration of `predictorCorrectorStep` at `a = 0` fixes any zero `y` of `H`. -/
theorem iteratedPredictorCorrectorStep_fixed_of_zero {ι : Type*} [Fintype ι]
    {H : ((Fin 4 × ι) ⊕ Unit → ℝ) → (Fin 4 × ι → ℝ)}
    (J : ((Fin 4 × ι) ⊕ Unit → ℝ) → Matrix (Fin 4 × ι) ((Fin 4 × ι) ⊕ Unit) ℝ)
    (τ : (Fin 4 × ι) ⊕ Unit → ℝ) (k : ℕ) {y : (Fin 4 × ι) ⊕ Unit → ℝ} (hy : H y = 0) :
    iteratedPredictorCorrectorStep H J τ 0 k y = y := by
  rw [iteratedPredictorCorrectorStep_def]
  exact Function.iterate_fixed (predictorCorrectorStep_fixed_of_zero J τ hy) k

end AlgorithmOperators

/-! ### Part 3: Predictor Direction Sign Theorem -/

section PredictorDirectionSign

/-- Augmented `(4n + 1) × (4n + 1)` Jacobian-predictor matrix at `(v^{(0)}, 1)`:
`[[R₁^{(0)}, R₂^{(0)}], [τ^{(0)ᵀ}]]` with top-left block `initialJacobianV v₀`, top-right
column `initialDerivativeMu A q v₀`, bottom-left row
`(initialPredictorNorm A q v₀)⁻¹ • initialTangentVec A q v₀`, and bottom-right entry
`-(initialPredictorNorm A q v₀)⁻¹`. -/
noncomputable def augmentedPredictorMatrix {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : (Fin m → ι) → ℝ) (q : ι → ℝ) (v₀ : StateSpace ι) :
    Matrix ((Fin 4 × ι) ⊕ Unit) ((Fin 4 × ι) ⊕ Unit) ℝ :=
  Matrix.fromBlocks (initialJacobianV v₀)
    (Matrix.replicateCol Unit (initialDerivativeMu A q v₀))
    (Matrix.replicateRow Unit ((initialPredictorNorm A q v₀)⁻¹ • initialTangentVec A q v₀))
    (Matrix.diagonal (fun _ : Unit ↦ -(initialPredictorNorm A q v₀)⁻¹))

/-- Definitional expansion of `augmentedPredictorMatrix`. -/
theorem augmentedPredictorMatrix_def {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : (Fin m → ι) → ℝ) (q : ι → ℝ) (v₀ : StateSpace ι) :
    augmentedPredictorMatrix A q v₀ =
      Matrix.fromBlocks (initialJacobianV v₀)
        (Matrix.replicateCol Unit (initialDerivativeMu A q v₀))
        (Matrix.replicateRow Unit ((initialPredictorNorm A q v₀)⁻¹ • initialTangentVec A q v₀))
        (Matrix.diagonal (fun _ : Unit ↦ -(initialPredictorNorm A q v₀)⁻¹)) := by
  rfl

/-- Top-left block evaluation of `augmentedPredictorMatrix`. -/
@[simp]
theorem augmentedPredictorMatrix_inl_inl {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : (Fin m → ι) → ℝ) (q : ι → ℝ) (v₀ : StateSpace ι) (p r : Fin 4 × ι) :
    augmentedPredictorMatrix A q v₀ (Sum.inl p) (Sum.inl r) = initialJacobianV v₀ p r := by
  rfl

/-- Top-right block evaluation of `augmentedPredictorMatrix`. -/
@[simp]
theorem augmentedPredictorMatrix_inl_inr {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : (Fin m → ι) → ℝ) (q : ι → ℝ) (v₀ : StateSpace ι) (p : Fin 4 × ι) (u : Unit) :
    augmentedPredictorMatrix A q v₀ (Sum.inl p) (Sum.inr u) = initialDerivativeMu A q v₀ p := by
  rfl

/-- Bottom-left block evaluation of `augmentedPredictorMatrix`. -/
@[simp]
theorem augmentedPredictorMatrix_inr_inl {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : (Fin m → ι) → ℝ) (q : ι → ℝ) (v₀ : StateSpace ι) (u : Unit) (r : Fin 4 × ι) :
    augmentedPredictorMatrix A q v₀ (Sum.inr u) (Sum.inl r) =
      (initialPredictorNorm A q v₀)⁻¹ * initialTangentVec A q v₀ r := by
  rfl

/-- Bottom-right block evaluation of `augmentedPredictorMatrix`. -/
@[simp]
theorem augmentedPredictorMatrix_inr_inr {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : (Fin m → ι) → ℝ) (q : ι → ℝ) (v₀ : StateSpace ι) (u w : Unit) :
    augmentedPredictorMatrix A q v₀ (Sum.inr u) (Sum.inr w) =
      -(initialPredictorNorm A q v₀)⁻¹ := by
  rfl

/-- Whenever `IsUnit (initialJacobianV v₀).det`, the determinant of
`augmentedPredictorMatrix A q v₀` equals
`-(initialPredictorNorm A q v₀) * ∏ i : ι, v₀.1 i * v₀.2.1 i`. -/
theorem det_augmentedPredictorMatrix_eq_of_isUnit {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : (Fin m → ι) → ℝ) (q : ι → ℝ) {v₀ : StateSpace ι}
    (hdet : IsUnit (initialJacobianV v₀).det) :
    (augmentedPredictorMatrix A q v₀).det =
      -(initialPredictorNorm A q v₀) * ∏ i : ι, v₀.1 i * v₀.2.1 i := by
  let _ : Invertible (initialJacobianV v₀) :=
    Matrix.invertibleOfIsUnitDet (initialJacobianV v₀) hdet
  rw [augmentedPredictorMatrix_def, Matrix.det_fromBlocks₁₁, Matrix.det_unique (n := Unit)]
  simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.mul_apply,
    Matrix.replicateRow_apply, Matrix.replicateCol_apply, Matrix.invOf_eq_nonsing_inv,
    Pi.smul_apply, smul_eq_mul]
  have hsum :
      (∑ k : Fin 4 × ι,
        (∑ j : Fin 4 × ι,
          ((initialPredictorNorm A q v₀)⁻¹ * initialTangentVec A q v₀ j) *
            (initialJacobianV v₀)⁻¹ j k) *
          initialDerivativeMu A q v₀ k) =
      (initialPredictorNorm A q v₀)⁻¹ *
        ∑ j : Fin 4 × ι, (initialTangentVec A q v₀ j) ^ 2 := by
    calc
      (∑ k : Fin 4 × ι,
          (∑ j : Fin 4 × ι,
            ((initialPredictorNorm A q v₀)⁻¹ * initialTangentVec A q v₀ j) *
              (initialJacobianV v₀)⁻¹ j k) *
            initialDerivativeMu A q v₀ k)
        = ∑ k : Fin 4 × ι, ∑ j : Fin 4 × ι,
            (initialPredictorNorm A q v₀)⁻¹ * initialTangentVec A q v₀ j *
              ((initialJacobianV v₀)⁻¹ j k * initialDerivativeMu A q v₀ k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ j : Fin 4 × ι, ∑ k : Fin 4 × ι,
            (initialPredictorNorm A q v₀)⁻¹ * initialTangentVec A q v₀ j *
              ((initialJacobianV v₀)⁻¹ j k * initialDerivativeMu A q v₀ k) :=
          Finset.sum_comm
      _ = ∑ j : Fin 4 × ι,
            (initialPredictorNorm A q v₀)⁻¹ * initialTangentVec A q v₀ j *
              initialTangentVec A q v₀ j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.mul_sum]
          rfl
      _ = (initialPredictorNorm A q v₀)⁻¹ *
            ∑ j : Fin 4 × ι, (initialTangentVec A q v₀ j) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  have hschur :
      -(initialPredictorNorm A q v₀)⁻¹ -
        (initialPredictorNorm A q v₀)⁻¹ *
          ∑ j : Fin 4 × ι, (initialTangentVec A q v₀ j) ^ 2 =
      -(initialPredictorNorm A q v₀) := by
    have hn := sq_initialPredictorNorm A q v₀
    have hne : initialPredictorNorm A q v₀ ≠ 0 := initialPredictorNorm_ne_zero A q v₀
    calc
      -(initialPredictorNorm A q v₀)⁻¹ -
          (initialPredictorNorm A q v₀)⁻¹ *
            ∑ j : Fin 4 × ι, (initialTangentVec A q v₀ j) ^ 2
        = -(initialPredictorNorm A q v₀)⁻¹ *
            (1 + ∑ j : Fin 4 × ι, (initialTangentVec A q v₀ j) ^ 2) := by ring
      _ = -(initialPredictorNorm A q v₀)⁻¹ * (initialPredictorNorm A q v₀) ^ 2 := by rw [hn]
      _ = -(initialPredictorNorm A q v₀) := by field_simp [hne]
  rw [hschur, det_initialJacobianV_eq_prod]
  ring

/-- For `v₀ ∈ interiorDomain ι`, the determinant of `augmentedPredictorMatrix A q v₀` equals
`-(initialPredictorNorm A q v₀) * ∏ i : ι, v₀.1 i * v₀.2.1 i`. -/
theorem det_augmentedPredictorMatrix_eq {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : (Fin m → ι) → ℝ) (q : ι → ℝ) {v₀ : StateSpace ι} (hv₀ : v₀ ∈ interiorDomain ι) :
    (augmentedPredictorMatrix A q v₀).det =
      -(initialPredictorNorm A q v₀) * ∏ i : ι, v₀.1 i * v₀.2.1 i :=
  det_augmentedPredictorMatrix_eq_of_isUnit A q (isUnit_det_initialJacobianV hv₀)

/-- Predictor direction sign characterization: for every initial point `v₀ ∈ interiorDomain ι`,
the augmented predictor Jacobian matrix has strictly negative determinant
`(augmentedPredictorMatrix A q v₀).det < 0`. -/
theorem det_augmentedPredictorMatrix_neg {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : (Fin m → ι) → ℝ) (q : ι → ℝ) {v₀ : StateSpace ι} (hv₀ : v₀ ∈ interiorDomain ι) :
    (augmentedPredictorMatrix A q v₀).det < 0 := by
  rw [det_augmentedPredictorMatrix_eq A q hv₀]
  rcases mem_interiorDomain.mp hv₀ with ⟨hx, hw, _, _⟩
  have hprod : 0 < ∏ i : ι, v₀.1 i * v₀.2.1 i :=
    Finset.prod_pos fun i _ ↦ mul_pos (hx i) (hw i)
  have hnorm : 0 < initialPredictorNorm A q v₀ := initialPredictorNorm_pos A q v₀
  nlinarith

/-- Sign formulation of the predictor direction determinant characterization: for every
`v₀ ∈ interiorDomain ι`, `Real.sign (augmentedPredictorMatrix A q v₀).det = -1`. -/
theorem sign_det_augmentedPredictorMatrix_eq_neg_one {m : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : (Fin m → ι) → ℝ) (q : ι → ℝ) {v₀ : StateSpace ι}
    (hv₀ : v₀ ∈ interiorDomain ι) :
    Real.sign (augmentedPredictorMatrix A q v₀).det = -1 :=
  Real.sign_of_neg (det_augmentedPredictorMatrix_neg A q hv₀)

end PredictorDirectionSign

end Papers.arxiv_2205_02042
