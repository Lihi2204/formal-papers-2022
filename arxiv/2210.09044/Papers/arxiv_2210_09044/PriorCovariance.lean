module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Hart, Bart van Bloemen Waanders,
   "Hyper-differential sensitivity analysis with respect to model discrepancy: Optimal solution
   updating", arXiv:2210.09044 (v1), https://arxiv.org/abs/2210.09044v1, DOI:
   https://doi.org/10.1016/j.cma.2023.116082. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09044.DiscrepancyOperator
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.Covariance
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Prior Precision, Square-Root Factorization, and Gaussian Discrepancy Norm

This module formalizes Section 4.1 ("Defining the prior") of `arXiv:2210.09044v1`. Starting from a
symmetric positive definite weighting matrix `L` on the discretized state space `ℝ^m` and the
mass matrix `M_z` on the controller coordinate space `ℝ^n`, we construct:

1. The pointwise quadratic form matrix `stateQuadraticMatrix` representing the `L`-weighted squared
   norm `δ(z, θ)ᵀ L δ(z, θ)` as a quadratic form in `θ`.
2. The prior precision matrix `priorPrecision` (`M_θ`) obtained by averaging `δ(z, θ)ᵀ L δ(z, θ)`
   against the controller Gaussian measure `𝓝(z̃, ζ² M_z⁻¹)`.
3. The block lower-triangular Kronecker square-root factor `priorFactor` (`C`) and its explicit
   inverse `priorFactorInv` (`C⁻¹`), proving `C * C⁻¹ = 1`, `C⁻¹ * C = 1`, `C⁻¹ = priorFactorInv`,
   `C * Cᵀ = M_θ`, positive definiteness of `M_θ` and `M_θ⁻¹`, and `M_θ⁻¹ = (C⁻¹)ᵀ * C⁻¹`.
4. The exact multivariate Gaussian second-moment identity and expected discrepancy norm formula
   `∫ z, δ(z, θ)ᵀ L δ(z, θ) dμ(z) = θᵀ M_θ θ`, together with the pushforward and Lebesgue density
   characterizations of the prior distribution `𝓝(0, M_θ⁻¹)`.

All results in this module are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_09044.stateQuadraticMatrix` and
  `Papers.arxiv_2210_09044.discrepancy_weighted_norm_sq_eq`: block Kronecker quadratic form for
  `δ(z, θ)ᵀ L δ(z, θ)`.
* `Papers.arxiv_2210_09044.priorPrecision` and `Papers.arxiv_2210_09044.priorPrecision_posDef`:
  the prior precision matrix `M_θ` and its positive definiteness.
* `Papers.arxiv_2210_09044.priorFactor`, `Papers.arxiv_2210_09044.priorFactorInv`,
  `Papers.arxiv_2210_09044.priorFactor_inv_eq`,
  `Papers.arxiv_2210_09044.priorFactor_mul_transpose_eq_priorPrecision`, and
  `Papers.arxiv_2210_09044.priorPrecision_inv_eq`: closed-form Kronecker factor `C` and its
  inverse `C⁻¹`.
* `Papers.arxiv_2210_09044.integral_multivariateGaussian_quadratic` and
  `Papers.arxiv_2210_09044.integral_discrepancy_weighted_norm_sq`: multivariate Gaussian second
  moments and expectation of the `L`-weighted squared discrepancy norm.

## Source correspondence

* `main.tex` (`arXiv:2210.09044v1`): Section 4.1, lines 216–272.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_09044

open Matrix MeasureTheory ProbabilityTheory
open scoped Kronecker InnerProductSpace MatrixOrder

section StateQuadraticForm

variable {ιm ιn : Type*}

/-- Block Kronecker matrix representing the pointwise `L`-weighted quadratic form of the model
discrepancy `δ(z, θ)` in parameter coordinates `θ : ParamIdx ιm ιn → ℝ`. -/
def stateQuadraticMatrix [Fintype ιn] (L : Matrix ιm ιm ℝ) (M_z : Matrix ιn ιn ℝ)
    (z : ιn → ℝ) : Matrix (ParamIdx ιm ιn) (ParamIdx ιm ιn) ℝ :=
  Matrix.fromBlocks L (kronRowVec L (M_z *ᵥ z)) (kronColVec L (M_z *ᵥ z))
    (L ⊗ₖ Matrix.vecMulVec (M_z *ᵥ z) (M_z *ᵥ z))

theorem stateQuadraticMatrix_def [Fintype ιn] (L : Matrix ιm ιm ℝ) (M_z : Matrix ιn ιn ℝ)
    (z : ιn → ℝ) :
    stateQuadraticMatrix L M_z z =
      Matrix.fromBlocks L (kronRowVec L (M_z *ᵥ z)) (kronColVec L (M_z *ᵥ z))
        (L ⊗ₖ Matrix.vecMulVec (M_z *ᵥ z) (M_z *ᵥ z)) := by rfl

@[simp] theorem stateQuadraticMatrix_apply_inl_inl [Fintype ιn] (L : Matrix ιm ιm ℝ)
    (M_z : Matrix ιn ιn ℝ) (z : ιn → ℝ) (i j : ιm) :
    stateQuadraticMatrix L M_z z (Sum.inl i) (Sum.inl j) = L i j := by rfl

@[simp] theorem stateQuadraticMatrix_apply_inl_inr [Fintype ιn] (L : Matrix ιm ιm ℝ)
    (M_z : Matrix ιn ιn ℝ) (z : ιn → ℝ) (i : ιm) (jr : ιm × ιn) :
    stateQuadraticMatrix L M_z z (Sum.inl i) (Sum.inr jr) = L i jr.1 * (M_z *ᵥ z) jr.2 := by rfl

@[simp] theorem stateQuadraticMatrix_apply_inr_inl [Fintype ιn] (L : Matrix ιm ιm ℝ)
    (M_z : Matrix ιn ιn ℝ) (z : ιn → ℝ) (ir : ιm × ιn) (j : ιm) :
    stateQuadraticMatrix L M_z z (Sum.inr ir) (Sum.inl j) = L ir.1 j * (M_z *ᵥ z) ir.2 := by rfl

@[simp] theorem stateQuadraticMatrix_apply_inr_inr [Fintype ιn] (L : Matrix ιm ιm ℝ)
    (M_z : Matrix ιn ιn ℝ) (z : ιn → ℝ) (ir js : ιm × ιn) :
    stateQuadraticMatrix L M_z z (Sum.inr ir) (Sum.inr js) =
      L ir.1 js.1 * ((M_z *ᵥ z) ir.2 * (M_z *ᵥ z) js.2) := by rfl

/-- `stateQuadraticMatrix L M_z z` is symmetric whenever `L` is symmetric. -/
theorem stateQuadraticMatrix_isSymm [Fintype ιn] {L : Matrix ιm ιm ℝ} (hL : L.IsSymm)
    (M_z : Matrix ιn ιn ℝ) (z : ιn → ℝ) :
    (stateQuadraticMatrix L M_z z).IsSymm := by
  ext p q
  rcases p with i | ⟨i, r⟩ <;> rcases q with j | ⟨j, s⟩
  · simp [hL.apply j i]
  · simp [hL.apply j i]
  · simp [hL.apply j i]
  · simp [hL.apply j i, mul_comm ((M_z *ᵥ z) s)]

/-- Matrix factorization `(δ_θ(z))ᵀ * L * δ_θ(z) = stateQuadraticMatrix L M_z z`. -/
theorem transpose_discrepancyMatrix_mul_mul_eq_stateQuadraticMatrix [Fintype ιm] [Fintype ιn]
    (L : Matrix ιm ιm ℝ) (M_z : Matrix ιn ιn ℝ) (z : ιn → ℝ) :
    (discrepancyMatrix ιm M_z z)ᵀ * L * discrepancyMatrix ιm M_z z =
      stateQuadraticMatrix L M_z z := by
  classical
  ext p q
  rcases p with i | ⟨i, r⟩ <;> rcases q with j | ⟨j, s⟩
  · simp [Matrix.mul_apply]
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, discrepancyMatrix_inl,
      discrepancyMatrix_inr, stateQuadraticMatrix_apply_inl_inr]
    simp [ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, discrepancyMatrix_inl,
      discrepancyMatrix_inr, stateQuadraticMatrix_apply_inr_inl]
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, discrepancyMatrix_inr,
      stateQuadraticMatrix_apply_inr_inr]
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_mul]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring

/-- The `L`-weighted inner product of `δ(z, θ)` with itself equals the quadratic form of
`stateQuadraticMatrix L M_z z` evaluated at `θ`. -/
theorem discrepancy_weighted_norm_sq_eq [Fintype ιm] [Fintype ιn]
    (L : Matrix ιm ιm ℝ) (M_z : Matrix ιn ιn ℝ) (z : ιn → ℝ) (θ : ParamIdx ιm ιn → ℝ) :
    discrepancyEval M_z z θ ⬝ᵥ (L *ᵥ discrepancyEval M_z z θ) =
      θ ⬝ᵥ (stateQuadraticMatrix L M_z z *ᵥ θ) := by
  let D := discrepancyMatrix ιm M_z z
  have hD : D *ᵥ θ = θ ᵥ* Dᵀ := by
    simpa only [Matrix.transpose_transpose] using Matrix.mulVec_transpose Dᵀ θ
  calc
    discrepancyEval M_z z θ ⬝ᵥ (L *ᵥ discrepancyEval M_z z θ)
        = (D *ᵥ θ) ⬝ᵥ (L *ᵥ (D *ᵥ θ)) := rfl
    _ = ((D *ᵥ θ) ᵥ* L) ⬝ᵥ (D *ᵥ θ) := Matrix.dotProduct_mulVec (D *ᵥ θ) L (D *ᵥ θ)
    _ = (((D *ᵥ θ) ᵥ* L) ᵥ* D) ⬝ᵥ θ := Matrix.dotProduct_mulVec ((D *ᵥ θ) ᵥ* L) D θ
    _ = (((θ ᵥ* Dᵀ) ᵥ* L) ᵥ* D) ⬝ᵥ θ := by rw [hD]
    _ = (θ ᵥ* (Dᵀ * L * D)) ⬝ᵥ θ := by
      rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, ← Matrix.mul_assoc]
    _ = θ ⬝ᵥ (stateQuadraticMatrix L M_z z *ᵥ θ) := by
      rw [transpose_discrepancyMatrix_mul_mul_eq_stateQuadraticMatrix, ← Matrix.dotProduct_mulVec]

end StateQuadraticForm

section PriorPrecision

variable {ιm ιn : Type*}

/-- The prior precision matrix `M_θ` on `ParamIdx ιm ιn`, with top-left block `L`, off-diagonal
blocks `L ⊗ (M_z z̃)ᵀ` and `L ⊗ (M_z z̃)`, and bottom-right block
`L ⊗ (ζ² M_z + (M_z z̃)(M_z z̃)ᵀ)`. -/
def priorPrecision [Fintype ιn] (L : Matrix ιm ιm ℝ) (M_z : Matrix ιn ιn ℝ)
    (zTilde : ιn → ℝ) (ζ : ℝ) : Matrix (ParamIdx ιm ιn) (ParamIdx ιm ιn) ℝ :=
  Matrix.fromBlocks L (kronRowVec L (M_z *ᵥ zTilde)) (kronColVec L (M_z *ᵥ zTilde))
    (L ⊗ₖ (ζ ^ 2 • M_z + Matrix.vecMulVec (M_z *ᵥ zTilde) (M_z *ᵥ zTilde)))

theorem priorPrecision_def [Fintype ιn] (L : Matrix ιm ιm ℝ) (M_z : Matrix ιn ιn ℝ)
    (zTilde : ιn → ℝ) (ζ : ℝ) :
    priorPrecision L M_z zTilde ζ =
      Matrix.fromBlocks L (kronRowVec L (M_z *ᵥ zTilde)) (kronColVec L (M_z *ᵥ zTilde))
        (L ⊗ₖ (ζ ^ 2 • M_z + Matrix.vecMulVec (M_z *ᵥ zTilde) (M_z *ᵥ zTilde))) := by rfl

@[simp] theorem priorPrecision_apply_inl_inl [Fintype ιn] (L : Matrix ιm ιm ℝ)
    (M_z : Matrix ιn ιn ℝ) (zTilde : ιn → ℝ) (ζ : ℝ) (i j : ιm) :
    priorPrecision L M_z zTilde ζ (Sum.inl i) (Sum.inl j) = L i j := by rfl

@[simp] theorem priorPrecision_apply_inl_inr [Fintype ιn] (L : Matrix ιm ιm ℝ)
    (M_z : Matrix ιn ιn ℝ) (zTilde : ιn → ℝ) (ζ : ℝ) (i : ιm) (jr : ιm × ιn) :
    priorPrecision L M_z zTilde ζ (Sum.inl i) (Sum.inr jr) =
      L i jr.1 * (M_z *ᵥ zTilde) jr.2 := by rfl

@[simp] theorem priorPrecision_apply_inr_inl [Fintype ιn] (L : Matrix ιm ιm ℝ)
    (M_z : Matrix ιn ιn ℝ) (zTilde : ιn → ℝ) (ζ : ℝ) (ir : ιm × ιn) (j : ιm) :
    priorPrecision L M_z zTilde ζ (Sum.inr ir) (Sum.inl j) =
      L ir.1 j * (M_z *ᵥ zTilde) ir.2 := by rfl

@[simp] theorem priorPrecision_apply_inr_inr [Fintype ιn] (L : Matrix ιm ιm ℝ)
    (M_z : Matrix ιn ιn ℝ) (zTilde : ιn → ℝ) (ζ : ℝ) (ir js : ιm × ιn) :
    priorPrecision L M_z zTilde ζ (Sum.inr ir) (Sum.inr js) =
      L ir.1 js.1 *
        (ζ ^ 2 * M_z ir.2 js.2 + (M_z *ᵥ zTilde) ir.2 * (M_z *ᵥ zTilde) js.2) := by rfl

/-- At `ζ = 0`, `priorPrecision L M_z zTilde 0` reduces to `stateQuadraticMatrix L M_z zTilde`. -/
@[simp] theorem priorPrecision_zero_zeta [Fintype ιn] (L : Matrix ιm ιm ℝ) (M_z : Matrix ιn ιn ℝ)
    (zTilde : ιn → ℝ) :
    priorPrecision L M_z zTilde 0 = stateQuadraticMatrix L M_z zTilde := by
  ext p q; rcases p with i | ⟨i, r⟩ <;> rcases q with j | ⟨j, s⟩ <;> simp

/-- `priorPrecision L M_z zTilde ζ` is symmetric whenever `L` and `M_z` are symmetric. -/
theorem priorPrecision_isSymm [Fintype ιn] {L : Matrix ιm ιm ℝ} {M_z : Matrix ιn ιn ℝ}
    (hL : L.IsSymm) (hMz : M_z.IsSymm) (zTilde : ιn → ℝ) (ζ : ℝ) :
    (priorPrecision L M_z zTilde ζ).IsSymm := by
  ext p q
  rcases p with i | ⟨i, r⟩ <;> rcases q with j | ⟨j, s⟩
  · simp [hL.apply j i]
  · simp [hL.apply j i]
  · simp [hL.apply j i]
  · simp [hL.apply j i, hMz.apply s r, mul_comm ((M_z *ᵥ zTilde) s)]

end PriorPrecision

section SquareRootFactorization

variable {ιm ιn : Type*}

private theorem transpose_inv_cfcSqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) :
    ((CFC.sqrt S)⁻¹)ᵀ = (CFC.sqrt S)⁻¹ := by
  have htr : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S)).isHermitian.eq]
  rw [Matrix.transpose_nonsing_inv, htr]

private theorem transpose_kronecker_real {α β γ δ : Type*}
    (A : Matrix α β ℝ) (B : Matrix γ δ ℝ) :
    (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ := by
  ext ⟨i, r⟩ ⟨j, s⟩; simp

/-- The block lower-triangular Kronecker factor `C` of the prior precision matrix `M_θ`,
defined using the symmetric positive semidefinite square roots `CFC.sqrt L` and `CFC.sqrt M_z`. -/
noncomputable def priorFactor [Fintype ιm] [DecidableEq ιm] [Fintype ιn] [DecidableEq ιn]
    (L : Matrix ιm ιm ℝ) (M_z : Matrix ιn ιn ℝ) (zTilde : ιn → ℝ) (ζ : ℝ) :
    Matrix (ParamIdx ιm ιn) (ParamIdx ιm ιn) ℝ :=
  Matrix.fromBlocks (CFC.sqrt L) 0
    (kronColVec (CFC.sqrt L) (M_z *ᵥ zTilde))
    (CFC.sqrt L ⊗ₖ (ζ • CFC.sqrt M_z))

theorem priorFactor_def [Fintype ιm] [DecidableEq ιm] [Fintype ιn] [DecidableEq ιn]
    (L : Matrix ιm ιm ℝ) (M_z : Matrix ιn ιn ℝ) (zTilde : ιn → ℝ) (ζ : ℝ) :
    priorFactor L M_z zTilde ζ =
      Matrix.fromBlocks (CFC.sqrt L) 0
        (kronColVec (CFC.sqrt L) (M_z *ᵥ zTilde))
        (CFC.sqrt L ⊗ₖ (ζ • CFC.sqrt M_z)) := by rfl

@[simp] theorem priorFactor_apply_inl_inl [Fintype ιm] [DecidableEq ιm] [Fintype ιn]
    [DecidableEq ιn] (L : Matrix ιm ιm ℝ) (M_z : Matrix ιn ιn ℝ) (zTilde : ιn → ℝ) (ζ : ℝ)
    (i j : ιm) : priorFactor L M_z zTilde ζ (Sum.inl i) (Sum.inl j) = CFC.sqrt L i j := by rfl

@[simp] theorem priorFactor_apply_inl_inr [Fintype ιm] [DecidableEq ιm] [Fintype ιn]
    [DecidableEq ιn] (L : Matrix ιm ιm ℝ) (M_z : Matrix ιn ιn ℝ) (zTilde : ιn → ℝ) (ζ : ℝ)
    (i : ιm) (jr : ιm × ιn) :
    priorFactor L M_z zTilde ζ (Sum.inl i) (Sum.inr jr) = 0 := by rfl

@[simp] theorem priorFactor_apply_inr_inl [Fintype ιm] [DecidableEq ιm] [Fintype ιn]
    [DecidableEq ιn] (L : Matrix ιm ιm ℝ) (M_z : Matrix ιn ιn ℝ) (zTilde : ιn → ℝ) (ζ : ℝ)
    (ir : ιm × ιn) (j : ιm) :
    priorFactor L M_z zTilde ζ (Sum.inr ir) (Sum.inl j) =
      CFC.sqrt L ir.1 j * (M_z *ᵥ zTilde) ir.2 := by rfl

@[simp] theorem priorFactor_apply_inr_inr [Fintype ιm] [DecidableEq ιm] [Fintype ιn]
    [DecidableEq ιn] (L : Matrix ιm ιm ℝ) (M_z : Matrix ιn ιn ℝ) (zTilde : ιn → ℝ) (ζ : ℝ)
    (ir js : ιm × ιn) :
    priorFactor L M_z zTilde ζ (Sum.inr ir) (Sum.inr js) =
      CFC.sqrt L ir.1 js.1 * (ζ * CFC.sqrt M_z ir.2 js.2) := by rfl

/-- Explicit block lower-triangular Kronecker inverse `C⁻¹` of `priorFactor L M_z zTilde ζ`. -/
noncomputable def priorFactorInv [Fintype ιm] [DecidableEq ιm] [Fintype ιn] [DecidableEq ιn]
    (L : Matrix ιm ιm ℝ) (M_z : Matrix ιn ιn ℝ) (zTilde : ιn → ℝ) (ζ : ℝ) :
    Matrix (ParamIdx ιm ιn) (ParamIdx ιm ιn) ℝ :=
  Matrix.fromBlocks (CFC.sqrt L)⁻¹ 0
    (kronColVec (CFC.sqrt L)⁻¹ ((-ζ⁻¹) • (CFC.sqrt M_z *ᵥ zTilde)))
    ((CFC.sqrt L)⁻¹ ⊗ₖ (ζ⁻¹ • (CFC.sqrt M_z)⁻¹))

theorem priorFactorInv_def [Fintype ιm] [DecidableEq ιm] [Fintype ιn] [DecidableEq ιn]
    (L : Matrix ιm ιm ℝ) (M_z : Matrix ιn ιn ℝ) (zTilde : ιn → ℝ) (ζ : ℝ) :
    priorFactorInv L M_z zTilde ζ =
      Matrix.fromBlocks (CFC.sqrt L)⁻¹ 0
        (kronColVec (CFC.sqrt L)⁻¹ ((-ζ⁻¹) • (CFC.sqrt M_z *ᵥ zTilde)))
        ((CFC.sqrt L)⁻¹ ⊗ₖ (ζ⁻¹ • (CFC.sqrt M_z)⁻¹)) := by rfl

@[simp] theorem priorFactorInv_apply_inl_inl [Fintype ιm] [DecidableEq ιm] [Fintype ιn]
    [DecidableEq ιn] (L : Matrix ιm ιm ℝ) (M_z : Matrix ιn ιn ℝ) (zTilde : ιn → ℝ) (ζ : ℝ)
    (i j : ιm) :
    priorFactorInv L M_z zTilde ζ (Sum.inl i) (Sum.inl j) = (CFC.sqrt L)⁻¹ i j := by rfl

@[simp] theorem priorFactorInv_apply_inl_inr [Fintype ιm] [DecidableEq ιm] [Fintype ιn]
    [DecidableEq ιn] (L : Matrix ιm ιm ℝ) (M_z : Matrix ιn ιn ℝ) (zTilde : ιn → ℝ) (ζ : ℝ)
    (i : ιm) (jr : ιm × ιn) :
    priorFactorInv L M_z zTilde ζ (Sum.inl i) (Sum.inr jr) = 0 := by rfl

@[simp] theorem priorFactorInv_apply_inr_inl [Fintype ιm] [DecidableEq ιm] [Fintype ιn]
    [DecidableEq ιn] (L : Matrix ιm ιm ℝ) (M_z : Matrix ιn ιn ℝ) (zTilde : ιn → ℝ) (ζ : ℝ)
    (ir : ιm × ιn) (j : ιm) :
    priorFactorInv L M_z zTilde ζ (Sum.inr ir) (Sum.inl j) =
      (CFC.sqrt L)⁻¹ ir.1 j * (-ζ⁻¹ * (CFC.sqrt M_z *ᵥ zTilde) ir.2) := by rfl

@[simp] theorem priorFactorInv_apply_inr_inr [Fintype ιm] [DecidableEq ιm] [Fintype ιn]
    [DecidableEq ιn] (L : Matrix ιm ιm ℝ) (M_z : Matrix ιn ιn ℝ) (zTilde : ιn → ℝ) (ζ : ℝ)
    (ir js : ιm × ιn) :
    priorFactorInv L M_z zTilde ζ (Sum.inr ir) (Sum.inr js) =
      (CFC.sqrt L)⁻¹ ir.1 js.1 * (ζ⁻¹ * (CFC.sqrt M_z)⁻¹ ir.2 js.2) := by rfl

/-- Explicit block upper-triangular form of `(priorFactor L M_z zTilde ζ)ᵀ`. -/
theorem transpose_priorFactor [Fintype ιm] [DecidableEq ιm] [Fintype ιn] [DecidableEq ιn]
    (L : Matrix ιm ιm ℝ) (M_z : Matrix ιn ιn ℝ) (zTilde : ιn → ℝ) (ζ : ℝ) :
    (priorFactor L M_z zTilde ζ)ᵀ =
      Matrix.fromBlocks (CFC.sqrt L) (kronRowVec (CFC.sqrt L) (M_z *ᵥ zTilde)) 0
        (CFC.sqrt L ⊗ₖ (ζ • CFC.sqrt M_z)) := by
  have htrL : (CFC.sqrt L)ᵀ = CFC.sqrt L := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg L)).isHermitian.eq]
  have htrM : (CFC.sqrt M_z)ᵀ = CFC.sqrt M_z := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg M_z)).isHermitian.eq]
  rw [priorFactor_def, Matrix.fromBlocks_transpose, transpose_zero, transpose_kronColVec,
    transpose_kronecker_real, Matrix.transpose_smul, htrL, htrM]

/-- Explicit block upper-triangular form of `(priorFactorInv L M_z zTilde ζ)ᵀ`. -/
theorem transpose_priorFactorInv [Fintype ιm] [DecidableEq ιm] [Fintype ιn] [DecidableEq ιn]
    (L : Matrix ιm ιm ℝ) (M_z : Matrix ιn ιn ℝ) (zTilde : ιn → ℝ) (ζ : ℝ) :
    (priorFactorInv L M_z zTilde ζ)ᵀ =
      Matrix.fromBlocks (CFC.sqrt L)⁻¹
        (kronRowVec (CFC.sqrt L)⁻¹ ((-ζ⁻¹) • (CFC.sqrt M_z *ᵥ zTilde))) 0
        ((CFC.sqrt L)⁻¹ ⊗ₖ (ζ⁻¹ • (CFC.sqrt M_z)⁻¹)) := by
  rw [priorFactorInv_def, Matrix.fromBlocks_transpose, transpose_zero, transpose_kronColVec,
    transpose_kronecker_real, Matrix.transpose_smul, transpose_inv_cfcSqrt, transpose_inv_cfcSqrt]

/-- Right inverse identity `C * C⁻¹ = 1` for positive definite `L`, `M_z` and `ζ ≠ 0`. -/
theorem priorFactor_mul_priorFactorInv [Fintype ιm] [DecidableEq ιm] [Fintype ιn] [DecidableEq ιn]
    {L : Matrix ιm ιm ℝ} {M_z : Matrix ιn ιn ℝ}
    (hL : L.PosDef) (hMz : M_z.PosDef) (zTilde : ιn → ℝ) {ζ : ℝ} (hζ : ζ ≠ 0) :
    priorFactor L M_z zTilde ζ * priorFactorInv L M_z zTilde ζ = 1 := by
  have hLu : IsUnit (CFC.sqrt L) := hL.isStrictlyPositive.isUnit_cfcSqrt L
  have hMu : IsUnit (CFC.sqrt M_z) := hMz.isStrictlyPositive.isUnit_cfcSqrt M_z
  have hLL : CFC.sqrt L * (CFC.sqrt L)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hLu)
  have hMM : CFC.sqrt M_z * (CFC.sqrt M_z)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hMu)
  have hMsq : CFC.sqrt M_z * CFC.sqrt M_z = M_z :=
    CFC.sqrt_mul_sqrt_self M_z hMz.posSemidef.nonneg
  rw [priorFactor_def, priorFactorInv_def, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  rw [kronColVec_mul, kronecker_mul_kronColVec, hLL, ← Matrix.mul_kronecker_mul, hLL]
  have hvec : (ζ • CFC.sqrt M_z) *ᵥ ((-ζ⁻¹) • (CFC.sqrt M_z *ᵥ zTilde)) = -(M_z *ᵥ zTilde) := by
    rw [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, Matrix.mulVec_mulVec, hMsq]
    have hζ1 : ζ * -ζ⁻¹ = -1 := by field_simp [hζ]
    rw [hζ1, neg_one_smul]
  have hbr : (ζ • CFC.sqrt M_z) * (ζ⁻¹ • (CFC.sqrt M_z)⁻¹) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hζ, one_smul, hMM]
  rw [hvec, ← kronColVec_add, add_neg_cancel, kronColVec_zero, hbr, Matrix.one_kronecker_one,
    Matrix.fromBlocks_one]

/-- Left inverse identity `C⁻¹ * C = 1` for positive definite `L`, `M_z` and `ζ ≠ 0`. -/
theorem priorFactorInv_mul_priorFactor [Fintype ιm] [DecidableEq ιm] [Fintype ιn] [DecidableEq ιn]
    {L : Matrix ιm ιm ℝ} {M_z : Matrix ιn ιn ℝ}
    (hL : L.PosDef) (hMz : M_z.PosDef) (zTilde : ιn → ℝ) {ζ : ℝ} (hζ : ζ ≠ 0) :
    priorFactorInv L M_z zTilde ζ * priorFactor L M_z zTilde ζ = 1 := by
  have hLu : IsUnit (CFC.sqrt L) := hL.isStrictlyPositive.isUnit_cfcSqrt L
  have hMu : IsUnit (CFC.sqrt M_z) := hMz.isStrictlyPositive.isUnit_cfcSqrt M_z
  have hLL : (CFC.sqrt L)⁻¹ * CFC.sqrt L = 1 :=
    Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hLu)
  have hMM : (CFC.sqrt M_z)⁻¹ * CFC.sqrt M_z = 1 :=
    Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hMu)
  have hMsq : CFC.sqrt M_z * CFC.sqrt M_z = M_z :=
    CFC.sqrt_mul_sqrt_self M_z hMz.posSemidef.nonneg
  rw [priorFactorInv_def, priorFactor_def, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  rw [kronColVec_mul, kronecker_mul_kronColVec, hLL, ← Matrix.mul_kronecker_mul, hLL]
  have hMz_vec : M_z *ᵥ zTilde = CFC.sqrt M_z *ᵥ (CFC.sqrt M_z *ᵥ zTilde) := by
    rw [Matrix.mulVec_mulVec, hMsq]
  have hvec : (ζ⁻¹ • (CFC.sqrt M_z)⁻¹) *ᵥ (M_z *ᵥ zTilde) = ζ⁻¹ • (CFC.sqrt M_z *ᵥ zTilde) := by
    rw [hMz_vec, Matrix.smul_mulVec, Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec]
  have hbr : (ζ⁻¹ • (CFC.sqrt M_z)⁻¹) * (ζ • CFC.sqrt M_z) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hζ, one_smul, hMM]
  have hsum : (-ζ⁻¹) • (CFC.sqrt M_z *ᵥ zTilde) + ζ⁻¹ • (CFC.sqrt M_z *ᵥ zTilde) = 0 := by
    rw [← add_smul, neg_add_cancel, zero_smul]
  rw [hvec, ← kronColVec_add, hsum, kronColVec_zero, hbr, Matrix.one_kronecker_one,
    Matrix.fromBlocks_one]

/-- `priorFactor L M_z zTilde ζ` is an invertible matrix when `L` and `M_z` are positive definite
and `ζ ≠ 0`. -/
theorem isUnit_priorFactor [Fintype ιm] [DecidableEq ιm] [Fintype ιn] [DecidableEq ιn]
    {L : Matrix ιm ιm ℝ} {M_z : Matrix ιn ιn ℝ}
    (hL : L.PosDef) (hMz : M_z.PosDef) (zTilde : ιn → ℝ) {ζ : ℝ} (hζ : ζ ≠ 0) :
    IsUnit (priorFactor L M_z zTilde ζ) :=
  ⟨⟨priorFactor L M_z zTilde ζ, priorFactorInv L M_z zTilde ζ,
    priorFactor_mul_priorFactorInv hL hMz zTilde hζ,
    priorFactorInv_mul_priorFactor hL hMz zTilde hζ⟩, rfl⟩

/-- `priorFactorInv L M_z zTilde ζ` is an invertible matrix when `L` and `M_z` are positive
definite and `ζ ≠ 0`. -/
theorem isUnit_priorFactorInv [Fintype ιm] [DecidableEq ιm] [Fintype ιn] [DecidableEq ιn]
    {L : Matrix ιm ιm ℝ} {M_z : Matrix ιn ιn ℝ}
    (hL : L.PosDef) (hMz : M_z.PosDef) (zTilde : ιn → ℝ) {ζ : ℝ} (hζ : ζ ≠ 0) :
    IsUnit (priorFactorInv L M_z zTilde ζ) :=
  ⟨⟨priorFactorInv L M_z zTilde ζ, priorFactor L M_z zTilde ζ,
    priorFactorInv_mul_priorFactor hL hMz zTilde hζ,
    priorFactor_mul_priorFactorInv hL hMz zTilde hζ⟩, rfl⟩

/-- The nonsingular matrix inverse of `priorFactor L M_z zTilde ζ` equals
`priorFactorInv L M_z zTilde ζ`. -/
theorem priorFactor_inv_eq [Fintype ιm] [DecidableEq ιm] [Fintype ιn] [DecidableEq ιn]
    {L : Matrix ιm ιm ℝ} {M_z : Matrix ιn ιn ℝ}
    (hL : L.PosDef) (hMz : M_z.PosDef) (zTilde : ιn → ℝ) {ζ : ℝ} (hζ : ζ ≠ 0) :
    (priorFactor L M_z zTilde ζ)⁻¹ = priorFactorInv L M_z zTilde ζ :=
  Matrix.inv_eq_right_inv (priorFactor_mul_priorFactorInv hL hMz zTilde hζ)

/-- Square-root factorization `C * Cᵀ = M_θ` for positive semidefinite `L` and `M_z`. -/
theorem priorFactor_mul_transpose_eq_priorPrecision_of_posSemidef
    [Fintype ιm] [DecidableEq ιm] [Fintype ιn] [DecidableEq ιn]
    {L : Matrix ιm ιm ℝ} {M_z : Matrix ιn ιn ℝ}
    (hL : L.PosSemidef) (hMz : M_z.PosSemidef) (zTilde : ιn → ℝ) (ζ : ℝ) :
    priorFactor L M_z zTilde ζ * (priorFactor L M_z zTilde ζ)ᵀ =
      priorPrecision L M_z zTilde ζ := by
  have hLsq : CFC.sqrt L * CFC.sqrt L = L := CFC.sqrt_mul_sqrt_self L hL.nonneg
  have hMsq : CFC.sqrt M_z * CFC.sqrt M_z = M_z := CFC.sqrt_mul_sqrt_self M_z hMz.nonneg
  rw [transpose_priorFactor, priorFactor_def, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero]
  rw [mul_kronRowVec, kronColVec_mul, kronColVec_mul_kronRowVec, ← Matrix.mul_kronecker_mul, hLsq]
  have hbr : (ζ • CFC.sqrt M_z) * (ζ • CFC.sqrt M_z) = ζ ^ 2 • M_z := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, hMsq]
  rw [hbr, priorPrecision_def]
  congr 1
  ext ⟨i, r⟩ ⟨j, s⟩
  simp [Matrix.add_apply, add_comm, mul_add]

/-- Square-root factorization `C * Cᵀ = M_θ` for positive definite `L` and `M_z`. -/
theorem priorFactor_mul_transpose_eq_priorPrecision
    [Fintype ιm] [DecidableEq ιm] [Fintype ιn] [DecidableEq ιn]
    {L : Matrix ιm ιm ℝ} {M_z : Matrix ιn ιn ℝ}
    (hL : L.PosDef) (hMz : M_z.PosDef) (zTilde : ιn → ℝ) (ζ : ℝ) :
    priorFactor L M_z zTilde ζ * (priorFactor L M_z zTilde ζ)ᵀ =
      priorPrecision L M_z zTilde ζ :=
  priorFactor_mul_transpose_eq_priorPrecision_of_posSemidef hL.posSemidef hMz.posSemidef zTilde ζ

/-- The prior precision matrix `M_θ` is symmetric positive definite whenever `L` and `M_z` are
positive definite and `ζ ≠ 0`. -/
theorem priorPrecision_posDef [Finite ιm] [Fintype ιn]
    {L : Matrix ιm ιm ℝ} {M_z : Matrix ιn ιn ℝ}
    (hL : L.PosDef) (hMz : M_z.PosDef) (zTilde : ιn → ℝ) {ζ : ℝ} (hζ : ζ ≠ 0) :
    (priorPrecision L M_z zTilde ζ).PosDef := by
  classical
  have := Fintype.ofFinite ιm
  have hSymm : (priorPrecision L M_z zTilde ζ).IsSymm :=
    priorPrecision_isSymm hL.isHermitian.isSymm hMz.isHermitian.isSymm zTilde ζ
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr hSymm) fun x hx ↦ ?_
  let C := priorFactor L M_z zTilde ζ
  let Ci := priorFactorInv L M_z zTilde ζ
  have hCC : C * Cᵀ = priorPrecision L M_z zTilde ζ :=
    priorFactor_mul_transpose_eq_priorPrecision hL hMz zTilde ζ
  have hne : Cᵀ *ᵥ x ≠ 0 := by
    intro hzero
    apply hx
    have h1 : Ciᵀ * Cᵀ = 1 := by
      rw [← Matrix.transpose_mul, priorFactor_mul_priorFactorInv hL hMz zTilde hζ,
        Matrix.transpose_one]
    calc
      x = (1 : Matrix (ParamIdx ιm ιn) (ParamIdx ιm ιn) ℝ) *ᵥ x := (Matrix.one_mulVec x).symm
      _ = (Ciᵀ * Cᵀ) *ᵥ x := by rw [h1]
      _ = Ciᵀ *ᵥ (Cᵀ *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hzero, Matrix.mulVec_zero]
  have hquad : star x ⬝ᵥ (priorPrecision L M_z zTilde ζ *ᵥ x) = (Cᵀ *ᵥ x) ⬝ᵥ (Cᵀ *ᵥ x) := by
    rw [← hCC, ← Matrix.mulVec_mulVec, star_trivial, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
  rw [hquad]
  obtain ⟨p, hp⟩ : ∃ p, (Cᵀ *ᵥ x) p ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  exact Finset.sum_pos' (fun q _ ↦ mul_self_nonneg _) ⟨p, Finset.mem_univ p, mul_self_pos.mpr hp⟩

/-- Inverse factorization `M_θ⁻¹ = (C⁻¹)ᵀ * C⁻¹` of the prior covariance matrix. -/
theorem priorPrecision_inv_eq [Fintype ιm] [DecidableEq ιm] [Fintype ιn] [DecidableEq ιn]
    {L : Matrix ιm ιm ℝ} {M_z : Matrix ιn ιn ℝ}
    (hL : L.PosDef) (hMz : M_z.PosDef) (zTilde : ιn → ℝ) {ζ : ℝ} (hζ : ζ ≠ 0) :
    (priorPrecision L M_z zTilde ζ)⁻¹ =
      (priorFactorInv L M_z zTilde ζ)ᵀ * priorFactorInv L M_z zTilde ζ := by
  apply Matrix.inv_eq_right_inv
  rw [← priorFactor_mul_transpose_eq_priorPrecision hL hMz zTilde ζ]
  calc
    priorFactor L M_z zTilde ζ * (priorFactor L M_z zTilde ζ)ᵀ *
        ((priorFactorInv L M_z zTilde ζ)ᵀ * priorFactorInv L M_z zTilde ζ)
      = priorFactor L M_z zTilde ζ *
          (((priorFactorInv L M_z zTilde ζ * priorFactor L M_z zTilde ζ)ᵀ) *
            priorFactorInv L M_z zTilde ζ) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = 1 := by
          rw [priorFactorInv_mul_priorFactor hL hMz zTilde hζ, Matrix.transpose_one,
            Matrix.one_mul, priorFactor_mul_priorFactorInv hL hMz zTilde hζ]

/-- The prior covariance matrix `(priorPrecision L M_z zTilde ζ)⁻¹` is symmetric positive
definite whenever `L` and `M_z` are positive definite and `ζ ≠ 0`. -/
theorem priorPrecision_inv_posDef [Fintype ιm] [DecidableEq ιm] [Fintype ιn] [DecidableEq ιn]
    {L : Matrix ιm ιm ℝ} {M_z : Matrix ιn ιn ℝ}
    (hL : L.PosDef) (hMz : M_z.PosDef) (zTilde : ιn → ℝ) {ζ : ℝ} (hζ : ζ ≠ 0) :
    (priorPrecision L M_z zTilde ζ)⁻¹.PosDef :=
  (priorPrecision_posDef hL hMz zTilde hζ).inv

end SquareRootFactorization

section GaussianExpectationAndPriorLaw

variable {ιm ιn : Type*}

private theorem integrable_sum_univ {α κ : Type*} [MeasurableSpace α] [Fintype κ]
    {μ : Measure α} {f : κ → α → ℝ} (hf : ∀ k, Integrable (f k) μ) :
    Integrable (fun x ↦ ∑ k : κ, f k x) μ := by
  classical
  have h : ∀ s : Finset κ, Integrable (fun x ↦ ∑ k ∈ s, f k x) μ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hks ih =>
      simp_rw [Finset.sum_insert hks]
      exact (hf k).add ih
  exact h Finset.univ

private theorem integral_sum_univ {α κ : Type*} [MeasurableSpace α] [Fintype κ]
    {μ : Measure α} {f : κ → α → ℝ} (hf : ∀ k, Integrable (f k) μ) :
    (∫ x, (∑ k : κ, f k x) ∂μ) = ∑ k : κ, ∫ x, f k x ∂μ := by
  classical
  have h : ∀ s : Finset κ, (∫ x, (∑ k ∈ s, f k x) ∂μ) = ∑ k ∈ s, ∫ x, f k x ∂μ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hks ih =>
      have hs : Integrable (fun x ↦ ∑ j ∈ s, f j x) μ := by
        clear ih hks
        induction s using Finset.induction_on with
        | empty => simp
        | @insert j t hjt iht =>
          simp_rw [Finset.sum_insert hjt]
          exact (hf j).add iht
      simp_rw [Finset.sum_insert hks]
      rw [integral_add (hf k) hs, ih]
  exact h Finset.univ

private theorem integrable_mul_eval_multivariateGaussian [Fintype ιn] [DecidableEq ιn]
    (m : EuclideanSpace ℝ ιn) (S : Matrix ιn ιn ℝ) (r s : ιn) :
    Integrable (fun z : EuclideanSpace ℝ ιn ↦ z.ofLp r * z.ofLp s)
      (ProbabilityTheory.multivariateGaussian m S) := by
  have hr : MemLp (EuclideanSpace.proj (𝕜 := ℝ) r) 2
      (ProbabilityTheory.multivariateGaussian m S) :=
    IsGaussian.memLp_dual _ _ 2 (by simp)
  have hs : MemLp (EuclideanSpace.proj (𝕜 := ℝ) s) 2
      (ProbabilityTheory.multivariateGaussian m S) :=
    IsGaussian.memLp_dual _ _ 2 (by simp)
  exact hr.integrable_mul hs

private theorem integral_multivariateGaussian_quadratic_of_posSemidef [Fintype ιn] [DecidableEq ιn]
    (m : EuclideanSpace ℝ ιn) {S : Matrix ιn ιn ℝ} (hS : S.PosSemidef) (r s : ιn) :
    ∫ z, z.ofLp r * z.ofLp s ∂(ProbabilityTheory.multivariateGaussian m S) =
      S r s + m.ofLp r * m.ofLp s := by
  have hr : MemLp (fun z : EuclideanSpace ℝ ιn ↦ z.ofLp r) 2
      (ProbabilityTheory.multivariateGaussian m S) :=
    IsGaussian.memLp_dual _ (EuclideanSpace.proj (𝕜 := ℝ) r) 2 (by simp)
  have hs : MemLp (fun z : EuclideanSpace ℝ ιn ↦ z.ofLp s) 2
      (ProbabilityTheory.multivariateGaussian m S) :=
    IsGaussian.memLp_dual _ (EuclideanSpace.proj (𝕜 := ℝ) s) 2 (by simp)
  have hcov : cov[fun z : EuclideanSpace ℝ ιn ↦ z.ofLp r,
      fun z : EuclideanSpace ℝ ιn ↦ z.ofLp s; ProbabilityTheory.multivariateGaussian m S] = S r s :=
    ProbabilityTheory.covariance_eval_multivariateGaussian hS r s
  rw [ProbabilityTheory.covariance_eq_sub hr hs] at hcov
  change (∫ z, z.ofLp r * z.ofLp s ∂ProbabilityTheory.multivariateGaussian m S) -
    (∫ z, z r ∂ProbabilityTheory.multivariateGaussian m S) *
      (∫ z, z s ∂ProbabilityTheory.multivariateGaussian m S) = S r s at hcov
  rw [TauCeti.Probability.integral_eval_multivariateGaussian,
    TauCeti.Probability.integral_eval_multivariateGaussian] at hcov
  change _ - m.ofLp r * m.ofLp s = S r s at hcov
  linarith

/-- Second-moment identity `∫ z, z_r z_s d𝓝(m, S)(z) = S_{r,s} + m_r m_s` for positive definite
covariance `S`. -/
theorem integral_multivariateGaussian_quadratic [Fintype ιn] [DecidableEq ιn]
    (m : EuclideanSpace ℝ ιn) {S : Matrix ιn ιn ℝ} (hS : S.PosDef) (r s : ιn) :
    ∫ z, z.ofLp r * z.ofLp s ∂(ProbabilityTheory.multivariateGaussian m S) =
      S r s + m.ofLp r * m.ofLp s :=
  integral_multivariateGaussian_quadratic_of_posSemidef m hS.posSemidef r s

private theorem integrable_mulVec_eval_multivariateGaussian [Fintype ιn] [DecidableEq ιn]
    (M_z : Matrix ιn ιn ℝ) (m : EuclideanSpace ℝ ιn) (S : Matrix ιn ιn ℝ) (r : ιn) :
    Integrable (fun z : EuclideanSpace ℝ ιn ↦ (M_z *ᵥ z.ofLp) r)
      (ProbabilityTheory.multivariateGaussian m S) := by
  change Integrable (fun z : EuclideanSpace ℝ ιn ↦ ∑ k : ιn, M_z r k * z.ofLp k) _
  exact integrable_sum_univ fun k ↦
    (IsGaussian.integrable_dual _ (EuclideanSpace.proj (𝕜 := ℝ) k)).const_mul (M_z r k)

private theorem integral_mulVec_eval_multivariateGaussian [Fintype ιn] [DecidableEq ιn]
    (M_z : Matrix ιn ιn ℝ) (m : EuclideanSpace ℝ ιn) (S : Matrix ιn ιn ℝ) (r : ιn) :
    ∫ z, (M_z *ᵥ z.ofLp) r ∂(ProbabilityTheory.multivariateGaussian m S) =
      (M_z *ᵥ m.ofLp) r := by
  change (∫ z : EuclideanSpace ℝ ιn, (∑ k : ιn, M_z r k * z k)
      ∂(ProbabilityTheory.multivariateGaussian m S)) = ∑ k : ιn, M_z r k * m k
  rw [integral_sum_univ (f := fun k (z : EuclideanSpace ℝ ιn) ↦ M_z r k * z k) fun k ↦
    (IsGaussian.integrable_dual _ (EuclideanSpace.proj (𝕜 := ℝ) k)).const_mul (M_z r k)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, TauCeti.Probability.integral_eval_multivariateGaussian]

private theorem integrable_mul_mulVec_eval_multivariateGaussian [Fintype ιn] [DecidableEq ιn]
    (M_z : Matrix ιn ιn ℝ) (m : EuclideanSpace ℝ ιn) (S : Matrix ιn ιn ℝ) (r s : ιn) :
    Integrable (fun z : EuclideanSpace ℝ ιn ↦ (M_z *ᵥ z.ofLp) r * (M_z *ᵥ z.ofLp) s)
      (ProbabilityTheory.multivariateGaussian m S) := by
  have heq : (fun z : EuclideanSpace ℝ ιn ↦ (M_z *ᵥ z.ofLp) r * (M_z *ᵥ z.ofLp) s) =
      fun z ↦ ∑ a : ιn, ∑ b : ιn, (M_z r a * M_z s b) * (z.ofLp a * z.ofLp b) := by
    ext z
    change (∑ a : ιn, M_z r a * z.ofLp a) * (∑ b : ιn, M_z s b * z.ofLp b) = _
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  rw [heq]
  exact integrable_sum_univ fun a ↦ integrable_sum_univ fun b ↦
    (integrable_mul_eval_multivariateGaussian m S a b).const_mul _

private theorem integral_mul_mulVec_eval_multivariateGaussian [Fintype ιn] [DecidableEq ιn]
    {M_z : Matrix ιn ιn ℝ} (hMz : M_z.PosDef) (zTilde : ιn → ℝ) (ζ : ℝ) (r s : ιn) :
    ∫ z, (M_z *ᵥ z.ofLp) r * (M_z *ᵥ z.ofLp) s
        ∂(ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 zTilde) (ζ ^ 2 • M_z⁻¹)) =
      ζ ^ 2 * M_z r s + (M_z *ᵥ zTilde) r * (M_z *ᵥ zTilde) s := by
  have hS : (ζ ^ 2 • M_z⁻¹).PosSemidef := hMz.inv.posSemidef.smul (sq_nonneg ζ)
  have heq : (fun z : EuclideanSpace ℝ ιn ↦ (M_z *ᵥ z.ofLp) r * (M_z *ᵥ z.ofLp) s) =
      fun z ↦ ∑ a : ιn, ∑ b : ιn, (M_z r a * M_z s b) * (z.ofLp a * z.ofLp b) := by
    ext z
    change (∑ a : ιn, M_z r a * z.ofLp a) * (∑ b : ιn, M_z s b * z.ofLp b) = _
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  rw [heq, integral_sum_univ fun a ↦ integrable_sum_univ fun b ↦
    (integrable_mul_eval_multivariateGaussian _ _ a b).const_mul _]
  trans ∑ a : ιn, ∑ b : ιn,
      (M_z r a * M_z s b) * (ζ ^ 2 * M_z⁻¹ a b + zTilde a * zTilde b)
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_sum_univ fun b ↦
      (integrable_mul_eval_multivariateGaussian _ _ a b).const_mul _]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [integral_const_mul, integral_multivariateGaussian_quadratic_of_posSemidef _ hS]
    simp
  · have hSymm : M_z.IsSymm := hMz.isHermitian.isSymm
    have hMinv : M_z * M_z⁻¹ = 1 := Matrix.mul_nonsing_inv _ hMz.det_pos.ne'.isUnit
    have h1 : ∑ a : ιn, ∑ b : ιn, M_z r a * M_z s b * (ζ ^ 2 * M_z⁻¹ a b) =
        ζ ^ 2 * M_z r s := by
      calc
        ∑ a : ιn, ∑ b : ιn, M_z r a * M_z s b * (ζ ^ 2 * M_z⁻¹ a b)
            = ζ ^ 2 * ∑ b : ιn, (∑ a : ιn, M_z r a * M_z⁻¹ a b) * M_z b s := by
              rw [Finset.mul_sum, Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [hSymm.apply b s]
              ring
        _ = ζ ^ 2 * ((M_z * M_z⁻¹ * M_z) r s) := by
              simp only [Matrix.mul_apply]
        _ = ζ ^ 2 * M_z r s := by rw [hMinv, Matrix.one_mul]
    have h2 : ∑ a : ιn, ∑ b : ιn, M_z r a * M_z s b * (zTilde a * zTilde b) =
        (M_z *ᵥ zTilde) r * (M_z *ᵥ zTilde) s := by
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ by ring
    calc
      ∑ a : ιn, ∑ b : ιn, (M_z r a * M_z s b) * (ζ ^ 2 * M_z⁻¹ a b + zTilde a * zTilde b)
          = (∑ a : ιn, ∑ b : ιn, M_z r a * M_z s b * (ζ ^ 2 * M_z⁻¹ a b)) +
            (∑ a : ιn, ∑ b : ιn, M_z r a * M_z s b * (zTilde a * zTilde b)) := by
            simp_rw [mul_add, Finset.sum_add_distrib]
      _ = ζ ^ 2 * M_z r s + (M_z *ᵥ zTilde) r * (M_z *ᵥ zTilde) s := by rw [h1, h2]

/-- **Expected weighted discrepancy norm** (`Eq. \eqref{eqn:M_theta_ip}`): integrating the
`L`-weighted squared norm `δ(z, θ)ᵀ L δ(z, θ)` with respect to the Gaussian measure
`𝓝(z̃, ζ² M_z⁻¹)` yields `θᵀ M_θ θ`. -/
theorem integral_discrepancy_weighted_norm_sq [Fintype ιm] [Fintype ιn] [DecidableEq ιn]
    (L : Matrix ιm ιm ℝ) {M_z : Matrix ιn ιn ℝ} (hMz : M_z.PosDef)
    (zTilde : ιn → ℝ) (ζ : ℝ) (θ : ParamIdx ιm ιn → ℝ) :
    ∫ z, discrepancyEval M_z z.ofLp θ ⬝ᵥ (L *ᵥ discrepancyEval M_z z.ofLp θ)
        ∂(ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 zTilde) (ζ ^ 2 • M_z⁻¹)) =
      θ ⬝ᵥ (priorPrecision L M_z zTilde ζ *ᵥ θ) := by
  let μ := ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 zTilde) (ζ ^ 2 • M_z⁻¹)
  have hpoint : ∀ z : EuclideanSpace ℝ ιn,
      discrepancyEval M_z z.ofLp θ ⬝ᵥ (L *ᵥ discrepancyEval M_z z.ofLp θ) =
        ∑ p : ParamIdx ιm ιn, ∑ q : ParamIdx ιm ιn,
          (θ p * θ q) * stateQuadraticMatrix L M_z z.ofLp p q := by
    intro z
    rw [discrepancy_weighted_norm_sq_eq]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  have hint : ∀ p q : ParamIdx ιm ιn,
      Integrable (fun z : EuclideanSpace ℝ ιn ↦
        (θ p * θ q) * stateQuadraticMatrix L M_z z.ofLp p q) μ := by
    intro p q
    have hentry : Integrable (fun z : EuclideanSpace ℝ ιn ↦
        stateQuadraticMatrix L M_z z.ofLp p q) μ := by
      rcases p with i | ⟨i, r⟩ <;> rcases q with j | ⟨j, s⟩
      · exact integrable_const (L i j)
      · exact (integrable_mulVec_eval_multivariateGaussian M_z _ _ s).const_mul (L i j)
      · exact (integrable_mulVec_eval_multivariateGaussian M_z _ _ r).const_mul (L i j)
      · exact (integrable_mul_mulVec_eval_multivariateGaussian M_z _ _ r s).const_mul (L i j)
    exact hentry.const_mul (θ p * θ q)
  have hentry_int : ∀ p q : ParamIdx ιm ιn,
      ∫ z, stateQuadraticMatrix L M_z z.ofLp p q ∂μ = priorPrecision L M_z zTilde ζ p q := by
    intro p q
    rcases p with i | ⟨i, r⟩ <;> rcases q with j | ⟨j, s⟩
    · simp [μ]
    · simp only [stateQuadraticMatrix_apply_inl_inr, priorPrecision_apply_inl_inr]
      rw [integral_const_mul, integral_mulVec_eval_multivariateGaussian]
    · simp only [stateQuadraticMatrix_apply_inr_inl, priorPrecision_apply_inr_inl]
      rw [integral_const_mul, integral_mulVec_eval_multivariateGaussian]
    · simp only [stateQuadraticMatrix_apply_inr_inr, priorPrecision_apply_inr_inr]
      rw [integral_const_mul, integral_mul_mulVec_eval_multivariateGaussian hMz zTilde ζ r s]
  simp_rw [hpoint]
  rw [integral_sum_univ fun p ↦ integrable_sum_univ fun q ↦ hint p q]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [integral_sum_univ fun q ↦ hint p q]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [integral_const_mul, hentry_int p q]
  ring

/-- For any nonzero parameter vector `θ ≠ 0`, the expected `L`-weighted squared discrepancy norm
is strictly positive when `L` and `M_z` are positive definite and `ζ ≠ 0`. -/
theorem integral_discrepancy_weighted_norm_sq_pos [Fintype ιm] [Fintype ιn] [DecidableEq ιn]
    {L : Matrix ιm ιm ℝ} {M_z : Matrix ιn ιn ℝ}
    (hL : L.PosDef) (hMz : M_z.PosDef) (zTilde : ιn → ℝ) {ζ : ℝ} (hζ : ζ ≠ 0)
    {θ : ParamIdx ιm ιn → ℝ} (hθ : θ ≠ 0) :
    0 < ∫ z, discrepancyEval M_z z.ofLp θ ⬝ᵥ (L *ᵥ discrepancyEval M_z z.ofLp θ)
        ∂(ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 zTilde) (ζ ^ 2 • M_z⁻¹)) := by
  rw [integral_discrepancy_weighted_norm_sq L hMz zTilde ζ θ]
  simpa using (priorPrecision_posDef hL hMz zTilde hζ).dotProduct_mulVec_pos hθ

/-- Pushing the standard multivariate Gaussian `𝓝(0, I)` on `ParamIdx ιm ιn` forward by
`(C⁻¹)ᵀ` produces the prior Gaussian measure `𝓝(0, M_θ⁻¹)`. -/
theorem map_transpose_priorFactorInv_stdGaussian
    [Fintype ιm] [DecidableEq ιm] [Fintype ιn] [DecidableEq ιn]
    {L : Matrix ιm ιm ℝ} {M_z : Matrix ιn ιn ℝ}
    (hL : L.PosDef) (hMz : M_z.PosDef) (zTilde : ιn → ℝ) {ζ : ℝ} (hζ : ζ ≠ 0) :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (ParamIdx ιm ιn))).map
        (fun ω ↦ Matrix.toEuclideanLin (priorFactorInv L M_z zTilde ζ)ᵀ ω) =
      ProbabilityTheory.multivariateGaussian 0 (priorPrecision L M_z zTilde ζ)⁻¹ := by
  have h1 : (1 : Matrix (ParamIdx ιm ιn) (ParamIdx ιm ιn) ℝ).PosSemidef := Matrix.PosSemidef.one
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (ParamIdx ιm ιn)) h1 (priorFactorInv L M_z zTilde ζ)ᵀ 0
  simp only [ProbabilityTheory.multivariateGaussian_zero_one, add_zero, map_zero,
    Matrix.mul_one, Matrix.transpose_transpose] at hmap
  rw [hmap, priorPrecision_inv_eq hL hMz zTilde hζ]

/-- The prior Gaussian measure `𝓝(0, M_θ⁻¹)` admits the strictly positive Lebesgue density
`multivariateGaussianPDF 0 M_θ⁻¹` when `L` and `M_z` are positive definite and `ζ ≠ 0`. -/
theorem priorGaussian_eq_withDensity
    [Fintype ιm] [DecidableEq ιm] [Fintype ιn] [DecidableEq ιn]
    {L : Matrix ιm ιm ℝ} {M_z : Matrix ιn ιn ℝ}
    (hL : L.PosDef) (hMz : M_z.PosDef) (zTilde : ιn → ℝ) {ζ : ℝ} (hζ : ζ ≠ 0) :
    ProbabilityTheory.multivariateGaussian 0 (priorPrecision L M_z zTilde ζ)⁻¹ =
      MeasureTheory.volume.withDensity
        (TauCeti.Probability.multivariateGaussianPDF 0 (priorPrecision L M_z zTilde ζ)⁻¹) :=
  TauCeti.Probability.multivariateGaussian_eq_withDensity
    (priorPrecision_inv_posDef hL hMz zTilde hζ) 0

end GaussianExpectationAndPriorLaw

end Papers.arxiv_2210_09044
