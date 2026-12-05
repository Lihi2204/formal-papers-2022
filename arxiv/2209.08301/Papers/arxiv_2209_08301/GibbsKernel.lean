module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Austin Brown, "Geometric ergodicity of
   Gibbs samplers for Bayesian error-in-variable regression", arXiv:2209.08301,
   https://arxiv.org/abs/2209.08301. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.WithDensity
public import Papers.arxiv_2209_08301.GeneralModel
public import TauCeti.MeasureTheory.Measure.ProductKernel

import PaperLib.Optimization.Conic.SymmFrobenius
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.LinearAlgebra.Matrix.Vec
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Three-Variable Deterministic Scan Gibbs Kernel

Formalizes the 3-step conditional parameter maps, conditional transition kernels, single-block
update kernels, deterministic scan Gibbs kernel, and exact transition density for the 3-variable
Gibbs sampler of Section 2 of `arXiv:2209.08301`.

## Main declarations

* `Papers.arxiv_2209_08301.step1Scale`, `Papers.arxiv_2209_08301.step1Kernel`:
  Step 1 inverse-Wishart conditional for `Σ | A, θ, β`.
* `Papers.arxiv_2209_08301.designMat`, `Papers.arxiv_2209_08301.step2Gram`,
  `Papers.arxiv_2209_08301.step2Factor`, `Papers.arxiv_2209_08301.step2Cov`,
  `Papers.arxiv_2209_08301.step2Mean`, `Papers.arxiv_2209_08301.step2Kernel`:
  Step 2 multivariate Gaussian conditional for `(θ, β)ᵀ | A, Σ`.
* `Papers.arxiv_2209_08301.step3Cov`, `Papers.arxiv_2209_08301.step3Mean`,
  `Papers.arxiv_2209_08301.step3Mean_sub_d_eq`, `Papers.arxiv_2209_08301.step3Kernel`:
  Step 3 product Gaussian conditional for `A_i | θ, β, Σ` (`i = 1, …, n`).
* `Papers.arxiv_2209_08301.updateCovKernel0`, `Papers.arxiv_2209_08301.updateCovKernel`,
  `Papers.arxiv_2209_08301.updateThetaBetaKernel`, `Papers.arxiv_2209_08301.updateAKernel`:
  full-state single-block Gibbs update kernels.
* `Papers.arxiv_2209_08301.gibbsKernel0`, `Papers.arxiv_2209_08301.gibbsKernel`,
  `Papers.arxiv_2209_08301.gibbsTransitionDensity`,
  `Papers.arxiv_2209_08301.gibbsKernel0_eq_withDensity`:
  3-variable deterministic scan Gibbs kernel, de-initialized first-coordinate form, and exact
  transition density representation.

## Source correspondence

`main.tex` (`arXiv:2209.08301`), Section 2
(`\label{section:gibbs_sampler}`), Steps 1–3, transition density `p`, and equation
`\eqref{eq:expectation_A_norm}` (`main.tex:233–306, 380–385`).

## Formalization notes

Step 2 requires conjugating the Kronecker precision `Σ⁻¹ ⊗ [M, A]ᵀ [M, A]` and the vector
`(Σ⁻¹ ⊗ [M, A]ᵀ) vec(R)` by `vecStackEquiv m q p` to match the stacked `(θ, β)ᵀ` coordinates;
see `Papers/arxiv_2209_08301/Errata.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal Kronecker Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

namespace Papers.arxiv_2209_08301

variable {m n p q : ℕ}

private lemma toEuclideanLin_mul_vec {ι κ μ : Type*} [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ]
    (A : Matrix ι κ ℝ) (B : Matrix κ μ ℝ) (x : EuclideanSpace ℝ μ) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma toEuclideanLin_add_vec {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (A B : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) :
    (A + B).toEuclideanLin x = A.toEuclideanLin x + B.toEuclideanLin x := by
  ext i
  simp [Matrix.toLpLin_apply]

/-! ### 1. Conditional Parameter Maps and Transition Kernels -/

section ConditionalKernels

/-- Step 1 inverse-Wishart scale matrix `(R - M Θ - A B)ᵀ (R - M Θ - A B) + B₀`. -/
def step1Scale (P : GeneralEIVRegression m n p q) (x : EIVFirstCoord n p m q) :
    Matrix (Fin m) (Fin m) ℝ :=
  (generalResidual P x.1 x.2)ᵀ * generalResidual P x.1 x.2 + P.B₀

theorem step1Scale_def (P : GeneralEIVRegression m n p q) (x : EIVFirstCoord n p m q) :
    step1Scale P x = (generalResidual P x.1 x.2)ᵀ * generalResidual P x.1 x.2 + P.B₀ := rfl

theorem continuous_step1Scale (P : GeneralEIVRegression m n p q) :
    Continuous (step1Scale P) := by
  have hres := continuous_generalResidual P
  exact (hres.matrix_transpose.matrix_mul hres).add continuous_const

@[fun_prop]
theorem measurable_step1Scale (P : GeneralEIVRegression m n p q) :
    Measurable (step1Scale P) :=
  (continuous_step1Scale P).measurable

theorem posDef_step1Scale (P : GeneralEIVRegression m n p q) (hB₀ : P.B₀.PosDef)
    (x : EIVFirstCoord n p m q) : (step1Scale P x).PosDef := by
  have hgram : ((generalResidual P x.1 x.2)ᵀ * generalResidual P x.1 x.2).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (generalResidual P x.1 x.2)
  exact hB₀.posSemidef_add hgram

theorem le_step1Scale (P : GeneralEIVRegression m n p q) (x : EIVFirstCoord n p m q) :
    P.B₀ ≤ step1Scale P x := by
  rw [Matrix.le_iff, step1Scale, add_sub_cancel_right]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (generalResidual P x.1 x.2)

/-- Joint measurability of `inverseWishartMeasure ν S` in `(ν, S)`. -/
theorem measurable_inverseWishartMeasure (m : ℕ) :
    Measurable fun y : ℝ × Matrix (Fin m) (Fin m) ℝ ↦ inverseWishartMeasure y.1 y.2 := by
  classical
  let κ₀ : Kernel (ℝ × Matrix (Fin m) (Fin m) ℝ) (SymMat m) :=
    (Kernel.const _ (symmetricLebesgue m)).withDensity
      (fun y cov ↦ inverseWishartPDF y.1 y.2 cov)
  let U : Set (ℝ × Matrix (Fin m) (Fin m) ℝ) := {y | (m : ℝ) - 1 < y.1 ∧ y.2.PosDef}
  have hU : MeasurableSet U :=
    (measurableSet_Ioi.preimage measurable_fst).inter
      (TauCeti.measurableSet_setOfPred_posDef.preimage measurable_snd)
  have hfun : (fun y : ℝ × Matrix (Fin m) (Fin m) ℝ ↦ inverseWishartMeasure y.1 y.2) =
      fun y ↦ if y ∈ U then κ₀ y else 0 := by
    ext1 y
    by_cases hy : y ∈ U
    · rw [ite_eq_left hy]
      rcases hy with ⟨hν, hS⟩
      dsimp only [κ₀]
      rw [Kernel.withDensity_apply _ (measurable_uncurry_inverseWishartPDF m), Kernel.const_apply,
        inverseWishartMeasure_of_posDef hS hν]
    · rw [ite_eq_right hy]
      by_cases hS : y.2.PosDef
      · have hν : y.1 ≤ (m : ℝ) - 1 := not_lt.mp fun hlt ↦ hy ⟨hlt, hS⟩
        exact inverseWishartMeasure_of_le y.2 hν
      · exact inverseWishartMeasure_of_not_posDef y.1 hS
  rw [hfun]
  exact Measurable.ite hU κ₀.measurable measurable_const

/-- Step 1 conditional distribution `Σ | A, θ, β`. -/
def step1Measure (P : GeneralEIVRegression m n p q) (x : EIVFirstCoord n p m q) :
    Measure (SymMat m) :=
  inverseWishartMeasure ((n : ℝ) + P.a₀) (step1Scale P x)

/-- Step 1 Markov transition kernel for `Σ | A, θ, β`. -/
def step1Kernel (P : GeneralEIVRegression m n p q) :
    Kernel (EIVFirstCoord n p m q) (SymMat m) where
  toFun := step1Measure P
  measurable' := (measurable_inverseWishartMeasure m).comp
    (measurable_const.prodMk (measurable_step1Scale P))

@[simp]
theorem step1Kernel_apply (P : GeneralEIVRegression m n p q) (x : EIVFirstCoord n p m q) :
    step1Kernel P x = inverseWishartMeasure ((n : ℝ) + P.a₀) (step1Scale P x) := rfl

theorem step1Kernel_eq_withDensity (P : GeneralEIVRegression m n p q) (hB₀ : P.B₀.PosDef)
    (ha₀ : (m : ℝ) - 1 < (n : ℝ) + P.a₀) (x : EIVFirstCoord n p m q) :
    step1Kernel P x =
      (symmetricLebesgue m).withDensity
        (inverseWishartPDF ((n : ℝ) + P.a₀) (step1Scale P x)) := by
  rw [step1Kernel_apply, inverseWishartMeasure_of_posDef (posDef_step1Scale P hB₀ x) ha₀]

theorem isMarkovKernel_step1Kernel (P : GeneralEIVRegression m n p q) (hB₀ : P.B₀.PosDef)
    (ha₀ : (m : ℝ) - 1 < (n : ℝ) + P.a₀) :
    IsMarkovKernel (step1Kernel P) :=
  ⟨fun x ↦ by
    rw [step1Kernel_apply]
    exact isProbabilityMeasure_inverseWishartMeasure (posDef_step1Scale P hB₀ x) ha₀⟩

/-- Augmented design matrix `[M, A] ∈ ℝ^{n × (q + p)}`. -/
def designMat (P : GeneralEIVRegression m n p q) (A : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin n) (Fin q ⊕ Fin p) ℝ :=
  Matrix.fromCols P.M A

theorem designMat_def (P : GeneralEIVRegression m n p q) (A : Matrix (Fin n) (Fin p) ℝ) :
    designMat P A = Matrix.fromCols P.M A := rfl

theorem continuous_designMat (P : GeneralEIVRegression m n p q) :
    Continuous (designMat P) := by
  refine continuous_matrix fun i u ↦ ?_
  rcases u with j | l
  · exact continuous_const
  · exact continuous_id.matrix_elem i l

@[fun_prop]
theorem measurable_designMat (P : GeneralEIVRegression m n p q) :
    Measurable (designMat P) :=
  (continuous_designMat P).measurable

/-- Block product `[M, A] * stackThetaBeta θβ = M Θ + A B`. -/
theorem designMat_mul_stackThetaBeta (P : GeneralEIVRegression m n p q)
    (A : Matrix (Fin n) (Fin p) ℝ) (θβ : EuclideanSpace ℝ (ThetaBetaIndex m q p)) :
    designMat P A * stackThetaBeta θβ = P.M * extractTheta θβ + A * extractBeta θβ :=
  Matrix.fromCols_mul_fromRows P.M A (extractTheta θβ) (extractBeta θβ)

theorem generalResidual_eq_sub_designMat (P : GeneralEIVRegression m n p q)
    (A : Matrix (Fin n) (Fin p) ℝ) (θβ : EuclideanSpace ℝ (ThetaBetaIndex m q p)) :
    generalResidual P A θβ = P.R - designMat P A * stackThetaBeta θβ := by
  rw [generalResidual_def, designMat_mul_stackThetaBeta, sub_sub]

/-- Step 2 precision Gram term `(Σ⁻¹ ⊗ [M, A]ᵀ [M, A])` reindexed to `ThetaBetaIndex m q p`. -/
def step2Gram (P : GeneralEIVRegression m n p q) (A : Matrix (Fin n) (Fin p) ℝ)
    (cov : SymMat m) :
    Matrix (ThetaBetaIndex m q p) (ThetaBetaIndex m q p) ℝ :=
  (((cov : Matrix (Fin m) (Fin m) ℝ)⁻¹ ⊗ₖ ((designMat P A)ᵀ * designMat P A))).submatrix
    (vecStackEquiv m q p) (vecStackEquiv m q p)

theorem step2Gram_def (P : GeneralEIVRegression m n p q) (A : Matrix (Fin n) (Fin p) ℝ)
    (cov : SymMat m) :
    step2Gram P A cov =
      (((cov : Matrix (Fin m) (Fin m) ℝ)⁻¹ ⊗ₖ ((designMat P A)ᵀ * designMat P A))).submatrix
        (vecStackEquiv m q p) (vecStackEquiv m q p) := rfl

/-- Step 2 square-root design factor `(Σ⁻¹/² ⊗ [M, A])` in `(Fin m × Fin n) × ThetaBetaIndex`. -/
def step2Factor (P : GeneralEIVRegression m n p q) (A : Matrix (Fin n) (Fin p) ℝ)
    (cov : SymMat m) :
    Matrix (Fin m × Fin n) (ThetaBetaIndex m q p) ℝ :=
  ((CFC.sqrt (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹) ⊗ₖ designMat P A).submatrix
    (Equiv.refl _) (vecStackEquiv m q p)

theorem step2Factor_def (P : GeneralEIVRegression m n p q) (A : Matrix (Fin n) (Fin p) ℝ)
    (cov : SymMat m) :
    step2Factor P A cov =
      ((CFC.sqrt (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹) ⊗ₖ designMat P A).submatrix
        (Equiv.refl _) (vecStackEquiv m q p) := rfl

/-- For `Σ > 0`, `(step2Factor P A Σ)ᵀ * step2Factor P A Σ = step2Gram P A Σ`. -/
theorem step2Factor_transpose_mul_self (P : GeneralEIVRegression m n p q)
    (A : Matrix (Fin n) (Fin p) ℝ) {cov : SymMat m}
    (hcov : (cov : Matrix (Fin m) (Fin m) ℝ).PosDef) :
    (step2Factor P A cov)ᵀ * step2Factor P A cov = step2Gram P A cov := by
  set R := CFC.sqrt (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹
  have hR_psd : R.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg _)
  have hR_sym : ∀ a b : Fin m, R a b = R b a := fun a b ↦ hR_psd.isHermitian.apply b a
  have hRR : R * R = (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹ :=
    CFC.sqrt_mul_sqrt_self _ hcov.inv.posSemidef.nonneg
  ext u v
  simp only [step2Factor, step2Gram, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.submatrix_apply, Equiv.refl_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  calc ∑ k : Fin m, ∑ i : Fin n,
        (R k (vecStackEquiv m q p u).1 * designMat P A i (vecStackEquiv m q p u).2) *
        (R k (vecStackEquiv m q p v).1 * designMat P A i (vecStackEquiv m q p v).2)
      = ∑ k : Fin m, ∑ i : Fin n,
          (R (vecStackEquiv m q p u).1 k * R k (vecStackEquiv m q p v).1) *
          (designMat P A i (vecStackEquiv m q p u).2 *
            designMat P A i (vecStackEquiv m q p v).2) := by
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hR_sym k (vecStackEquiv m q p u).1]
        ring
    _ = (∑ k : Fin m, R (vecStackEquiv m q p u).1 k * R k (vecStackEquiv m q p v).1) *
          (∑ i : Fin n, designMat P A i (vecStackEquiv m q p u).2 *
            designMat P A i (vecStackEquiv m q p v).2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
    _ = (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹
            (vecStackEquiv m q p u).1 (vecStackEquiv m q p v).1 *
          ((designMat P A)ᵀ * designMat P A)
            (vecStackEquiv m q p u).2 (vecStackEquiv m q p v).2 := by
        congr 1
        · rw [← Matrix.mul_apply, hRR]

theorem posSemidef_step2Gram (P : GeneralEIVRegression m n p q) (A : Matrix (Fin n) (Fin p) ℝ)
    {cov : SymMat m} (hcov : (cov : Matrix (Fin m) (Fin m) ℝ).PosDef) :
    (step2Gram P A cov).PosSemidef := by
  rw [← step2Factor_transpose_mul_self P A hcov]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (step2Factor P A cov)

@[fun_prop]
theorem measurable_step2Gram (P : GeneralEIVRegression m n p q) :
    Measurable fun y : Matrix (Fin n) (Fin p) ℝ × SymMat m ↦ step2Gram P y.1 y.2 := by
  rw [Matrix.measurable_iff]
  intro u v
  simp only [step2Gram, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  have hinv : Measurable fun y : Matrix (Fin n) (Fin p) ℝ × SymMat m ↦
      (y.2 : Matrix (Fin m) (Fin m) ℝ)⁻¹ :=
    measurable_matrix_inv.comp (measurable_subtype_coe.comp measurable_snd)
  have hdes : Measurable fun y : Matrix (Fin n) (Fin p) ℝ × SymMat m ↦ designMat P y.1 :=
    (measurable_designMat P).comp measurable_fst
  refine (hinv.eval_matrix (i := (vecStackEquiv m q p u).1)
    (j := (vecStackEquiv m q p v).1)).mul ?_
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  exact (hdes.eval_matrix (i := i) (j := (vecStackEquiv m q p u).2)).mul
    (hdes.eval_matrix (i := i) (j := (vecStackEquiv m q p v).2))

/-- Step 2 conditional covariance matrix `C_n(A, Σ) = (step2Gram P A Σ + C₀⁻¹)⁻¹`. -/
def step2Cov (P : GeneralEIVRegression m n p q) (A : Matrix (Fin n) (Fin p) ℝ)
    (cov : SymMat m) :
    Matrix (ThetaBetaIndex m q p) (ThetaBetaIndex m q p) ℝ :=
  (step2Gram P A cov + P.C₀⁻¹)⁻¹

theorem step2Cov_def (P : GeneralEIVRegression m n p q) (A : Matrix (Fin n) (Fin p) ℝ)
    (cov : SymMat m) :
    step2Cov P A cov = (step2Gram P A cov + P.C₀⁻¹)⁻¹ := rfl

theorem posDef_step2Cov (P : GeneralEIVRegression m n p q) (hC₀ : P.C₀.PosDef)
    (A : Matrix (Fin n) (Fin p) ℝ) {cov : SymMat m}
    (hcov : (cov : Matrix (Fin m) (Fin m) ℝ).PosDef) :
    (step2Cov P A cov).PosDef :=
  (hC₀.inv.posSemidef_add (posSemidef_step2Gram P A hcov)).inv

@[fun_prop]
theorem measurable_step2Cov (P : GeneralEIVRegression m n p q) :
    Measurable fun y : Matrix (Fin n) (Fin p) ℝ × SymMat m ↦ step2Cov P y.1 y.2 :=
  measurable_matrix_inv.comp ((measurable_step2Gram P).add measurable_const)

/-- Linear-term right-hand side `(Σ⁻¹ ⊗ [M, A]ᵀ) vec(R) + C₀⁻¹ c₀` in `ThetaBetaIndex`. -/
def step2Rhs (P : GeneralEIVRegression m n p q) (A : Matrix (Fin n) (Fin p) ℝ)
    (cov : SymMat m) : EuclideanSpace ℝ (ThetaBetaIndex m q p) :=
  WithLp.toLp 2 ((((cov : Matrix (Fin m) (Fin m) ℝ)⁻¹ ⊗ₖ (designMat P A)ᵀ) *ᵥ P.R.vec) ∘
    vecStackEquiv m q p) + P.C₀⁻¹.toEuclideanLin P.c₀

theorem step2Rhs_def (P : GeneralEIVRegression m n p q) (A : Matrix (Fin n) (Fin p) ℝ)
    (cov : SymMat m) :
    step2Rhs P A cov =
      WithLp.toLp 2 ((((cov : Matrix (Fin m) (Fin m) ℝ)⁻¹ ⊗ₖ (designMat P A)ᵀ) *ᵥ P.R.vec) ∘
        vecStackEquiv m q p) + P.C₀⁻¹.toEuclideanLin P.c₀ := rfl

@[fun_prop]
theorem measurable_step2Rhs (P : GeneralEIVRegression m n p q) :
    Measurable fun y : Matrix (Fin n) (Fin p) ℝ × SymMat m ↦ step2Rhs P y.1 y.2 := by
  have hinv : Measurable fun y : Matrix (Fin n) (Fin p) ℝ × SymMat m ↦
      (y.2 : Matrix (Fin m) (Fin m) ℝ)⁻¹ :=
    measurable_matrix_inv.comp (measurable_subtype_coe.comp measurable_snd)
  have hdes : Measurable fun y : Matrix (Fin n) (Fin p) ℝ × SymMat m ↦ designMat P y.1 :=
    (measurable_designMat P).comp measurable_fst
  have hvec : Measurable fun y : Matrix (Fin n) (Fin p) ℝ × SymMat m ↦
      (((y.2 : Matrix (Fin m) (Fin m) ℝ)⁻¹ ⊗ₖ (designMat P y.1)ᵀ) *ᵥ P.R.vec) ∘
        vecStackEquiv m q p := by
    refine measurable_pi_iff.mpr fun u ↦ ?_
    simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply,
      Matrix.transpose_apply]
    refine Finset.measurable_sum _ fun p' _ ↦ ?_
    exact ((hinv.eval_matrix (i := (vecStackEquiv m q p u).1) (j := p'.1)).mul
      (hdes.eval_matrix (i := p'.2) (j := (vecStackEquiv m q p u).2))).mul measurable_const
  exact ((MeasurableEquiv.toLp 2 _).measurable.comp hvec).add measurable_const

/-- Step 2 conditional mean `c_n(A, Σ) = C_n(A, Σ) ((Σ⁻¹ ⊗ [M, A]ᵀ) vec(R) + C₀⁻¹ c₀)`. -/
def step2Mean (P : GeneralEIVRegression m n p q) (A : Matrix (Fin n) (Fin p) ℝ)
    (cov : SymMat m) : EuclideanSpace ℝ (ThetaBetaIndex m q p) :=
  (step2Cov P A cov).toEuclideanLin (step2Rhs P A cov)

theorem step2Mean_def (P : GeneralEIVRegression m n p q) (A : Matrix (Fin n) (Fin p) ℝ)
    (cov : SymMat m) :
    step2Mean P A cov = (step2Cov P A cov).toEuclideanLin (step2Rhs P A cov) := rfl

@[fun_prop]
theorem measurable_step2Mean (P : GeneralEIVRegression m n p q) :
    Measurable fun y : Matrix (Fin n) (Fin p) ℝ × SymMat m ↦ step2Mean P y.1 y.2 := by
  have hcov := measurable_step2Cov P
  have hrhs := measurable_step2Rhs P
  refine (MeasurableEquiv.toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun u ↦ ?_)
  change Measurable fun y : Matrix (Fin n) (Fin p) ℝ × SymMat m ↦
    (step2Cov P y.1 y.2 *ᵥ (step2Rhs P y.1 y.2).ofLp) u
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.measurable_sum _ fun v _ ↦ ?_
  have hrhs_v : Measurable fun y : Matrix (Fin n) (Fin p) ℝ × SymMat m ↦
      (step2Rhs P y.1 y.2) v := (PiLp.continuous_apply 2 _ v).measurable.comp hrhs
  exact (hcov.eval_matrix (i := u) (j := v)).mul hrhs_v

/-- Step 2 Markov kernel `(θ, β)ᵀ | A, Σ ~ N(c_n(A, Σ), C_n(A, Σ))`. -/
def step2Kernel (P : GeneralEIVRegression m n p q) :
    Kernel (Matrix (Fin n) (Fin p) ℝ × SymMat m) (EuclideanSpace ℝ (ThetaBetaIndex m q p)) where
  toFun y := multivariateGaussian (step2Mean P y.1 y.2) (step2Cov P y.1 y.2)
  measurable' := measurable_multivariateGaussian.comp
    ((measurable_step2Mean P).prodMk (measurable_step2Cov P))

@[simp]
theorem step2Kernel_apply (P : GeneralEIVRegression m n p q) (A : Matrix (Fin n) (Fin p) ℝ)
    (cov : SymMat m) :
    step2Kernel P (A, cov) = multivariateGaussian (step2Mean P A cov) (step2Cov P A cov) := rfl

instance isMarkovKernel_step2Kernel (P : GeneralEIVRegression m n p q) :
    IsMarkovKernel (step2Kernel P) :=
  ⟨fun y ↦ inferInstanceAs (IsProbabilityMeasure
    (multivariateGaussian (step2Mean P y.1 y.2) (step2Cov P y.1 y.2)))⟩

/-- Step 3 conditional covariance matrix `D_{n, i}(β, Σ) = (B Σ⁻¹ Bᵀ + D_i⁻¹)⁻¹`. -/
def step3Cov (P : GeneralEIVRegression m n p q)
    (θβ : EuclideanSpace ℝ (ThetaBetaIndex m q p)) (cov : SymMat m) (i : Fin n) :
    Matrix (Fin p) (Fin p) ℝ :=
  (extractBeta θβ * (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹ * (extractBeta θβ)ᵀ + (P.D i)⁻¹)⁻¹

theorem step3Cov_def (P : GeneralEIVRegression m n p q)
    (θβ : EuclideanSpace ℝ (ThetaBetaIndex m q p)) (cov : SymMat m) (i : Fin n) :
    step3Cov P θβ cov i =
      (extractBeta θβ * (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹ * (extractBeta θβ)ᵀ +
        (P.D i)⁻¹)⁻¹ := rfl

theorem posDef_step3Cov (P : GeneralEIVRegression m n p q) (hD : ∀ i, (P.D i).PosDef)
    (θβ : EuclideanSpace ℝ (ThetaBetaIndex m q p)) {cov : SymMat m}
    (hcov : (cov : Matrix (Fin m) (Fin m) ℝ).PosDef) (i : Fin n) :
    (step3Cov P θβ cov i).PosDef := by
  have hquad : (extractBeta θβ * (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹ *
      (extractBeta θβ)ᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hcov.inv.posSemidef.mul_mul_conjTranspose_same (extractBeta θβ)
  exact ((hD i).inv.posSemidef_add hquad).inv

@[fun_prop]
theorem measurable_step3Cov (P : GeneralEIVRegression m n p q) (i : Fin n) :
    Measurable fun y : EuclideanSpace ℝ (ThetaBetaIndex m q p) × SymMat m ↦
      step3Cov P y.1 y.2 i := by
  rw [Matrix.measurable_iff]
  intro l₁ l₂
  have hB : Measurable fun y : EuclideanSpace ℝ (ThetaBetaIndex m q p) × SymMat m ↦
      extractBeta y.1 := measurable_extractBeta.comp measurable_fst
  have hinv : Measurable fun y : EuclideanSpace ℝ (ThetaBetaIndex m q p) × SymMat m ↦
      (y.2 : Matrix (Fin m) (Fin m) ℝ)⁻¹ :=
    measurable_matrix_inv.comp (measurable_subtype_coe.comp measurable_snd)
  have hprod : Measurable fun y : EuclideanSpace ℝ (ThetaBetaIndex m q p) × SymMat m ↦
      extractBeta y.1 * (y.2 : Matrix (Fin m) (Fin m) ℝ)⁻¹ * (extractBeta y.1)ᵀ := by
    rw [Matrix.measurable_iff]
    intro a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.measurable_sum _ fun k₂ _ ↦ ?_
    refine (Finset.measurable_sum _ fun k₁ _ ↦
      (hB.eval_matrix (i := a) (j := k₁)).mul (hinv.eval_matrix (i := k₁) (j := k₂))).mul
      (hB.eval_matrix (i := b) (j := k₂))
  exact (measurable_matrix_inv.comp (hprod.add measurable_const)).eval_matrix

/-- Step 3 right-hand side `D_i⁻¹ d_i + B Σ⁻¹ (R_i - Θᵀ M_i)`. -/
def step3Rhs (P : GeneralEIVRegression m n p q)
    (θβ : EuclideanSpace ℝ (ThetaBetaIndex m q p)) (cov : SymMat m) (i : Fin n) :
    EuclideanSpace ℝ (Fin p) :=
  (P.D i)⁻¹.toEuclideanLin (P.d i) +
    (extractBeta θβ * (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹).toEuclideanLin
      (WithLp.toLp 2 (P.R i - (extractTheta θβ)ᵀ *ᵥ P.M i))

theorem step3Rhs_def (P : GeneralEIVRegression m n p q)
    (θβ : EuclideanSpace ℝ (ThetaBetaIndex m q p)) (cov : SymMat m) (i : Fin n) :
    step3Rhs P θβ cov i =
      (P.D i)⁻¹.toEuclideanLin (P.d i) +
        (extractBeta θβ * (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹).toEuclideanLin
          (WithLp.toLp 2 (P.R i - (extractTheta θβ)ᵀ *ᵥ P.M i)) := rfl

@[fun_prop]
theorem measurable_step3Rhs (P : GeneralEIVRegression m n p q) (i : Fin n) :
    Measurable fun y : EuclideanSpace ℝ (ThetaBetaIndex m q p) × SymMat m ↦
      step3Rhs P y.1 y.2 i := by
  have hΘ : Measurable fun y : EuclideanSpace ℝ (ThetaBetaIndex m q p) × SymMat m ↦
      extractTheta y.1 := measurable_extractTheta.comp measurable_fst
  have hB : Measurable fun y : EuclideanSpace ℝ (ThetaBetaIndex m q p) × SymMat m ↦
      extractBeta y.1 := measurable_extractBeta.comp measurable_fst
  have hinv : Measurable fun y : EuclideanSpace ℝ (ThetaBetaIndex m q p) × SymMat m ↦
      (y.2 : Matrix (Fin m) (Fin m) ℝ)⁻¹ :=
    measurable_matrix_inv.comp (measurable_subtype_coe.comp measurable_snd)
  have hres : Measurable fun y : EuclideanSpace ℝ (ThetaBetaIndex m q p) × SymMat m ↦
      P.R i - (extractTheta y.1)ᵀ *ᵥ P.M i := by
    refine measurable_pi_iff.mpr fun k ↦ measurable_const.sub ?_
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.measurable_sum _ fun j _ ↦ (hΘ.eval_matrix (i := j) (j := k)).mul measurable_const
  have hlin : Measurable fun y : EuclideanSpace ℝ (ThetaBetaIndex m q p) × SymMat m ↦
      (extractBeta y.1 * (y.2 : Matrix (Fin m) (Fin m) ℝ)⁻¹).toEuclideanLin
        (WithLp.toLp 2 (P.R i - (extractTheta y.1)ᵀ *ᵥ P.M i)) := by
    refine (MeasurableEquiv.toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun l ↦ ?_)
    change Measurable fun y : EuclideanSpace ℝ (ThetaBetaIndex m q p) × SymMat m ↦
      ((extractBeta y.1 * (y.2 : Matrix (Fin m) (Fin m) ℝ)⁻¹) *ᵥ
        (P.R i - (extractTheta y.1)ᵀ *ᵥ P.M i)) l
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]
    refine Finset.measurable_sum _ fun k₂ _ ↦ ?_
    exact (Finset.measurable_sum _ fun k₁ _ ↦
      (hB.eval_matrix (i := l) (j := k₁)).mul (hinv.eval_matrix (i := k₁) (j := k₂))).mul
      ((measurable_pi_apply k₂).comp hres)
  exact measurable_const.add hlin

/-- Step 3 conditional mean `d_{n, i}(θ, β, Σ)`. -/
def step3Mean (P : GeneralEIVRegression m n p q)
    (θβ : EuclideanSpace ℝ (ThetaBetaIndex m q p)) (cov : SymMat m) (i : Fin n) :
    EuclideanSpace ℝ (Fin p) :=
  (step3Cov P θβ cov i).toEuclideanLin (step3Rhs P θβ cov i)

theorem step3Mean_def (P : GeneralEIVRegression m n p q)
    (θβ : EuclideanSpace ℝ (ThetaBetaIndex m q p)) (cov : SymMat m) (i : Fin n) :
    step3Mean P θβ cov i = (step3Cov P θβ cov i).toEuclideanLin (step3Rhs P θβ cov i) := rfl

@[fun_prop]
theorem measurable_step3Mean (P : GeneralEIVRegression m n p q) (i : Fin n) :
    Measurable fun y : EuclideanSpace ℝ (ThetaBetaIndex m q p) × SymMat m ↦
      step3Mean P y.1 y.2 i := by
  have hcov := measurable_step3Cov P i
  have hrhs := measurable_step3Rhs P i
  refine (MeasurableEquiv.toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun l ↦ ?_)
  change Measurable fun y : EuclideanSpace ℝ (ThetaBetaIndex m q p) × SymMat m ↦
    (step3Cov P y.1 y.2 i *ᵥ (step3Rhs P y.1 y.2 i).ofLp) l
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.measurable_sum _ fun l' _ ↦ ?_
  have hrhs_l : Measurable fun y : EuclideanSpace ℝ (ThetaBetaIndex m q p) × SymMat m ↦
      (step3Rhs P y.1 y.2 i) l' := (PiLp.continuous_apply 2 _ l').measurable.comp hrhs
  exact (hcov.eval_matrix (i := l) (j := l')).mul hrhs_l

/-- Centered Step 3 mean identity `\eqref{main.tex:381–384}`:
`d_{n, i}(θ, β, Σ) - d_i = D_{n, i}(β, Σ) B Σ⁻¹ (R_i - Θᵀ M_i - Bᵀ d_i)`. -/
theorem step3Mean_sub_d_eq (P : GeneralEIVRegression m n p q) (hD : ∀ i, (P.D i).PosDef)
    (θβ : EuclideanSpace ℝ (ThetaBetaIndex m q p)) {cov : SymMat m}
    (hcov : (cov : Matrix (Fin m) (Fin m) ℝ).PosDef) (i : Fin n) :
    step3Mean P θβ cov i - P.d i =
      (step3Cov P θβ cov i * extractBeta θβ * (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹).toEuclideanLin
        (WithLp.toLp 2 (generalResidual P (dMatrix P) θβ i)) := by
  set Dni := step3Cov P θβ cov i
  have hDni_inv : (extractBeta θβ * (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹ *
      (extractBeta θβ)ᵀ + (P.D i)⁻¹).PosDef := by
    have hq : (extractBeta θβ * (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹ *
        (extractBeta θβ)ᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hcov.inv.posSemidef.mul_mul_conjTranspose_same (extractBeta θβ)
    exact (hD i).inv.posSemidef_add hq
  let _ : Invertible (extractBeta θβ * (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹ *
      (extractBeta θβ)ᵀ + (P.D i)⁻¹) := hDni_inv.isUnit.invertible
  have hmul_id : Dni * (extractBeta θβ * (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹ *
      (extractBeta θβ)ᵀ + (P.D i)⁻¹) = 1 :=
    Matrix.inv_mul_of_invertible _
  have hd_eq : P.d i = Dni.toEuclideanLin
      ((extractBeta θβ * (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹ *
        (extractBeta θβ)ᵀ).toEuclideanLin (P.d i) + (P.D i)⁻¹.toEuclideanLin (P.d i)) := by
    rw [← toEuclideanLin_add_vec, ← toEuclideanLin_mul_vec, hmul_id, Matrix.toLpLin_one,
      LinearMap.id_apply]
  have hres : generalResidual P (dMatrix P) θβ i =
      (P.R i - (extractTheta θβ)ᵀ *ᵥ P.M i) - (extractBeta θβ)ᵀ *ᵥ (P.d i).ofLp := by
    rw [generalResidual_row]
    rfl
  rw [step3Mean_def]
  conv_lhs => rw [hd_eq, ← map_sub]
  change Dni.toEuclideanLin ((P.D i)⁻¹.toEuclideanLin (P.d i) +
      (extractBeta θβ * (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹).toEuclideanLin
        (WithLp.toLp 2 (P.R i - (extractTheta θβ)ᵀ *ᵥ P.M i)) -
      ((extractBeta θβ * (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹ *
        (extractBeta θβ)ᵀ).toEuclideanLin (P.d i) + (P.D i)⁻¹.toEuclideanLin (P.d i))) =
    (Dni * extractBeta θβ * (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹).toEuclideanLin
      (WithLp.toLp 2 (generalResidual P (dMatrix P) θβ i))
  have hsub : (P.D i)⁻¹.toEuclideanLin (P.d i) +
      (extractBeta θβ * (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹).toEuclideanLin
        (WithLp.toLp 2 (P.R i - (extractTheta θβ)ᵀ *ᵥ P.M i)) -
      ((extractBeta θβ * (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹ *
        (extractBeta θβ)ᵀ).toEuclideanLin (P.d i) + (P.D i)⁻¹.toEuclideanLin (P.d i)) =
      (extractBeta θβ * (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹).toEuclideanLin
        (WithLp.toLp 2 (generalResidual P (dMatrix P) θβ i)) := by
    rw [hres]
    ext l
    simp only [PiLp.sub_apply, PiLp.add_apply, Matrix.toLpLin_apply, Matrix.mulVec_sub,
      Matrix.mul_assoc, Matrix.mulVec_mulVec, Pi.sub_apply]
    ring
  rw [hsub, ← toEuclideanLin_mul_vec, Matrix.mul_assoc]

/-- Row-wise Step 3 product kernel generating `(A_1, …, A_n) | θ, β, Σ`. -/
def step3PiKernel (P : GeneralEIVRegression m n p q) :
    Kernel (EuclideanSpace ℝ (ThetaBetaIndex m q p) × SymMat m)
      (Fin n → EuclideanSpace ℝ (Fin p)) where
  toFun y := Measure.pi fun i : Fin n ↦
    multivariateGaussian (step3Mean P y.1 y.2 i) (step3Cov P y.1 y.2 i)
  measurable' := by
    let ν : Fin n → (EuclideanSpace ℝ (ThetaBetaIndex m q p) × SymMat m) →
        ProbabilityMeasure (EuclideanSpace ℝ (Fin p)) := fun i y ↦
      ⟨multivariateGaussian (step3Mean P y.1 y.2 i) (step3Cov P y.1 y.2 i), inferInstance⟩
    have hν : ∀ i, Measurable (ν i) := fun i ↦
      (measurable_multivariateGaussian.comp
        ((measurable_step3Mean P i).prodMk (measurable_step3Cov P i))).subtype_mk
    exact TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_toMeasure ν hν

/-- Step 3 Markov kernel generating independent rows `A_i | θ, β, Σ` assembled into `Matrix n p`.
-/
def step3Kernel (P : GeneralEIVRegression m n p q) :
    Kernel (EuclideanSpace ℝ (ThetaBetaIndex m q p) × SymMat m) (Matrix (Fin n) (Fin p) ℝ) :=
  (step3PiKernel P).map (rowsEquiv n p)

@[simp]
theorem step3Kernel_apply (P : GeneralEIVRegression m n p q)
    (θβ : EuclideanSpace ℝ (ThetaBetaIndex m q p)) (cov : SymMat m) :
    step3Kernel P (θβ, cov) =
      (Measure.pi fun i : Fin n ↦
        multivariateGaussian (step3Mean P θβ cov i) (step3Cov P θβ cov i)).map
        (rowsEquiv n p) := by
  rw [step3Kernel, Kernel.map_apply _ (rowsEquiv n p).measurable, step3PiKernel]
  rfl

instance isMarkovKernel_step3PiKernel (P : GeneralEIVRegression m n p q) :
    IsMarkovKernel (step3PiKernel P) :=
  ⟨fun y ↦ by dsimp [step3PiKernel]; infer_instance⟩

instance isMarkovKernel_step3Kernel (P : GeneralEIVRegression m n p q) :
    IsMarkovKernel (step3Kernel P) :=
  Kernel.IsMarkovKernel.map (step3PiKernel P) (rowsEquiv n p).measurable

theorem step3Kernel_eq_withDensity (P : GeneralEIVRegression m n p q) (hD : ∀ i, (P.D i).PosDef)
    (θβ : EuclideanSpace ℝ (ThetaBetaIndex m q p)) {cov : SymMat m}
    (hcov : (cov : Matrix (Fin m) (Fin m) ℝ).PosDef) :
    step3Kernel P (θβ, cov) =
      volume.withDensity fun A : Matrix (Fin n) (Fin p) ℝ ↦
        ∏ i : Fin n, multivariateGaussianPDF (step3Mean P θβ cov i)
          (step3Cov P θβ cov i) (extractRow A i) := by
  rw [step3Kernel_apply]
  have hcomp : ∀ i : Fin n, multivariateGaussian (step3Mean P θβ cov i) (step3Cov P θβ cov i) =
      volume.withDensity (multivariateGaussianPDF (step3Mean P θβ cov i)
        (step3Cov P θβ cov i)) := fun i ↦
    multivariateGaussian_eq_withDensity (posDef_step3Cov P hD θβ hcov i) _
  have hsf : ∀ i : Fin n, SigmaFinite (volume.withDensity
      (multivariateGaussianPDF (step3Mean P θβ cov i) (step3Cov P θβ cov i))) := fun i ↦ by
    rw [← hcomp i]
    infer_instance
  simp_rw [hcomp]
  rw [TauCeti.pi_withDensity (fun _ : Fin n ↦ (volume : Measure (EuclideanSpace ℝ (Fin p))))
    (fun i ↦ measurable_multivariateGaussianPDF _ _), ← volume_pi,
    (rowsEquiv n p).map_withDensity, (volume_preserving_rowsEquiv n p).map_eq]
  rfl

end ConditionalKernels

/-! ### 2. Single-Block Gibbs Kernels and the 3-Variable Deterministic Scan Kernel -/

section SingleBlockAndGibbs

/-- Swap equivalence isolating `(A, Σ)` as first block and `(θ, β)` as second block. -/
def swapThetaBetaEquiv (n p m q : ℕ) :
    EIVSpace n p m q ≃ᵐ (Matrix (Fin n) (Fin p) ℝ × SymMat m) ×
      EuclideanSpace ℝ (ThetaBetaIndex m q p) :=
  MeasurableEquiv.prodAssoc.trans
    (((MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodComm).trans
      MeasurableEquiv.prodAssoc.symm)

@[simp]
theorem swapThetaBetaEquiv_apply (z : EIVSpace n p m q) :
    swapThetaBetaEquiv n p m q z = ((z.1.1, z.2), z.1.2) := rfl

@[simp]
theorem swapThetaBetaEquiv_symm_apply
    (w : (Matrix (Fin n) (Fin p) ℝ × SymMat m) × EuclideanSpace ℝ (ThetaBetaIndex m q p)) :
    (swapThetaBetaEquiv n p m q).symm w = ((w.1.1, w.2), w.1.2) := rfl

theorem measurePreserving_swapThetaBetaEquiv (n p m q : ℕ) :
    MeasurePreserving (swapThetaBetaEquiv n p m q) (generalRefMeasure m n p q)
      (((volume : Measure (Matrix (Fin n) (Fin p) ℝ)).prod (symmetricLebesgue m)).prod
        (volume : Measure (EuclideanSpace ℝ (ThetaBetaIndex m q p)))) := by
  let μA : Measure (Matrix (Fin n) (Fin p) ℝ) := volume
  let μθβ : Measure (EuclideanSpace ℝ (ThetaBetaIndex m q p)) := volume
  let μcov : Measure (SymMat m) := symmetricLebesgue m
  have h1 : MeasurePreserving MeasurableEquiv.prodAssoc
      ((μA.prod μθβ).prod μcov) (μA.prod (μθβ.prod μcov)) :=
    measurePreserving_prodAssoc μA μθβ μcov
  have h2 : MeasurePreserving ((MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodComm)
      (μA.prod (μθβ.prod μcov)) (μA.prod (μcov.prod μθβ)) :=
    (MeasurePreserving.id μA).prod Measure.measurePreserving_swap
  have h3 : MeasurePreserving MeasurableEquiv.prodAssoc.symm
      (μA.prod (μcov.prod μθβ)) ((μA.prod μcov).prod μθβ) :=
    (measurePreserving_prodAssoc μA μcov μθβ).symm _
  exact (h3.comp h2).comp h1

/-- Swap equivalence isolating `(θβ, Σ)` as first block and `A` as second block. -/
def swapAEquiv (n p m q : ℕ) :
    EIVSpace n p m q ≃ᵐ (EuclideanSpace ℝ (ThetaBetaIndex m q p) × SymMat m) ×
      Matrix (Fin n) (Fin p) ℝ :=
  (MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl _)).trans
    (MeasurableEquiv.prodAssoc.trans
      (((MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodComm).trans
        MeasurableEquiv.prodAssoc.symm))

@[simp]
theorem swapAEquiv_apply (z : EIVSpace n p m q) :
    swapAEquiv n p m q z = ((z.1.2, z.2), z.1.1) := rfl

@[simp]
theorem swapAEquiv_symm_apply
    (w : (EuclideanSpace ℝ (ThetaBetaIndex m q p) × SymMat m) × Matrix (Fin n) (Fin p) ℝ) :
    (swapAEquiv n p m q).symm w = ((w.2, w.1.1), w.1.2) := rfl

theorem measurePreserving_swapAEquiv (n p m q : ℕ) :
    MeasurePreserving (swapAEquiv n p m q) (generalRefMeasure m n p q)
      (((volume : Measure (EuclideanSpace ℝ (ThetaBetaIndex m q p))).prod
          (symmetricLebesgue m)).prod
        (volume : Measure (Matrix (Fin n) (Fin p) ℝ))) := by
  let μA : Measure (Matrix (Fin n) (Fin p) ℝ) := volume
  let μθβ : Measure (EuclideanSpace ℝ (ThetaBetaIndex m q p)) := volume
  let μcov : Measure (SymMat m) := symmetricLebesgue m
  have h0 : MeasurePreserving
      (MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl (SymMat m)))
      ((μA.prod μθβ).prod μcov) ((μθβ.prod μA).prod μcov) :=
    Measure.measurePreserving_swap.prod (MeasurePreserving.id μcov)
  have h1 : MeasurePreserving MeasurableEquiv.prodAssoc
      ((μθβ.prod μA).prod μcov) (μθβ.prod (μA.prod μcov)) :=
    measurePreserving_prodAssoc μθβ μA μcov
  have h2 : MeasurePreserving ((MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodComm)
      (μθβ.prod (μA.prod μcov)) (μθβ.prod (μcov.prod μA)) :=
    (MeasurePreserving.id μθβ).prod Measure.measurePreserving_swap
  have h3 : MeasurePreserving MeasurableEquiv.prodAssoc.symm
      (μθβ.prod (μcov.prod μA)) ((μθβ.prod μcov).prod μA) :=
    (measurePreserving_prodAssoc μθβ μcov μA).symm _
  rw [generalRefMeasure_def]
  exact ((h3.comp h2).comp h1).comp h0

/-- Step 1 update kernel from the first coordinate `(A, (θ, β))` to the full state `((A, θβ), Σ)`.
-/
def updateCovKernel0 (P : GeneralEIVRegression m n p q) :
    Kernel (EIVFirstCoord n p m q) (EIVSpace n p m q) :=
  Kernel.id ×ₖ step1Kernel P

theorem updateCovKernel0_def (P : GeneralEIVRegression m n p q) :
    updateCovKernel0 P = Kernel.id ×ₖ step1Kernel P := rfl

/-- Full-state Step 1 Gibbs update kernel `Σ | A, θ, β`. -/
def updateCovKernel (P : GeneralEIVRegression m n p q) :
    Kernel (EIVSpace n p m q) (EIVSpace n p m q) :=
  (updateCovKernel0 P).comap Prod.fst measurable_fst

/-- Full-state Step 2 Gibbs update kernel `(θ, β) | A, Σ`. -/
def updateThetaBetaKernel (P : GeneralEIVRegression m n p q) :
    Kernel (EIVSpace n p m q) (EIVSpace n p m q) :=
  ((Kernel.id ×ₖ step2Kernel P).comap (fun z : EIVSpace n p m q ↦ (z.1.1, z.2))
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).map
    (swapThetaBetaEquiv n p m q).symm

/-- Full-state Step 3 Gibbs update kernel `A | θ, β, Σ`. -/
def updateAKernel (P : GeneralEIVRegression m n p q) :
    Kernel (EIVSpace n p m q) (EIVSpace n p m q) :=
  ((Kernel.id ×ₖ step3Kernel P).comap (fun z : EIVSpace n p m q ↦ (z.1.2, z.2))
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).map
    (swapAEquiv n p m q).symm

/-- De-initialized 3-variable Gibbs transition kernel from `(A, θ, β)` to `(A', θ', β', Σ')`. -/
def gibbsKernel0 (P : GeneralEIVRegression m n p q) :
    Kernel (EIVFirstCoord n p m q) (EIVSpace n p m q) :=
  updateAKernel P ∘ₖ updateThetaBetaKernel P ∘ₖ updateCovKernel0 P

theorem gibbsKernel0_def (P : GeneralEIVRegression m n p q) :
    gibbsKernel0 P = updateAKernel P ∘ₖ updateThetaBetaKernel P ∘ₖ updateCovKernel0 P := rfl

/-- Full-state 3-variable deterministic scan Gibbs transition kernel `P`. -/
def gibbsKernel (P : GeneralEIVRegression m n p q) :
    Kernel (EIVSpace n p m q) (EIVSpace n p m q) :=
  (gibbsKernel0 P).comap Prod.fst measurable_fst

theorem gibbsKernel_def (P : GeneralEIVRegression m n p q) :
    gibbsKernel P = (gibbsKernel0 P).comap Prod.fst measurable_fst := rfl

theorem gibbsKernel_eq_comp (P : GeneralEIVRegression m n p q) :
    gibbsKernel P = updateAKernel P ∘ₖ updateThetaBetaKernel P ∘ₖ updateCovKernel P := by
  ext1 z
  simp only [gibbsKernel, gibbsKernel0, updateCovKernel, Kernel.comap_apply, Kernel.comp_apply,
    Kernel.comp_assoc]

theorem isMarkovKernel_updateCovKernel0 (P : GeneralEIVRegression m n p q) (hB₀ : P.B₀.PosDef)
    (ha₀ : (m : ℝ) - 1 < (n : ℝ) + P.a₀) :
    IsMarkovKernel (updateCovKernel0 P) := by
  have := isMarkovKernel_step1Kernel P hB₀ ha₀
  dsimp [updateCovKernel0]
  infer_instance

theorem isMarkovKernel_updateCovKernel (P : GeneralEIVRegression m n p q) (hB₀ : P.B₀.PosDef)
    (ha₀ : (m : ℝ) - 1 < (n : ℝ) + P.a₀) :
    IsMarkovKernel (updateCovKernel P) := by
  have := isMarkovKernel_updateCovKernel0 P hB₀ ha₀
  dsimp [updateCovKernel]
  infer_instance

instance isMarkovKernel_updateThetaBetaKernel (P : GeneralEIVRegression m n p q) :
    IsMarkovKernel (updateThetaBetaKernel P) :=
  Kernel.IsMarkovKernel.map _ (swapThetaBetaEquiv n p m q).symm.measurable

instance isMarkovKernel_updateAKernel (P : GeneralEIVRegression m n p q) :
    IsMarkovKernel (updateAKernel P) :=
  Kernel.IsMarkovKernel.map _ (swapAEquiv n p m q).symm.measurable

theorem isMarkovKernel_gibbsKernel0 (P : GeneralEIVRegression m n p q) (hB₀ : P.B₀.PosDef)
    (ha₀ : (m : ℝ) - 1 < (n : ℝ) + P.a₀) :
    IsMarkovKernel (gibbsKernel0 P) := by
  have := isMarkovKernel_updateCovKernel0 P hB₀ ha₀
  dsimp [gibbsKernel0]
  infer_instance

theorem isMarkovKernel_gibbsKernel (P : GeneralEIVRegression m n p q) (hB₀ : P.B₀.PosDef)
    (ha₀ : (m : ℝ) - 1 < (n : ℝ) + P.a₀) :
    IsMarkovKernel (gibbsKernel P) := by
  have := isMarkovKernel_gibbsKernel0 P hB₀ ha₀
  dsimp [gibbsKernel]
  infer_instance

/-- Gibbs transition density `p((A, θ, β, ·), (A', θ', β', Σ'))`:
`π_n(A' | θ', β', Σ') π_n(θ', β' | A, Σ') π_n(Σ' | A, θ, β)`. -/
def gibbsTransitionDensity (P : GeneralEIVRegression m n p q)
    (x : EIVFirstCoord n p m q) (z : EIVSpace n p m q) : ℝ≥0∞ :=
  (∏ i : Fin n, multivariateGaussianPDF (step3Mean P z.1.2 z.2 i)
      (step3Cov P z.1.2 z.2 i) (extractRow z.1.1 i)) *
    multivariateGaussianPDF (step2Mean P x.1 z.2) (step2Cov P x.1 z.2) z.1.2 *
    inverseWishartPDF ((n : ℝ) + P.a₀) (step1Scale P x) z.2

theorem gibbsTransitionDensity_def (P : GeneralEIVRegression m n p q)
    (x : EIVFirstCoord n p m q) (z : EIVSpace n p m q) :
    gibbsTransitionDensity P x z =
      (∏ i : Fin n, multivariateGaussianPDF (step3Mean P z.1.2 z.2 i)
          (step3Cov P z.1.2 z.2 i) (extractRow z.1.1 i)) *
        multivariateGaussianPDF (step2Mean P x.1 z.2) (step2Cov P x.1 z.2) z.1.2 *
        inverseWishartPDF ((n : ℝ) + P.a₀) (step1Scale P x) z.2 := rfl

private lemma measurable_uncurry_multivariateGaussianPDF {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Measurable fun y : (EuclideanSpace ℝ ι × Matrix ι ι ℝ) × EuclideanSpace ℝ ι ↦
      multivariateGaussianPDF y.1.1 y.1.2 y.2 := by
  have hrpow : Measurable fun a : ℝ × ℝ ↦ a.1 ^ a.2 := by fun_prop
  have hdet : Measurable fun y : (EuclideanSpace ℝ ι × Matrix ι ι ℝ) × EuclideanSpace ℝ ι ↦
      y.1.2.det :=
    (Continuous.matrix_det continuous_id).measurable.comp (measurable_snd.comp measurable_fst)
  have hinv : Measurable fun y : (EuclideanSpace ℝ ι × Matrix ι ι ℝ) × EuclideanSpace ℝ ι ↦
      y.1.2⁻¹ :=
    measurable_matrix_inv.comp (measurable_snd.comp measurable_fst)
  have hcoord : ∀ u : ι, Measurable fun y : (EuclideanSpace ℝ ι × Matrix ι ι ℝ) ×
      EuclideanSpace ℝ ι ↦ y.2 u - y.1.1 u := fun u ↦
    ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) u).measurable.comp measurable_snd).sub
      ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) u).measurable.comp
        (measurable_fst.comp measurable_fst))
  have hquad : Measurable fun y : (EuclideanSpace ℝ ι × Matrix ι ι ℝ) × EuclideanSpace ℝ ι ↦
      ⟪y.2 - y.1.1, y.1.2⁻¹.toEuclideanLin (y.2 - y.1.1)⟫_ℝ := by
    have hsum : (fun y : (EuclideanSpace ℝ ι × Matrix ι ι ℝ) × EuclideanSpace ℝ ι ↦
        ⟪y.2 - y.1.1, y.1.2⁻¹.toEuclideanLin (y.2 - y.1.1)⟫_ℝ) =
        fun y ↦ ∑ u : ι, ∑ v : ι,
          (y.2 u - y.1.1 u) * (y.1.2⁻¹ u v * (y.2 v - y.1.1 v)) := by
      ext y
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, PiLp.sub_apply]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      ring
    rw [hsum]
    refine Finset.measurable_sum _ fun u _ ↦ Finset.measurable_sum _ fun v _ ↦ ?_
    exact (hcoord u).mul ((hinv.eval_matrix (i := u) (j := v)).mul (hcoord v))
  have hreal : Measurable fun y : (EuclideanSpace ℝ ι × Matrix ι ι ℝ) × EuclideanSpace ℝ ι ↦
      multivariateGaussianPDFReal y.1.1 y.1.2 y.2 := by
    simp_rw [multivariateGaussianPDFReal_def]
    exact (measurable_const.mul (hrpow.comp (hdet.prodMk measurable_const))).mul
      (Real.measurable_exp.comp ((hquad.neg).div_const 2))
  simp_rw [multivariateGaussianPDF_def]
  exact hreal.ennreal_ofReal

@[fun_prop]
theorem measurable_gibbsTransitionDensity_right (P : GeneralEIVRegression m n p q)
    (x : EIVFirstCoord n p m q) :
    Measurable (gibbsTransitionDensity P x) := by
  have h1 : Measurable fun z : EIVSpace n p m q ↦
      inverseWishartPDF ((n : ℝ) + P.a₀) (step1Scale P x) z.2 :=
    (measurable_inverseWishartPDF _ _).comp measurable_snd
  have h2 : Measurable fun z : EIVSpace n p m q ↦
      multivariateGaussianPDF (step2Mean P x.1 z.2) (step2Cov P x.1 z.2) z.1.2 :=
    measurable_uncurry_multivariateGaussianPDF.comp
      ((((measurable_step2Mean P).comp (measurable_const.prodMk measurable_snd)).prodMk
        ((measurable_step2Cov P).comp (measurable_const.prodMk measurable_snd))).prodMk
        (measurable_snd.comp measurable_fst))
  have h3 : Measurable fun z : EIVSpace n p m q ↦
      ∏ i : Fin n, multivariateGaussianPDF (step3Mean P z.1.2 z.2 i)
        (step3Cov P z.1.2 z.2 i) (extractRow z.1.1 i) := by
    refine Finset.measurable_prod _ fun i _ ↦ ?_
    exact measurable_uncurry_multivariateGaussianPDF.comp
      ((((measurable_step3Mean P i).comp
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).prodMk
        ((measurable_step3Cov P i).comp
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).prodMk
        ((measurable_pi_apply i).comp
          ((rowsEquiv n p).symm.measurable.comp (measurable_fst.comp measurable_fst))))
  exact (h3.mul h2).mul h1

theorem lintegral_updateThetaBetaKernel (P : GeneralEIVRegression m n p q)
    (z : EIVSpace n p m q) {f : EIVSpace n p m q → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z', f z' ∂(updateThetaBetaKernel P z) =
      ∫⁻ θβ', f ((z.1.1, θβ'), z.2) ∂(step2Kernel P (z.1.1, z.2)) := by
  rw [updateThetaBetaKernel, Kernel.map_apply _ (swapThetaBetaEquiv n p m q).symm.measurable,
    lintegral_map hf (swapThetaBetaEquiv n p m q).symm.measurable, Kernel.comap_apply]
  change ∫⁻ a, (f ∘ (swapThetaBetaEquiv n p m q).symm) a
      ∂((Kernel.id ×ₖ step2Kernel P) (z.1.1, z.2)) = _
  rw [Kernel.lintegral_id_prod (hf.comp (swapThetaBetaEquiv n p m q).symm.measurable)]
  simp only [Function.comp_apply, swapThetaBetaEquiv_symm_apply]

theorem lintegral_updateAKernel (P : GeneralEIVRegression m n p q)
    (z : EIVSpace n p m q) {f : EIVSpace n p m q → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z', f z' ∂(updateAKernel P z) =
      ∫⁻ A', f ((A', z.1.2), z.2) ∂(step3Kernel P (z.1.2, z.2)) := by
  rw [updateAKernel, Kernel.map_apply _ (swapAEquiv n p m q).symm.measurable,
    lintegral_map hf (swapAEquiv n p m q).symm.measurable, Kernel.comap_apply]
  change ∫⁻ a, (f ∘ (swapAEquiv n p m q).symm) a
      ∂((Kernel.id ×ₖ step3Kernel P) (z.1.2, z.2)) = _
  rw [Kernel.lintegral_id_prod (hf.comp (swapAEquiv n p m q).symm.measurable)]
  simp only [Function.comp_apply, swapAEquiv_symm_apply]

/-- `gibbsKernel0 P x` has exact density `gibbsTransitionDensity P x` against
`generalRefMeasure m n p q`. -/
theorem gibbsKernel0_eq_withDensity (P : GeneralEIVRegression m n p q)
    (hB₀ : P.B₀.PosDef) (hC₀ : P.C₀.PosDef) (hD : ∀ i, (P.D i).PosDef)
    (ha₀ : (m : ℝ) - 1 < (n : ℝ) + P.a₀) (x : EIVFirstCoord n p m q) :
    gibbsKernel0 P x =
      (generalRefMeasure m n p q).withDensity (gibbsTransitionDensity P x) := by
  have := isMarkovKernel_step1Kernel P hB₀ ha₀
  have := isMarkovKernel_updateCovKernel0 P hB₀ ha₀
  ext s hs
  rw [withDensity_apply _ hs, ← lintegral_indicator hs, gibbsKernel0,
    Kernel.comp_apply' _ _ _ hs, updateCovKernel0]
  change ∫⁻ a, (fun b ↦ ((updateAKernel P ∘ₖ updateThetaBetaKernel P) b) s) a
      ∂((Kernel.id ×ₖ step1Kernel P) x) = _
  rw [Kernel.lintegral_id_prod (Kernel.measurable_coe _ hs)]
  let g : EIVSpace n p m q → ℝ≥0∞ := s.indicator 1
  have hg : Measurable g := measurable_const.indicator hs
  have h23 : ∀ (a : EIVFirstCoord n p m q) (cov' : SymMat m),
      ((updateAKernel P ∘ₖ updateThetaBetaKernel P) (a, cov')) s =
        ∫⁻ θβ', ∫⁻ A', g ((A', θβ'), cov') ∂(step3Kernel P (θβ', cov'))
          ∂(step2Kernel P (a.1, cov')) := fun a cov' ↦ by
    rw [Kernel.comp_apply' _ _ _ hs,
      lintegral_updateThetaBetaKernel P (a, cov') (Kernel.measurable_coe _ hs)]
    refine lintegral_congr fun θβ' ↦ ?_
    rw [← lintegral_indicator_one hs]
    exact lintegral_updateAKernel P ((a.1, θβ'), cov') hg
  have h23_meas : Measurable fun cov' : SymMat m ↦
      ∫⁻ θβ', ∫⁻ A', g ((A', θβ'), cov') ∂(step3Kernel P (θβ', cov'))
        ∂(step2Kernel P (x.1, cov')) := by
    have h := (Kernel.measurable_coe (updateAKernel P ∘ₖ updateThetaBetaKernel P) hs).comp
      ((measurable_const (a := x)).prodMk measurable_id)
    simpa only [Function.comp_def, id_eq, h23 x] using h
  have h3_meas : ∀ cov' : SymMat m, Measurable fun θβ' : EuclideanSpace ℝ (ThetaBetaIndex m q p) ↦
      ∫⁻ A', g ((A', θβ'), cov') ∂(step3Kernel P (θβ', cov')) := fun cov' ↦ by
    have h := (Kernel.measurable_coe (updateAKernel P) hs).comp
      (((measurable_const (a := x.1)).prodMk measurable_id).prodMk
        (measurable_const (a := cov')))
    have heq : (fun θβ' ↦ updateAKernel P ((x.1, id θβ'), cov') s) =
        fun θβ' ↦ ∫⁻ A', g ((A', θβ'), cov') ∂(step3Kernel P (θβ', cov')) := by
      ext θβ'
      simp only [id_eq, ← lintegral_indicator_one hs]
      exact lintegral_updateAKernel P ((x.1, θβ'), cov') hg
    exact heq ▸ h
  simp_rw [h23 x]
  rw [step1Kernel_eq_withDensity P hB₀ ha₀ x,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_inverseWishartPDF _ _) h23_meas]
  have hcov_in : ∀ cov' : SymMat m,
      inverseWishartPDF ((n : ℝ) + P.a₀) (step1Scale P x) cov' *
        (∫⁻ θβ', ∫⁻ A', g ((A', θβ'), cov') ∂(step3Kernel P (θβ', cov'))
          ∂(step2Kernel P (x.1, cov'))) =
      ∫⁻ θβ', ∫⁻ A', gibbsTransitionDensity P x ((A', θβ'), cov') * g ((A', θβ'), cov')
        ∂volume ∂volume := fun cov' ↦ by
    by_cases hcov : (cov' : Matrix (Fin m) (Fin m) ℝ).PosDef
    · rw [step2Kernel_apply, multivariateGaussian_eq_withDensity (posDef_step2Cov P hC₀ x.1 hcov) _,
        lintegral_withDensity_eq_lintegral_mul _ (measurable_multivariateGaussianPDF _ _)
          (h3_meas cov'),
        ← lintegral_const_mul _ ((measurable_multivariateGaussianPDF _ _).mul (h3_meas cov'))]
      refine lintegral_congr fun θβ' ↦ ?_
      dsimp only [Pi.mul_apply]
      have hA_meas : Measurable fun A' : Matrix (Fin n) (Fin p) ℝ ↦
          ∏ i : Fin n, multivariateGaussianPDF (step3Mean P θβ' cov' i)
            (step3Cov P θβ' cov' i) (extractRow A' i) :=
        Finset.measurable_prod _ fun i _ ↦ (measurable_multivariateGaussianPDF _ _).comp
          ((measurable_pi_apply i).comp (rowsEquiv n p).symm.measurable)
      have hgA_meas : Measurable fun A' : Matrix (Fin n) (Fin p) ℝ ↦ g ((A', θβ'), cov') :=
        hg.comp ((measurable_id.prodMk measurable_const).prodMk measurable_const)
      rw [step3Kernel_eq_withDensity P hD θβ' hcov,
        lintegral_withDensity_eq_lintegral_mul _ hA_meas hgA_meas,
        ← lintegral_const_mul _ (hA_meas.mul hgA_meas),
        ← lintegral_const_mul _ ((hA_meas.mul hgA_meas).const_mul _)]
      refine lintegral_congr fun A' ↦ ?_
      dsimp only [Pi.mul_apply]
      rw [gibbsTransitionDensity_def]
      ring
    · have hiw : inverseWishartPDF ((n : ℝ) + P.a₀) (step1Scale P x) cov' = 0 :=
        inverseWishartPDF_of_not_posDef _ _ hcov
      simp only [hiw, zero_mul, gibbsTransitionDensity_def, mul_zero, lintegral_zero]
  dsimp only [Pi.mul_apply]
  simp_rw [hcov_in]
  rw [generalRefMeasure_def, lintegral_prod_symm _
    (((measurable_gibbsTransitionDensity_right P x).indicator hs).aemeasurable)]
  refine lintegral_congr fun cov' ↦ ?_
  rw [lintegral_prod_symm
    (fun w : EIVFirstCoord n p m q ↦ s.indicator (gibbsTransitionDensity P x) (w, cov'))
    (((measurable_gibbsTransitionDensity_right P x).indicator hs).comp
      (measurable_id.prodMk (measurable_const (a := cov')))).aemeasurable]
  refine lintegral_congr fun θβ' ↦ ?_
  refine lintegral_congr fun A' ↦ ?_
  dsimp only [g]
  by_cases hmem : ((A', θβ'), cov') ∈ s <;> simp [hmem]

theorem lintegral_gibbsKernel0 (P : GeneralEIVRegression m n p q)
    (hB₀ : P.B₀.PosDef) (hC₀ : P.C₀.PosDef) (hD : ∀ i, (P.D i).PosDef)
    (ha₀ : (m : ℝ) - 1 < (n : ℝ) + P.a₀) (x : EIVFirstCoord n p m q)
    {f : EIVSpace n p m q → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂(gibbsKernel0 P x) =
      ∫⁻ z, gibbsTransitionDensity P x z * f z ∂generalRefMeasure m n p q := by
  rw [gibbsKernel0_eq_withDensity P hB₀ hC₀ hD ha₀ x,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gibbsTransitionDensity_right P x) hf]
  rfl

end SingleBlockAndGibbs

end Papers.arxiv_2209_08301
