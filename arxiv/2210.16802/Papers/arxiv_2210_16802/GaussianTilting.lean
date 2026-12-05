module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shenglun Yi, Mattia Zorzi, "Robust
   fixed-lag smoothing under model perturbations", arXiv:2210.16802v1,
   https://arxiv.org/abs/2210.16802. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Kernel.CondDistrib
public import Papers.arxiv_2210_16802.Model
public import Papers.arxiv_2210_16802.RiskSensitivity
public import Papers.arxiv_2210_16802.Variational
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import PaperLib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Gaussian Quadratic Tilting, Conditional Posterior, and MSE Optimality

This module formalizes the Gaussian algebraic and probabilistic engine underlying Theorem 2 of
Shenglun Yi and Mattia Zorzi, *Robust fixed-lag smoothing under model
perturbations* (`arXiv:2210.16802v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_16802.optimalEstimator`: optimal affine smoother
  `g_t^0(y_t) = Ã ξ̂_t + G̃_t (y_t - C̃ ξ̂_t)`.
* `Papers.arxiv_2210_16802.lossFactor`, `Papers.arxiv_2210_16802.lossQuadMatrix`,
  `Papers.arxiv_2210_16802.lagrangianWeight`,
  `Papers.arxiv_2210_16802.negDef_lagrangianWeight_iff`:
  quadratic loss matrix `[I; -G̃_tᵀ] H̃ᵀ H̃ [I, -G̃_t]` and strict concavity criterion
  `W(λ) < 0 ↔ λ > r(H̃ P̃_{t+1} H̃ᵀ)`.
* `Papers.arxiv_2210_16802.leastFavorableJointCov`,
  `Papers.arxiv_2210_16802.leastFavorableJointCov_blocks`,
  `Papers.arxiv_2210_16802.posDef_leastFavorableJointCov`,
  `Papers.arxiv_2210_16802.leastFavorableJointCov_inv_eq_sub`,
  `Papers.arxiv_2210_16802.jointCov_le_leastFavorableJointCov`: least-favorable joint
  covariance `K̃_{z_t | Y_{t-1}}^0`.
* `Papers.arxiv_2210_16802.marginalObjective_multivariateGaussian_optimalEstimator`: closed-form
  Gaussian risk formula.
* `Papers.arxiv_2210_16802.integrable_exp_smoothingLoss_optimalEstimator`,
  `Papers.arxiv_2210_16802.tilted_multivariateGaussian_eq_leastFavorable`,
  `Papers.arxiv_2210_16802.klDiv_leastFavorable_eq_gammaDiv`,
  `Papers.arxiv_2210_16802.optimalEstimator_mem_marginalAdmissibleEstimators`: exact quadratic
  exponential tilting of the nominal marginal Gaussian, closed-form KL identity `\gamma(\lambda)`,
  and admissibility of `g_t^0`.
* `Papers.arxiv_2210_16802.gaussianCondMean_leastFavorableJointCov`,
  `Papers.arxiv_2210_16802.gaussianCondCov_leastFavorableJointCov`,
  `Papers.arxiv_2210_16802.condDistrib_leastFavorableJoint`,
  `Papers.arxiv_2210_16802.marginalObjective_optimalEstimator_le`: Gaussian conditional
  posterior `N(g_t^0(y_t), Ṽ_{t+1})` and MSE optimality of `g_t^0` (`\label{tildef}`,
  second inequality in `\label{Jt}`).

## Source correspondence

* Optimal estimator `\label{g0t}` (`Final-FI-D-21-01970.tex:411-414`): `optimalEstimator`.
* Gaussian Lagrangian, `W(\lambda)`, and UDL covariances `\label{mK}`, `\label{tildeK2}`
  (`Final-FI-D-21-01970.tex:457-544`):
  `lossQuadMatrix`, `lagrangianWeight`, `negDef_lagrangianWeight_iff`,
  `leastFavorableJointCov`, `leastFavorableJointCov_blocks`,
  `leastFavorableJointCov_inv_eq_sub`, `marginalObjective_multivariateGaussian_optimalEstimator`.
* Gaussian tilting and KL divergence `\label{tildef0}`, `\label{gamma_t}`
  (`Final-FI-D-21-01970.tex:368-376`, `433-438`, `543-558`):
  `tilted_multivariateGaussian_eq_leastFavorable`, `klDiv_leastFavorable_eq_gammaDiv`.
* Conditional posterior and MSE optimality (`\label{tildef}`,
  `Final-FI-D-21-01970.tex:349-357`, `453-465`, `563-564`):
  `condDistrib_leastFavorableJoint`, `marginalObjective_optimalEstimator_le`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Matrix Real
open scoped ENNReal MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2210_16802

/-! ### Private Linear Algebra and Integrability Helpers -/

private lemma real_transpose_eq_of_isHermitian {ι : Type*} {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) : Aᵀ = A := by
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA

private lemma fromBlocks_sub_fromBlocks {ι κ : Type*}
    (A₁ C₁ : Matrix ι ι ℝ) (B₁ D₁ : Matrix ι κ ℝ)
    (A₂ C₂ : Matrix κ ι ℝ) (B₂ D₂ : Matrix κ κ ℝ) :
    Matrix.fromBlocks A₁ B₁ A₂ B₂ - Matrix.fromBlocks C₁ D₁ C₂ D₂ =
      Matrix.fromBlocks (A₁ - C₁) (B₁ - D₁) (A₂ - C₂) (B₂ - D₂) := by
  ext i j
  cases i <;> cases j <;> rfl

private lemma smul_fromBlocks {ι κ : Type*} (c : ℝ)
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (C : Matrix κ ι ℝ) (D : Matrix κ κ ℝ) :
    c • Matrix.fromBlocks A B C D = Matrix.fromBlocks (c • A) (c • B) (c • C) (c • D) := by
  ext i j
  cases i <;> cases j <;> rfl

private lemma inv_mul_maxEig_lt_one {L n : ℕ} [NeZero n]
    {P : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hP : P.PosDef)
    {lam : ℝ} (hlam : maxEigBlock P hP < lam) :
    lam⁻¹ * maxEigBlock P hP < 1 := by
  have hlam_pos : 0 < lam := (maxEigBlock_pos hP).trans hlam
  rw [inv_mul_lt_iff₀ hlam_pos, mul_one]
  exact hlam

private lemma jointCov_submatrix_inr_inr {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (V : Matrix (AugIdx L n) (AugIdx L n) ℝ) :
    (jointCov M L V).submatrix Sum.inr Sum.inr = innovCov M L V :=
  jointCov_toBlocks₂₂ M L V

private lemma posDef_fromBlocks_zero {ι κ : Type*} [Finite ι] [Finite κ]
    {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ}
    (hA : A.PosDef) (hB : B.PosDef) : (Matrix.fromBlocks A 0 0 B).PosDef := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  have hH : (Matrix.fromBlocks A 0 0 B).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.fromBlocks_transpose]
    simp [real_transpose_eq_of_isHermitian hA.isHermitian,
      real_transpose_eq_of_isHermitian hB.isHermitian]
  have hA' := (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2
  have hB' := (Matrix.posDef_iff_dotProduct_mulVec.mp hB).2
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hH, fun x hx ↦ ?_⟩
  let x₁ : ι → ℝ := fun i ↦ x (Sum.inl i)
  let x₂ : κ → ℝ := fun j ↦ x (Sum.inr j)
  have hsum : star x ⬝ᵥ (Matrix.fromBlocks A 0 0 B) *ᵥ x =
      star x₁ ⬝ᵥ A *ᵥ x₁ + star x₂ ⬝ᵥ B *ᵥ x₂ := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
      zero_add, x₁, x₂]
  rw [hsum]
  have hx12 : x₁ ≠ 0 ∨ x₂ ≠ 0 := by
    by_contra h
    push Not at h
    apply hx
    funext k
    cases k with
    | inl i => exact congrFun h.1 i
    | inr j => exact congrFun h.2 j
  have h1 : 0 ≤ star x₁ ⬝ᵥ A *ᵥ x₁ := by
    by_cases h0 : x₁ = 0
    · simp [h0]
    · exact (hA' h0).le
  have h2 : 0 ≤ star x₂ ⬝ᵥ B *ᵥ x₂ := by
    by_cases h0 : x₂ = 0
    · simp [h0]
    · exact (hB' h0).le
  rcases hx12 with h1ne | h2ne
  · linarith [hA' h1ne]
  · linarith [hB' h2ne]

private lemma posSemidef_fromBlocks_zero {ι κ : Type*} [Finite ι] [Finite κ]
    {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (Matrix.fromBlocks A 0 0 B).PosSemidef := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  have hH : (Matrix.fromBlocks A 0 0 B).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.fromBlocks_transpose]
    simp [real_transpose_eq_of_isHermitian hA.isHermitian,
      real_transpose_eq_of_isHermitian hB.isHermitian]
  have hA' := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2
  have hB' := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hB).2
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hH, fun x ↦ ?_⟩
  let x₁ : ι → ℝ := fun i ↦ x (Sum.inl i)
  let x₂ : κ → ℝ := fun j ↦ x (Sum.inr j)
  have hsum : star x ⬝ᵥ (Matrix.fromBlocks A 0 0 B) *ᵥ x =
      star x₁ ⬝ᵥ A *ᵥ x₁ + star x₂ ⬝ᵥ B *ᵥ x₂ := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
      zero_add, x₁, x₂]
  rw [hsum]
  exact add_nonneg (hA' x₁) (hB' x₂)

private lemma blockUpperShear_vecMul_injective {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (G : Matrix ι κ ℝ) :
    Function.Injective (Matrix.blockUpperShear G).vecMul := by
  intro x y hxy
  have hmul := congrArg (· ᵥ* Matrix.blockUpperShear (-G)) hxy
  simpa only [Matrix.vecMul_vecMul, ← Matrix.blockUpperShear_add, add_neg_cancel,
    Matrix.blockUpperShear_zero, Matrix.vecMul_one] using hmul

private lemma blockLowerShear_vecMul_injective {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (G : Matrix κ ι ℝ) :
    Function.Injective (Matrix.blockLowerShear G).vecMul := by
  intro x y hxy
  have hmul := congrArg (· ᵥ* Matrix.blockLowerShear (-G)) hxy
  simpa only [Matrix.vecMul_vecMul, ← Matrix.blockLowerShear_add, add_neg_cancel,
    Matrix.blockLowerShear_zero, Matrix.vecMul_one] using hmul

private lemma inner_toEuclideanLin_eq_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    ⟪x, A.toEuclideanLin y⟫ = x.ofLp ⬝ᵥ A *ᵥ y.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change (A *ᵥ y.ofLp) ⬝ᵥ star x.ofLp = x.ofLp ⬝ᵥ A *ᵥ y.ofLp
  rw [star_trivial, dotProduct_comm]

private lemma norm_sq_toEuclideanLin {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] (F : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) :
    ‖F.toEuclideanLin x‖ ^ 2 = ⟪x, (Fᵀ * F).toEuclideanLin x⟫ := by
  classical
  rw [EuclideanSpace.norm_sq_eq, inner_toEuclideanLin_eq_dotProduct]
  simp only [Real.norm_eq_abs, sq_abs]
  change ∑ i : κ, ((F *ᵥ x.ofLp) i) ^ 2 = x.ofLp ⬝ᵥ (Fᵀ * F) *ᵥ x.ofLp
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp only [dotProduct, sq]

private lemma young_mul_le_mul_log_add_exp {u v : ℝ} (hu : 0 ≤ u) :
    u * v ≤ u * Real.log u + Real.exp v := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · simp [le_of_lt (Real.exp_pos v)]
  · have h1 := Real.add_one_le_exp (v - Real.log u)
    rw [Real.exp_sub, Real.exp_log hpos] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hpos.le
    rw [mul_div_cancel₀ _ hpos.ne'] at h2
    linarith

/-! ### 1. Optimal Estimator, Quadratic Loss Matrix, and Lagrangian Weight `W(λ)` -/

/-- Optimal affine fixed-lag smoothing estimator `g_t^0(y_t) = Ã ξ̂_t + G̃_t (y_t - C̃ ξ̂_t)`
(Theorem 2, Eq. `\label{g0t}`, `Final-FI-D-21-01970.tex:411`). -/
noncomputable def optimalEstimator {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (ξHat : EuclideanSpace ℝ (AugIdx L n)) (V : Matrix (AugIdx L n) (AugIdx L n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (AugIdx L n) :=
  (augA L M.A).toEuclideanLin ξHat +
    (nominalGain M L V).toEuclideanLin (y - (augC L M.C).toEuclideanLin ξHat)

/-- Defining equation for `optimalEstimator`. -/
theorem optimalEstimator_def {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (ξHat : EuclideanSpace ℝ (AugIdx L n)) (V : Matrix (AugIdx L n) (AugIdx L n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) :
    optimalEstimator M L ξHat V y =
      (augA L M.A).toEuclideanLin ξHat +
        (nominalGain M L V).toEuclideanLin (y - (augC L M.C).toEuclideanLin ξHat) := by rfl

/-- Continuity of `optimalEstimator M L ξHat V`. -/
theorem continuous_optimalEstimator {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (ξHat : EuclideanSpace ℝ (AugIdx L n)) (V : Matrix (AugIdx L n) (AugIdx L n) ℝ) :
    Continuous (optimalEstimator M L ξHat V) := by
  have hG : Continuous (nominalGain M L V).toEuclideanLin :=
    (nominalGain M L V).toEuclideanLin.continuous_of_finiteDimensional
  exact continuous_const.add (hG.comp (continuous_id.sub continuous_const))

/-- Measurability of `optimalEstimator M L ξHat V`. -/
theorem measurable_optimalEstimator {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (ξHat : EuclideanSpace ℝ (AugIdx L n)) (V : Matrix (AugIdx L n) (AugIdx L n) ℝ) :
    Measurable (optimalEstimator M L ξHat V) :=
  (continuous_optimalEstimator M L ξHat V).measurable

/-- Linear residual factor `F_t = H̃ [I, -G̃_t] ∈ ℝ^{n × ((L+1)n + m)}`. -/
noncomputable def lossFactor {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (V : Matrix (AugIdx L n) (AugIdx L n) ℝ) : Matrix (Fin n) (JointIdx L n m) ℝ :=
  Matrix.fromCols (augH L n) (-(augH L n * nominalGain M L V))

/-- Defining equation for `lossFactor`. -/
theorem lossFactor_def {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (V : Matrix (AugIdx L n) (AugIdx L n) ℝ) :
    lossFactor M L V = Matrix.fromCols (augH L n) (-(augH L n * nominalGain M L V)) := by rfl

/-- Quadratic smoothing-loss weight matrix `Q_t = [I; -G̃_tᵀ] H̃ᵀ H̃ [I, -G̃_t]`
(`Final-FI-D-21-01970.tex:469`). -/
noncomputable def lossQuadMatrix {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (V : Matrix (AugIdx L n) (AugIdx L n) ℝ) : Matrix (JointIdx L n m) (JointIdx L n m) ℝ :=
  (lossFactor M L V)ᵀ * lossFactor M L V

/-- Defining equation for `lossQuadMatrix`. -/
theorem lossQuadMatrix_def {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (V : Matrix (AugIdx L n) (AugIdx L n) ℝ) :
    lossQuadMatrix M L V = (lossFactor M L V)ᵀ * lossFactor M L V := by rfl

/-- `lossQuadMatrix M L V` is Hermitian (symmetric). -/
theorem isHermitian_lossQuadMatrix {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (V : Matrix (AugIdx L n) (AugIdx L n) ℝ) :
    (lossQuadMatrix M L V).IsHermitian := by
  rw [lossQuadMatrix_def, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Block UDL congruence form of `lossQuadMatrix M L V`:
`Q_t = blockLowerShear (-G̃_tᵀ) * blockDiag (H̃ᵀ H̃, 0) * blockUpperShear (-G̃_t)`. -/
theorem lossQuadMatrix_eq_udl {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (V : Matrix (AugIdx L n) (AugIdx L n) ℝ) :
    lossQuadMatrix M L V =
      Matrix.blockLowerShear (-(nominalGain M L V)ᵀ) *
        Matrix.fromBlocks ((augH L n)ᵀ * augH L n) 0 0 0 *
        Matrix.blockUpperShear (-nominalGain M L V) := by
  have htr : (Matrix.fromCols (augH L n) (-(augH L n * nominalGain M L V)))ᵀ =
      Matrix.fromRows (augH L n)ᵀ (-(augH L n * nominalGain M L V))ᵀ := by
    ext i j; cases i <;> rfl
  rw [lossQuadMatrix_def, lossFactor_def, htr, Matrix.fromRows_mul_fromCols,
    Matrix.blockLowerShear_def, Matrix.blockUpperShear_def,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, add_zero, Matrix.neg_mul,
    Matrix.mul_neg, neg_neg, Matrix.transpose_neg, Matrix.transpose_mul, Matrix.mul_assoc]

/-- Action of `lossFactor M L V` on the centered joint vector `z - m_{z_t | Y_{t-1}}`:
it equals `H̃ (ξ_{t+1} - g_t^0(y_t))`. -/
theorem lossFactor_apply_sub_jointMean {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (ξHat : EuclideanSpace ℝ (AugIdx L n)) (V : Matrix (AugIdx L n) (AugIdx L n) ℝ)
    (z : EuclideanSpace ℝ (JointIdx L n m)) :
    (lossFactor M L V).toEuclideanLin (z - jointMean M L ξHat) =
      (augH L n).toEuclideanLin
        ((EuclideanSpace.sumEquivProd z).1 -
          optimalEstimator M L ξHat V (EuclideanSpace.sumEquivProd z).2) := by
  ext a
  change (lossFactor M L V *ᵥ (z - jointMean M L ξHat).ofLp) a =
    (augH L n *ᵥ ((EuclideanSpace.sumEquivProd z).1 -
      optimalEstimator M L ξHat V (EuclideanSpace.sumEquivProd z).2).ofLp) a
  set dx := (EuclideanSpace.sumEquivProd z).1.ofLp - augA L M.A *ᵥ ξHat.ofLp
  set dy := (EuclideanSpace.sumEquivProd z).2.ofLp - augC L M.C *ᵥ ξHat.ofLp
  have hsub_inl : (z - jointMean M L ξHat).ofLp ∘ Sum.inl = dx := by
    funext p
    simp [dx, jointMean_inl]
  have hsub_inr : (z - jointMean M L ξHat).ofLp ∘ Sum.inr = dy := by
    funext i
    simp [dy, jointMean_inr]
  have hopt_ofLp : ((EuclideanSpace.sumEquivProd z).1 -
      optimalEstimator M L ξHat V (EuclideanSpace.sumEquivProd z).2).ofLp =
      dx - nominalGain M L V *ᵥ dy := by
    funext p
    simp only [dx, dy, Pi.sub_apply]
    change (EuclideanSpace.sumEquivProd z).1.ofLp p -
      ((augA L M.A *ᵥ ξHat.ofLp) p +
        (nominalGain M L V *ᵥ
          ((EuclideanSpace.sumEquivProd z).2.ofLp - augC L M.C *ᵥ ξHat.ofLp)) p) = _
    ring
  rw [lossFactor_def, Matrix.fromCols_mulVec, hsub_inl, hsub_inr, hopt_ofLp,
    Matrix.mulVec_sub, Matrix.neg_mulVec, Matrix.mulVec_mulVec]
  simp only [dx, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
  ring

/-- Exact quadratic-form representation of `smoothingLoss (optimalEstimator M L ξHat V)`:
`(1/2) ‖H̃ (ξ_{t+1} - g_t^0(y_t))‖^2 = (1/2) ⟪z - m, Q_t (z - m)⟫`. -/
theorem smoothingLoss_optimalEstimator_eq_quadratic {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (ξHat : EuclideanSpace ℝ (AugIdx L n)) (V : Matrix (AugIdx L n) (AugIdx L n) ℝ)
    (z : EuclideanSpace ℝ (JointIdx L n m)) :
    smoothingLoss (optimalEstimator M L ξHat V) z =
      2⁻¹ * ⟪z - jointMean M L ξHat, (lossQuadMatrix M L V).toEuclideanLin
        (z - jointMean M L ξHat)⟫ := by
  rw [smoothingLoss_def, ← lossFactor_apply_sub_jointMean M L ξHat V z,
    norm_sq_toEuclideanLin, lossQuadMatrix_def]

/-- Gaussian Lagrangian weight matrix `W(λ) = Q_t - λ K_{z_t | Y_{t-1}}⁻¹`
(`Final-FI-D-21-01970.tex:484`). -/
noncomputable def lagrangianWeight {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (V : Matrix (AugIdx L n) (AugIdx L n) ℝ) (lam : ℝ) :
    Matrix (JointIdx L n m) (JointIdx L n m) ℝ :=
  lossQuadMatrix M L V - lam • (jointCov M L V)⁻¹

/-- Defining equation for `lagrangianWeight`. -/
theorem lagrangianWeight_def {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (V : Matrix (AugIdx L n) (AugIdx L n) ℝ) (lam : ℝ) :
    lagrangianWeight M L V lam = lossQuadMatrix M L V - lam • (jointCov M L V)⁻¹ := by rfl

/-- Spectral threshold for strict concavity of the Gaussian Lagrangian
(`Final-FI-D-21-01970.tex:498-508`): `-W(λ)` is positive definite (i.e., `W(λ) < 0`) if and only
if `λ > r(H̃ P̃_{t+1} H̃ᵀ)`. -/
theorem negDef_lagrangianWeight_iff {n m : ℕ} [NeZero n] (M : StateSpaceModel n m) (L : ℕ)
    {V : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV : V.PosDef) (lam : ℝ) :
    (-lagrangianWeight M L V lam).PosDef ↔
      maxEigBlock (nominalRiccatiCov M L V) (posDef_nominalRiccatiCov M L hV) < lam := by
  have hP := posDef_nominalRiccatiCov M L hV
  have hS := posDef_innovCov M L hV.posSemidef
  have hW_udl : -lagrangianWeight M L V lam =
      Matrix.blockLowerShear (-(nominalGain M L V)ᵀ) *
        Matrix.fromBlocks (lam • (nominalRiccatiCov M L V)⁻¹ - (augH L n)ᵀ * augH L n) 0 0
          (lam • (innovCov M L V)⁻¹) *
        (Matrix.blockLowerShear (-(nominalGain M L V)ᵀ))ᴴ := by
    rw [lagrangianWeight_def, neg_sub, lossQuadMatrix_eq_udl, jointCov_inv_eq_udl M L hV,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_blockLowerShear,
      Matrix.transpose_neg, Matrix.transpose_transpose]
    have hsmul : lam • (Matrix.blockLowerShear (-(nominalGain M L V)ᵀ) *
        Matrix.fromBlocks (nominalRiccatiCov M L V)⁻¹ 0 0 (innovCov M L V)⁻¹ *
        Matrix.blockUpperShear (-nominalGain M L V)) =
      Matrix.blockLowerShear (-(nominalGain M L V)ᵀ) *
        Matrix.fromBlocks (lam • (nominalRiccatiCov M L V)⁻¹) 0 0 (lam • (innovCov M L V)⁻¹) *
        Matrix.blockUpperShear (-nominalGain M L V) := by
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      simp only [smul_fromBlocks, smul_zero]
    rw [hsmul, ← Matrix.sub_mul, ← Matrix.mul_sub, fromBlocks_sub_fromBlocks, sub_zero, sub_zero,
      sub_zero]
  have hcong : (-lagrangianWeight M L V lam).PosDef ↔
      (Matrix.fromBlocks (lam • (nominalRiccatiCov M L V)⁻¹ - (augH L n)ᵀ * augH L n) 0 0
        (lam • (innovCov M L V)⁻¹)).PosDef := by
    rw [hW_udl]
    refine ⟨fun h ↦ ?_, fun h ↦ h.mul_mul_conjTranspose_same (blockLowerShear_vecMul_injective _)⟩
    have h' := h.mul_mul_conjTranspose_same (blockLowerShear_vecMul_injective (nominalGain M L V)ᵀ)
    have hL : Matrix.blockLowerShear (nominalGain M L V)ᵀ *
        Matrix.blockLowerShear (-(nominalGain M L V)ᵀ) = 1 := by
      rw [← Matrix.blockLowerShear_add, add_neg_cancel, Matrix.blockLowerShear_zero]
    have hU : (Matrix.blockLowerShear (-(nominalGain M L V)ᵀ))ᴴ *
        (Matrix.blockLowerShear (nominalGain M L V)ᵀ)ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, hL, Matrix.conjTranspose_one]
    have hrew : Matrix.blockLowerShear (nominalGain M L V)ᵀ *
        (Matrix.blockLowerShear (-(nominalGain M L V)ᵀ) *
          Matrix.fromBlocks (lam • (nominalRiccatiCov M L V)⁻¹ - (augH L n)ᵀ * augH L n) 0 0
            (lam • (innovCov M L V)⁻¹) *
          (Matrix.blockLowerShear (-(nominalGain M L V)ᵀ))ᴴ) *
        (Matrix.blockLowerShear (nominalGain M L V)ᵀ)ᴴ =
      Matrix.fromBlocks (lam • (nominalRiccatiCov M L V)⁻¹ - (augH L n)ᵀ * augH L n) 0 0
        (lam • (innovCov M L V)⁻¹) := by
      calc _ = (Matrix.blockLowerShear (nominalGain M L V)ᵀ *
              Matrix.blockLowerShear (-(nominalGain M L V)ᵀ)) *
            Matrix.fromBlocks (lam • (nominalRiccatiCov M L V)⁻¹ - (augH L n)ᵀ * augH L n) 0 0
              (lam • (innovCov M L V)⁻¹) *
            ((Matrix.blockLowerShear (-(nominalGain M L V)ᵀ))ᴴ *
              (Matrix.blockLowerShear (nominalGain M L V)ᵀ)ᴴ) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hL, hU, Matrix.one_mul, Matrix.mul_one]
    rwa [hrew] at h'
  rw [hcong]
  constructor
  · intro hblk
    have h11 : (lam • (nominalRiccatiCov M L V)⁻¹ - (augH L n)ᵀ * augH L n).PosDef :=
      hblk.submatrix (Sum.inl_injective : Function.Injective (Sum.inl :
        AugIdx L n → JointIdx L n m))
    have hlam_pos : 0 < lam := by
      by_contra hle
      push Not at hle
      let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
      let v : AugIdx L n → ℝ := Pi.single (Fin.last L, i₀) 1
      have hv_ne : v ≠ 0 := by
        intro hv0
        have := congrFun hv0 (Fin.last L, i₀)
        simp [v] at this
      have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp h11).2 hv_ne
      have hPinv_pos : 0 < star v ⬝ᵥ (nominalRiccatiCov M L V)⁻¹ *ᵥ v :=
        (Matrix.posDef_iff_dotProduct_mulVec.mp hP.inv).2 hv_ne
      have hHv : augH L n *ᵥ v = Pi.single i₀ 1 := by
        ext a
        rw [augH_mulVec, blockVec_apply]
        by_cases ha : a = i₀
        · subst ha; simp [v]
        · have hne : (Fin.last L, a) ≠ (Fin.last L, i₀) := fun h ↦ ha (Prod.mk.inj h).2
          simp [v, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne ha]
      have hH_val : star v ⬝ᵥ ((augH L n)ᵀ * augH L n) *ᵥ v = 1 := by
        rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
          hHv]
        simp [dotProduct, Pi.single_apply]
      have hquad : star v ⬝ᵥ (lam • (nominalRiccatiCov M L V)⁻¹ - (augH L n)ᵀ * augH L n) *ᵥ v =
          lam * (star v ⬝ᵥ (nominalRiccatiCov M L V)⁻¹ *ᵥ v) -
            star v ⬝ᵥ ((augH L n)ᵀ * augH L n) *ᵥ v := by
        simp [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      rw [hquad, hH_val] at hpos
      nlinarith
    have hscaled : ((nominalRiccatiCov M L V)⁻¹ - lam⁻¹ • ((augH L n)ᵀ * augH L n)).PosDef := by
      have heq : (nominalRiccatiCov M L V)⁻¹ - lam⁻¹ • ((augH L n)ᵀ * augH L n) =
          lam⁻¹ • (lam • (nominalRiccatiCov M L V)⁻¹ - (augH L n)ᵀ * augH L n) := by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hlam_pos.ne', one_smul]
      rw [heq]
      exact h11.smul (inv_pos.mpr hlam_pos)
    have hlt := (posDef_inv_sub_smul_augH_iff_lt_inv hP lam⁻¹).mp hscaled
    have hmax_pos := maxEigBlock_pos hP
    simpa only [inv_inv] using (inv_lt_inv₀ (inv_pos.mpr hmax_pos) (inv_pos.mpr hlam_pos)).mpr hlt
  · intro hlam
    have hmax_pos := maxEigBlock_pos hP
    have hlam_pos : 0 < lam := hmax_pos.trans hlam
    have hlt : lam⁻¹ < (maxEigBlock (nominalRiccatiCov M L V) hP)⁻¹ :=
      (inv_lt_inv₀ hlam_pos hmax_pos).mpr hlam
    have hinv_sub := (posDef_inv_sub_smul_augH_iff_lt_inv hP lam⁻¹).mpr hlt
    have h11 : (lam • (nominalRiccatiCov M L V)⁻¹ - (augH L n)ᵀ * augH L n).PosDef := by
      have heq : lam • (nominalRiccatiCov M L V)⁻¹ - (augH L n)ᵀ * augH L n =
          lam • ((nominalRiccatiCov M L V)⁻¹ - lam⁻¹ • ((augH L n)ᵀ * augH L n)) := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hlam_pos.ne', one_smul]
      rw [heq]
      exact hinv_sub.smul hlam_pos
    exact posDef_fromBlocks_zero h11 (hS.inv.smul hlam_pos)

/-! ### 2. Least-Favorable Joint Covariance `K̃^0_{z_t | Y_{t-1}}` -/

/-- Least-favorable joint covariance `K̃_{z_t | Y_{t-1}}^0` in block UDL form
(Eq. `\label{tildeK2}`, `Final-FI-D-21-01970.tex:539`). -/
noncomputable def leastFavorableJointCov {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (V : Matrix (AugIdx L n) (AugIdx L n) ℝ) (θ : ℝ) :
    Matrix (JointIdx L n m) (JointIdx L n m) ℝ :=
  Matrix.blockUpperShear (nominalGain M L V) *
    Matrix.fromBlocks (perturbedCov (nominalRiccatiCov M L V) θ) 0 0 (innovCov M L V) *
    Matrix.blockLowerShear (nominalGain M L V)ᵀ

/-- Defining equation for `leastFavorableJointCov`. -/
theorem leastFavorableJointCov_def {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (V : Matrix (AugIdx L n) (AugIdx L n) ℝ) (θ : ℝ) :
    leastFavorableJointCov M L V θ =
      Matrix.blockUpperShear (nominalGain M L V) *
        Matrix.fromBlocks (perturbedCov (nominalRiccatiCov M L V) θ) 0 0 (innovCov M L V) *
        Matrix.blockLowerShear (nominalGain M L V)ᵀ := by rfl

/-- At `θ = 0`, `leastFavorableJointCov` reduces to the nominal `jointCov`. -/
theorem leastFavorableJointCov_zero {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    {V : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV : V.PosDef) :
    leastFavorableJointCov M L V 0 = jointCov M L V := by
  rw [leastFavorableJointCov_def, perturbedCov_zero (posDef_nominalRiccatiCov M L hV),
    jointCov_eq_udl M L hV.posSemidef]

/-- Block structure of `K̃_{z_t | Y_{t-1}}^0` (Eq. `\label{mK}`, `Final-FI-D-21-01970.tex:461`):
its `(1, 2)`, `(2, 1)`, and `(2, 2)` blocks coincide with those of the nominal `K_{z_t | Y_{t-1}}`,
and its `(1, 1)` block is `Ṽ_{t+1} + G̃_t K_{y_t | Y_{t-1}} G̃_tᵀ`. -/
theorem leastFavorableJointCov_blocks {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    {V : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV : V.PosSemidef) (θ : ℝ) :
    (leastFavorableJointCov M L V θ).submatrix Sum.inl Sum.inl =
        perturbedCov (nominalRiccatiCov M L V) θ +
          nominalGain M L V * innovCov M L V * (nominalGain M L V)ᵀ ∧
      (leastFavorableJointCov M L V θ).submatrix Sum.inl Sum.inr =
        (jointCov M L V).submatrix Sum.inl Sum.inr ∧
      (leastFavorableJointCov M L V θ).submatrix Sum.inr Sum.inl =
        (jointCov M L V).submatrix Sum.inr Sum.inl ∧
      (leastFavorableJointCov M L V θ).submatrix Sum.inr Sum.inr =
        (jointCov M L V).submatrix Sum.inr Sum.inr := by
  have hK : ∀ P : Matrix (AugIdx L n) (AugIdx L n) ℝ,
      Matrix.blockUpperShear (nominalGain M L V) *
        Matrix.fromBlocks P 0 0 (innovCov M L V) *
        Matrix.blockLowerShear (nominalGain M L V)ᵀ =
      Matrix.fromBlocks
        (P + nominalGain M L V * innovCov M L V * (nominalGain M L V)ᵀ)
        (nominalGain M L V * innovCov M L V)
        (innovCov M L V * (nominalGain M L V)ᵀ)
        (innovCov M L V) := by
    intro P
    rw [Matrix.blockUpperShear_def, Matrix.blockLowerShear_def,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  have hLF := hK (perturbedCov (nominalRiccatiCov M L V) θ)
  have hNom : jointCov M L V =
      Matrix.fromBlocks
        (nominalRiccatiCov M L V + nominalGain M L V * innovCov M L V * (nominalGain M L V)ᵀ)
        (nominalGain M L V * innovCov M L V)
        (innovCov M L V * (nominalGain M L V)ᵀ)
        (innovCov M L V) := by
    rw [jointCov_eq_udl M L hV, hK]
  rw [leastFavorableJointCov_def, hLF, hNom]
  refine ⟨by ext i j; rfl, by ext i j; rfl, by ext i j; rfl, by ext i j; rfl⟩

/-- Positive definiteness of `K̃_{z_t | Y_{t-1}}^0` below the spectral threshold. -/
theorem posDef_leastFavorableJointCov {n m : ℕ} [NeZero n] (M : StateSpaceModel n m) (L : ℕ)
    {V : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV : V.PosDef)
    {θ : ℝ} (hθ : θ * maxEigBlock (nominalRiccatiCov M L V) (posDef_nominalRiccatiCov M L hV) < 1) :
    (leastFavorableJointCov M L V θ).PosDef := by
  rw [leastFavorableJointCov_def]
  have hdiag := posDef_fromBlocks_zero
    (posDef_perturbedCov (posDef_nominalRiccatiCov M L hV) hθ) (posDef_innovCov M L hV.posSemidef)
  have hconj : Matrix.blockLowerShear (nominalGain M L V)ᵀ =
      (Matrix.blockUpperShear (nominalGain M L V))ᴴ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_blockUpperShear]
  rw [hconj]
  exact hdiag.mul_mul_conjTranspose_same (blockUpperShear_vecMul_injective _)

/-- Loewner dominance `K_{z_t | Y_{t-1}} ≤ K̃_{z_t | Y_{t-1}}^0` (`Final-FI-D-21-01970.tex:557`). -/
theorem jointCov_le_leastFavorableJointCov {n m : ℕ} [NeZero n] (M : StateSpaceModel n m) (L : ℕ)
    {V : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV : V.PosDef)
    {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ : θ * maxEigBlock (nominalRiccatiCov M L V) (posDef_nominalRiccatiCov M L hV) < 1) :
    jointCov M L V ≤ leastFavorableJointCov M L V θ := by
  rw [Matrix.le_iff, leastFavorableJointCov_def, jointCov_eq_udl M L hV.posSemidef]
  have hsub :
      Matrix.blockUpperShear (nominalGain M L V) *
          Matrix.fromBlocks (perturbedCov (nominalRiccatiCov M L V) θ) 0 0 (innovCov M L V) *
          Matrix.blockLowerShear (nominalGain M L V)ᵀ -
        Matrix.blockUpperShear (nominalGain M L V) *
          Matrix.fromBlocks (nominalRiccatiCov M L V) 0 0 (innovCov M L V) *
          Matrix.blockLowerShear (nominalGain M L V)ᵀ =
      Matrix.blockUpperShear (nominalGain M L V) *
        Matrix.fromBlocks (perturbedCov (nominalRiccatiCov M L V) θ - nominalRiccatiCov M L V)
          0 0 0 *
        (Matrix.blockUpperShear (nominalGain M L V))ᴴ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_blockUpperShear,
      ← Matrix.sub_mul, ← Matrix.mul_sub, fromBlocks_sub_fromBlocks, sub_zero, sub_self, sub_self]
  rw [hsub]
  have hdiff := perturbedCov_sub_posSemidef (posDef_nominalRiccatiCov M L hV) hθ0 hθ
  exact (posSemidef_fromBlocks_zero hdiff Matrix.PosSemidef.zero).mul_mul_conjTranspose_same _

/-- Block UDL factorization of `(K̃_{z_t | Y_{t-1}}^0)⁻¹` (`Final-FI-D-21-01970.tex:533`). -/
theorem leastFavorableJointCov_inv_eq_udl {n m : ℕ} [NeZero n] (M : StateSpaceModel n m) (L : ℕ)
    {V : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV : V.PosDef)
    {θ : ℝ} (hθ : θ * maxEigBlock (nominalRiccatiCov M L V) (posDef_nominalRiccatiCov M L hV) < 1) :
    (leastFavorableJointCov M L V θ)⁻¹ =
      Matrix.blockLowerShear (-(nominalGain M L V)ᵀ) *
        Matrix.fromBlocks ((nominalRiccatiCov M L V)⁻¹ - θ • ((augH L n)ᵀ * augH L n)) 0 0
          (innovCov M L V)⁻¹ *
        Matrix.blockUpperShear (-nominalGain M L V) := by
  have hP := posDef_nominalRiccatiCov M L hV
  have hV1_inv := (posDef_inv_sub_smul_augH_iff hP θ).mpr hθ
  have hS := posDef_innovCov M L hV.posSemidef
  have hV1_det : IsUnit ((nominalRiccatiCov M L V)⁻¹ - θ • ((augH L n)ᵀ * augH L n)).det :=
    isUnit_iff_ne_zero.mpr hV1_inv.det_pos.ne'
  have hS_det : IsUnit (innovCov M L V).det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
  refine Matrix.inv_eq_right_inv ?_
  rw [leastFavorableJointCov_def, perturbedCov_def]
  have hL : Matrix.blockLowerShear (nominalGain M L V)ᵀ *
      Matrix.blockLowerShear (-(nominalGain M L V)ᵀ) = 1 := by
    rw [← Matrix.blockLowerShear_add, add_neg_cancel, Matrix.blockLowerShear_zero]
  have hU : Matrix.blockUpperShear (nominalGain M L V) *
      Matrix.blockUpperShear (-nominalGain M L V) = 1 := by
    rw [← Matrix.blockUpperShear_add, add_neg_cancel, Matrix.blockUpperShear_zero]
  have hD : Matrix.fromBlocks ((nominalRiccatiCov M L V)⁻¹ - θ • ((augH L n)ᵀ * augH L n))⁻¹
        0 0 (innovCov M L V) *
      Matrix.fromBlocks ((nominalRiccatiCov M L V)⁻¹ - θ • ((augH L n)ᵀ * augH L n))
        0 0 (innovCov M L V)⁻¹ = 1 := by
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      Matrix.nonsing_inv_mul _ hV1_det, Matrix.mul_nonsing_inv _ hS_det]
    exact Matrix.fromBlocks_one
  calc _ = Matrix.blockUpperShear (nominalGain M L V) *
        Matrix.fromBlocks ((nominalRiccatiCov M L V)⁻¹ - θ • ((augH L n)ᵀ * augH L n))⁻¹
          0 0 (innovCov M L V) *
        (Matrix.blockLowerShear (nominalGain M L V)ᵀ *
          Matrix.blockLowerShear (-(nominalGain M L V)ᵀ)) *
        Matrix.fromBlocks ((nominalRiccatiCov M L V)⁻¹ - θ • ((augH L n)ᵀ * augH L n))
          0 0 (innovCov M L V)⁻¹ *
        Matrix.blockUpperShear (-nominalGain M L V) := by simp only [Matrix.mul_assoc]
    _ = Matrix.blockUpperShear (nominalGain M L V) *
        (Matrix.fromBlocks ((nominalRiccatiCov M L V)⁻¹ - θ • ((augH L n)ᵀ * augH L n))⁻¹
          0 0 (innovCov M L V) *
          Matrix.fromBlocks ((nominalRiccatiCov M L V)⁻¹ - θ • ((augH L n)ᵀ * augH L n))
            0 0 (innovCov M L V)⁻¹) *
        Matrix.blockUpperShear (-nominalGain M L V) := by
          rw [hL, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hD, Matrix.mul_one, hU]

/-- Precision update identity (Eq. `\label{tildeK}`, `Final-FI-D-21-01970.tex:520`):
`(K̃_{z_t | Y_{t-1}}^0)⁻¹ = K_{z_t | Y_{t-1}}⁻¹ - θ Q_t`. -/
theorem leastFavorableJointCov_inv_eq_sub {n m : ℕ} [NeZero n] (M : StateSpaceModel n m) (L : ℕ)
    {V : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV : V.PosDef)
    {θ : ℝ} (hθ : θ * maxEigBlock (nominalRiccatiCov M L V) (posDef_nominalRiccatiCov M L hV) < 1) :
    (leastFavorableJointCov M L V θ)⁻¹ = (jointCov M L V)⁻¹ - θ • lossQuadMatrix M L V := by
  rw [leastFavorableJointCov_inv_eq_udl M L hV hθ, jointCov_inv_eq_udl M L hV,
    lossQuadMatrix_eq_udl]
  have hsmul : θ • (Matrix.blockLowerShear (-(nominalGain M L V)ᵀ) *
      Matrix.fromBlocks ((augH L n)ᵀ * augH L n) 0 0 0 *
      Matrix.blockUpperShear (-nominalGain M L V)) =
    Matrix.blockLowerShear (-(nominalGain M L V)ᵀ) *
      Matrix.fromBlocks (θ • ((augH L n)ᵀ * augH L n)) 0 0 0 *
      Matrix.blockUpperShear (-nominalGain M L V) := by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    simp only [smul_fromBlocks, smul_zero]
  rw [hsmul, ← Matrix.sub_mul, ← Matrix.mul_sub, fromBlocks_sub_fromBlocks, sub_zero, sub_zero,
    sub_zero]

/-- Determinant ratio `det(K) / det(K̃^0) = det(I - θ H̃ᵀ H̃ P̃)`. -/
theorem det_jointCov_div_leastFavorableJointCov {n m : ℕ} [NeZero n] (M : StateSpaceModel n m)
    (L : ℕ) {V : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV : V.PosDef)
    {θ : ℝ} (hθ : θ * maxEigBlock (nominalRiccatiCov M L V) (posDef_nominalRiccatiCov M L hV) < 1) :
    (jointCov M L V).det / (leastFavorableJointCov M L V θ).det =
      (1 - θ • ((augH L n)ᵀ * augH L n * nominalRiccatiCov M L V)).det := by
  have hP := posDef_nominalRiccatiCov M L hV
  have hS := posDef_innovCov M L hV.posSemidef
  have hdet_K : (jointCov M L V).det = (nominalRiccatiCov M L V).det * (innovCov M L V).det := by
    rw [jointCov_eq_udl M L hV.posSemidef, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_blockUpperShear, Matrix.det_blockLowerShear, Matrix.det_fromBlocks_zero₂₁,
      one_mul, mul_one]
  have hdet_K0 : (leastFavorableJointCov M L V θ).det =
      (perturbedCov (nominalRiccatiCov M L V) θ).det * (innovCov M L V).det := by
    rw [leastFavorableJointCov_def, Matrix.det_mul, Matrix.det_mul, Matrix.det_blockUpperShear,
      Matrix.det_blockLowerShear, Matrix.det_fromBlocks_zero₂₁, one_mul, mul_one]
  have hV1_inv : (perturbedCov (nominalRiccatiCov M L V) θ)⁻¹ =
      (nominalRiccatiCov M L V)⁻¹ - θ • ((augH L n)ᵀ * augH L n) := by
    rw [perturbedCov_def]
    exact Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr
      ((posDef_inv_sub_smul_augH_iff hP θ).mpr hθ).det_pos.ne')
  have hmul : ((nominalRiccatiCov M L V)⁻¹ - θ • ((augH L n)ᵀ * augH L n)) *
      nominalRiccatiCov M L V = 1 - θ • ((augH L n)ᵀ * augH L n * nominalRiccatiCov M L V) := by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.mpr hP.det_pos.ne')]
  rw [hdet_K, hdet_K0, mul_div_mul_right _ _ hS.det_pos.ne', div_eq_inv_mul,
    ← Ring.inverse_eq_inv', ← Matrix.det_nonsing_inv, ← Matrix.det_mul, hV1_inv, hmul]

/-! ### 3. Closed-Form Gaussian Risk, Quadratic Tilting, KL Divergence, and Admissibility -/

/-- Closed-form Gaussian risk for `g_t^0` (Eq. `\label{Jt2}`, `Final-FI-D-21-01970.tex:469`):
for any Gaussian `N(m̃, K̃)` with `K̃ ≥ 0`,
`J_t(N(m̃, K̃), g_t^0) = (1/2) tr(Q_t (K̃ + Δm Δmᵀ))` where `Δm = m̃ - m_{z_t | Y_{t-1}}`. -/
theorem marginalObjective_multivariateGaussian_optimalEstimator {n m : ℕ}
    (M : StateSpaceModel n m) (L : ℕ) (ξHat : EuclideanSpace ℝ (AugIdx L n))
    (V : Matrix (AugIdx L n) (AugIdx L n) ℝ)
    (mTilde : EuclideanSpace ℝ (JointIdx L n m))
    {KTilde : Matrix (JointIdx L n m) (JointIdx L n m) ℝ} (hKTilde : KTilde.PosSemidef) :
    marginalObjective (multivariateGaussian mTilde KTilde) (optimalEstimator M L ξHat V) =
      2⁻¹ * (lossQuadMatrix M L V *
        (KTilde + Matrix.vecMulVec (mTilde - jointMean M L ξHat).ofLp
          (mTilde - jointMean M L ξHat).ofLp)).trace := by
  rw [marginalObjective_def]
  simp_rw [smoothingLoss_optimalEstimator_eq_quadratic M L ξHat V]
  rw [integral_const_mul]
  congr 1
  have hint := InformationTheory.integral_inner_toEuclideanLin_sub_eq_trace_add
    (P := multivariateGaussian mTilde KTilde) IsGaussian.memLp_two_id
    (isHermitian_lossQuadMatrix M L V) (jointMean M L ξHat)
  have hmean : ∫ x, x ∂multivariateGaussian mTilde KTilde = mTilde :=
    TauCeti.Probability.integral_of_hasLaw_multivariateGaussian
      (X := id) ⟨aemeasurable_id, Measure.map_id⟩
  have hquad : ⟪mTilde - jointMean M L ξHat,
      (lossQuadMatrix M L V).toEuclideanLin (mTilde - jointMean M L ξHat)⟫ =
      (lossQuadMatrix M L V * Matrix.vecMulVec (mTilde - jointMean M L ξHat).ofLp
        (mTilde - jointMean M L ξHat).ofLp).trace := by
    rw [inner_toEuclideanLin_eq_dotProduct]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct,
      Matrix.mulVec]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hint, TauCeti.Probability.covMatrix_multivariateGaussian mTilde hKTilde, hmean, hquad,
    ← Matrix.trace_add, ← Matrix.mul_add]

private lemma exp_smoothingLoss_mul_pdf_eq {n m : ℕ} [NeZero n] (M : StateSpaceModel n m) (L : ℕ)
    (ξHat : EuclideanSpace ℝ (AugIdx L n)) {V : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV : V.PosDef)
    {lam : ℝ} (hlam : maxEigBlock (nominalRiccatiCov M L V) (posDef_nominalRiccatiCov M L hV) < lam)
    (z : EuclideanSpace ℝ (JointIdx L n m)) :
    Real.exp (smoothingLoss (optimalEstimator M L ξHat V) z / lam) *
        TauCeti.Probability.multivariateGaussianPDFReal (jointMean M L ξHat) (jointCov M L V) z =
      Real.sqrt ((leastFavorableJointCov M L V lam⁻¹).det / (jointCov M L V).det) *
        TauCeti.Probability.multivariateGaussianPDFReal (jointMean M L ξHat)
          (leastFavorableJointCov M L V lam⁻¹) z := by
  have hθ_lt := inv_mul_maxEig_lt_one (posDef_nominalRiccatiCov M L hV) hlam
  have hK_det : 0 < (jointCov M L V).det := (posDef_jointCov M L hV).det_pos
  have hK0_det : 0 < (leastFavorableJointCov M L V lam⁻¹).det :=
    (posDef_leastFavorableJointCov M L hV hθ_lt).det_pos
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def,
    smoothingLoss_optimalEstimator_eq_quadratic M L ξHat V z]
  dsimp only
  have hexp_eq :
      Real.exp (2⁻¹ * ⟪z - jointMean M L ξHat, (lossQuadMatrix M L V).toEuclideanLin
          (z - jointMean M L ξHat)⟫ / lam) *
        Real.exp (-⟪z - jointMean M L ξHat, (jointCov M L V)⁻¹.toEuclideanLin
          (z - jointMean M L ξHat)⟫ / 2) =
      Real.exp (-⟪z - jointMean M L ξHat, (leastFavorableJointCov M L V lam⁻¹)⁻¹.toEuclideanLin
          (z - jointMean M L ξHat)⟫ / 2) := by
    rw [← Real.exp_add]
    congr 1
    rw [leastFavorableJointCov_inv_eq_sub M L hV hθ_lt]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, inner_sub_right,
      inner_smul_right]
    ring
  have hrpow : (jointCov M L V).det ^ (-(1 : ℝ) / 2) =
      Real.sqrt ((leastFavorableJointCov M L V lam⁻¹).det / (jointCov M L V).det) *
        (leastFavorableJointCov M L V lam⁻¹).det ^ (-(1 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.div_rpow hK0_det.le hK_det.le]
    have hmul : (leastFavorableJointCov M L V lam⁻¹).det ^ ((1 : ℝ) / 2) *
        (leastFavorableJointCov M L V lam⁻¹).det ^ (-(1 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hK0_det]
      norm_num
    have hdiv : (jointCov M L V).det ^ (-(1 : ℝ) / 2) =
        ((jointCov M L V).det ^ ((1 : ℝ) / 2))⁻¹ := by
      rw [neg_div, Real.rpow_neg hK_det.le]
    calc (jointCov M L V).det ^ (-(1 : ℝ) / 2)
        = 1 * ((jointCov M L V).det ^ ((1 : ℝ) / 2))⁻¹ := by rw [one_mul, hdiv]
      _ = ((leastFavorableJointCov M L V lam⁻¹).det ^ ((1 : ℝ) / 2) *
            (leastFavorableJointCov M L V lam⁻¹).det ^ (-(1 : ℝ) / 2)) *
            ((jointCov M L V).det ^ ((1 : ℝ) / 2))⁻¹ := by rw [hmul]
      _ = (leastFavorableJointCov M L V lam⁻¹).det ^ ((1 : ℝ) / 2) /
            (jointCov M L V).det ^ ((1 : ℝ) / 2) *
            (leastFavorableJointCov M L V lam⁻¹).det ^ (-(1 : ℝ) / 2) := by ring
  calc Real.exp (2⁻¹ * ⟪z - jointMean M L ξHat, (lossQuadMatrix M L V).toEuclideanLin
          (z - jointMean M L ξHat)⟫ / lam) *
        ((2 * π) ^ (-(Fintype.card (JointIdx L n m) : ℝ) / 2) *
          (jointCov M L V).det ^ (-(1 : ℝ) / 2) *
          Real.exp (-⟪z - jointMean M L ξHat, (jointCov M L V)⁻¹.toEuclideanLin
            (z - jointMean M L ξHat)⟫ / 2))
      = (2 * π) ^ (-(Fintype.card (JointIdx L n m) : ℝ) / 2) *
          (jointCov M L V).det ^ (-(1 : ℝ) / 2) *
          (Real.exp (2⁻¹ * ⟪z - jointMean M L ξHat, (lossQuadMatrix M L V).toEuclideanLin
            (z - jointMean M L ξHat)⟫ / lam) *
          Real.exp (-⟪z - jointMean M L ξHat, (jointCov M L V)⁻¹.toEuclideanLin
            (z - jointMean M L ξHat)⟫ / 2)) := by ring
    _ = (2 * π) ^ (-(Fintype.card (JointIdx L n m) : ℝ) / 2) *
          (Real.sqrt ((leastFavorableJointCov M L V lam⁻¹).det / (jointCov M L V).det) *
            (leastFavorableJointCov M L V lam⁻¹).det ^ (-(1 : ℝ) / 2)) *
          Real.exp (-⟪z - jointMean M L ξHat, (leastFavorableJointCov M L V lam⁻¹)⁻¹.toEuclideanLin
            (z - jointMean M L ξHat)⟫ / 2) := by rw [hexp_eq, hrpow]
    _ = _ := by ring

/-- Exact exponential integrability of `smoothingLoss (optimalEstimator M L ξHat V) / lam` under
the nominal marginal Gaussian `N(m_{z_t | Y_{t-1}}, K_{z_t | Y_{t-1}})` for every
`λ > r(H̃ P̃_{t+1} H̃ᵀ)`. -/
theorem integrable_exp_smoothingLoss_optimalEstimator {n m : ℕ} [NeZero n]
    (M : StateSpaceModel n m) (L : ℕ) (ξHat : EuclideanSpace ℝ (AugIdx L n))
    {V : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV : V.PosDef) {lam : ℝ}
    (hlam : maxEigBlock (nominalRiccatiCov M L V) (posDef_nominalRiccatiCov M L hV) < lam) :
    Integrable (fun z ↦ Real.exp (smoothingLoss (optimalEstimator M L ξHat V) z / lam))
      (multivariateGaussian (jointMean M L ξHat) (jointCov M L V)) := by
  have hθ_lt := inv_mul_maxEig_lt_one (posDef_nominalRiccatiCov M L hV) hlam
  have hK := posDef_jointCov M L hV
  have hK0 := posDef_leastFavorableJointCov M L hV hθ_lt
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hK (jointMean M L ξHat)]
  rw [integrable_withDensity_iff_integrable_smul₀'
    (TauCeti.Probability.measurable_multivariateGaussianPDF _ _).aemeasurable
    (ae_of_all _ fun z ↦ TauCeti.Probability.multivariateGaussianPDF_lt_top _ _ z)]
  have hpdf0_int : Integrable
      (TauCeti.Probability.multivariateGaussianPDFReal (jointMean M L ξHat)
        (leastFavorableJointCov M L V lam⁻¹)) volume := by
    have hprob : (volume.withDensity (TauCeti.Probability.multivariateGaussianPDF
        (jointMean M L ξHat) (leastFavorableJointCov M L V lam⁻¹))) Set.univ = 1 := by
      rw [← TauCeti.Probability.multivariateGaussian_eq_withDensity hK0 (jointMean M L ξHat),
        measure_univ]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hprob
    refine ⟨(TauCeti.Probability.measurable_multivariateGaussianPDFReal _ _).aestronglyMeasurable,
      ?_⟩
    rw [HasFiniteIntegral]
    have heq : (∫⁻ z, ‖TauCeti.Probability.multivariateGaussianPDFReal (jointMean M L ξHat)
          (leastFavorableJointCov M L V lam⁻¹) z‖ₑ ∂volume) =
        ∫⁻ z, TauCeti.Probability.multivariateGaussianPDF (jointMean M L ξHat)
          (leastFavorableJointCov M L V lam⁻¹) z ∂volume := by
      refine lintegral_congr fun z ↦ ?_
      rw [TauCeti.Probability.multivariateGaussianPDF_def, Real.eNorm_eq_ofReal
        (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ z)]
    rw [heq, hprob]
    exact ENNReal.one_lt_top
  have hfun : (fun z ↦ (TauCeti.Probability.multivariateGaussianPDF (jointMean M L ξHat)
        (jointCov M L V) z).toReal •
        Real.exp (smoothingLoss (optimalEstimator M L ξHat V) z / lam)) =
      fun z ↦ Real.sqrt ((leastFavorableJointCov M L V lam⁻¹).det / (jointCov M L V).det) *
        TauCeti.Probability.multivariateGaussianPDFReal (jointMean M L ξHat)
          (leastFavorableJointCov M L V lam⁻¹) z := by
    funext z
    rw [smul_eq_mul, TauCeti.Probability.toReal_multivariateGaussianPDF, mul_comm,
      exp_smoothingLoss_mul_pdf_eq M L ξHat hV hlam z]
  rw [hfun]
  exact hpdf0_int.const_mul _

/-- Closed-form normalizing constant `M_t(λ) = √(det(K̃^0) / det(K))`. -/
theorem integral_exp_smoothingLoss_optimalEstimator {n m : ℕ} [NeZero n]
    (M : StateSpaceModel n m) (L : ℕ) (ξHat : EuclideanSpace ℝ (AugIdx L n))
    {V : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV : V.PosDef) {lam : ℝ}
    (hlam : maxEigBlock (nominalRiccatiCov M L V) (posDef_nominalRiccatiCov M L hV) < lam) :
    ∫ z, Real.exp (smoothingLoss (optimalEstimator M L ξHat V) z / lam)
        ∂(multivariateGaussian (jointMean M L ξHat) (jointCov M L V)) =
      Real.sqrt ((leastFavorableJointCov M L V lam⁻¹).det / (jointCov M L V).det) := by
  have hθ_lt := inv_mul_maxEig_lt_one (posDef_nominalRiccatiCov M L hV) hlam
  have hK := posDef_jointCov M L hV
  have hK0 := posDef_leastFavorableJointCov M L hV hθ_lt
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hK (jointMean M L ξHat),
    integral_withDensity_eq_integral_toReal_smul
      (TauCeti.Probability.measurable_multivariateGaussianPDF _ _)
      (ae_of_all _ fun z ↦ TauCeti.Probability.multivariateGaussianPDF_lt_top _ _ z)]
  have hfun : (fun z ↦ (TauCeti.Probability.multivariateGaussianPDF (jointMean M L ξHat)
        (jointCov M L V) z).toReal •
        Real.exp (smoothingLoss (optimalEstimator M L ξHat V) z / lam)) =
      fun z ↦ Real.sqrt ((leastFavorableJointCov M L V lam⁻¹).det / (jointCov M L V).det) *
        TauCeti.Probability.multivariateGaussianPDFReal (jointMean M L ξHat)
          (leastFavorableJointCov M L V lam⁻¹) z := by
    funext z
    rw [smul_eq_mul, TauCeti.Probability.toReal_multivariateGaussianPDF, mul_comm,
      exp_smoothingLoss_mul_pdf_eq M L ξHat hV hlam z]
  rw [hfun, integral_const_mul]
  have hone : ∫ z, TauCeti.Probability.multivariateGaussianPDFReal (jointMean M L ξHat)
      (leastFavorableJointCov M L V lam⁻¹) z ∂volume = 1 := by
    have h1 : ∫ z, (1 : ℝ) ∂(multivariateGaussian (jointMean M L ξHat)
        (leastFavorableJointCov M L V lam⁻¹)) = 1 := by simp
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hK0 (jointMean M L ξHat),
      integral_withDensity_eq_integral_toReal_smul
        (TauCeti.Probability.measurable_multivariateGaussianPDF _ _)
        (ae_of_all _ fun z ↦ TauCeti.Probability.multivariateGaussianPDF_lt_top _ _ z)] at h1
    simpa [smul_eq_mul, TauCeti.Probability.toReal_multivariateGaussianPDF] using h1
  rw [hone, mul_one]

/-- Exact Gaussian quadratic tilting identity (Eq. `\label{tildef0}`):
for every `λ > r(H̃ P̃_{t+1} H̃ᵀ)`, exponentially tilting the nominal marginal Gaussian
`N(m_{z_t | Y_{t-1}}, K_{z_t | Y_{t-1}})` by `smoothingLoss (optimalEstimator M L ξHat V) / λ`
yields the non-degenerate Gaussian `N(m_{z_t | Y_{t-1}}, K̃_{z_t | Y_{t-1}}^0)`. -/
theorem tilted_multivariateGaussian_eq_leastFavorable {n m : ℕ} [NeZero n]
    (M : StateSpaceModel n m) (L : ℕ) (ξHat : EuclideanSpace ℝ (AugIdx L n))
    {V : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV : V.PosDef) {lam : ℝ}
    (hlam : maxEigBlock (nominalRiccatiCov M L V) (posDef_nominalRiccatiCov M L hV) < lam) :
    (multivariateGaussian (jointMean M L ξHat) (jointCov M L V)).tilted
        (fun z ↦ smoothingLoss (optimalEstimator M L ξHat V) z / lam) =
      multivariateGaussian (jointMean M L ξHat) (leastFavorableJointCov M L V lam⁻¹) := by
  have hθ_lt := inv_mul_maxEig_lt_one (posDef_nominalRiccatiCov M L hV) hlam
  have hK := posDef_jointCov M L hV
  have hK0 := posDef_leastFavorableJointCov M L hV hθ_lt
  have hsqrt_pos :
      0 < Real.sqrt ((leastFavorableJointCov M L V lam⁻¹).det / (jointCov M L V).det) :=
    Real.sqrt_pos.mpr (div_pos hK0.det_pos hK.det_pos)
  have htilted_meas : Measurable (fun x : EuclideanSpace ℝ (JointIdx L n m) ↦
      ENNReal.ofReal (Real.exp (smoothingLoss (optimalEstimator M L ξHat V) x / lam) /
        Real.sqrt ((leastFavorableJointCov M L V lam⁻¹).det / (jointCov M L V).det))) :=
    ENNReal.measurable_ofReal.comp
      ((Real.measurable_exp.comp
        ((measurable_smoothingLoss
          (measurable_optimalEstimator M L ξHat V)).div_const lam)).div_const _)
  rw [Measure.tilted, integral_exp_smoothingLoss_optimalEstimator M L ξHat hV hlam,
    TauCeti.Probability.multivariateGaussian_eq_withDensity hK (jointMean M L ξHat),
    TauCeti.Probability.multivariateGaussian_eq_withDensity hK0 (jointMean M L ξHat),
    ← withDensity_mul volume (TauCeti.Probability.measurable_multivariateGaussianPDF _ _)
      htilted_meas]
  congr 1
  funext z
  rw [Pi.mul_apply, TauCeti.Probability.multivariateGaussianPDF_def,
    TauCeti.Probability.multivariateGaussianPDF_def,
    ← ENNReal.ofReal_mul (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ z)]
  congr 1
  rw [mul_div_assoc', mul_comm (TauCeti.Probability.multivariateGaussianPDFReal _ _ z),
    exp_smoothingLoss_mul_pdf_eq M L ξHat hV hlam z, mul_div_cancel_left₀ _ hsqrt_pos.ne']

/-- Exact KL divergence between the least-favorable and nominal marginal Gaussians
(Eq. `\label{tildeE2}`, `Final-FI-D-21-01970.tex:435, 543-544`):
`D(N(m, K̃^0) ‖ N(m, K)) = ENNReal.ofReal (γ(P̃_{t+1}, θ))`. -/
theorem klDiv_leastFavorable_eq_gammaDiv {n m : ℕ} [NeZero n] (M : StateSpaceModel n m) (L : ℕ)
    (ξHat : EuclideanSpace ℝ (AugIdx L n)) {V : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV : V.PosDef)
    {θ : ℝ} (hθ : θ * maxEigBlock (nominalRiccatiCov M L V) (posDef_nominalRiccatiCov M L hV) < 1) :
    klDiv (multivariateGaussian (jointMean M L ξHat) (leastFavorableJointCov M L V θ))
        (multivariateGaussian (jointMean M L ξHat) (jointCov M L V)) =
      ENNReal.ofReal (gammaDiv (nominalRiccatiCov M L V) θ) := by
  have hP := posDef_nominalRiccatiCov M L hV
  have hK := posDef_jointCov M L hV
  have hK0 := posDef_leastFavorableJointCov M L hV hθ
  have hS := posDef_innovCov M L hV.posSemidef
  have hS_det : IsUnit (innovCov M L V).det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
  rw [InformationTheory.klDiv_multivariateGaussian_same_mean (jointMean M L ξHat) hK0 hK,
    det_jointCov_div_leastFavorableJointCov M L hV hθ, gammaDiv_def]
  congr 2
  have hU : Matrix.blockUpperShear (-nominalGain M L V) *
      Matrix.blockUpperShear (nominalGain M L V) = 1 := by
    rw [← Matrix.blockUpperShear_add, neg_add_cancel, Matrix.blockUpperShear_zero]
  have hL : Matrix.blockLowerShear (nominalGain M L V)ᵀ *
      Matrix.blockLowerShear (-(nominalGain M L V)ᵀ) = 1 := by
    rw [← Matrix.blockLowerShear_add, add_neg_cancel, Matrix.blockLowerShear_zero]
  have hmul : (jointCov M L V)⁻¹ * leastFavorableJointCov M L V θ =
      Matrix.blockLowerShear (-(nominalGain M L V)ᵀ) *
        Matrix.fromBlocks ((nominalRiccatiCov M L V)⁻¹ * perturbedCov (nominalRiccatiCov M L V) θ)
          0 0 1 *
        Matrix.blockLowerShear (nominalGain M L V)ᵀ := by
    rw [jointCov_inv_eq_udl M L hV, leastFavorableJointCov_def]
    calc _ = Matrix.blockLowerShear (-(nominalGain M L V)ᵀ) *
          Matrix.fromBlocks (nominalRiccatiCov M L V)⁻¹ 0 0 (innovCov M L V)⁻¹ *
          (Matrix.blockUpperShear (-nominalGain M L V) *
            Matrix.blockUpperShear (nominalGain M L V)) *
          Matrix.fromBlocks (perturbedCov (nominalRiccatiCov M L V) θ) 0 0 (innovCov M L V) *
          Matrix.blockLowerShear (nominalGain M L V)ᵀ := by simp only [Matrix.mul_assoc]
      _ = Matrix.blockLowerShear (-(nominalGain M L V)ᵀ) *
          (Matrix.fromBlocks (nominalRiccatiCov M L V)⁻¹ 0 0 (innovCov M L V)⁻¹ *
            Matrix.fromBlocks (perturbedCov (nominalRiccatiCov M L V) θ) 0 0 (innovCov M L V)) *
          Matrix.blockLowerShear (nominalGain M L V)ᵀ := by
            rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [Matrix.fromBlocks_multiply]
          simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
            Matrix.nonsing_inv_mul _ hS_det]
  have htr_prod : ((jointCov M L V)⁻¹ * leastFavorableJointCov M L V θ).trace =
      ((nominalRiccatiCov M L V)⁻¹ * perturbedCov (nominalRiccatiCov M L V) θ).trace + (m : ℝ) := by
    rw [hmul, Matrix.trace_mul_cycle, hL, Matrix.one_mul]
    simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₂₂, Matrix.one_apply_eq, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hinv_eq : (nominalRiccatiCov M L V)⁻¹ * perturbedCov (nominalRiccatiCov M L V) θ =
      (1 - θ • ((augH L n)ᵀ * augH L n * nominalRiccatiCov M L V))⁻¹ := by
    rw [perturbedCov_def]
    refine (Matrix.inv_eq_left_inv ?_).symm
    have hP_det : IsUnit (nominalRiccatiCov M L V).det := isUnit_iff_ne_zero.mpr hP.det_pos.ne'
    have hV1_det : IsUnit ((nominalRiccatiCov M L V)⁻¹ - θ • ((augH L n)ᵀ * augH L n)).det :=
      isUnit_iff_ne_zero.mpr ((posDef_inv_sub_smul_augH_iff hP θ).mpr hθ).det_pos.ne'
    have hfac : 1 - θ • ((augH L n)ᵀ * augH L n * nominalRiccatiCov M L V) =
        ((nominalRiccatiCov M L V)⁻¹ - θ • ((augH L n)ᵀ * augH L n)) *
          nominalRiccatiCov M L V := by
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.nonsing_inv_mul _ hP_det]
    calc (nominalRiccatiCov M L V)⁻¹ *
            ((nominalRiccatiCov M L V)⁻¹ - θ • ((augH L n)ᵀ * augH L n))⁻¹ *
            (1 - θ • ((augH L n)ᵀ * augH L n * nominalRiccatiCov M L V))
        = (nominalRiccatiCov M L V)⁻¹ *
            (((nominalRiccatiCov M L V)⁻¹ - θ • ((augH L n)ᵀ * augH L n))⁻¹ *
              ((nominalRiccatiCov M L V)⁻¹ - θ • ((augH L n)ᵀ * augH L n))) *
            nominalRiccatiCov M L V := by rw [hfac]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.nonsing_inv_mul _ hV1_det, Matrix.mul_one,
          Matrix.nonsing_inv_mul _ hP_det]
  have htr_sub : ((1 - θ • ((augH L n)ᵀ * augH L n * nominalRiccatiCov M L V))⁻¹ - 1).trace =
      ((1 - θ • ((augH L n)ᵀ * augH L n * nominalRiccatiCov M L V))⁻¹).trace -
        (Fintype.card (AugIdx L n) : ℝ) := by
    rw [Matrix.trace_sub, Matrix.trace_one]
  have hcard : (Fintype.card (JointIdx L n m) : ℝ) = (Fintype.card (AugIdx L n) : ℝ) + (m : ℝ) := by
    simp [Fintype.card_sum, Fintype.card_fin]
  rw [htr_prod, hinv_eq, htr_sub, hcard]
  ring

/-- Real-valued form of `klDiv_leastFavorable_eq_gammaDiv`. -/
theorem toReal_klDiv_leastFavorable_eq_gammaDiv {n m : ℕ} [NeZero n] (M : StateSpaceModel n m)
    (L : ℕ) (ξHat : EuclideanSpace ℝ (AugIdx L n))
    {V : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV : V.PosDef)
    {θ : ℝ} (hθ : θ * maxEigBlock (nominalRiccatiCov M L V) (posDef_nominalRiccatiCov M L hV) < 1) :
    (klDiv (multivariateGaussian (jointMean M L ξHat) (leastFavorableJointCov M L V θ))
        (multivariateGaussian (jointMean M L ξHat) (jointCov M L V))).toReal =
      gammaDiv (nominalRiccatiCov M L V) θ := by
  rw [klDiv_leastFavorable_eq_gammaDiv M L ξHat hV hθ,
    ENNReal.toReal_ofReal (gammaDiv_nonneg (posDef_nominalRiccatiCov M L hV) hθ)]

/-- The optimal affine smoother `optimalEstimator M L ξHat V` is admissible in
`marginalAdmissibleEstimators` for every KL radius `c` (by Young's entropy inequality combined with
quadratic exponential integrability above `r(H̃ P̃_{t+1} H̃ᵀ)`). -/
theorem optimalEstimator_mem_marginalAdmissibleEstimators {n m : ℕ} [NeZero n]
    (M : StateSpaceModel n m) (L : ℕ) (ξHat : EuclideanSpace ℝ (AugIdx L n))
    {V : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV : V.PosDef) (c : ℝ) :
    optimalEstimator M L ξHat V ∈
      marginalAdmissibleEstimators M L (multivariateGaussian ξHat V) c := by
  rw [mem_marginalAdmissibleEstimators_iff]
  refine ⟨measurable_optimalEstimator M L ξHat V, fun ν hν ↦ ?_⟩
  rcases mem_marginalAmbiguitySet_iff.mp hν with ⟨hν_prob, hν_le⟩
  let : IsProbabilityMeasure ν := hν_prob
  rw [snd_compProd_nominalTransitionKernel M L ξHat hV.posSemidef] at hν_le
  set μ₀ := multivariateGaussian (jointMean M L ξHat) (jointCov M L V)
  let : IsProbabilityMeasure μ₀ := by dsimp [μ₀]; infer_instance
  let : ν.HaveLebesgueDecomposition μ₀ := Measure.haveLebesgueDecomposition_of_finiteMeasure
  have hP := posDef_nominalRiccatiCov M L hV
  set lam : ℝ := maxEigBlock (nominalRiccatiCov M L V) hP + 1
  have hlam_gt : maxEigBlock (nominalRiccatiCov M L V) hP < lam := by linarith
  have hlam_pos : 0 < lam := (maxEigBlock_pos hP).trans hlam_gt
  have h_exp : Integrable (fun z ↦ Real.exp (smoothingLoss (optimalEstimator M L ξHat V) z / lam))
      μ₀ := integrable_exp_smoothingLoss_optimalEstimator M L ξHat hV hlam_gt
  have hkl_ne : klDiv ν μ₀ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hν_le
  obtain ⟨h_ac, h_llr_int⟩ := klDiv_ne_top_iff.mp hkl_ne
  have h_rn_int : Integrable (fun z ↦ (ν.rnDeriv μ₀ z).toReal *
      |Real.log (ν.rnDeriv μ₀ z).toReal|) μ₀ := by
    have h1 := (integrable_rnDeriv_smul_iff h_ac).mpr h_llr_int.norm
    refine h1.congr (ae_of_all _ fun z ↦ ?_)
    simp only [smul_eq_mul, Real.norm_eq_abs, llr_def]
  have hf_meas : Measurable (smoothingLoss (optimalEstimator M L ξHat V)) :=
    measurable_smoothingLoss (measurable_optimalEstimator M L ξHat V)
  have hdom : Integrable (fun z ↦ (ν.rnDeriv μ₀ z).toReal *
      (smoothingLoss (optimalEstimator M L ξHat V) z / lam)) μ₀ := by
    refine (h_rn_int.add h_exp).mono'
      (((Measure.measurable_rnDeriv ν μ₀).ennreal_toReal.mul
        (hf_meas.div_const lam)).aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
    have hu : 0 ≤ (ν.rnDeriv μ₀ z).toReal := ENNReal.toReal_nonneg
    have hv : 0 ≤ smoothingLoss (optimalEstimator M L ξHat V) z / lam :=
      div_nonneg (smoothingLoss_nonneg _ z) hlam_pos.le
    rw [Real.norm_of_nonneg (mul_nonneg hu hv)]
    dsimp only [Pi.add_apply]
    have hy := young_mul_le_mul_log_add_exp
      (v := smoothingLoss (optimalEstimator M L ξHat V) z / lam) hu
    have hlog_le : (ν.rnDeriv μ₀ z).toReal * Real.log (ν.rnDeriv μ₀ z).toReal ≤
        (ν.rnDeriv μ₀ z).toReal * |Real.log (ν.rnDeriv μ₀ z).toReal| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hu
    linarith
  have hdiv_int : Integrable (fun z ↦ smoothingLoss (optimalEstimator M L ξHat V) z / lam) ν :=
    (integrable_rnDeriv_smul_iff h_ac).mp (by simpa [smul_eq_mul] using hdom)
  simpa [mul_div_cancel₀ _ hlam_pos.ne'] using hdiv_int.const_mul lam

/-! ### 4. Conditional Posterior and MSE Optimality of `g_t^0` -/

/-- The Gaussian conditional mean of `ξ_{t+1}` given `y_t` under `N(m_{z_t | Y_{t-1}}, K̃^0)` is
the optimal affine estimator `g_t^0(y_t)` (`Final-FI-D-21-01970.tex:351, 465`). -/
theorem gaussianCondMean_leastFavorableJointCov {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (ξHat : EuclideanSpace ℝ (AugIdx L n)) {V : Matrix (AugIdx L n) (AugIdx L n) ℝ}
    (hV : V.PosSemidef) (θ : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    (jointMean M L ξHat).gaussianCondMean (leastFavorableJointCov M L V θ) y =
      optimalEstimator M L ξHat V y := by
  have hblks := leastFavorableJointCov_blocks M L hV θ
  have hS : ((leastFavorableJointCov M L V θ).submatrix Sum.inr Sum.inr).PosDef := by
    rw [hblks.2.2.2, jointCov_submatrix_inr_inr]
    exact posDef_innovCov M L hV
  rw [EuclideanSpace.gaussianCondMean_of_posDef (jointMean M L ξHat) hS y]
  have h12 : (jointCov M L V).submatrix Sum.inl Sum.inr = augA L M.A * V * (augC L M.C)ᵀ := by
    rw [jointCov_eq_fromBlocks]; rfl
  have h12_eq : (leastFavorableJointCov M L V θ).submatrix Sum.inl Sum.inr *
      ((leastFavorableJointCov M L V θ).submatrix Sum.inr Sum.inr)⁻¹ = nominalGain M L V := by
    rw [hblks.2.1, hblks.2.2.2, jointCov_submatrix_inr_inr, h12, nominalGain_def]
  rw [h12_eq, optimalEstimator_def]
  congr 1
  · ext p; simp [jointMean_inl]
  · congr 1
    ext i; simp [jointMean_inr]

/-- The Gaussian conditional covariance of `ξ_{t+1}` given `y_t` under `N(m_{z_t | Y_{t-1}}, K̃^0)`
is the perturbed error covariance `Ṽ_{t+1} = (P̃_{t+1}⁻¹ - θ H̃ᵀ H̃)⁻¹`
(`Final-FI-D-21-01970.tex:563-564`). -/
theorem gaussianCondCov_leastFavorableJointCov {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    {V : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV : V.PosSemidef) (θ : ℝ) :
    (leastFavorableJointCov M L V θ).gaussianCondCov =
      perturbedCov (nominalRiccatiCov M L V) θ := by
  have hblks := leastFavorableJointCov_blocks M L hV θ
  have hS : ((leastFavorableJointCov M L V θ).submatrix Sum.inr Sum.inr).PosDef := by
    rw [hblks.2.2.2, jointCov_submatrix_inr_inr]
    exact posDef_innovCov M L hV
  have hS_det : IsUnit (innovCov M L V).det :=
    isUnit_iff_ne_zero.mpr (posDef_innovCov M L hV).det_pos.ne'
  have hV_symm : Vᵀ = V := real_transpose_eq_of_isHermitian hV.isHermitian
  have hS_symm : (innovCov M L V)ᵀ = innovCov M L V :=
    real_transpose_eq_of_isHermitian (posDef_innovCov M L hV).isHermitian
  have h12 : (jointCov M L V).submatrix Sum.inl Sum.inr = augA L M.A * V * (augC L M.C)ᵀ := by
    rw [jointCov_eq_fromBlocks]; rfl
  have h21 : (jointCov M L V).submatrix Sum.inr Sum.inl = augC L M.C * V * (augA L M.A)ᵀ := by
    rw [jointCov_eq_fromBlocks]; rfl
  rw [Matrix.gaussianCondCov_of_posDef hS, hblks.1, hblks.2.1, hblks.2.2.1, hblks.2.2.2,
    jointCov_submatrix_inr_inr, h12, h21]
  have hGS : nominalGain M L V * innovCov M L V = augA L M.A * V * (augC L M.C)ᵀ := by
    rw [nominalGain_def, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hS_det, Matrix.mul_one, ← Matrix.mul_assoc]
  have hterm : nominalGain M L V * innovCov M L V * (nominalGain M L V)ᵀ =
      augA L M.A * V * (augC L M.C)ᵀ * (innovCov M L V)⁻¹ * (augC L M.C * V * (augA L M.A)ᵀ) := by
    have hGt : (nominalGain M L V)ᵀ = (innovCov M L V)⁻¹ * (augC L M.C * V * (augA L M.A)ᵀ) := by
      have hSinv_symm : ((innovCov M L V)⁻¹)ᵀ = (innovCov M L V)⁻¹ := by
        rw [Matrix.transpose_nonsing_inv, hS_symm]
      rw [nominalGain_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hV_symm, hSinv_symm]
      simp only [Matrix.mul_assoc]
    rw [hGS, hGt]
    simp only [Matrix.mul_assoc]
  rw [hterm, add_sub_cancel_right]

/-- Exact Gaussian conditional posterior under the least-favorable joint law
(`Final-FI-D-21-01970.tex:353-356, 407, 563-564`):
if `Z = (ξ_{t+1}, y_t) ~ N(m_{z_t | Y_{t-1}}, K̃_{z_t | Y_{t-1}}^0)`, then the regular conditional
distribution of `ξ_{t+1}` given `y_t` is almost surely `N(g_t^0(y_t), Ṽ_{t+1})`. -/
theorem condDistrib_leastFavorableJoint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {n m : ℕ} [NeZero n] (M : StateSpaceModel n m) (L : ℕ)
    (ξHat : EuclideanSpace ℝ (AugIdx L n)) {V : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV : V.PosDef)
    {θ : ℝ} (hθ : θ * maxEigBlock (nominalRiccatiCov M L V) (posDef_nominalRiccatiCov M L hV) < 1)
    {Z : Ω → EuclideanSpace ℝ (JointIdx L n m)}
    (hZ : HasLaw Z (multivariateGaussian (jointMean M L ξHat) (leastFavorableJointCov M L V θ)) P) :
    condDistrib (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).1)
        (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).2) P =ᵐ[
      P.map (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).2)]
      fun y ↦ multivariateGaussian (optimalEstimator M L ξHat V y)
        (perturbedCov (nominalRiccatiCov M L V) θ) := by
  have hK0 := (posDef_leastFavorableJointCov M L hV hθ).posSemidef
  have hcd := TauCeti.Probability.condDistrib_multivariateGaussian Z (jointMean M L ξHat) hZ hK0
  refine hcd.trans (ae_of_all _ fun y ↦ ?_)
  rw [EuclideanSpace.gaussianCondKernel_apply,
    gaussianCondMean_leastFavorableJointCov M L ξHat hV.posSemidef θ y,
    gaussianCondCov_leastFavorableJointCov M L hV.posSemidef θ]

/-- MSE optimality of `g_t^0` under `N(m_{z_t | Y_{t-1}}, K̃_{z_t | Y_{t-1}}^0)`
(second inequality in Eq. `\label{Jt}`, `Final-FI-D-21-01970.tex:454, 465`):
for every measurable estimator `g` with finite second moment under `ν₀ = N(m, K̃^0)`,
`J_t(ν₀, g_t^0) ≤ J_t(ν₀, g)` (with excess `(1/2) ∫ ‖H̃ (g_t^0(y) - g(y))‖^2 dν₀`). -/
theorem marginalObjective_optimalEstimator_le {n m : ℕ} (M : StateSpaceModel n m)
    (L : ℕ) (ξHat : EuclideanSpace ℝ (AugIdx L n))
    {V : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV : V.PosDef) (θ : ℝ)
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (AugIdx L n)} (hg : Measurable g)
    (hg_int : Integrable (smoothingLoss g)
      (multivariateGaussian (jointMean M L ξHat) (leastFavorableJointCov M L V θ))) :
    marginalObjective (multivariateGaussian (jointMean M L ξHat) (leastFavorableJointCov M L V θ))
        (optimalEstimator M L ξHat V) ≤
      marginalObjective (multivariateGaussian (jointMean M L ξHat) (leastFavorableJointCov M L V θ))
        g := by
  set μ := multivariateGaussian (jointMean M L ξHat) (leastFavorableJointCov M L V θ)
  set g₀ := optimalEstimator M L ξHat V
  let R : EuclideanSpace ℝ (JointIdx L n m) → EuclideanSpace ℝ (Fin n) :=
    fun z ↦ (augH L n).toEuclideanLin ((EuclideanSpace.sumEquivProd z).1 -
      g₀ (EuclideanSpace.sumEquivProd z).2)
  let D : EuclideanSpace ℝ (JointIdx L n m) → EuclideanSpace ℝ (Fin n) :=
    fun z ↦ (augH L n).toEuclideanLin (g₀ (EuclideanSpace.sumEquivProd z).2 -
      g (EuclideanSpace.sumEquivProd z).2)
  have hH_cont : Continuous (augH L n).toEuclideanLin :=
    (augH L n).toEuclideanLin.continuous_of_finiteDimensional
  have hR_eq : ∀ z, R z = (lossFactor M L V).toEuclideanLin (z - jointMean M L ξHat) :=
    fun z ↦ (lossFactor_apply_sub_jointMean M L ξHat V z).symm
  have hR_meas : Measurable R := by
    have hF : Continuous (lossFactor M L V).toEuclideanLin :=
      (lossFactor M L V).toEuclideanLin.continuous_of_finiteDimensional
    have hsub : Continuous (fun z : EuclideanSpace ℝ (JointIdx L n m) ↦ z - jointMean M L ξHat) :=
      continuous_id.sub continuous_const
    have heq : R = fun z ↦ (lossFactor M L V).toEuclideanLin (z - jointMean M L ξHat) :=
      funext hR_eq
    rw [heq]
    exact (hF.comp hsub).measurable
  have hD_meas : Measurable D :=
    hH_cont.measurable.comp
      (((measurable_optimalEstimator M L ξHat V).comp
          EuclideanSpace.sumEquivProd.continuous.measurable.snd).sub
        (hg.comp EuclideanSpace.sumEquivProd.continuous.measurable.snd))
  have hR_sq_int : Integrable (fun z ↦ ‖R z‖ ^ 2) μ := by
    have hloss := InformationTheory.integrable_inner_toEuclideanLin_sub_of_memLp_two
      (P := μ) IsGaussian.memLp_two_id (lossQuadMatrix M L V) (jointMean M L ξHat)
    refine hloss.congr (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [hR_eq z, norm_sq_toEuclideanLin, lossQuadMatrix_def]
  have hRD_sq_int : Integrable (fun z ↦ ‖R z + D z‖ ^ 2) μ := by
    have h := hg_int.const_mul 2
    refine h.congr (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [smoothingLoss_def]
    have hadd : R z + D z = (augH L n).toEuclideanLin
        ((EuclideanSpace.sumEquivProd z).1 - g (EuclideanSpace.sumEquivProd z).2) := by
      simp only [R, D, ← map_add, sub_add_sub_cancel]
    rw [hadd]; ring
  have hD_sq_int : Integrable (fun z ↦ ‖D z‖ ^ 2) μ := by
    refine ((hRD_sq_int.const_mul 2).add (hR_sq_int.const_mul 2)).mono'
      (hD_meas.norm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [Pi.add_apply]
    have htr : ‖D z‖ ≤ ‖R z + D z‖ + ‖R z‖ := by
      calc ‖D z‖ = ‖(R z + D z) - R z‖ := by rw [add_sub_cancel_left]
        _ ≤ ‖R z + D z‖ + ‖R z‖ := norm_sub_le _ _
    nlinarith [sq_nonneg (‖R z + D z‖ - ‖R z‖), norm_nonneg (D z), norm_nonneg (R z + D z),
      norm_nonneg (R z)]
  have hcoord_R_mean : ∀ a : Fin n, ∫ z, R z a ∂μ = 0 := by
    intro a
    have hmean_id : ∫ z, z ∂μ = jointMean M L ξHat :=
      TauCeti.Probability.integral_of_hasLaw_multivariateGaussian
        (X := id) ⟨aemeasurable_id, Measure.map_id⟩
    let Lmap : EuclideanSpace ℝ (JointIdx L n m) →L[ℝ] ℝ :=
      (EuclideanSpace.proj a).comp (lossFactor M L V).toEuclideanLin.toContinuousLinearMap
    have hlin : (fun z ↦ R z a) = fun z ↦ Lmap (z - jointMean M L ξHat) := by
      funext z; rw [hR_eq z]; rfl
    have hid_int : Integrable (fun z : EuclideanSpace ℝ (JointIdx L n m) ↦ z) μ :=
      IsGaussian.integrable_id
    have hsub_int : Integrable (fun z ↦ z - jointMean M L ξHat) μ :=
      hid_int.sub (integrable_const _)
    rw [hlin, ContinuousLinearMap.integral_comp_comm Lmap hsub_int,
      integral_sub hid_int (integrable_const _), hmean_id, integral_const,
      probReal_univ, one_smul, sub_self, map_zero]
  have hindep_res : IndepFun
      (fun z ↦ (EuclideanSpace.sumEquivProd z).1 - g₀ (EuclideanSpace.sumEquivProd z).2)
      (fun z ↦ (EuclideanSpace.sumEquivProd z).2) μ := by
    have hlaw : HasLaw id μ μ := ⟨aemeasurable_id, Measure.map_id⟩
    have hind := hlaw.indepFun_gaussianResidual
    set K0 := leastFavorableJointCov M L V θ
    have hres_eq : (fun z : EuclideanSpace ℝ (JointIdx L n m) ↦
        (EuclideanSpace.sumEquivProd z).1 - (EuclideanSpace.sumEquivProd (jointMean M L ξHat)).1 -
          (K0.submatrix Sum.inl Sum.inr *
            (K0.submatrix Sum.inr Sum.inr).covariancePseudoInverse).toEuclideanLin
              ((EuclideanSpace.sumEquivProd z).2 -
                (EuclideanSpace.sumEquivProd (jointMean M L ξHat)).2)) =
      fun z ↦ (EuclideanSpace.sumEquivProd z).1 - g₀ (EuclideanSpace.sumEquivProd z).2 := by
      funext z
      have hgm := gaussianCondMean_leastFavorableJointCov M L ξHat hV.posSemidef θ
        (EuclideanSpace.sumEquivProd z).2
      rw [EuclideanSpace.gaussianCondMean_def] at hgm
      change _ = (EuclideanSpace.sumEquivProd z).1 -
        optimalEstimator M L ξHat V (EuclideanSpace.sumEquivProd z).2
      rw [← hgm]
      abel
    simpa only [id_eq, hres_eq] using hind
  have hprod_int : ∀ a : Fin n, Integrable (fun z ↦ R z a * D z a) μ := by
    intro a
    refine ((hR_sq_int.add hD_sq_int).const_mul 2⁻¹).mono'
      (((EuclideanSpace.proj a).continuous.measurable.comp hR_meas).mul
        ((EuclideanSpace.proj a).continuous.measurable.comp hD_meas)).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    have hRa : |R z a| ≤ ‖R z‖ := PiLp.norm_apply_le (R z) a
    have hDa : |D z a| ≤ ‖D z‖ := PiLp.norm_apply_le (D z) a
    rw [Real.norm_eq_abs, abs_mul]
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (|R z a| - |D z a|), sq_nonneg (‖R z‖ - |R z a|),
      sq_nonneg (‖D z‖ - |D z a|), abs_nonneg (R z a), abs_nonneg (D z a)]
  have hinner : ∀ z, ⟪R z, D z⟫ = ∑ a : Fin n, R z a * D z a := by
    intro z
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Pi.star_apply, star_trivial, mul_comm]
  have hsum_int : ∀ s : Finset (Fin n), Integrable (fun z ↦ ∑ a ∈ s, R z a * D z a) μ := by
    intro s
    refine Finset.induction_on s (by simp) fun a s ha ih ↦ ?_
    simp_rw [Finset.sum_insert ha]
    exact (hprod_int a).add ih
  have hsum_integral : ∀ s : Finset (Fin n),
      ∫ z, (∑ a ∈ s, R z a * D z a) ∂μ = ∑ a ∈ s, ∫ z, R z a * D z a ∂μ := by
    intro s
    refine Finset.induction_on s (by simp) fun a s ha ih ↦ ?_
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hprod_int a) (hsum_int s), ih]
  have hcross_zero : ∫ z, ⟪R z, D z⟫ ∂μ = 0 := by
    simp_rw [hinner]
    rw [hsum_integral Finset.univ]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have hind_a : IndepFun (fun z ↦ R z a) (fun z ↦ D z a) μ := by
      have h1 : Measurable (fun v : EuclideanSpace ℝ (AugIdx L n) ↦
          ((augH L n).toEuclideanLin v) a) :=
        (EuclideanSpace.proj a).continuous.measurable.comp hH_cont.measurable
      have h2 : Measurable (fun y : EuclideanSpace ℝ (Fin m) ↦
          ((augH L n).toEuclideanLin (g₀ y - g y)) a) :=
        (EuclideanSpace.proj a).continuous.measurable.comp
          (hH_cont.measurable.comp ((measurable_optimalEstimator M L ξHat V).sub hg))
      exact hindep_res.comp h1 h2
    rw [hind_a.integral_fun_mul_eq_mul_integral
      ((EuclideanSpace.proj a).continuous.measurable.comp hR_meas).aestronglyMeasurable
      ((EuclideanSpace.proj a).continuous.measurable.comp hD_meas).aestronglyMeasurable,
      hcoord_R_mean a, zero_mul]
  rw [marginalObjective_def, marginalObjective_def]
  have hloss_expand : ∀ z, smoothingLoss g z =
      smoothingLoss g₀ z + ⟪R z, D z⟫ + 2⁻¹ * ‖D z‖ ^ 2 := by
    intro z
    rw [smoothingLoss_def, smoothingLoss_def]
    have hadd : (augH L n).toEuclideanLin
        ((EuclideanSpace.sumEquivProd z).1 - g (EuclideanSpace.sumEquivProd z).2) = R z + D z := by
      simp only [R, D, ← map_add, sub_add_sub_cancel]
    rw [hadd, norm_add_sq_real]
    change 2⁻¹ * (‖R z‖ ^ 2 + 2 * ⟪R z, D z⟫ + ‖D z‖ ^ 2) = 2⁻¹ * ‖R z‖ ^ 2 + ⟪R z, D z⟫ +
      2⁻¹ * ‖D z‖ ^ 2
    ring
  have hinner_int : Integrable (fun z ↦ ⟪R z, D z⟫) μ := by
    simp_rw [hinner]
    exact hsum_int Finset.univ
  have hg₀_int : Integrable (smoothingLoss g₀) μ := by
    have heq : smoothingLoss g₀ = fun z ↦ 2⁻¹ * ‖R z‖ ^ 2 := by
      funext z; rw [smoothingLoss_def]
    rw [heq]
    exact hR_sq_int.const_mul 2⁻¹
  simp_rw [hloss_expand]
  have h1 : ∫ z, ((smoothingLoss g₀ z + ⟪R z, D z⟫) + 2⁻¹ * ‖D z‖ ^ 2) ∂μ =
      (∫ z, (smoothingLoss g₀ z + ⟪R z, D z⟫) ∂μ) + ∫ z, 2⁻¹ * ‖D z‖ ^ 2 ∂μ :=
    integral_add (hg₀_int.add hinner_int) (hD_sq_int.const_mul 2⁻¹)
  have h2 : ∫ z, (smoothingLoss g₀ z + ⟪R z, D z⟫) ∂μ =
      (∫ z, smoothingLoss g₀ z ∂μ) + ∫ z, ⟪R z, D z⟫ ∂μ :=
    integral_add hg₀_int hinner_int
  rw [h1, h2, hcross_zero, add_zero]
  have hnn : 0 ≤ ∫ z, 2⁻¹ * ‖D z‖ ^ 2 ∂μ := integral_nonneg fun z ↦ by positivity
  linarith

end Papers.arxiv_2210_16802
