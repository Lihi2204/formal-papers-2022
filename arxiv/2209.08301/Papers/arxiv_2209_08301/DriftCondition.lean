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

public import Papers.arxiv_2209_08301.PosteriorInvariance

import PaperLib.Analysis.Matrix.RidgeSpectral
import PaperLib.Optimization.Conic.SymmFrobenius
import PaperLib.Probability.RandomMatrix.WishartMoments
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.MinkowskiDeterminant
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Moments.Covariance

/-!
# Lyapunov Drift Function and One-Step Foster–Lyapunov Bound

Defines the quadratic Lyapunov drift function `driftV P` and proves the uniform one-step
Foster–Lyapunov drift bound (`γ = 0`, `K = generalDriftBound P`) for the de-initialized Gibbs
transition kernel `gibbsKernel0 P` of Section 2 of `arXiv:2209.08301`.

## Main declarations

* `Papers.arxiv_2209_08301.driftVA`, `Papers.arxiv_2209_08301.driftVThetaBeta`,
  `Papers.arxiv_2209_08301.driftV`: quadratic Lyapunov drift function `V(A, θ, β)`.
* `Papers.arxiv_2209_08301.generalDriftBound`: uniform upper drift constant `L ≥ 0`.
* `Papers.arxiv_2209_08301.isHairerMattinglyDrift_gibbsKernel0`: one-step conditional drift
  bound `∫ z, driftV P z.1 ∂(gibbsKernel0 P x) ≤ generalDriftBound P`.

## Source correspondence

`main.tex` (`arXiv:2209.08301`), Section 2
(`\label{section:gibbs_sampler}`), Proof of Theorem 1 (`\label{theorem:ge}`), equations
`\eqref{eq:expectation_A_norm}`–`\eqref{eq:drift_bound_3}` (`main.tex:307–313, 376–663`).

## Formalization notes

Uses `(dMatrix P)` and `(generalResidual P (dMatrix P) θβ)` directly without dimension-mismatched
matrix transposition (`main.tex:642, 649` writes `E Eᵀ + B₀` instead of `Eᵀ E + B₀`) and uses
the Wishart second-moment coefficient `(n + a₀) * (n + a₀ + 2)` rather than
`(n + a₀) * (n + a₀ + 1)` (`main.tex:654`); see `Papers/arxiv_2209_08301/Errata.lean`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal Kronecker Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

namespace Papers.arxiv_2209_08301

variable {m n p q : ℕ}

/-! ### 1. Matrix Loewner, Norm, and Gaussian Moment Helpers -/

section Helpers

private lemma inner_toEuclideanLin_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) (u v : EuclideanSpace ℝ ι) :
    ⟪u, M.toEuclideanLin v⟫_ℝ = ⟪v, M.toEuclideanLin u⟫_ℝ := by
  have hh : M.IsHermitian := (Matrix.conjTranspose_eq_transpose_of_trivial M).trans hM
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hh
  exact (real_inner_comm _ _).trans (hsym v u)

private lemma toEuclideanLin_mul_vec {ι κ μ : Type*} [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ]
    (A : Matrix ι κ ℝ) (B : Matrix κ μ ℝ) (x : EuclideanSpace ℝ μ) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma norm_toEuclideanLin_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) :
    ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ :=
  A.l2_opNorm_mulVec x

private lemma inner_toEuclideanLin_le_l2_opNorm_mul_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    ⟪v, M.toEuclideanLin v⟫_ℝ ≤ ‖M‖ * ‖v‖ ^ 2 := by
  calc ⟪v, M.toEuclideanLin v⟫_ℝ
      ≤ ‖v‖ * ‖M.toEuclideanLin v‖ := real_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖M‖ * ‖v‖) := mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le M v) (norm_nonneg _)
    _ = ‖M‖ * ‖v‖ ^ 2 := by ring

private lemma norm_toEuclideanLin_cfcSqrt_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (v : EuclideanSpace ℝ ι) :
    ‖(CFC.sqrt M).toEuclideanLin v‖ ^ 2 = ⟪v, M.toEuclideanLin v⟫_ℝ := by
  have hsym : (CFC.sqrt M)ᵀ = CFC.sqrt M := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg M)).isHermitian.eq
  have hsq : CFC.sqrt M * CFC.sqrt M = M := CFC.sqrt_mul_sqrt_self M hM.nonneg
  rw [← real_inner_self_eq_norm_sq]
  simpa only [Matrix.toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
    Matrix.conjTranspose_eq_transpose_of_trivial, hsym, hsq] using
    (CFC.sqrt M).inner_toEuclideanLin_toEuclideanLin 1 v

private lemma inner_toEuclideanLin_nonneg_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (v : EuclideanSpace ℝ ι) :
    0 ≤ ⟪v, M.toEuclideanLin v⟫_ℝ := by
  have h := hM.dotProduct_mulVec_nonneg v.ofLp
  have heq : ⟪v, M.toEuclideanLin v⟫_ℝ = v.ofLp ⬝ᵥ M *ᵥ v.ofLp := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rwa [heq]

private lemma norm_sq_le_l2_opNorm_mul_inner_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) (v : EuclideanSpace ℝ ι) :
    ‖v‖ ^ 2 ≤ ‖M‖ * ⟪v, M⁻¹.toEuclideanLin v⟫_ℝ := by
  classical
  rcases isEmpty_or_nonempty ι with hEmpty | hNe
  · have hv : v = 0 := Subsingleton.elim v 0
    simp [hv]
  · obtain ⟨i₀⟩ := hNe
    let e : EuclideanSpace ℝ ι := EuclideanSpace.single i₀ (1 : ℝ)
    have he1 : ‖e‖ = 1 := by simp [e]
    have he0 : e ≠ 0 := fun h ↦ by simp [h] at he1
    have hM_pos : 0 < ‖M‖ := by
      have hin : 0 < ⟪e, M.toEuclideanLin e⟫_ℝ := by
        have heq : ⟪e, M.toEuclideanLin e⟫_ℝ = e.ofLp ⬝ᵥ M *ᵥ e.ofLp := by
          rw [PiLp.inner_apply]
          simp only [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, dotProduct]
          refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        rw [heq]
        exact hM.dotProduct_mulVec_pos (fun h0 ↦ he0 (WithLp.ofLp_injective 2 h0))
      have hle := inner_toEuclideanLin_le_l2_opNorm_mul_norm_sq M e
      rw [he1, one_pow, mul_one] at hle
      linarith
    have hleM : M ≤ ‖M‖ • (1 : Matrix ι ι ℝ) :=
      Matrix.le_iff.mpr hM.posSemidef.l2_opNorm_smul_one_sub_posSemidef
    have hinv_le : (‖M‖ • (1 : Matrix ι ι ℝ))⁻¹ ≤ M⁻¹ := hM.inv_le_inv hleM
    have hsmul_inv : (‖M‖ • (1 : Matrix ι ι ℝ))⁻¹ = ‖M‖⁻¹ • (1 : Matrix ι ι ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hM_pos.ne', one_smul,
        Matrix.one_mul]
    rw [hsmul_inv, Matrix.le_iff] at hinv_le
    have hv_in : 0 ≤ ⟪v, (M⁻¹ - ‖M‖⁻¹ • (1 : Matrix ι ι ℝ)).toEuclideanLin v⟫_ℝ :=
      inner_toEuclideanLin_nonneg_of_posSemidef hinv_le v
    have hlin : (M⁻¹ - ‖M‖⁻¹ • (1 : Matrix ι ι ℝ)).toEuclideanLin v =
        M⁻¹.toEuclideanLin v - ‖M‖⁻¹ • v := by
      ext i
      simp [Matrix.toLpLin_apply]
    rw [hlin, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq] at hv_in
    have hmul : 0 ≤ ‖M‖ * (⟪v, M⁻¹.toEuclideanLin v⟫_ℝ - ‖M‖⁻¹ * ‖v‖ ^ 2) :=
      mul_nonneg hM_pos.le hv_in
    have hdiv : ‖M‖ * (‖M‖⁻¹ * ‖v‖ ^ 2) = ‖v‖ ^ 2 := by
      rw [← mul_assoc, mul_inv_cancel₀ hM_pos.ne', one_mul]
    linarith

private lemma trace_le_trace_of_le {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ}
    (hab : A ≤ B) : A.trace ≤ B.trace := by
  have hnonneg : 0 ≤ (B - A).trace := (Matrix.le_iff.mp hab).trace_nonneg
  rw [Matrix.trace_sub] at hnonneg
  linarith

private lemma integral_inner_toEuclideanLin_multivariateGaussian {ι : Type*}
    [Fintype ι] [DecidableEq ι] (μ c : EuclideanSpace ℝ ι)
    {S W : Matrix ι ι ℝ} (hS : S.PosSemidef) (hW : W.IsSymm) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ ⟪x - c, W.toEuclideanLin (x - c)⟫_ℝ)
        (multivariateGaussian μ S) ∧
      ∫ x : EuclideanSpace ℝ ι, ⟪x - c, W.toEuclideanLin (x - c)⟫_ℝ
          ∂(multivariateGaussian μ S) =
        ⟪μ - c, W.toEuclideanLin (μ - c)⟫_ℝ + (S * W).trace := by
  let ν := multivariateGaussian μ S
  have hmem : MemLp id 2 ν := IsGaussian.memLp_two_id
  have h_id : Integrable (fun x : EuclideanSpace ℝ ι ↦ x) ν := hmem.integrable one_le_two
  have hmem_c : MemLp (fun x : EuclideanSpace ℝ ι ↦ x - c) 2 ν := hmem.sub (memLp_const c)
  have hmem_μ : MemLp (fun x : EuclideanSpace ℝ ι ↦ x - μ) 2 ν := hmem.sub (memLp_const μ)
  have hsq_c : Integrable (fun x : EuclideanSpace ℝ ι ↦ ‖x - c‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm hmem_c.aestronglyMeasurable).mp hmem_c
  have hsq_μ : Integrable (fun x : EuclideanSpace ℝ ι ↦ ‖x - μ‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm hmem_μ.aestronglyMeasurable).mp hmem_μ
  have hcont_c : Continuous fun x : EuclideanSpace ℝ ι ↦ ⟪x - c, W.toEuclideanLin (x - c)⟫_ℝ :=
    Continuous.inner (continuous_id.sub continuous_const)
      ((LinearMap.continuous_of_finiteDimensional _).comp (continuous_id.sub continuous_const))
  have hcont_μ : Continuous fun x : EuclideanSpace ℝ ι ↦ ⟪x - μ, W.toEuclideanLin (x - μ)⟫_ℝ :=
    Continuous.inner (continuous_id.sub continuous_const)
      ((LinearMap.continuous_of_finiteDimensional _).comp (continuous_id.sub continuous_const))
  have hint_c : Integrable (fun x : EuclideanSpace ℝ ι ↦
      ⟪x - c, W.toEuclideanLin (x - c)⟫_ℝ) ν := by
    refine (hsq_c.const_mul ‖W‖).mono' hcont_c.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    have hbd : |⟪x - c, W.toEuclideanLin (x - c)⟫_ℝ| ≤ ‖W‖ * ‖x - c‖ ^ 2 := by
      calc |⟪x - c, W.toEuclideanLin (x - c)⟫_ℝ|
          ≤ ‖x - c‖ * ‖W.toEuclideanLin (x - c)‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖x - c‖ * (‖W‖ * ‖x - c‖) :=
            mul_le_mul_of_nonneg_left (W.l2_opNorm_mulVec (x - c)) (norm_nonneg _)
        _ = ‖W‖ * ‖x - c‖ ^ 2 := by ring
    simpa [Real.norm_eq_abs, norm_mul, norm_norm] using hbd
  refine ⟨hint_c, ?_⟩
  have hint_μ : Integrable (fun x : EuclideanSpace ℝ ι ↦
      ⟪x - μ, W.toEuclideanLin (x - μ)⟫_ℝ) ν := by
    refine (hsq_μ.const_mul ‖W‖).mono' hcont_μ.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    have hbd : |⟪x - μ, W.toEuclideanLin (x - μ)⟫_ℝ| ≤ ‖W‖ * ‖x - μ‖ ^ 2 := by
      calc |⟪x - μ, W.toEuclideanLin (x - μ)⟫_ℝ|
          ≤ ‖x - μ‖ * ‖W.toEuclideanLin (x - μ)‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖x - μ‖ * (‖W‖ * ‖x - μ‖) :=
            mul_le_mul_of_nonneg_left (W.l2_opNorm_mulVec (x - μ)) (norm_nonneg _)
        _ = ‖W‖ * ‖x - μ‖ ^ 2 := by ring
    simpa [Real.norm_eq_abs, norm_mul, norm_norm] using hbd
  have hint_lin : Integrable (fun x : EuclideanSpace ℝ ι ↦
      (2 : ℝ) * ⟪x - μ, W.toEuclideanLin (μ - c)⟫_ℝ) ν :=
    ((hmem_μ.integrable one_le_two).inner_const (W.toEuclideanLin (μ - c))).const_mul (2 : ℝ)
  have hsplit : ∀ x : EuclideanSpace ℝ ι,
      ⟪x - c, W.toEuclideanLin (x - c)⟫_ℝ =
        ⟪x - μ, W.toEuclideanLin (x - μ)⟫_ℝ +
          2 * ⟪x - μ, W.toEuclideanLin (μ - c)⟫_ℝ +
          ⟪μ - c, W.toEuclideanLin (μ - c)⟫_ℝ := fun x ↦ by
    have hx : x - c = (x - μ) + (μ - c) := by abel
    have hsym : ⟪μ - c, W.toEuclideanLin (x - μ)⟫_ℝ =
        ⟪x - μ, W.toEuclideanLin (μ - c)⟫_ℝ :=
      inner_toEuclideanLin_symm hW (μ - c) (x - μ)
    rw [hx, map_add, inner_add_left, inner_add_right, inner_add_right, hsym]
    ring
  have hcov_int : ∫ x : EuclideanSpace ℝ ι, ⟪x - μ, W.toEuclideanLin (x - μ)⟫_ℝ ∂ν =
      (S * W).trace := by
    have hswap : (fun x : EuclideanSpace ℝ ι ↦ ⟪x - μ, W.toEuclideanLin (x - μ)⟫_ℝ) =
        fun x ↦ ⟪W.toEuclideanLin (x - ∫ y, y ∂ν), x - ∫ y, y ∂ν⟫_ℝ := by
      ext x
      rw [integral_id_multivariateGaussian, real_inner_comm]
    rw [hswap, integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix ν hmem W,
      covMatrix_multivariateGaussian μ hS, Matrix.trace_mul_comm]
  have hcross_zero : ∫ x : EuclideanSpace ℝ ι, 2 * ⟪x - μ, W.toEuclideanLin (μ - c)⟫_ℝ ∂ν = 0 := by
    have h0 : ∫ x : EuclideanSpace ℝ ι, x - μ ∂ν = 0 := by
      rw [integral_sub h_id (integrable_const μ),
        integral_id_multivariateGaussian, integral_const, probReal_univ, one_smul, sub_self]
    have h_sub_int : Integrable (fun x : EuclideanSpace ℝ ι ↦ x - μ) ν :=
      h_id.sub (integrable_const μ)
    have hcr : (fun x : EuclideanSpace ℝ ι ↦ ⟪x - μ, W.toEuclideanLin (μ - c)⟫_ℝ) =
        fun x ↦ ⟪W.toEuclideanLin (μ - c), x - μ⟫_ℝ :=
      funext fun x ↦ real_inner_comm _ _
    rw [integral_const_mul, hcr, integral_inner h_sub_int, h0, inner_zero_right, mul_zero]
  have hsplit_fun :
      (fun x : EuclideanSpace ℝ ι ↦ ⟪x - c, W.toEuclideanLin (x - c)⟫_ℝ) =
        fun x ↦ (⟪x - μ, W.toEuclideanLin (x - μ)⟫_ℝ +
            2 * ⟪x - μ, W.toEuclideanLin (μ - c)⟫_ℝ) +
          ⟪μ - c, W.toEuclideanLin (μ - c)⟫_ℝ :=
    funext hsplit
  have hint_12 : Integrable (fun x : EuclideanSpace ℝ ι ↦
      ⟪x - μ, W.toEuclideanLin (x - μ)⟫_ℝ +
        2 * ⟪x - μ, W.toEuclideanLin (μ - c)⟫_ℝ) ν :=
    hint_μ.add hint_lin
  rw [hsplit_fun, integral_add hint_12 (integrable_const _),
    integral_add hint_μ hint_lin, hcov_int, hcross_zero, integral_const, probReal_univ,
    smul_eq_mul, one_mul]
  ring

end Helpers

/-! ### 2. Drift Function and Foster–Lyapunov Drift Inequality -/

section DriftCondition

/-- Rowwise quadratic drift component `V_A(A) = (1/2) ∑_i (A_i - d_i)ᵀ D_i⁻¹ (A_i - d_i)`. -/
def driftVA (P : GeneralEIVRegression m n p q) (A : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n,
    ⟪extractRow A i - P.d i, (P.D i)⁻¹.toEuclideanLin (extractRow A i - P.d i)⟫_ℝ

theorem driftVA_def (P : GeneralEIVRegression m n p q) (A : Matrix (Fin n) (Fin p) ℝ) :
    driftVA P A = (1 / 2 : ℝ) * ∑ i : Fin n,
      ⟪extractRow A i - P.d i, (P.D i)⁻¹.toEuclideanLin (extractRow A i - P.d i)⟫_ℝ := rfl

/-- Stacked regression quadratic drift component `V_{θβ}(θ, β) = (1/2) (θ, β) C₀⁻¹ (θ, β)ᵀ`. -/
def driftVThetaBeta (P : GeneralEIVRegression m n p q)
    (θβ : EuclideanSpace ℝ (ThetaBetaIndex m q p)) : ℝ :=
  (1 / 2 : ℝ) * ⟪θβ, P.C₀⁻¹.toEuclideanLin θβ⟫_ℝ

theorem driftVThetaBeta_def (P : GeneralEIVRegression m n p q)
    (θβ : EuclideanSpace ℝ (ThetaBetaIndex m q p)) :
    driftVThetaBeta P θβ = (1 / 2 : ℝ) * ⟪θβ, P.C₀⁻¹.toEuclideanLin θβ⟫_ℝ := rfl

/-- Lyapunov drift function `V(A, θ, β)` from `main.tex:309–313`. -/
def driftV (P : GeneralEIVRegression m n p q) (x : EIVFirstCoord n p m q) : ℝ :=
  driftVA P x.1 + driftVThetaBeta P x.2

theorem driftV_def (P : GeneralEIVRegression m n p q) (x : EIVFirstCoord n p m q) :
    driftV P x =
      (1 / 2 : ℝ) * ∑ i : Fin n,
          ⟪extractRow x.1 i - P.d i, (P.D i)⁻¹.toEuclideanLin (extractRow x.1 i - P.d i)⟫_ℝ +
        (1 / 2 : ℝ) * ⟪x.2, P.C₀⁻¹.toEuclideanLin x.2⟫_ℝ := rfl

theorem driftV_eq_add (P : GeneralEIVRegression m n p q) (x : EIVFirstCoord n p m q) :
    driftV P x = driftVA P x.1 + driftVThetaBeta P x.2 := rfl

theorem driftVA_nonneg (P : GeneralEIVRegression m n p q) (hD : ∀ i, (P.D i).PosDef)
    (A : Matrix (Fin n) (Fin p) ℝ) : 0 ≤ driftVA P A := by
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ ?_)
  exact inner_toEuclideanLin_nonneg_of_posSemidef (hD i).inv.posSemidef (extractRow A i - P.d i)

theorem driftVThetaBeta_nonneg (P : GeneralEIVRegression m n p q) (hC₀ : P.C₀.PosDef)
    (θβ : EuclideanSpace ℝ (ThetaBetaIndex m q p)) : 0 ≤ driftVThetaBeta P θβ :=
  mul_nonneg (by norm_num) (inner_toEuclideanLin_nonneg_of_posSemidef hC₀.inv.posSemidef θβ)

theorem driftV_nonneg (P : GeneralEIVRegression m n p q) (hC₀ : P.C₀.PosDef)
    (hD : ∀ i, (P.D i).PosDef) (x : EIVFirstCoord n p m q) : 0 ≤ driftV P x :=
  add_nonneg (driftVA_nonneg P hD x.1) (driftVThetaBeta_nonneg P hC₀ x.2)

theorem continuous_driftVA (P : GeneralEIVRegression m n p q) :
    Continuous (driftVA P) := by
  refine continuous_const.mul (continuous_finsetSum _ fun i _ ↦ ?_)
  have hrow : Continuous fun A : Matrix (Fin n) (Fin p) ℝ ↦ extractRow A i - P.d i := by
    have h1 : Continuous fun A : Matrix (Fin n) (Fin p) ℝ ↦ A i := continuous_apply i
    exact ((EuclideanSpace.equiv (Fin p) ℝ).symm.continuous.comp h1).sub continuous_const
  exact Continuous.inner hrow ((LinearMap.continuous_of_finiteDimensional _).comp hrow)

theorem continuous_driftVThetaBeta (P : GeneralEIVRegression m n p q) :
    Continuous (driftVThetaBeta P) :=
  continuous_const.mul
    (Continuous.inner continuous_id
      ((LinearMap.continuous_of_finiteDimensional _).comp continuous_id))

theorem continuous_driftV (P : GeneralEIVRegression m n p q) : Continuous (driftV P) :=
  ((continuous_driftVA P).comp continuous_fst).add
    ((continuous_driftVThetaBeta P).comp continuous_snd)

@[fun_prop]
theorem measurable_driftV (P : GeneralEIVRegression m n p q) : Measurable (driftV P) :=
  (continuous_driftV P).measurable

/-- Squared Frobenius norm of the centered augmented design matrix `[M, d̃]`. -/
def designMatFrobSq (P : GeneralEIVRegression m n p q) : ℝ :=
  ∑ i : Fin n, ∑ u : Fin q ⊕ Fin p, (designMat P (dMatrix P) i u) ^ 2

private lemma designMatFrobSq_nonneg (P : GeneralEIVRegression m n p q) :
    0 ≤ designMatFrobSq P :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Squared Frobenius norm of the response matrix `R`. -/
def respFrobSq (P : GeneralEIVRegression m n p q) : ℝ :=
  ∑ i : Fin n, ∑ k : Fin m, (P.R i k) ^ 2

private lemma respFrobSq_nonneg (P : GeneralEIVRegression m n p q) : 0 ≤ respFrobSq P :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma sum_residual_dMatrix_sq_le (P : GeneralEIVRegression m n p q) (hC₀ : P.C₀.PosDef)
    (θβ : EuclideanSpace ℝ (ThetaBetaIndex m q p)) :
    ∑ i : Fin n, ‖WithLp.toLp 2 (generalResidual P (dMatrix P) θβ i)‖ ^ 2 ≤
      2 * respFrobSq P + 4 * designMatFrobSq P * ‖P.C₀‖ * driftVThetaBeta P θβ := by
  set X := designMat P (dMatrix P)
  set W := stackThetaBeta θβ
  have hres : generalResidual P (dMatrix P) θβ = P.R - X * W :=
    generalResidual_eq_sub_designMat P (dMatrix P) θβ
  have hnorm_sum : ∑ i : Fin n, ‖WithLp.toLp 2 (generalResidual P (dMatrix P) θβ i)‖ ^ 2 =
      ∑ i : Fin n, ∑ k : Fin m, (P.R i k - (X * W) i k) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hres]
    rfl
  have hconv : ∑ i : Fin n, ∑ k : Fin m, (P.R i k - (X * W) i k) ^ 2 ≤
      2 * respFrobSq P + 2 * ∑ i : Fin n, ∑ k : Fin m, ((X * W) i k) ^ 2 := by
    have hpt : ∀ i k, (P.R i k - (X * W) i k) ^ 2 ≤ 2 * (P.R i k) ^ 2 + 2 * ((X * W) i k) ^ 2 :=
      fun i k ↦ by nlinarith [sq_nonneg (P.R i k + (X * W) i k)]
    calc ∑ i : Fin n, ∑ k : Fin m, (P.R i k - (X * W) i k) ^ 2
        ≤ ∑ i : Fin n, ∑ k : Fin m, (2 * (P.R i k) ^ 2 + 2 * ((X * W) i k) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ hpt i k
      _ = 2 * respFrobSq P + 2 * ∑ i : Fin n, ∑ k : Fin m, ((X * W) i k) ^ 2 := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, respFrobSq]
  have hW_sum : ∑ k : Fin m, ∑ u : Fin q ⊕ Fin p, (W u k) ^ 2 = ‖θβ‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have h1 : ∑ i : ThetaBetaIndex m q p, θβ.ofLp i ^ 2 =
        ∑ i : ThetaBetaIndex m q p, (W.vec (vecStackEquiv m q p i)) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← congrFun (vec_stackThetaBeta_comp_vecStackEquiv θβ) i]
      rfl
    rw [h1, Equiv.sum_comp (vecStackEquiv m q p) (fun v ↦ (W.vec v) ^ 2), Fintype.sum_prod_type]
    rfl
  have hXW_bd : ∑ i : Fin n, ∑ k : Fin m, ((X * W) i k) ^ 2 ≤
      designMatFrobSq P * ‖θβ‖ ^ 2 := by
    calc ∑ i : Fin n, ∑ k : Fin m, ((X * W) i k) ^ 2
        = ∑ i : Fin n, ∑ k : Fin m, (∑ u : Fin q ⊕ Fin p, X i u * W u k) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [Matrix.mul_apply]
      _ ≤ ∑ i : Fin n, ∑ k : Fin m,
            (∑ u : Fin q ⊕ Fin p, (X i u) ^ 2) * (∑ u : Fin q ⊕ Fin p, (W u k) ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
          exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (X i) (fun u ↦ W u k)
      _ = designMatFrobSq P * ∑ k : Fin m, ∑ u : Fin q ⊕ Fin p, (W u k) ^ 2 := by
          rw [designMatFrobSq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          have : ∑ k : Fin m, (∑ u : Fin q ⊕ Fin p, (X i u) ^ 2) *
              (∑ u : Fin q ⊕ Fin p, (W u k) ^ 2) =
              (∑ u : Fin q ⊕ Fin p, (X i u) ^ 2) *
                ∑ k : Fin m, ∑ u : Fin q ⊕ Fin p, (W u k) ^ 2 :=
            (Finset.mul_sum _ _ _).symm
          rw [Finset.sum_comm, this]
      _ = designMatFrobSq P * ‖θβ‖ ^ 2 := by rw [hW_sum]
  have hnorm_C₀ : ‖θβ‖ ^ 2 ≤ 2 * ‖P.C₀‖ * driftVThetaBeta P θβ := by
    have h1 := norm_sq_le_l2_opNorm_mul_inner_inv hC₀ θβ
    rw [driftVThetaBeta]
    linarith
  have h2 : 2 * ∑ i : Fin n, ∑ k : Fin m, ((X * W) i k) ^ 2 ≤
      4 * designMatFrobSq P * ‖P.C₀‖ * driftVThetaBeta P θβ := by
    have hnn := designMatFrobSq_nonneg P
    calc 2 * ∑ i : Fin n, ∑ k : Fin m, ((X * W) i k) ^ 2
        ≤ 2 * (designMatFrobSq P * ‖θβ‖ ^ 2) := by gcongr
      _ ≤ 2 * (designMatFrobSq P * (2 * ‖P.C₀‖ * driftVThetaBeta P θβ)) := by gcongr
      _ = 4 * designMatFrobSq P * ‖P.C₀‖ * driftVThetaBeta P θβ := by ring
  rw [hnorm_sum]
  exact hconv.trans (add_le_add le_rfl h2)

/-- Step 3 conditional drift bound (`main.tex:387–482`): under `step3Kernel P (θβ, cov)`,
`driftVA P` is integrable and bounded by a linear function of `‖cov⁻¹‖` and
`‖cov⁻¹‖ * driftVThetaBeta P θβ`. -/
private lemma step3_drift_bound (P : GeneralEIVRegression m n p q) (hC₀ : P.C₀.PosDef)
    (hD : ∀ i, (P.D i).PosDef) (θβ : EuclideanSpace ℝ (ThetaBetaIndex m q p)) {cov : SymMat m}
    (hcov : (cov : Matrix (Fin m) (Fin m) ℝ).PosDef) :
    Integrable (driftVA P) (step3Kernel P (θβ, cov)) ∧
      ∫ A', driftVA P A' ∂(step3Kernel P (θβ, cov)) ≤
        (1 / 4 : ℝ) * ‖(cov : Matrix (Fin m) (Fin m) ℝ)⁻¹‖ * respFrobSq P +
          ((1 / 2 : ℝ) * designMatFrobSq P * ‖P.C₀‖) *
            ‖(cov : Matrix (Fin m) (Fin m) ℝ)⁻¹‖ * driftVThetaBeta P θβ +
          ((n : ℝ) * (p : ℝ) / 2) := by
  let μ_fam : Fin n → Measure (EuclideanSpace ℝ (Fin p)) := fun i ↦
    multivariateGaussian (step3Mean P θβ cov i) (step3Cov P θβ cov i)
  let μpi : Measure (Fin n → EuclideanSpace ℝ (Fin p)) := Measure.pi μ_fam
  have hDni : ∀ i, (step3Cov P θβ cov i).PosDef := fun i ↦ posDef_step3Cov P hD θβ hcov i
  have hrow_int : ∀ i : Fin n,
      Integrable (fun a : EuclideanSpace ℝ (Fin p) ↦
        ⟪a - P.d i, (P.D i)⁻¹.toEuclideanLin (a - P.d i)⟫_ℝ)
        (μ_fam i) ∧
      ∫ a : EuclideanSpace ℝ (Fin p),
        ⟪a - P.d i, (P.D i)⁻¹.toEuclideanLin (a - P.d i)⟫_ℝ
          ∂(μ_fam i) =
        ⟪step3Mean P θβ cov i - P.d i,
            (P.D i)⁻¹.toEuclideanLin (step3Mean P θβ cov i - P.d i)⟫_ℝ +
          (step3Cov P θβ cov i * (P.D i)⁻¹).trace := fun i ↦
    integral_inner_toEuclideanLin_multivariateGaussian (step3Mean P θβ cov i) (P.d i)
      (hDni i).posSemidef (hD i).inv.isHermitian.isSymm
  have hcont_row : ∀ i : Fin n,
      Continuous fun a : EuclideanSpace ℝ (Fin p) ↦
        ⟪a - P.d i, (P.D i)⁻¹.toEuclideanLin (a - P.d i)⟫_ℝ := fun i ↦
    Continuous.inner (continuous_id.sub continuous_const)
      ((LinearMap.continuous_of_finiteDimensional _).comp (continuous_id.sub continuous_const))
  have hpi_int_row : ∀ i : Fin n,
      Integrable (fun f : Fin n → EuclideanSpace ℝ (Fin p) ↦
        ⟪f i - P.d i, (P.D i)⁻¹.toEuclideanLin (f i - P.d i)⟫_ℝ) μpi := fun i ↦ by
    refine (integrable_map_measure (hcont_row i).aestronglyMeasurable
      (continuous_apply i).measurable.aemeasurable).mp ?_
    rw [(measurePreserving_eval μ_fam i).map_eq]
    exact (hrow_int i).1
  have hpi_int : Integrable (fun f : Fin n → EuclideanSpace ℝ (Fin p) ↦
      (1 / 2 : ℝ) * ∑ i : Fin n,
        ⟪f i - P.d i, (P.D i)⁻¹.toEuclideanLin (f i - P.d i)⟫_ℝ) μpi :=
    (integrable_finsetSum _ fun i _ ↦ hpi_int_row i).const_mul _
  have hstep3_eq : step3Kernel P (θβ, cov) = μpi.map (rowsEquiv n p) :=
    step3Kernel_apply P θβ cov
  have hint_step3 : Integrable (driftVA P) (step3Kernel P (θβ, cov)) := by
    rw [hstep3_eq]
    refine (integrable_map_measure (continuous_driftVA P).aestronglyMeasurable
      (rowsEquiv n p).measurable.aemeasurable).mpr ?_
    exact hpi_int
  refine ⟨hint_step3, ?_⟩
  have hS_eq : ∫ A', driftVA P A' ∂(step3Kernel P (θβ, cov)) =
      (1 / 2 : ℝ) * ∑ i : Fin n,
        (⟪step3Mean P θβ cov i - P.d i,
            (P.D i)⁻¹.toEuclideanLin (step3Mean P θβ cov i - P.d i)⟫_ℝ +
          (step3Cov P θβ cov i * (P.D i)⁻¹).trace) := by
    rw [hstep3_eq, integral_map (rowsEquiv n p).measurable.aemeasurable
      (continuous_driftVA P).aestronglyMeasurable]
    change ∫ f : Fin n → EuclideanSpace ℝ (Fin p),
        (1 / 2 : ℝ) * ∑ i : Fin n,
          ⟪f i - P.d i, (P.D i)⁻¹.toEuclideanLin (f i - P.d i)⟫_ℝ ∂μpi = _
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hpi_int_row i]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have heval : ∫ f : Fin n → EuclideanSpace ℝ (Fin p),
        ⟪f i - P.d i, (P.D i)⁻¹.toEuclideanLin (f i - P.d i)⟫_ℝ ∂μpi =
        ∫ a : EuclideanSpace ℝ (Fin p),
          ⟪a - P.d i, (P.D i)⁻¹.toEuclideanLin (a - P.d i)⟫_ℝ ∂(μ_fam i) := by
      rw [← (measurePreserving_eval μ_fam i).map_eq]
      exact (integral_map (μ := μpi) (φ := Function.eval i)
        (continuous_apply i).measurable.aemeasurable
        ((hcont_row i).aestronglyMeasurable
          (μ := μpi.map (Function.eval i)))).symm
    rw [heval, (hrow_int i).2]
  have hmean_bd : ∀ i : Fin n,
      ⟪step3Mean P θβ cov i - P.d i,
        (P.D i)⁻¹.toEuclideanLin (step3Mean P θβ cov i - P.d i)⟫_ℝ ≤
        (1 / 4 : ℝ) * ‖(cov : Matrix (Fin m) (Fin m) ℝ)⁻¹‖ *
          ‖WithLp.toLp 2 (generalResidual P (dMatrix P) θβ i)‖ ^ 2 := fun i ↦ by
    set covMat := (cov : Matrix (Fin m) (Fin m) ℝ)
    have hmean_eq := step3Mean_sub_d_eq P hD θβ hcov i
    rw [← norm_toEuclideanLin_cfcSqrt_sq (hD i).inv.posSemidef, hmean_eq,
      ← toEuclideanLin_mul_vec]
    set M := CFC.sqrt (P.D i)⁻¹ * (step3Cov P θβ cov i * extractBeta θβ * covMat⁻¹)
    have hM_op : ‖M‖ ≤ (1 / 2 : ℝ) * ‖CFC.sqrt covMat⁻¹‖ := by
      have hM' : M = CFC.sqrt (P.D i)⁻¹ * step3Cov P θβ cov i * extractBeta θβ * covMat⁻¹ := by
        simp only [M, Matrix.mul_assoc]
      rw [hM', step3Cov_def]
      exact (hD i).l2_opNorm_cfcSqrt_inv_mul_inv_mul_transpose_add_inv_mul_le hcov (extractBeta θβ)
    have hnorm_vec : ‖M.toEuclideanLin (WithLp.toLp 2 (generalResidual P (dMatrix P) θβ i))‖ ^ 2 ≤
        ((1 / 2 : ℝ) * ‖CFC.sqrt covMat⁻¹‖ *
          ‖WithLp.toLp 2 (generalResidual P (dMatrix P) θβ i)‖) ^ 2 := by
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      exact (norm_toEuclideanLin_le M
        (WithLp.toLp 2 (generalResidual P (dMatrix P) θβ i))).trans
        (mul_le_mul_of_nonneg_right hM_op (norm_nonneg _))
    have hcfc_sq : ‖CFC.sqrt covMat⁻¹‖ ^ 2 = ‖covMat⁻¹‖ :=
      hcov.inv.posSemidef.l2_opNorm_cfcSqrt_sq
    calc ‖M.toEuclideanLin (WithLp.toLp 2 (generalResidual P (dMatrix P) θβ i))‖ ^ 2
        ≤ ((1 / 2 : ℝ) * ‖CFC.sqrt covMat⁻¹‖ *
            ‖WithLp.toLp 2 (generalResidual P (dMatrix P) θβ i)‖) ^ 2 := hnorm_vec
      _ = (1 / 4 : ℝ) * ‖CFC.sqrt covMat⁻¹‖ ^ 2 *
            ‖WithLp.toLp 2 (generalResidual P (dMatrix P) θβ i)‖ ^ 2 := by ring
      _ = (1 / 4 : ℝ) * ‖covMat⁻¹‖ *
            ‖WithLp.toLp 2 (generalResidual P (dMatrix P) θβ i)‖ ^ 2 := by rw [hcfc_sq]
  have htr_bd : ∀ i : Fin n, (step3Cov P θβ cov i * (P.D i)⁻¹).trace ≤ (p : ℝ) := fun i ↦ by
    rw [step3Cov_def]
    simpa only [Fintype.card_fin] using
      (hD i).trace_inv_mul_transpose_add_inv_mul_inv_le hcov (extractBeta θβ)
  have hsum_bd : ∑ i : Fin n,
      (⟪step3Mean P θβ cov i - P.d i,
          (P.D i)⁻¹.toEuclideanLin (step3Mean P θβ cov i - P.d i)⟫_ℝ +
        (step3Cov P θβ cov i * (P.D i)⁻¹).trace) ≤
      (1 / 4 : ℝ) * ‖(cov : Matrix (Fin m) (Fin m) ℝ)⁻¹‖ *
        (2 * respFrobSq P + 4 * designMatFrobSq P * ‖P.C₀‖ * driftVThetaBeta P θβ) +
        (n : ℝ) * (p : ℝ) := by
    calc ∑ i : Fin n,
          (⟪step3Mean P θβ cov i - P.d i,
              (P.D i)⁻¹.toEuclideanLin (step3Mean P θβ cov i - P.d i)⟫_ℝ +
            (step3Cov P θβ cov i * (P.D i)⁻¹).trace)
        ≤ ∑ i : Fin n,
            ((1 / 4 : ℝ) * ‖(cov : Matrix (Fin m) (Fin m) ℝ)⁻¹‖ *
              ‖WithLp.toLp 2 (generalResidual P (dMatrix P) θβ i)‖ ^ 2 + (p : ℝ)) :=
          Finset.sum_le_sum fun i _ ↦ add_le_add (hmean_bd i) (htr_bd i)
      _ = (1 / 4 : ℝ) * ‖(cov : Matrix (Fin m) (Fin m) ℝ)⁻¹‖ *
            ∑ i : Fin n, ‖WithLp.toLp 2 (generalResidual P (dMatrix P) θβ i)‖ ^ 2 +
            (n : ℝ) * (p : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (1 / 4 : ℝ) * ‖(cov : Matrix (Fin m) (Fin m) ℝ)⁻¹‖ *
            (2 * respFrobSq P + 4 * designMatFrobSq P * ‖P.C₀‖ * driftVThetaBeta P θβ) +
            (n : ℝ) * (p : ℝ) := by
          gcongr
          exact sum_residual_dMatrix_sq_le P hC₀ θβ
  rw [hS_eq]
  linarith

/-- Linear identity relating `step2Rhs P A₀ cov` to `(step2Factor P A₀ cov)ᵀ`. -/
private lemma step2_rhs_linear_factor (P : GeneralEIVRegression m n p q)
    (A₀ : Matrix (Fin n) (Fin p) ℝ) {cov : SymMat m}
    (hcov : (cov : Matrix (Fin m) (Fin m) ℝ).PosDef) :
    let covMat := (cov : Matrix (Fin m) (Fin m) ℝ)
    let vR : EuclideanSpace ℝ (Fin m × Fin n) :=
      WithLp.toLp 2 fun kj : Fin m × Fin n ↦ ∑ j : Fin m, CFC.sqrt covMat⁻¹ kj.1 j * P.R kj.2 j
    ‖vR‖ ^ 2 ≤ ‖covMat⁻¹‖ * respFrobSq P ∧
      WithLp.toLp 2
          (((covMat⁻¹ ⊗ₖ (designMat P A₀)ᵀ) *ᵥ P.R.vec) ∘ vecStackEquiv m q p) =
        (step2Factor P A₀ cov)ᵀ.toEuclideanLin vR := by
  intro covMat vR
  have hR_psd : (CFC.sqrt covMat⁻¹).PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg _)
  have hR_sym : ∀ a b : Fin m, CFC.sqrt covMat⁻¹ a b = CFC.sqrt covMat⁻¹ b a := fun a b ↦
    hR_psd.isHermitian.apply b a
  have hRR : CFC.sqrt covMat⁻¹ * CFC.sqrt covMat⁻¹ = covMat⁻¹ :=
    CFC.sqrt_mul_sqrt_self _ hcov.inv.posSemidef.nonneg
  refine ⟨?_, ?_⟩
  · have hnorm_vR : ‖vR‖ ^ 2 = ∑ i : Fin n,
        ‖(CFC.sqrt covMat⁻¹).toEuclideanLin (WithLp.toLp 2 (P.R i))‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rfl
    have hcfc_sq : ‖CFC.sqrt covMat⁻¹‖ ^ 2 = ‖covMat⁻¹‖ :=
      hcov.inv.posSemidef.l2_opNorm_cfcSqrt_sq
    calc ‖vR‖ ^ 2
        = ∑ i : Fin n, ‖(CFC.sqrt covMat⁻¹).toEuclideanLin (WithLp.toLp 2 (P.R i))‖ ^ 2 :=
          hnorm_vR
      _ ≤ ∑ i : Fin n, (‖CFC.sqrt covMat⁻¹‖ * ‖WithLp.toLp 2 (P.R i)‖) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦
            pow_le_pow_left₀ (norm_nonneg _)
              (norm_toEuclideanLin_le (CFC.sqrt covMat⁻¹) (WithLp.toLp 2 (P.R i))) 2
      _ = ‖CFC.sqrt covMat⁻¹‖ ^ 2 * ∑ i : Fin n, ‖WithLp.toLp 2 (P.R i)‖ ^ 2 := by
          simp_rw [mul_pow, ← Finset.mul_sum]
      _ = ‖covMat⁻¹‖ * respFrobSq P := by
          rw [hcfc_sq, respFrobSq]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [EuclideanSpace.real_norm_sq_eq]
  · ext u
    simp only [step2Factor_def, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Matrix.submatrix_apply, Equiv.refl_apply,
      Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Function.comp_apply, WithLp.ofLp_toLp]
    set k₀ := (vecStackEquiv m q p u).1
    set s₀ := (vecStackEquiv m q p u).2
    symm
    calc ∑ k' : Fin m, ∑ i : Fin n,
          (CFC.sqrt covMat⁻¹ k' k₀ * designMat P A₀ i s₀) *
            ∑ j : Fin m, CFC.sqrt covMat⁻¹ k' j * P.R i j
        = ∑ i : Fin n, ∑ j : Fin m,
            (∑ k' : Fin m, CFC.sqrt covMat⁻¹ k₀ k' * CFC.sqrt covMat⁻¹ k' j) *
              designMat P A₀ i s₀ * P.R i j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k' _ ↦ ?_
          rw [hR_sym k' k₀]
          ring
      _ = ∑ i : Fin n, ∑ j : Fin m,
            (covMat⁻¹ k₀ j * designMat P A₀ i s₀) * P.R i j := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Matrix.mul_apply, hRR]
      _ = ∑ j : Fin m, ∑ i : Fin n,
            (covMat⁻¹ k₀ j * designMat P A₀ i s₀) * P.R.vec (j, i) := by
          rw [Finset.sum_comm]
          rfl

/-- Step 2 conditional drift bound (`main.tex:484–599`): under `step2Kernel P (A₀, cov)`,
`driftVThetaBeta P` is integrable and bounded by
`(respFrobSq P / 4) * ‖cov⁻¹‖ + ⟪c₀, C₀⁻¹ c₀⟫ + m * (p + q) / 2`. -/
private lemma step2_drift_bound (P : GeneralEIVRegression m n p q) (hC₀ : P.C₀.PosDef)
    (A₀ : Matrix (Fin n) (Fin p) ℝ) {cov : SymMat m}
    (hcov : (cov : Matrix (Fin m) (Fin m) ℝ).PosDef) :
    Integrable (driftVThetaBeta P) (step2Kernel P (A₀, cov)) ∧
      ∫ θβ, driftVThetaBeta P θβ ∂(step2Kernel P (A₀, cov)) ≤
        (respFrobSq P / 4) * ‖(cov : Matrix (Fin m) (Fin m) ℝ)⁻¹‖ +
          ⟪P.c₀, P.C₀⁻¹.toEuclideanLin P.c₀⟫_ℝ +
          ((m : ℝ) * (p + q : ℝ) / 2) := by
  have hCn : (step2Cov P A₀ cov).PosDef := posDef_step2Cov P hC₀ A₀ hcov
  have hq_int := integral_inner_toEuclideanLin_multivariateGaussian (step2Mean P A₀ cov) 0
    hCn.posSemidef hC₀.inv.isHermitian.isSymm
  have hfn_eq : driftVThetaBeta P =
      fun θβ ↦ (1 / 2 : ℝ) * ⟪θβ - 0, P.C₀⁻¹.toEuclideanLin (θβ - 0)⟫_ℝ := by
    ext θβ
    simp [driftVThetaBeta_def]
  have hint : Integrable (driftVThetaBeta P) (step2Kernel P (A₀, cov)) := by
    rw [step2Kernel_apply, hfn_eq]
    exact hq_int.1.const_mul (1 / 2 : ℝ)
  refine ⟨hint, ?_⟩
  have hS_eq : ∫ θβ, driftVThetaBeta P θβ ∂(step2Kernel P (A₀, cov)) =
      (1 / 2 : ℝ) *
        (⟪step2Mean P A₀ cov, P.C₀⁻¹.toEuclideanLin (step2Mean P A₀ cov)⟫_ℝ +
          (step2Cov P A₀ cov * P.C₀⁻¹).trace) := by
    rw [step2Kernel_apply, hfn_eq, integral_const_mul]
    congr 1
    simpa only [sub_zero] using hq_int.2
  have hF_gram : step2Cov P A₀ cov =
      ((step2Factor P A₀ cov)ᵀ * step2Factor P A₀ cov + P.C₀⁻¹)⁻¹ := by
    rw [step2Cov_def, step2Factor_transpose_mul_self P A₀ hcov]
  have htr_bd : (step2Cov P A₀ cov * P.C₀⁻¹).trace ≤ (m : ℝ) * (p + q : ℝ) := by
    rw [hF_gram]
    have h1 := hC₀.trace_inv_transpose_mul_add_inv_mul_inv_le (step2Factor P A₀ cov)
    have hcard : (Fintype.card (ThetaBetaIndex m q p) : ℝ) = (m : ℝ) * (p + q : ℝ) := by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      push_cast
      ring
    rwa [hcard] at h1
  obtain ⟨hvR_sq, hw_eq⟩ := step2_rhs_linear_factor P A₀ hcov
  set covMat := (cov : Matrix (Fin m) (Fin m) ℝ)
  set F := step2Factor P A₀ cov
  set vR : EuclideanSpace ℝ (Fin m × Fin n) :=
    WithLp.toLp 2 fun kj : Fin m × Fin n ↦ ∑ j : Fin m, CFC.sqrt covMat⁻¹ kj.1 j * P.R kj.2 j
  have hmean_split : (CFC.sqrt P.C₀⁻¹).toEuclideanLin (step2Mean P A₀ cov) =
      (CFC.sqrt P.C₀⁻¹ * (Fᵀ * F + P.C₀⁻¹)⁻¹ * Fᵀ).toEuclideanLin vR +
        (CFC.sqrt P.C₀⁻¹ * (Fᵀ * F + P.C₀⁻¹)⁻¹ * CFC.sqrt P.C₀⁻¹).toEuclideanLin
          ((CFC.sqrt P.C₀⁻¹).toEuclideanLin P.c₀) := by
    have h1 : (CFC.sqrt P.C₀⁻¹).toEuclideanLin
        ((Fᵀ * F + P.C₀⁻¹)⁻¹.toEuclideanLin (Fᵀ.toEuclideanLin vR)) =
        (CFC.sqrt P.C₀⁻¹ * (Fᵀ * F + P.C₀⁻¹)⁻¹ * Fᵀ).toEuclideanLin vR := by
      simp only [toEuclideanLin_mul_vec, Matrix.mul_assoc]
    have h2 : (CFC.sqrt P.C₀⁻¹).toEuclideanLin
        ((Fᵀ * F + P.C₀⁻¹)⁻¹.toEuclideanLin (P.C₀⁻¹.toEuclideanLin P.c₀)) =
        (CFC.sqrt P.C₀⁻¹ * (Fᵀ * F + P.C₀⁻¹)⁻¹ * CFC.sqrt P.C₀⁻¹).toEuclideanLin
          ((CFC.sqrt P.C₀⁻¹).toEuclideanLin P.c₀) := by
      have hsq : P.C₀⁻¹.toEuclideanLin P.c₀ =
          (CFC.sqrt P.C₀⁻¹).toEuclideanLin ((CFC.sqrt P.C₀⁻¹).toEuclideanLin P.c₀) := by
        rw [← toEuclideanLin_mul_vec, CFC.sqrt_mul_sqrt_self P.C₀⁻¹ hC₀.inv.posSemidef.nonneg]
      rw [hsq, ← toEuclideanLin_mul_vec, ← toEuclideanLin_mul_vec, Matrix.mul_assoc]
    rw [step2Mean_def, step2Rhs_def, hw_eq, map_add, map_add, hF_gram, h1, h2]
  have hp1_bd : ‖(CFC.sqrt P.C₀⁻¹ * (Fᵀ * F + P.C₀⁻¹)⁻¹ * Fᵀ).toEuclideanLin vR‖ ^ 2 ≤
      (1 / 4 : ℝ) * ‖covMat⁻¹‖ * respFrobSq P := by
    have hop := hC₀.l2_opNorm_cfcSqrt_inv_mul_inv_transpose_mul_add_inv_mul_transpose_le F
    have hle : ‖(CFC.sqrt P.C₀⁻¹ * (Fᵀ * F + P.C₀⁻¹)⁻¹ * Fᵀ).toEuclideanLin vR‖ ^ 2 ≤
        ((1 / 2 : ℝ) * ‖vR‖) ^ 2 := by
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      exact (norm_toEuclideanLin_le (CFC.sqrt P.C₀⁻¹ * (Fᵀ * F + P.C₀⁻¹)⁻¹ * Fᵀ) vR).trans
        (mul_le_mul_of_nonneg_right hop (norm_nonneg _))
    calc ‖(CFC.sqrt P.C₀⁻¹ * (Fᵀ * F + P.C₀⁻¹)⁻¹ * Fᵀ).toEuclideanLin vR‖ ^ 2
        ≤ (1 / 4 : ℝ) * ‖vR‖ ^ 2 := by linarith
      _ ≤ (1 / 4 : ℝ) * (‖covMat⁻¹‖ * respFrobSq P) := by gcongr
      _ = (1 / 4 : ℝ) * ‖covMat⁻¹‖ * respFrobSq P := by ring
  have hp2_bd : ‖(CFC.sqrt P.C₀⁻¹ * (Fᵀ * F + P.C₀⁻¹)⁻¹ * CFC.sqrt P.C₀⁻¹).toEuclideanLin
      ((CFC.sqrt P.C₀⁻¹).toEuclideanLin P.c₀)‖ ^ 2 ≤ ⟪P.c₀, P.C₀⁻¹.toEuclideanLin P.c₀⟫_ℝ := by
    have hop := hC₀.l2_opNorm_cfcSqrt_inv_mul_inv_transpose_mul_add_inv_mul_cfcSqrt_le F
    have hle : ‖(CFC.sqrt P.C₀⁻¹ * (Fᵀ * F + P.C₀⁻¹)⁻¹ * CFC.sqrt P.C₀⁻¹).toEuclideanLin
        ((CFC.sqrt P.C₀⁻¹).toEuclideanLin P.c₀)‖ ^ 2 ≤
        (1 * ‖(CFC.sqrt P.C₀⁻¹).toEuclideanLin P.c₀‖) ^ 2 := by
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      exact (norm_toEuclideanLin_le
        (CFC.sqrt P.C₀⁻¹ * (Fᵀ * F + P.C₀⁻¹)⁻¹ * CFC.sqrt P.C₀⁻¹)
        ((CFC.sqrt P.C₀⁻¹).toEuclideanLin P.c₀)).trans
        (mul_le_mul_of_nonneg_right hop (norm_nonneg _))
    have hsq := norm_toEuclideanLin_cfcSqrt_sq hC₀.inv.posSemidef P.c₀
    linarith
  have hmean_bd : (1 / 2 : ℝ) * ⟪step2Mean P A₀ cov, P.C₀⁻¹.toEuclideanLin (step2Mean P A₀ cov)⟫_ℝ ≤
      (1 / 4 : ℝ) * ‖covMat⁻¹‖ * respFrobSq P + ⟪P.c₀, P.C₀⁻¹.toEuclideanLin P.c₀⟫_ℝ := by
    rw [← norm_toEuclideanLin_cfcSqrt_sq hC₀.inv.posSemidef, hmean_split]
    have hsq_add : ∀ a b : EuclideanSpace ℝ (ThetaBetaIndex m q p),
        ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := fun a b ↦ by
      have htri : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
      have h1 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
    have h1 := hsq_add
      ((CFC.sqrt P.C₀⁻¹ * (Fᵀ * F + P.C₀⁻¹)⁻¹ * Fᵀ).toEuclideanLin vR)
      ((CFC.sqrt P.C₀⁻¹ * (Fᵀ * F + P.C₀⁻¹)⁻¹ * CFC.sqrt P.C₀⁻¹).toEuclideanLin
        ((CFC.sqrt P.C₀⁻¹).toEuclideanLin P.c₀))
    linarith
  rw [hS_eq]
  linarith

/-- Iterated step 2 + 3 expectation bound (`main.tex:593–621`): for `cov.PosDef`,
`∫⁻ θβ', ∫⁻ A', ENNReal.ofReal (driftV P (A', θβ')) ∂(step3Kernel P (θβ', cov))
    ∂(step2Kernel P (A₀, cov)) ≤ ENNReal.ofReal (c₀ + c₁ * ‖cov⁻¹‖ + c₂ * ‖cov⁻¹‖ ^ 2)`. -/
private lemma step23_lintegral_driftV_le (P : GeneralEIVRegression m n p q)
    (hC₀ : P.C₀.PosDef) (hD : ∀ i, (P.D i).PosDef)
    (A₀ : Matrix (Fin n) (Fin p) ℝ) {cov : SymMat m}
    (hcov : (cov : Matrix (Fin m) (Fin m) ℝ).PosDef) :
    let covMat := (cov : Matrix (Fin m) (Fin m) ℝ)
    let K₀ : ℝ := (n : ℝ) * (p : ℝ) / 2 +
      ⟪P.c₀, P.C₀⁻¹.toEuclideanLin P.c₀⟫_ℝ + (m : ℝ) * (p + q : ℝ) / 2
    let K₁ : ℝ := respFrobSq P / 2 +
      ((1 / 2 : ℝ) * designMatFrobSq P * ‖P.C₀‖) *
        (⟪P.c₀, P.C₀⁻¹.toEuclideanLin P.c₀⟫_ℝ + (m : ℝ) * (p + q : ℝ) / 2)
    let K₂ : ℝ := ((1 / 2 : ℝ) * designMatFrobSq P * ‖P.C₀‖) * (respFrobSq P / 4)
    ∫⁻ θβ', ∫⁻ A', ENNReal.ofReal (driftV P (A', θβ'))
        ∂(step3Kernel P (θβ', cov)) ∂(step2Kernel P (A₀, cov)) ≤
      ENNReal.ofReal (K₀ + K₁ * ‖covMat⁻¹‖ + K₂ * ‖covMat⁻¹‖ ^ 2) := by
  intro covMat K₀ K₁ K₂
  have h3_eq : ∀ θβ' : EuclideanSpace ℝ (ThetaBetaIndex m q p),
      ∫⁻ A', ENNReal.ofReal (driftV P (A', θβ')) ∂(step3Kernel P (θβ', cov)) ≤
        ENNReal.ofReal
          ((1 / 4 : ℝ) * ‖covMat⁻¹‖ * respFrobSq P + (n : ℝ) * (p : ℝ) / 2 +
            (1 + ((1 / 2 : ℝ) * designMatFrobSq P * ‖P.C₀‖) * ‖covMat⁻¹‖) *
              driftVThetaBeta P θβ') := fun θβ' ↦ by
    obtain ⟨hintA, hbdA⟩ := step3_drift_bound P hC₀ hD θβ' hcov
    have hint_V : Integrable (fun A' ↦ driftV P (A', θβ')) (step3Kernel P (θβ', cov)) :=
      hintA.add (integrable_const (driftVThetaBeta P θβ'))
    have hV_nn : ∀ A', 0 ≤ driftV P (A', θβ') := fun A' ↦ driftV_nonneg P hC₀ hD (A', θβ')
    rw [← ofReal_integral_eq_lintegral_ofReal hint_V (Eventually.of_forall hV_nn)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hint_eq : ∫ A', driftV P (A', θβ') ∂(step3Kernel P (θβ', cov)) =
        (∫ A', driftVA P A' ∂(step3Kernel P (θβ', cov))) + driftVThetaBeta P θβ' := by
      simp only [driftV]
      rw [integral_add hintA (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
        one_mul]
    rw [hint_eq]
    linarith
  have h2_bd :
      ∫⁻ θβ', ENNReal.ofReal
          ((1 / 4 : ℝ) * ‖covMat⁻¹‖ * respFrobSq P + (n : ℝ) * (p : ℝ) / 2 +
            (1 + ((1 / 2 : ℝ) * designMatFrobSq P * ‖P.C₀‖) * ‖covMat⁻¹‖) *
              driftVThetaBeta P θβ')
          ∂(step2Kernel P (A₀, cov)) ≤
        ENNReal.ofReal (K₀ + K₁ * ‖covMat⁻¹‖ + K₂ * ‖covMat⁻¹‖ ^ 2) := by
    obtain ⟨hintθβ, hbdθβ⟩ := step2_drift_bound P hC₀ A₀ hcov
    set C_slope : ℝ := 1 + ((1 / 2 : ℝ) * designMatFrobSq P * ‖P.C₀‖) * ‖covMat⁻¹‖
    set C_add : ℝ := (1 / 4 : ℝ) * ‖covMat⁻¹‖ * respFrobSq P + (n : ℝ) * (p : ℝ) / 2
    have hC_slope_nn : 0 ≤ C_slope := by
      have h1 := designMatFrobSq_nonneg P
      positivity
    have hint_fn : Integrable (fun θβ' ↦ C_add + C_slope * driftVThetaBeta P θβ')
        (step2Kernel P (A₀, cov)) :=
      (integrable_const C_add).add (hintθβ.const_mul C_slope)
    have hfn_nn : ∀ θβ', 0 ≤ C_add + C_slope * driftVThetaBeta P θβ' := fun θβ' ↦ by
      have h1 := respFrobSq_nonneg P
      have h2 := driftVThetaBeta_nonneg P hC₀ θβ'
      positivity
    rw [← ofReal_integral_eq_lintegral_ofReal hint_fn (Eventually.of_forall hfn_nn)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_add (integrable_const C_add) (hintθβ.const_mul C_slope), integral_const,
      probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
    have hmul : C_slope * ∫ θβ', driftVThetaBeta P θβ' ∂(step2Kernel P (A₀, cov)) ≤
        C_slope * ((respFrobSq P / 4) * ‖covMat⁻¹‖ +
          ⟪P.c₀, P.C₀⁻¹.toEuclideanLin P.c₀⟫_ℝ + ((m : ℝ) * (p + q : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_left hbdθβ hC_slope_nn
    dsimp only [K₀, K₁, K₂, C_add, C_slope] at hmul ⊢
    linarith
  exact (lintegral_mono h3_eq).trans h2_bd

private lemma lintegral_gibbsKernel0_fst (P : GeneralEIVRegression m n p q)
    (hB₀ : P.B₀.PosDef) (ha₀ : (m : ℝ) - 1 < (n : ℝ) + P.a₀)
    {f : EIVFirstCoord n p m q → ℝ≥0∞} (hf : Measurable f)
    (x : EIVFirstCoord n p m q) :
    ∫⁻ z, f z.1 ∂(gibbsKernel0 P x) =
      ∫⁻ cov, ∫⁻ θβ', ∫⁻ A', f (A', θβ')
          ∂(step3Kernel P (θβ', cov)) ∂(step2Kernel P (x.1, cov)) ∂(step1Kernel P x) := by
  have := isMarkovKernel_step1Kernel P hB₀ ha₀
  have h1 : Measurable fun z : EIVSpace n p m q ↦ f z.1 := hf.comp measurable_fst
  have h2 : Measurable fun z : EIVSpace n p m q ↦
      ∫⁻ z', f z'.1 ∂(updateAKernel P z) :=
    h1.lintegral_kernel
  rw [gibbsKernel0_def, Kernel.comp_assoc, Kernel.lintegral_comp _ _ _ h1]
  have h2' : (fun z : EIVSpace n p m q ↦ ∫⁻ z', f z'.1 ∂(updateAKernel P z)) =
      fun z ↦ ∫⁻ A', f (A', z.1.2) ∂(step3Kernel P (z.1.2, z.2)) := by
    ext z
    exact lintegral_updateAKernel P z h1
  have h3 : Measurable fun z : EIVSpace n p m q ↦
      ∫⁻ A', f (A', z.1.2) ∂(step3Kernel P (z.1.2, z.2)) :=
    h2' ▸ h2
  simp_rw [h2']
  rw [Kernel.lintegral_comp _ _ _ h3, updateCovKernel0_def,
    Kernel.lintegral_id_prod h3.lintegral_kernel]
  refine lintegral_congr fun cov ↦ ?_
  exact lintegral_updateThetaBetaKernel P (x, cov) h3

/-- Uniform Foster–Lyapunov drift constant `L ≥ 0` for `gibbsKernel0 P` and `driftV P`. -/
def generalDriftBound (P : GeneralEIVRegression m n p q) : ℝ :=
  let ν : ℝ := (n : ℝ) + P.a₀
  let K₀ : ℝ := (n : ℝ) * (p : ℝ) / 2 +
    ⟪P.c₀, P.C₀⁻¹.toEuclideanLin P.c₀⟫_ℝ + (m : ℝ) * (p + q : ℝ) / 2
  let K₁ : ℝ := respFrobSq P / 2 +
    ((1 / 2 : ℝ) * designMatFrobSq P * ‖P.C₀‖) *
      (⟪P.c₀, P.C₀⁻¹.toEuclideanLin P.c₀⟫_ℝ + (m : ℝ) * (p + q : ℝ) / 2)
  let K₂ : ℝ := ((1 / 2 : ℝ) * designMatFrobSq P * ‖P.C₀‖) * (respFrobSq P / 4)
  K₀ + K₁ * (ν * P.B₀⁻¹.trace) + K₂ * (ν * (ν + 2) * P.B₀⁻¹.trace ^ 2)

theorem generalDriftBound_def (P : GeneralEIVRegression m n p q) :
    generalDriftBound P =
      let ν : ℝ := (n : ℝ) + P.a₀
      let K₀ : ℝ := (n : ℝ) * (p : ℝ) / 2 +
        ⟪P.c₀, P.C₀⁻¹.toEuclideanLin P.c₀⟫_ℝ + (m : ℝ) * (p + q : ℝ) / 2
      let K₁ : ℝ := respFrobSq P / 2 +
        ((1 / 2 : ℝ) * designMatFrobSq P * ‖P.C₀‖) *
          (⟪P.c₀, P.C₀⁻¹.toEuclideanLin P.c₀⟫_ℝ + (m : ℝ) * (p + q : ℝ) / 2)
      let K₂ : ℝ := ((1 / 2 : ℝ) * designMatFrobSq P * ‖P.C₀‖) * (respFrobSq P / 4)
      K₀ + K₁ * (ν * P.B₀⁻¹.trace) + K₂ * (ν * (ν + 2) * P.B₀⁻¹.trace ^ 2) := rfl

theorem generalDriftBound_nonneg (P : GeneralEIVRegression m n p q)
    (hB₀ : P.B₀.PosDef) (hC₀ : P.C₀.PosDef) (ha₀ : (m : ℝ) - 1 < (n : ℝ) + P.a₀) :
    0 ≤ generalDriftBound P := by
  have hc_inn : 0 ≤ ⟪P.c₀, P.C₀⁻¹.toEuclideanLin P.c₀⟫_ℝ :=
    inner_toEuclideanLin_nonneg_of_posSemidef hC₀.inv.posSemidef P.c₀
  have hBtr : 0 ≤ P.B₀⁻¹.trace := hB₀.inv.posSemidef.trace_nonneg
  have h1 := respFrobSq_nonneg P
  have h2 := designMatFrobSq_nonneg P
  rcases eq_or_ne m 0 with rfl | hm0
  · have htr0 : P.B₀⁻¹.trace = 0 := by simp [Matrix.trace]
    dsimp only [generalDriftBound]
    rw [htr0, mul_zero, sq, zero_mul, mul_zero, mul_zero, mul_zero, add_zero, add_zero]
    simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
    have hnp : 0 ≤ (n : ℝ) * (p : ℝ) / 2 := by positivity
    linarith
  · have hν : 0 ≤ (n : ℝ) + P.a₀ := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
      linarith
    dsimp only [generalDriftBound]
    positivity

/-- **Foster–Lyapunov drift condition** (`γ = 0`, `K = generalDriftBound P`) for the
de-initialized Gibbs kernel `gibbsKernel0 P` and `driftV P` (`main.tex:657–662`). -/
theorem isHairerMattinglyDrift_gibbsKernel0 (P : GeneralEIVRegression m n p q)
    (hB₀ : P.B₀.PosDef) (hC₀ : P.C₀.PosDef) (hD : ∀ i, (P.D i).PosDef)
    (ha₀ : (m : ℝ) - 1 < (n : ℝ) + P.a₀) :
    ∀ x : EIVFirstCoord n p m q,
      Integrable (fun z : EIVSpace n p m q ↦ driftV P z.1) (gibbsKernel0 P x) ∧
        ∫ z : EIVSpace n p m q, driftV P z.1 ∂(gibbsKernel0 P x) ≤ generalDriftBound P := by
  intro x
  set S := step1Scale P x
  have hS : S.PosDef := posDef_step1Scale P hB₀ x
  set ν : ℝ := (n : ℝ) + P.a₀
  set K₀ : ℝ := (n : ℝ) * (p : ℝ) / 2 +
    ⟪P.c₀, P.C₀⁻¹.toEuclideanLin P.c₀⟫_ℝ + (m : ℝ) * (p + q : ℝ) / 2
  set K₁ : ℝ := respFrobSq P / 2 +
    ((1 / 2 : ℝ) * designMatFrobSq P * ‖P.C₀‖) *
      (⟪P.c₀, P.C₀⁻¹.toEuclideanLin P.c₀⟫_ℝ + (m : ℝ) * (p + q : ℝ) / 2)
  set K₂ : ℝ := ((1 / 2 : ℝ) * designMatFrobSq P * ‖P.C₀‖) * (respFrobSq P / 4)
  have hc_inn : 0 ≤ ⟪P.c₀, P.C₀⁻¹.toEuclideanLin P.c₀⟫_ℝ :=
    inner_toEuclideanLin_nonneg_of_posSemidef hC₀.inv.posSemidef P.c₀
  have hK₀_nn : 0 ≤ K₀ := by positivity
  have hK₁_nn : 0 ≤ K₁ := by
    have h1 := respFrobSq_nonneg P
    have h2 := designMatFrobSq_nonneg P
    positivity
  have hK₂_nn : 0 ≤ K₂ := by
    have h1 := respFrobSq_nonneg P
    have h2 := designMatFrobSq_nonneg P
    positivity
  have hprob : IsProbabilityMeasure (step1Kernel P x) := by
    rw [step1Kernel_apply]
    exact isProbabilityMeasure_inverseWishartMeasure hS ha₀
  obtain ⟨hint1, hbd1⟩ := integral_l2_opNorm_inv_inverseWishartMeasure_le hS ha₀
  obtain ⟨hint2, hbd2⟩ := integral_l2_opNorm_inv_sq_inverseWishartMeasure_le hS ha₀
  have htr_le : S⁻¹.trace ≤ P.B₀⁻¹.trace :=
    trace_le_trace_of_le (hB₀.inv_le_inv (le_step1Scale P x))
  have hBtr_nn : 0 ≤ P.B₀⁻¹.trace := hB₀.inv.posSemidef.trace_nonneg
  have hStr_nn : 0 ≤ S⁻¹.trace := hS.inv.posSemidef.trace_nonneg
  have hbd1' : ∫ B : SymMat m, ‖(B : Matrix (Fin m) (Fin m) ℝ)⁻¹‖ ∂(step1Kernel P x) ≤
      ν * P.B₀⁻¹.trace := by
    rw [step1Kernel_apply]
    rcases eq_or_ne m 0 with rfl | hm0
    · have hzero : ∫ B : SymMat 0, ‖(B : Matrix (Fin 0) (Fin 0) ℝ)⁻¹‖
          ∂inverseWishartMeasure ν S = 0 := by
        refine integral_eq_zero_of_ae (Eventually.of_forall fun B ↦ ?_)
        simp [Subsingleton.elim (B : Matrix (Fin 0) (Fin 0) ℝ)⁻¹ 0]
      rw [hzero]
      simp [Matrix.trace]
    · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
      exact hbd1.trans (mul_le_mul_of_nonneg_left htr_le (by linarith))
  have hbd2' : ∫ B : SymMat m, ‖(B : Matrix (Fin m) (Fin m) ℝ)⁻¹‖ ^ 2 ∂(step1Kernel P x) ≤
      ν * (ν + 2) * P.B₀⁻¹.trace ^ 2 := by
    rw [step1Kernel_apply]
    rcases eq_or_ne m 0 with rfl | hm0
    · have hzero : ∫ B : SymMat 0, ‖(B : Matrix (Fin 0) (Fin 0) ℝ)⁻¹‖ ^ 2
          ∂inverseWishartMeasure ν S = 0 := by
        refine integral_eq_zero_of_ae (Eventually.of_forall fun B ↦ ?_)
        simp [Subsingleton.elim (B : Matrix (Fin 0) (Fin 0) ℝ)⁻¹ 0]
      rw [hzero]
      simp [Matrix.trace]
    · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
      have hν_nn : 0 ≤ ν := by linarith
      calc ∫ B : SymMat m, ‖(B : Matrix (Fin m) (Fin m) ℝ)⁻¹‖ ^ 2
            ∂inverseWishartMeasure ν S
          ≤ ν * (ν + 2) * S⁻¹.trace ^ 2 := hbd2
        _ ≤ ν * (ν + 2) * P.B₀⁻¹.trace ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hStr_nn htr_le 2)
              (mul_nonneg hν_nn (by linarith))
  have hint1' : Integrable (fun B : SymMat m ↦ ‖(B : Matrix (Fin m) (Fin m) ℝ)⁻¹‖)
      (step1Kernel P x) := by
    simpa only [step1Kernel_apply] using hint1
  have hint2' : Integrable (fun B : SymMat m ↦ ‖(B : Matrix (Fin m) (Fin m) ℝ)⁻¹‖ ^ 2)
      (step1Kernel P x) := by
    simpa only [step1Kernel_apply] using hint2
  have hint01 : Integrable (fun B : SymMat m ↦
      K₀ + K₁ * ‖(B : Matrix (Fin m) (Fin m) ℝ)⁻¹‖) (step1Kernel P x) :=
    (integrable_const K₀).add (hint1'.const_mul K₁)
  have hint2'' : Integrable (fun B : SymMat m ↦
      K₂ * ‖(B : Matrix (Fin m) (Fin m) ℝ)⁻¹‖ ^ 2) (step1Kernel P x) :=
    hint2'.const_mul K₂
  have hcomb_int : Integrable (fun B : SymMat m ↦
      K₀ + K₁ * ‖(B : Matrix (Fin m) (Fin m) ℝ)⁻¹‖ +
        K₂ * ‖(B : Matrix (Fin m) (Fin m) ℝ)⁻¹‖ ^ 2) (step1Kernel P x) :=
    hint01.add hint2''
  have hcomb_nn : ∀ B : SymMat m, 0 ≤ K₀ + K₁ * ‖(B : Matrix (Fin m) (Fin m) ℝ)⁻¹‖ +
      K₂ * ‖(B : Matrix (Fin m) (Fin m) ℝ)⁻¹‖ ^ 2 := fun B ↦ by positivity
  have hlint_bd :
      ∫⁻ z : EIVSpace n p m q, ENNReal.ofReal (driftV P z.1) ∂(gibbsKernel0 P x) ≤
        ENNReal.ofReal (generalDriftBound P) := by
    rw [lintegral_gibbsKernel0_fst P hB₀ ha₀
      (f := fun y : EIVFirstCoord n p m q ↦ ENNReal.ofReal (driftV P y))
      ((ENNReal.measurable_ofReal).comp (measurable_driftV P)) x]
    have hae : (fun cov : SymMat m ↦
        ∫⁻ θβ', ∫⁻ A', ENNReal.ofReal (driftV P (A', θβ'))
          ∂(step3Kernel P (θβ', cov)) ∂(step2Kernel P (x.1, cov))) ≤ᵐ[step1Kernel P x]
        fun cov : SymMat m ↦
          ENNReal.ofReal (K₀ + K₁ * ‖(cov : Matrix (Fin m) (Fin m) ℝ)⁻¹‖ +
            K₂ * ‖(cov : Matrix (Fin m) (Fin m) ℝ)⁻¹‖ ^ 2) := by
      filter_upwards [ae_posDef_inverseWishartMeasure ν S] with cov hcov
      exact step23_lintegral_driftV_le P hC₀ hD x.1 hcov
    calc ∫⁻ cov, ∫⁻ θβ', ∫⁻ A', ENNReal.ofReal (driftV P (A', θβ'))
            ∂(step3Kernel P (θβ', cov)) ∂(step2Kernel P (x.1, cov)) ∂(step1Kernel P x)
        ≤ ∫⁻ cov : SymMat m, ENNReal.ofReal (K₀ + K₁ * ‖(cov : Matrix (Fin m) (Fin m) ℝ)⁻¹‖ +
            K₂ * ‖(cov : Matrix (Fin m) (Fin m) ℝ)⁻¹‖ ^ 2) ∂(step1Kernel P x) :=
          lintegral_mono_ae hae
      _ = ENNReal.ofReal (∫ cov : SymMat m,
            (K₀ + K₁ * ‖(cov : Matrix (Fin m) (Fin m) ℝ)⁻¹‖ +
              K₂ * ‖(cov : Matrix (Fin m) (Fin m) ℝ)⁻¹‖ ^ 2) ∂(step1Kernel P x)) := by
          rw [ofReal_integral_eq_lintegral_ofReal hcomb_int (Eventually.of_forall hcomb_nn)]
      _ ≤ ENNReal.ofReal (generalDriftBound P) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [integral_add hint01 hint2'',
            integral_add (integrable_const K₀) (hint1'.const_mul K₁),
            integral_const, probReal_univ, smul_eq_mul, one_mul,
            integral_const_mul, integral_const_mul]
          have hgoal_eq : generalDriftBound P =
              K₀ + K₁ * (ν * P.B₀⁻¹.trace) + K₂ * (ν * (ν + 2) * P.B₀⁻¹.trace ^ 2) := rfl
          rw [hgoal_eq]
          gcongr
  have hint_V : Integrable (fun z : EIVSpace n p m q ↦ driftV P z.1) (gibbsKernel0 P x) := by
    refine ⟨((measurable_driftV P).comp measurable_fst).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : (fun z : EIVSpace n p m q ↦ ‖driftV P z.1‖ₑ) =
        fun z ↦ ENNReal.ofReal (driftV P z.1) := by
      ext z
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (driftV_nonneg P hC₀ hD z.1)]
    rw [heq]
    exact lt_of_le_of_lt hlint_bd ENNReal.ofReal_lt_top
  refine ⟨hint_V, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint_V
    (Eventually.of_forall fun z ↦ driftV_nonneg P hC₀ hD z.1)] at hlint_bd
  exact (ENNReal.ofReal_le_ofReal_iff (generalDriftBound_nonneg P hB₀ hC₀ ha₀)).mp hlint_bd

end DriftCondition

end Papers.arxiv_2209_08301
