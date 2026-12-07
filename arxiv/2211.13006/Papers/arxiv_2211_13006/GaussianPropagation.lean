module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangming Meng, Yoshiyuki Kabashima,
   "Quantized Compressed Sensing with Score-based Generative Models", arXiv:2211.13006 (v4),
   https://arxiv.org/abs/2211.13006. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_13006.Models
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Affine

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gaussian Noise Propagation and Interval Quantization Probabilities

This module formalizes the effective Gaussian noise propagation `ñ = n + β A w`, its diagonal
covariance factorization and component-wise independence under row-orthogonality of `A`, and the
exact interval quantization probability formula in terms of the standard normal cumulative
distribution function `Φ`.

## Main declarations

* `Papers.arxiv_2211_13006.effectiveNoiseVar` and `effectiveNoiseStd`: effective per-measurement
  noise variance `σ² + β² ‖a_m‖₂²` and standard deviation `√(σ² + β² ‖a_m‖₂²)`.
* `Papers.arxiv_2211_13006.effectiveNoiseCov`: effective multivariate noise covariance matrix
  `σ² I_M + β² A Aᵀ`.
* `Papers.arxiv_2211_13006.effectiveNoise_hasLaw`: Gaussian law `N(0, σ² I_M + β² A Aᵀ)` of
  `ñ = n + β A w`.
* `Papers.arxiv_2211_13006.effectiveNoise_coord_iIndepFun` and `effectiveNoise_coord_hasLaw`:
  mutual independence and marginal Gaussian laws `N(0, σ² + β² ‖a_m‖₂²)` of the coordinates of `ñ`
  when `A` is row-orthogonal.
* `Papers.arxiv_2211_13006.stdNormCDF`, `uTilde`, `lTilde`, and
  `gaussianIntervalProb_eq_cdf_sub`: extended standard normal CDF `Φ` and exact interval
  probability `ℙ(l ≤ ẑ + ñ_m < u) = Φ(-ũ) - Φ(-l̃)`.

## Source correspondence

* `iclr2023_conference.tex` (`arXiv:2211.13006v4`):
  Appendix C (`iclr2023_conference.tex:510-552`, eqs. (27)–(36)) and Appendix D
  (`iclr2023_conference.tex:555-575`, eqs. (37)–(40)).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Real Matrix Set
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2211_13006

section EffectiveNoise

/-- Effective noise variance `σ² + β² ‖a‖₂²` along a measurement row vector `a`. -/
noncomputable def effectiveNoiseVar {N : Type*} [Fintype N] (β σ : ℝ)
    (a : EuclideanSpace ℝ N) : ℝ :=
  σ ^ 2 + β ^ 2 * ‖a‖ ^ 2

/-- Unfolding lemma for `effectiveNoiseVar`. -/
theorem effectiveNoiseVar_def {N : Type*} [Fintype N] (β σ : ℝ) (a : EuclideanSpace ℝ N) :
    effectiveNoiseVar β σ a = σ ^ 2 + β ^ 2 * ‖a‖ ^ 2 := by
  rfl

/-- Effective noise standard deviation `√(σ² + β² ‖a‖₂²)` along a measurement row vector `a`. -/
noncomputable def effectiveNoiseStd {N : Type*} [Fintype N] (β σ : ℝ)
    (a : EuclideanSpace ℝ N) : ℝ :=
  Real.sqrt (effectiveNoiseVar β σ a)

/-- Unfolding lemma for `effectiveNoiseStd`. -/
theorem effectiveNoiseStd_def {N : Type*} [Fintype N] (β σ : ℝ) (a : EuclideanSpace ℝ N) :
    effectiveNoiseStd β σ a = Real.sqrt (effectiveNoiseVar β σ a) := by
  rfl

/-- `effectiveNoiseVar` is always nonnegative. -/
theorem effectiveNoiseVar_nonneg {N : Type*} [Fintype N] (β σ : ℝ) (a : EuclideanSpace ℝ N) :
    0 ≤ effectiveNoiseVar β σ a := by
  rw [effectiveNoiseVar_def]
  positivity

/-- For nonzero observation noise `σ ≠ 0`, `effectiveNoiseVar` is strictly positive. -/
theorem effectiveNoiseVar_pos {N : Type*} [Fintype N] (β : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (a : EuclideanSpace ℝ N) : 0 < effectiveNoiseVar β σ a := by
  rw [effectiveNoiseVar_def]
  have h1 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have h2 : 0 ≤ β ^ 2 * ‖a‖ ^ 2 := by positivity
  linarith

/-- For nonzero observation noise `σ ≠ 0`, `effectiveNoiseStd` is strictly positive. -/
theorem effectiveNoiseStd_pos {N : Type*} [Fintype N] (β : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (a : EuclideanSpace ℝ N) : 0 < effectiveNoiseStd β σ a :=
  Real.sqrt_pos.mpr (effectiveNoiseVar_pos β hσ a)

/-- For nonzero prior scale `β ≠ 0` and nonzero row vector `a ≠ 0`, `effectiveNoiseVar` is
strictly positive (including the noiseless case `σ = 0`). -/
theorem effectiveNoiseVar_pos_of_row_ne_zero {N : Type*} [Fintype N] {β : ℝ} (hβ : β ≠ 0)
    (σ : ℝ) {a : EuclideanSpace ℝ N} (ha : a ≠ 0) :
    0 < effectiveNoiseVar β σ a := by
  rw [effectiveNoiseVar_def]
  have h1 : 0 ≤ σ ^ 2 := sq_nonneg σ
  have h2 : 0 < β ^ 2 * ‖a‖ ^ 2 :=
    mul_pos (sq_pos_of_ne_zero hβ) (sq_pos_of_pos (norm_pos_iff.mpr ha))
  linarith

/-- Whenever `effectiveNoiseVar` is strictly positive, `effectiveNoiseStd` is strictly
positive. -/
theorem effectiveNoiseStd_pos_of_var_pos {N : Type*} [Fintype N] {β σ : ℝ}
    {a : EuclideanSpace ℝ N} (hvar : 0 < effectiveNoiseVar β σ a) :
    0 < effectiveNoiseStd β σ a :=
  Real.sqrt_pos.mpr hvar

/-- Squaring `effectiveNoiseStd` recovers `effectiveNoiseVar`. -/
@[simp]
theorem effectiveNoiseStd_sq {N : Type*} [Fintype N] (β σ : ℝ) (a : EuclideanSpace ℝ N) :
    (effectiveNoiseStd β σ a) ^ 2 = effectiveNoiseVar β σ a :=
  Real.sq_sqrt (effectiveNoiseVar_nonneg β σ a)

/-- Nonnegative-real wrapper for `effectiveNoiseVar`. -/
noncomputable def effectiveNoiseVarNNReal {N : Type*} [Fintype N] (β σ : ℝ)
    (a : EuclideanSpace ℝ N) : ℝ≥0 :=
  ⟨effectiveNoiseVar β σ a, effectiveNoiseVar_nonneg β σ a⟩

@[simp]
theorem coe_effectiveNoiseVarNNReal {N : Type*} [Fintype N] (β σ : ℝ)
    (a : EuclideanSpace ℝ N) :
    (effectiveNoiseVarNNReal β σ a : ℝ) = effectiveNoiseVar β σ a := by
  rfl

/-- Effective noise covariance matrix `σ² I_M + β² A Aᵀ` of `ñ = n + β A w`. -/
noncomputable def effectiveNoiseCov {M N : Type*} [Fintype N] [DecidableEq M]
    (β σ : ℝ) (A : Matrix M N ℝ) : Matrix M M ℝ :=
  σ ^ 2 • (1 : Matrix M M ℝ) + β ^ 2 • (A * Aᵀ)

/-- Unfolding lemma for `effectiveNoiseCov`. -/
theorem effectiveNoiseCov_def {M N : Type*} [Fintype N] [DecidableEq M]
    (β σ : ℝ) (A : Matrix M N ℝ) :
    effectiveNoiseCov β σ A = σ ^ 2 • (1 : Matrix M M ℝ) + β ^ 2 • (A * Aᵀ) := by
  rfl

private theorem mul_transpose_posSemidef {M N : Type*} [Finite M] [Fintype N]
    (A : Matrix M N ℝ) : (A * Aᵀ).PosSemidef := by
  let _ := Fintype.ofFinite M
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; simp [Matrix.mul_apply, mul_comm], fun x ↦ ?_⟩
  simp only [star_trivial]
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  exact Finset.sum_nonneg fun n _ ↦ mul_self_nonneg _

/-- The effective noise covariance matrix `σ² I_M + β² A Aᵀ` is always positive semidefinite. -/
theorem effectiveNoiseCov_posSemidef {M N : Type*} [Finite M] [Fintype N] [DecidableEq M]
    (β σ : ℝ) (A : Matrix M N ℝ) :
    (effectiveNoiseCov β σ A).PosSemidef := by
  rw [effectiveNoiseCov_def]
  exact (Matrix.PosSemidef.one.smul (sq_nonneg σ)).add
    ((mul_transpose_posSemidef A).smul (sq_nonneg β))

/-- For nonzero observation noise `σ ≠ 0`, `σ² I_M + β² A Aᵀ` is positive definite. -/
theorem effectiveNoiseCov_posDef {M N : Type*} [Finite M] [Fintype N] [DecidableEq M]
    (β : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (A : Matrix M N ℝ) :
    (effectiveNoiseCov β σ A).PosDef := by
  rw [effectiveNoiseCov_def]
  exact (Matrix.PosDef.one.smul (sq_pos_of_ne_zero hσ)).add_posSemidef
    ((mul_transpose_posSemidef A).smul (sq_nonneg β))

/-- Diagonal entry `(m, m)` of `effectiveNoiseCov β σ A` equals
`effectiveNoiseVar β σ (rowVec A m)`. -/
@[simp]
theorem effectiveNoiseCov_diag {M N : Type*} [Fintype N] [DecidableEq M]
    (β σ : ℝ) (A : Matrix M N ℝ) (m : M) :
    effectiveNoiseCov β σ A m m = effectiveNoiseVar β σ (rowVec A m) := by
  rw [effectiveNoiseCov_def, effectiveNoiseVar_def, Matrix.add_apply, Matrix.smul_apply,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, smul_eq_mul,
    mul_transpose_diag_eq_rowNormSq]

/-- When `A` is row-orthogonal (`IsRowOrthogonal A`), `effectiveNoiseCov β σ A` is diagonal. -/
theorem IsRowOrthogonal.effectiveNoiseCov_isDiag {M N : Type*} [Fintype N] [DecidableEq M]
    {A : Matrix M N ℝ} (hA : IsRowOrthogonal A) (β σ : ℝ) :
    (effectiveNoiseCov β σ A).IsDiag := by
  intro i j hij
  rw [effectiveNoiseCov_def, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.one_apply_ne hij, (isRowOrthogonal_iff A).mp hA hij]
  simp

/-- When `A` is row-orthogonal (`IsRowOrthogonal A`), `effectiveNoiseCov β σ A` equals the
diagonal matrix of per-row effective noise variances. -/
theorem IsRowOrthogonal.effectiveNoiseCov_eq_diagonal {M N : Type*} [Fintype N] [DecidableEq M]
    {A : Matrix M N ℝ} (hA : IsRowOrthogonal A) (β σ : ℝ) :
    effectiveNoiseCov β σ A = Matrix.diagonal (fun m ↦ effectiveNoiseVar β σ (rowVec A m)) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [effectiveNoiseCov_diag, Matrix.diagonal_apply_eq]
  · rw [hA.effectiveNoiseCov_isDiag β σ hij, Matrix.diagonal_apply_ne _ hij]

/-- When `A` is row-orthogonal (`IsRowOrthogonal A`) and every row has strictly positive
effective noise variance, `effectiveNoiseCov β σ A` is positive definite. -/
theorem IsRowOrthogonal.effectiveNoiseCov_posDef_of_var_pos {M N : Type*} [Fintype N]
    [DecidableEq M] {A : Matrix M N ℝ} (hA : IsRowOrthogonal A) {β σ : ℝ}
    (hvar : ∀ m, 0 < effectiveNoiseVar β σ (rowVec A m)) :
    (effectiveNoiseCov β σ A).PosDef := by
  rw [hA.effectiveNoiseCov_eq_diagonal β σ]
  exact Matrix.posDef_diagonal_iff.mpr hvar

/-- When `A` is row-orthogonal (`IsRowOrthogonal A`) and every row has strictly positive
effective noise variance, the inverse covariance matrix `(σ² I_M + β² A Aᵀ)⁻¹` is the diagonal
matrix with entries `(σ² + β² ‖a_m‖₂²)⁻¹`. -/
theorem IsRowOrthogonal.effectiveNoiseCov_inv_eq_diagonal {M N : Type*} [Fintype M] [Fintype N]
    [DecidableEq M] {A : Matrix M N ℝ} (hA : IsRowOrthogonal A) {β σ : ℝ}
    (hvar : ∀ m, 0 < effectiveNoiseVar β σ (rowVec A m)) :
    (effectiveNoiseCov β σ A)⁻¹ =
      Matrix.diagonal (fun m ↦ (effectiveNoiseVar β σ (rowVec A m))⁻¹) := by
  rw [hA.effectiveNoiseCov_eq_diagonal β σ]
  apply Matrix.inv_eq_right_inv
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp [(hvar i).ne']
  · simp [hij]

/-- Perturbed latent signal `x = x̃ + β w` under the uninformative prior approximation. -/
noncomputable def perturbedSignal {Ω N : Type*} (xTilde : EuclideanSpace ℝ N) (β : ℝ)
    (w : Ω → EuclideanSpace ℝ N) (ω : Ω) : EuclideanSpace ℝ N :=
  xTilde + β • w ω

/-- Unfolding lemma for `perturbedSignal`. -/
theorem perturbedSignal_def {Ω N : Type*} (xTilde : EuclideanSpace ℝ N) (β : ℝ)
    (w : Ω → EuclideanSpace ℝ N) (ω : Ω) :
    perturbedSignal xTilde β w ω = xTilde + β • w ω := by
  rfl

/-- Combined effective measurement noise `ñ = n + β A w`. -/
noncomputable def effectiveNoise {Ω M N : Type*} [Fintype N] [DecidableEq N]
    (β : ℝ) (A : Matrix M N ℝ) (w : Ω → EuclideanSpace ℝ N) (n : Ω → EuclideanSpace ℝ M)
    (ω : Ω) : EuclideanSpace ℝ M :=
  n ω + β • A.toEuclideanLin (w ω)

/-- Decomposition `A x + n = A x̃ + ñ` for `x = x̃ + β w` and `ñ = n + β A w`. -/
theorem effectiveNoise_decomposition {Ω M N : Type*} [Fintype N] [DecidableEq N]
    (xTilde : EuclideanSpace ℝ N) (β : ℝ) (A : Matrix M N ℝ)
    (w : Ω → EuclideanSpace ℝ N) (n : Ω → EuclideanSpace ℝ M) (ω : Ω) :
    A.toEuclideanLin (perturbedSignal xTilde β w ω) + n ω =
      A.toEuclideanLin xTilde + effectiveNoise β A w n ω := by
  simp only [perturbedSignal, effectiveNoise, map_add, map_smul]
  abel

/-- Gaussian law of the effective measurement noise `ñ = n + β A w`: when `w ~ N(0, I_N)` and
`n ~ N(0, σ² I_M)` are independent, `ñ` has multivariate Gaussian distribution
`N(0, σ² I_M + β² A Aᵀ)`. -/
theorem effectiveNoise_hasLaw {Ω M N : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N]
    (β σ : ℝ) (A : Matrix M N ℝ)
    {w : Ω → EuclideanSpace ℝ N} {n : Ω → EuclideanSpace ℝ M}
    (hw : HasLaw w (stdGaussian (EuclideanSpace ℝ N)) P)
    (hn : HasLaw n (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix M M ℝ))) P)
    (hindep : w ⟂ᵢ[P] n) :
    HasLaw (effectiveNoise β A w n) (multivariateGaussian 0 (effectiveNoiseCov β σ A)) P where
  aemeasurable := hn.aemeasurable.add ((by fun_prop : Continuous fun v ↦
    β • A.toEuclideanLin v).measurable.comp_aemeasurable hw.aemeasurable)
  map_eq := by
    let T : EuclideanSpace ℝ N → EuclideanSpace ℝ M := fun v ↦ (β • A).toEuclideanLin v + 0
    have hT_cont : Continuous T := by fun_prop
    have hT_eq : (fun ω ↦ β • A.toEuclideanLin (w ω)) = T ∘ w := by
      ext ω m
      simp [T, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Finset.mul_sum]
    have hTw_map : P.map (T ∘ w) = multivariateGaussian 0 (β ^ 2 • (A * Aᵀ)) := by
      rw [← AEMeasurable.map_map_of_aemeasurable hT_cont.aemeasurable hw.aemeasurable, hw.map_eq,
        ← multivariateGaussian_zero_one]
      have haff := TauCeti.Probability.map_affine_multivariateGaussian
        (0 : EuclideanSpace ℝ N) Matrix.PosSemidef.one (β • A) (0 : EuclideanSpace ℝ M)
      have hcov : (β • A) * (1 : Matrix N N ℝ) * (β • A)ᵀ = β ^ 2 • (A * Aᵀ) := by
        simp [sq, smul_smul]
      have hzero : (β • A).toEuclideanLin (0 : EuclideanSpace ℝ N) + (0 : EuclideanSpace ℝ M) =
          0 := by simp
      rw [hcov, hzero] at haff
      exact haff
    have hindep' : n ⟂ᵢ[P] (T ∘ w) :=
      (IndepFun.comp hindep hT_cont.measurable measurable_id).symm
    have heff : effectiveNoise β A w n = n + T ∘ w := by
      funext ω
      change n ω + β • A.toEuclideanLin (w ω) = n ω + (T ∘ w) ω
      rw [congrFun hT_eq ω]
    rw [heff, hindep'.map_add_eq_map_conv_map₀' hn.aemeasurable
      (hT_cont.measurable.comp_aemeasurable hw.aemeasurable),
      hn.map_eq, hTw_map]
    · apply Measure.ext_of_charFun
      ext t
      have hpsd1 : (σ ^ 2 • (1 : Matrix M M ℝ)).PosSemidef :=
        Matrix.PosSemidef.one.smul (sq_nonneg σ)
      have hpsd2 : (β ^ 2 • (A * Aᵀ)).PosSemidef :=
        (mul_transpose_posSemidef A).smul (sq_nonneg β)
      have hpsd3 : (effectiveNoiseCov β σ A).PosSemidef :=
        effectiveNoiseCov_posSemidef β σ A
      rw [charFun_conv, charFun_multivariateGaussian hpsd1, charFun_multivariateGaussian hpsd2,
        charFun_multivariateGaussian hpsd3, ← Complex.exp_add]
      congr 1
      simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, effectiveNoiseCov_def,
        Matrix.add_mulVec, dotProduct_add]
      push_cast
      ring
    · rw [hn.map_eq]; infer_instance
    · rw [hTw_map]; infer_instance

/-- Each coordinate `ñ_m` of `ñ = n + β A w` has marginal Gaussian law
`N(0, σ² + β² ‖a_m‖₂²)`. -/
theorem effectiveNoise_coord_hasLaw {Ω M N : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N]
    (β σ : ℝ) (A : Matrix M N ℝ)
    {w : Ω → EuclideanSpace ℝ N} {n : Ω → EuclideanSpace ℝ M}
    (hw : HasLaw w (stdGaussian (EuclideanSpace ℝ N)) P)
    (hn : HasLaw n (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix M M ℝ))) P)
    (hindep : w ⟂ᵢ[P] n) (m : M) :
    HasLaw (fun ω ↦ effectiveNoise β A w n ω m)
      (gaussianReal 0 (effectiveNoiseVarNNReal β σ (rowVec A m))) P := by
  have hlaw := effectiveNoise_hasLaw β σ A hw hn hindep
  have hmp := measurePreserving_eval_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ M)) (effectiveNoiseCov_posSemidef β σ A) (i := m)
  have hcomp := hmp.hasLaw.comp hlaw
  have hvar : (effectiveNoiseCov β σ A m m).toNNReal =
      effectiveNoiseVarNNReal β σ (rowVec A m) := by
    ext
    simp [Real.coe_toNNReal', effectiveNoiseVar_nonneg]
  rw [← hvar]
  exact hcomp

/-- When `A` is row-orthogonal (`IsRowOrthogonal A`), the coordinates `(ñ_m)_{m ∈ M}` of the
effective measurement noise are mutually independent. -/
theorem effectiveNoise_coord_iIndepFun {Ω M N : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N]
    (β σ : ℝ) {A : Matrix M N ℝ} (hA : IsRowOrthogonal A)
    {w : Ω → EuclideanSpace ℝ N} {n : Ω → EuclideanSpace ℝ M}
    (hw : HasLaw w (stdGaussian (EuclideanSpace ℝ N)) P)
    (hn : HasLaw n (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix M M ℝ))) P)
    (hindep : w ⟂ᵢ[P] n) :
    iIndepFun (fun m ω ↦ effectiveNoise β A w n ω m) P := by
  have hlaw := effectiveNoise_hasLaw β σ A hw hn hindep
  let L : EuclideanSpace ℝ M →L[ℝ] (M → Unit → ℝ) :=
    { toLinearMap :=
        { toFun := fun x m (_ : Unit) ↦ x m
          map_add' := fun x y ↦ by ext m _; simp
          map_smul' := fun c x ↦ by ext m _; simp }
      cont := by fun_prop }
  have hmap : P.map (L ∘ effectiveNoise β A w n) =
      (multivariateGaussian 0 (effectiveNoiseCov β σ A)).map L := by
    rw [← AEMeasurable.map_map_of_aemeasurable L.continuous.aemeasurable hlaw.aemeasurable,
      hlaw.map_eq]
  have hgauss : HasGaussianLaw (fun ω (m : M) (_ : Unit) ↦ effectiveNoise β A w n ω m) P :=
    { isGaussian_map := by
        change IsGaussian (P.map (L ∘ effectiveNoise β A w n))
        rw [hmap]
        infer_instance
      aemeasurable := L.continuous.aemeasurable.comp_aemeasurable hlaw.aemeasurable }
  have hcov : ∀ i j : M, i ≠ j → ∀ (_ : Unit) (_ : Unit),
      cov[fun ω ↦ effectiveNoise β A w n ω i, fun ω ↦ effectiveNoise β A w n ω j; P] = 0 := by
    intro i j hij _ _
    have hcomp := ProbabilityTheory.HasLaw.covariance_comp hlaw
      (f := fun x : EuclideanSpace ℝ M ↦ x i) (g := fun x : EuclideanSpace ℝ M ↦ x j)
      (by fun_prop) (by fun_prop)
    change cov[(fun x : EuclideanSpace ℝ M ↦ x i) ∘ effectiveNoise β A w n,
      (fun x : EuclideanSpace ℝ M ↦ x j) ∘ effectiveNoise β A w n; P] = 0
    rw [hcomp, covariance_eval_multivariateGaussian (effectiveNoiseCov_posSemidef β σ A) i j,
      hA.effectiveNoiseCov_isDiag β σ hij]
  have hind := ProbabilityTheory.HasGaussianLaw.iIndepFun_of_covariance_eval hgauss hcov
  exact hind.comp (fun _ f ↦ f ()) (fun _ ↦ measurable_pi_apply ())

end EffectiveNoise

section StandardNormalCDF

/-- Extended standard normal cumulative distribution function `Φ : EReal → ℝ`, sending `-∞ ↦ 0`,
`+∞ ↦ 1`, and `z : ℝ ↦ cdf (gaussianReal 0 1) z`. -/
noncomputable def stdNormCDF : EReal → ℝ
  | ⊥ => 0
  | ⊤ => 1
  | (z : ℝ) => cdf (gaussianReal 0 1) z

@[simp]
theorem stdNormCDF_bot : stdNormCDF ⊥ = 0 := by
  rfl

@[simp]
theorem stdNormCDF_top : stdNormCDF ⊤ = 1 := by
  rfl

@[simp]
theorem stdNormCDF_coe (z : ℝ) : stdNormCDF (z : EReal) = cdf (gaussianReal 0 1) z := by
  rfl

private theorem integrable_exp_neg_half_sq :
    Integrable (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2)) := by
  have h := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  convert h using 2 with t
  ring_nf

/-- Integral representation `Φ(z) = (√(2π))⁻¹ ∫_{-∞}^z exp(-t² / 2) dt` for real `z`. -/
theorem stdNormCDF_coe_eq_integral (z : ℝ) :
    stdNormCDF (z : EReal) = (√(2 * π))⁻¹ * ∫ t in Iic z, Real.exp (-t ^ 2 / 2) := by
  rw [stdNormCDF_coe, cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg fun x ↦ gaussianPDFReal_nonneg 0 1 x)]
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  rw [integral_const_mul]

/-- Difference of standard normal CDFs as an interval integral:
`Φ(b) - Φ(a) = (√(2π))⁻¹ ∫_a^b exp(-t² / 2) dt`. -/
theorem stdNormCDF_sub_eq_intervalIntegral (a b : ℝ) :
    stdNormCDF (b : EReal) - stdNormCDF (a : EReal) =
      (√(2 * π))⁻¹ * ∫ t in a..b, Real.exp (-t ^ 2 / 2) := by
  have hint := integrable_exp_neg_half_sq
  rw [stdNormCDF_coe_eq_integral, stdNormCDF_coe_eq_integral, ← mul_sub]
  congr 1
  rcases le_total a b with hab | hba
  · rw [intervalIntegral.integral_of_le hab, ← Iic_union_Ioc_eq_Iic hab,
      setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hint.integrableOn
        hint.integrableOn, add_sub_cancel_left]
  · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hba,
      ← Iic_union_Ioc_eq_Iic hba,
      setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hint.integrableOn
        hint.integrableOn]
    ring

/-- Symmetry `Φ(z) + Φ(-z) = 1` of the standard normal CDF for real `z`. -/
theorem stdNormCDF_coe_add_neg (z : ℝ) :
    stdNormCDF (z : EReal) + stdNormCDF ((-z : ℝ) : EReal) = 1 := by
  have hneg : cdf (gaussianReal 0 1) (-z) = (gaussianReal 0 1).real (Ici z) := by
    rw [cdf_eq_real]
    have hmap : (gaussianReal 0 1).map (fun x ↦ -x) = gaussianReal 0 1 := by
      simpa using gaussianReal_map_neg (μ := 0) (v := 1)
    calc
      (gaussianReal 0 1).real (Iic (-z)) =
          ((gaussianReal 0 1).map (fun x ↦ -x)).real (Iic (-z)) := by rw [hmap]
      _ = (gaussianReal 0 1).real ((fun x ↦ -x) ⁻¹' Iic (-z)) :=
          map_measureReal_apply measurable_neg measurableSet_Iic
      _ = (gaussianReal 0 1).real (Ici z) := by
          congr 1
          ext x
          simp
  rw [stdNormCDF_coe, stdNormCDF_coe, hneg, cdf_eq_real]
  have hunion : Iic z ∪ Ici z = univ := Iic_union_Ici
  have hinter : Iic z ∩ Ici z = {z} := by rw [Iic_inter_Ici, Icc_self]
  have hmeas := measureReal_union_add_inter (μ := gaussianReal 0 1) (s := Iic z) (t := Ici z)
    measurableSet_Ici
  rw [hunion, hinter] at hmeas
  have hsing : (gaussianReal 0 1).real {z} = 0 := by
    rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero]
    simp
  rw [hsing, add_zero, probReal_univ] at hmeas
  exact hmeas.symm

/-- `Φ(z) > 0` for every real `z`. -/
theorem stdNormCDF_coe_pos (z : ℝ) : 0 < stdNormCDF (z : EReal) := by
  rw [stdNormCDF_coe_eq_integral]
  refine mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) ?_
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
    integrable_exp_neg_half_sq.integrableOn]
  have hsupp : Function.support (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2)) = univ := by
    ext t
    simp [(Real.exp_pos _).ne']
  rw [hsupp, univ_inter, Real.volume_Iic]
  exact WithTop.top_pos

/-- `Φ(z) < 1` for every real `z`. -/
theorem stdNormCDF_coe_lt_one (z : ℝ) : stdNormCDF (z : EReal) < 1 := by
  have h1 := stdNormCDF_coe_add_neg z
  have h2 := stdNormCDF_coe_pos (-z)
  linarith

/-- Standardized threshold `(ẑ - r) / s` in `EReal` for `r ∈ [-∞, +∞]` and `s > 0`, sending
`-∞ ↦ +∞`, `+∞ ↦ -∞`, and `(r : ℝ) ↦ ((ẑ - r) / s : ℝ)`. -/
noncomputable def extendedStdThresh (zHat : ℝ) (thresh : EReal) (s : ℝ) : EReal :=
  match thresh with
  | ⊥ => ⊤
  | ⊤ => ⊥
  | (r : ℝ) => (((zHat - r) / s : ℝ) : EReal)

/-- Standardized upper threshold `ũ_{y_m} = (a_m^T x̃ - u_{y_m}) / s_m`. -/
noncomputable def uTilde (zHat : ℝ) (u : EReal) (s : ℝ) : EReal :=
  extendedStdThresh zHat u s

/-- Standardized lower threshold `l̃_{y_m} = (a_m^T x̃ - l_{y_m}) / s_m`. -/
noncomputable def lTilde (zHat : ℝ) (l : EReal) (s : ℝ) : EReal :=
  extendedStdThresh zHat l s

@[simp]
theorem uTilde_bot (zHat s : ℝ) : uTilde zHat ⊥ s = ⊤ := by
  rfl

@[simp]
theorem uTilde_top (zHat s : ℝ) : uTilde zHat ⊤ s = ⊥ := by
  rfl

@[simp]
theorem uTilde_coe (zHat r s : ℝ) : uTilde zHat (r : EReal) s = (((zHat - r) / s : ℝ) : EReal) := by
  rfl

@[simp]
theorem lTilde_bot (zHat s : ℝ) : lTilde zHat ⊥ s = ⊤ := by
  rfl

@[simp]
theorem lTilde_top (zHat s : ℝ) : lTilde zHat ⊤ s = ⊥ := by
  rfl

@[simp]
theorem lTilde_coe (zHat r s : ℝ) : lTilde zHat (r : EReal) s = (((zHat - r) / s : ℝ) : EReal) := by
  rfl

/-- Strict threshold ordering `l < u` reverses under standardization (`s > 0`): `ũ < l̃`. -/
theorem uTilde_lt_lTilde {zHat : ℝ} {l u : EReal} (hlu : l < u) {s : ℝ} (hs : 0 < s) :
    uTilde zHat u s < lTilde zHat l s := by
  cases l using EReal.rec <;> cases u using EReal.rec
  · exact (lt_irrefl _ hlu).elim
  · exact EReal.coe_lt_top _
  · exact bot_lt_top
  · exact (not_lt_of_ge bot_le hlu).elim
  · rw [uTilde_coe, lTilde_coe, EReal.coe_lt_coe_iff]
    rw [EReal.coe_lt_coe_iff] at hlu
    exact div_lt_div_of_pos_right (by linarith) hs
  · exact EReal.bot_lt_coe _
  · exact (not_lt_of_ge le_top hlu).elim
  · exact (not_lt_of_ge le_top hlu).elim
  · exact (lt_irrefl _ hlu).elim

/-- Interval probability of a centered Gaussian `N(0, s²)` (`s > 0`):
`ℙ(l ≤ ẑ + ε < u) = Φ(-ũ) - Φ(-l̃)`. -/
theorem gaussianIntervalProb_eq_cdf_sub {zHat : ℝ} {l u : EReal} (hlu : l < u)
    {s : ℝ} (hs : 0 < s) :
    (gaussianReal 0 ⟨s ^ 2, sq_nonneg s⟩).real
        {ε : ℝ | l ≤ ((zHat + ε : ℝ) : EReal) ∧ ((zHat + ε : ℝ) : EReal) < u} =
      stdNormCDF (-uTilde zHat u s) - stdNormCDF (-lTilde zHat l s) := by
  let v : ℝ≥0 := ⟨s ^ 2, sq_nonneg s⟩
  have hv : v ≠ 0 := by
    intro h0
    have hval : (v : ℝ) = 0 := congrArg NNReal.toReal h0
    exact (sq_pos_of_pos hs).ne' hval
  have hcdf_scale : ∀ x : ℝ,
      (gaussianReal 0 v).real (Iic x) = stdNormCDF ((x / s : ℝ) : EReal) := by
    intro x
    rw [← cdf_eq_real, stdNormCDF_coe]
    have hmap : (gaussianReal 0 1).map (s * ·) = gaussianReal 0 v := by
      rw [gaussianReal_map_const_mul]
      congr 1
      · ring
      · exact Subtype.ext (by dsimp [v]; ring)
    rw [← hmap, cdf_eq_real, map_measureReal_apply (measurable_const_mul s) measurableSet_Iic,
      cdf_eq_real]
    congr 1
    ext y
    simp only [mem_preimage, mem_Iic]
    exact (le_div_iff₀' hs).symm
  have hIio_eq_Iic : ∀ x : ℝ,
      (gaussianReal 0 v).real (Iio x) = (gaussianReal 0 v).real (Iic x) := by
    intro x
    have hsing : (gaussianReal 0 v).real {x} = 0 := by
      rw [measureReal_def, gaussianReal_apply_eq_integral 0 hv]
      simp
    have hdisj : Disjoint (Iio x) {x} := by simp
    have hunion : Iio x ∪ {x} = Iic x := Iio_union_right
    rw [← hunion, measureReal_union hdisj (measurableSet_singleton x), hsing, add_zero]
  cases l using EReal.rec <;> cases u using EReal.rec
  · exact (lt_irrefl _ hlu).elim
  · rename_i b
    have hset : {ε : ℝ | (⊥ : EReal) ≤ ((zHat + ε : ℝ) : EReal) ∧
        ((zHat + ε : ℝ) : EReal) < (b : EReal)} = Iio (b - zHat) := by
      ext ε
      simp only [mem_ofPred_eq, bot_le, true_and, EReal.coe_lt_coe_iff, mem_Iio,
        lt_sub_iff_add_lt']
    rw [hset, hIio_eq_Iic, hcdf_scale, uTilde_coe, lTilde_bot]
    simp only [EReal.neg_top, stdNormCDF_bot, sub_zero]
    congr 1
    rw [← EReal.coe_neg]
    congr 1
    ring
  · have hset : {ε : ℝ | (⊥ : EReal) ≤ ((zHat + ε : ℝ) : EReal) ∧
        ((zHat + ε : ℝ) : EReal) < ⊤} = univ := by
      ext ε
      simp only [mem_ofPred_eq, bot_le, EReal.coe_lt_top, and_self, mem_univ]
    rw [hset]
    change (gaussianReal 0 v).real univ =
      stdNormCDF (-uTilde zHat ⊤ s) - stdNormCDF (-lTilde zHat ⊥ s)
    rw [probReal_univ, uTilde_top, lTilde_bot]
    simp
  · exact (not_lt_of_ge bot_le hlu).elim
  · rename_i a b
    rw [EReal.coe_lt_coe_iff] at hlu
    have hset : {ε : ℝ | (a : EReal) ≤ ((zHat + ε : ℝ) : EReal) ∧
        ((zHat + ε : ℝ) : EReal) < (b : EReal)} = Ico (a - zHat) (b - zHat) := by
      ext ε
      simp only [mem_ofPred_eq, EReal.coe_le_coe_iff, EReal.coe_lt_coe_iff, mem_Ico,
        sub_le_iff_le_add', lt_sub_iff_add_lt']
    have hunion : Iio (a - zHat) ∪ Ico (a - zHat) (b - zHat) = Iio (b - zHat) :=
      Iio_union_Ico_eq_Iio (by linarith)
    have hdisj : Disjoint (Iio (a - zHat)) (Ico (a - zHat) (b - zHat)) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx2.1 hx1
    have hmeas := measureReal_union_add_inter (μ := gaussianReal 0 v)
      (s := Iio (a - zHat)) (t := Ico (a - zHat) (b - zHat)) measurableSet_Ico
    rw [hunion, hdisj.inter_eq, measureReal_empty, add_zero] at hmeas
    rw [hset]
    have hdiff : (gaussianReal 0 v).real (Ico (a - zHat) (b - zHat)) =
        (gaussianReal 0 v).real (Iio (b - zHat)) -
          (gaussianReal 0 v).real (Iio (a - zHat)) := by
      linarith
    rw [hdiff, hIio_eq_Iic, hIio_eq_Iic, hcdf_scale, hcdf_scale, uTilde_coe, lTilde_coe]
    rw [← EReal.coe_neg, ← EReal.coe_neg]
    congr 2
    · congr 1; ring
    · congr 1; ring
  · rename_i a
    have hset : {ε : ℝ | (a : EReal) ≤ ((zHat + ε : ℝ) : EReal) ∧
        ((zHat + ε : ℝ) : EReal) < ⊤} = (Iio (a - zHat))ᶜ := by
      ext ε
      simp only [mem_ofPred_eq, EReal.coe_le_coe_iff, EReal.coe_lt_top, and_true, mem_compl_iff,
        mem_Iio, not_lt, sub_le_iff_le_add']
    have huniv := measureReal_add_measureReal_compl (μ := gaussianReal 0 v)
      (s := Iio (a - zHat)) measurableSet_Iio
    rw [probReal_univ] at huniv
    rw [hset]
    have hcompl : (gaussianReal 0 v).real (Iio (a - zHat))ᶜ =
        1 - (gaussianReal 0 v).real (Iio (a - zHat)) := by linarith
    rw [hcompl, hIio_eq_Iic, hcdf_scale, uTilde_top, lTilde_coe]
    simp only [EReal.neg_bot, stdNormCDF_top]
    congr 2
    rw [← EReal.coe_neg]
    congr 1
    ring
  · exact (not_lt_of_ge le_top hlu).elim
  · exact (not_lt_of_ge le_top hlu).elim
  · exact (lt_irrefl _ hlu).elim

end StandardNormalCDF

end Papers.arxiv_2211_13006
