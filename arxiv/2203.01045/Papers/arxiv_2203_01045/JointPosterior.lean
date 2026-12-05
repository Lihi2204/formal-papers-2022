module

/- Source paper attribution (adapted work):
   Adapted from: Frederik H. Pedersen, Jakob S. Jørgensen, and Martin S. Andersen,
   "A Bayesian Approach to CT Reconstruction with Uncertain Geometry",
   arXiv:2203.01045 (v1), https://arxiv.org/abs/2203.01045.
   Copyright (c) 2022 Frederik H. Pedersen, Jakob S. Jørgensen, and Martin S. Andersen,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted
   from the preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Probability.MonteCarlo.Ergodicity
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Gamma.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Hierarchical Bayesian CT Reconstruction: Observation Model and Full Joint Posterior

Formalization of the observation model, multivariate Gaussian likelihood, priors and hyperpriors,
full joint posterior kernel, Bayes factorization, and unconditional posterior properness from
Section 3.2 of Pedersen, Jørgensen, and Andersen (`arXiv:2203.01045v1`).

## Main declarations

- **Observation model & likelihood**:
  `ProbabilityTheory.BayesianCT.extendedObs`, `ProbabilityTheory.BayesianCT.hasLaw_extendedObs`,
  `ProbabilityTheory.BayesianCT.gaussianLikelihoodPDF`,
  `ProbabilityTheory.BayesianCT.gaussianLikelihoodPDF_eq`,
  `ProbabilityTheory.BayesianCT.isMaxOn_gaussianLikelihoodPDF_iff_isMinOn_sq`.
- **Priors, hyperpriors & joint posterior**:
  `ProbabilityTheory.BayesianCT.weightedNormSq`,
  `ProbabilityTheory.BayesianCT.gaussianPriorPDF_eq`,
  `ProbabilityTheory.BayesianCT.jointBayesDensity`, `ProbabilityTheory.BayesianCT.priorNormConst`,
  `ProbabilityTheory.BayesianCT.posteriorKernel`,
  `ProbabilityTheory.BayesianCT.jointBayesDensity_eq_priorNormConst_mul_posteriorKernel`,
  `ProbabilityTheory.BayesianCT.integrable_posteriorKernel`,
  `ProbabilityTheory.BayesianCT.posteriorPartitionZ`,
  `ProbabilityTheory.BayesianCT.posteriorMeasure`,
  `ProbabilityTheory.BayesianCT.isProbabilityMeasure_posteriorMeasure`,
  `ProbabilityTheory.BayesianCT.normalizedDensityMeasure_jointBayesDensity_eq_posteriorMeasure`.

## Source correspondence

- `main.tex` (`arXiv:2203.01045v1`):
  - Section 3.2,  (line 108): `extendedObs`, `hasLaw_extendedObs`.
  - Section 3.2,  (lines 113–115): `gaussianLikelihoodPDF`,
    `gaussianLikelihoodPDF_eq`, `isMaxOn_gaussianLikelihoodPDF_iff_isMinOn_sq`.
  - Section 3.2,  (lines 118–129): `weightedNormSq`, `gaussianPriorPDF_eq`,
    `jointBayesDensity`, `priorNormConst`, `posteriorKernel`,
    `jointBayesDensity_eq_priorNormConst_mul_posteriorKernel`, `integrable_posteriorKernel`,
    `posteriorPartitionZ`, `posteriorMeasure`, `isProbabilityMeasure_posteriorMeasure`,
    `normalizedDensityMeasure_jointBayesDensity_eq_posteriorMeasure`.

## Formalization Notes

None in Section 3.2; see `Papers.arxiv_2203_01045.BayesianModel` for the
discrepancies in Section 4.1.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal RealInnerProductSpace Matrix

namespace ProbabilityTheory.BayesianCT

section Helpers

private lemma toEuclideanLin_one_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x = x := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one]; rfl

private lemma inv_smul_one {n : ℕ} {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  simpa [Units.smul_def] using
    Matrix.inv_smul' (1 : Matrix (Fin n) (Fin n) ℝ) (Units.mk0 c hc)
      (by simp : IsUnit (1 : Matrix (Fin n) (Fin n) ℝ).det)

/-- Measurability of `(M a).toEuclideanLin (v a)` when `M` and `v` are measurable. -/
theorem measurable_toEuclideanLin_apply {m n : ℕ} {α : Type*} [MeasurableSpace α]
    {M : α → Matrix (Fin m) (Fin n) ℝ} {v : α → EuclideanSpace ℝ (Fin n)}
    (hM : Measurable M) (hv : Measurable v) :
    Measurable (fun a ↦ (M a).toEuclideanLin (v a)) := by
  have hcoord : (fun a ↦ (M a).toEuclideanLin (v a)) = fun a ↦
      (MeasurableEquiv.toLp 2 (Fin m → ℝ))
        (fun i : Fin m ↦ ∑ j : Fin n,
          M a i j * (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm (v a) j) := by
    ext a i; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [hcoord]
  refine (MeasurableEquiv.toLp 2 (Fin m → ℝ)).measurable.comp (measurable_pi_iff.mpr fun i ↦ ?_)
  exact Finset.measurable_sum _ fun j _ ↦
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hM)).mul
      ((measurable_pi_apply j).comp
        ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurable.comp hv))

/-- Maximizing `C * exp (-r * g a)` for positive `C` and `r` is equivalent to minimizing `g a`. -/
theorem isMaxOn_const_mul_exp_neg_mul_iff_isMinOn {α : Type*} {C r : ℝ}
    (hC : 0 < C) (hr : 0 < r) (g : α → ℝ) (S : Set α) (a₀ : α) :
    IsMaxOn (fun a ↦ C * Real.exp (-r * g a)) S a₀ ↔ IsMinOn g S a₀ := by
  simp only [isMaxOn_iff, isMinOn_iff]
  refine ⟨fun h a ha ↦ ?_, fun h a ha ↦ ?_⟩
  · have hle := (mul_le_mul_iff_right₀ hC).mp (h a ha)
    nlinarith [Real.exp_le_exp.mp hle]
  · rw [mul_le_mul_iff_right₀ hC, Real.exp_le_exp]
    nlinarith [h a ha]

/-- Normalizing a kernel `K =ᵐ c * f` against a normalized density `f` yields `μ.withDensity f`. -/
theorem normalizedDensityMeasure_ofReal_eq_withDensity {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {K f : α → ℝ} {c : ℝ} (hc : 0 < c) (hf_meas : Measurable f)
    (hf_int : ∫⁻ x, ENNReal.ofReal (f x) ∂μ = 1) (hKf : K =ᵐ[μ] fun x ↦ c * f x) :
    normalizedDensityMeasure μ (fun x ↦ ENNReal.ofReal (K x)) =
      μ.withDensity (fun x ↦ ENNReal.ofReal (f x)) := by
  have hae : (fun x ↦ ENNReal.ofReal (K x)) =ᵐ[μ]
      fun x ↦ ENNReal.ofReal c * ENNReal.ofReal (f x) :=
    hKf.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx, ENNReal.ofReal_mul hc.le]
  have hZ : ∫⁻ x, ENNReal.ofReal (K x) ∂μ = ENNReal.ofReal c := by
    rw [lintegral_congr_ae hae, lintegral_const_mul _ hf_meas.ennreal_ofReal, hf_int, mul_one]
  ext s hs
  rw [normalizedDensityMeasure_apply _ _ hs, hZ,
    setLIntegral_congr_fun_ae hs (hae.mono fun x hx _ ↦ hx),
    lintegral_const_mul _ hf_meas.ennreal_ofReal, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top,
    one_mul, withDensity_apply _ hs]

/-- Scaling an unnormalized real density by a positive constant preserves
`normalizedDensityMeasure`. -/
theorem normalizedDensityMeasure_ofReal_const_mul {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {K₁ K₂ : α → ℝ} {c : ℝ} (hc : 0 < c) (hK : ∀ x, K₁ x = c * K₂ x) :
    normalizedDensityMeasure μ (fun x ↦ ENNReal.ofReal (K₁ x)) =
      normalizedDensityMeasure μ (fun x ↦ ENNReal.ofReal (K₂ x)) := by
  have hpt : ∀ x, ENNReal.ofReal (K₁ x) = ENNReal.ofReal c * ENNReal.ofReal (K₂ x) := fun x ↦ by
    rw [hK x, ENNReal.ofReal_mul hc.le]
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  ext s hs
  rw [normalizedDensityMeasure_apply _ _ hs, normalizedDensityMeasure_apply _ _ hs]
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ENNReal.mul_inv (Or.inl hc0) (Or.inl ENNReal.ofReal_ne_top)]
  calc ((ENNReal.ofReal c)⁻¹ * (∫⁻ x, ENNReal.ofReal (K₂ x) ∂μ)⁻¹) *
        (ENNReal.ofReal c * ∫⁻ x in s, ENNReal.ofReal (K₂ x) ∂μ)
      = ((ENNReal.ofReal c)⁻¹ * ENNReal.ofReal c) *
          ((∫⁻ x, ENNReal.ofReal (K₂ x) ∂μ)⁻¹ * ∫⁻ x in s, ENNReal.ofReal (K₂ x) ∂μ) := by ring
    _ = (∫⁻ x, ENNReal.ofReal (K₂ x) ∂μ)⁻¹ * ∫⁻ x in s, ENNReal.ofReal (K₂ x) ∂μ := by
        rw [ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top, one_mul]

end Helpers

/-! ### 1. Extended Observation Model and Gaussian Likelihood -/

section ExtendedObservationAndLikelihood

/-- Extended observation operator `A_c x + ε` for center-of-rotation offset `c`, reconstruction
`x`, forward projection family `A`, and additive noise `ε`. -/
def extendedObs {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (ε : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  (A c).toEuclideanLin x + ε

/-- Definitional unfolding of `ProbabilityTheory.BayesianCT.extendedObs`. -/
theorem extendedObs_def {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : extendedObs A c x = fun ε ↦ (A c).toEuclideanLin x + ε := rfl

/-- Evaluation form of `ProbabilityTheory.BayesianCT.extendedObs`. -/
@[simp, grind =]
theorem extendedObs_apply {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (ε : EuclideanSpace ℝ (Fin m)) :
    extendedObs A c x ε = (A c).toEuclideanLin x + ε := rfl

/-- If the additive noise `ε` has law `N(0, λ⁻¹ I)` with `0 < λ`, then the extended observation
`extendedObs A c x ∘ ε` has law `N(A_c x, λ⁻¹ I)`. -/
theorem hasLaw_extendedObs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m n : ℕ}
    (A : ℝ → Matrix (Fin m) (Fin n) ℝ) (c : ℝ) (x : EuclideanSpace ℝ (Fin n))
    {ε : Ω → EuclideanSpace ℝ (Fin m)} {lam : ℝ} (hlam : 0 < lam)
    (hε : HasLaw ε (multivariateGaussian 0 (lam⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ))) P) :
    HasLaw (extendedObs A c x ∘ ε)
      (multivariateGaussian ((A c).toEuclideanLin x)
        (lam⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ))) P := by
  have hS : (lam⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef :=
    (Matrix.PosDef.one.smul (inv_pos.mpr hlam)).posSemidef
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin m)) hS (1 : Matrix (Fin m) (Fin m) ℝ) ((A c).toEuclideanLin x)
  have haff : (fun y : EuclideanSpace ℝ (Fin m) ↦
      (1 : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin y + (A c).toEuclideanLin x) =
      extendedObs A c x := by
    ext y i; simp [extendedObs_apply, add_comm]
  have hcov : (1 : Matrix (Fin m) (Fin m) ℝ) * (lam⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ)) *
      (1 : Matrix (Fin m) (Fin m) ℝ)ᵀ = lam⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) := by simp
  rw [haff, toEuclideanLin_one_apply, zero_add, hcov] at hmap
  exact (⟨by unfold extendedObs; fun_prop, hmap⟩ : HasLaw (extendedObs A c x) _ _).comp hε

/-- Multivariate Gaussian likelihood density `π(b | x, c, λ)` of `b` under `N(A_c x, λ⁻¹ I)`. -/
def gaussianLikelihoodPDF {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) (c lam : ℝ) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal ((A c).toEuclideanLin x)
    (lam⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ)) b

/-- Definitional unfolding of `ProbabilityTheory.BayesianCT.gaussianLikelihoodPDF`. -/
theorem gaussianLikelihoodPDF_def {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    gaussianLikelihoodPDF A b x c = fun lam ↦
      TauCeti.Probability.multivariateGaussianPDFReal ((A c).toEuclideanLin x)
        (lam⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ)) b := rfl

/-- Evaluation form of `ProbabilityTheory.BayesianCT.gaussianLikelihoodPDF`. -/
@[simp, grind =]
theorem gaussianLikelihoodPDF_apply {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) (c lam : ℝ) :
    gaussianLikelihoodPDF A b x c lam =
      TauCeti.Probability.multivariateGaussianPDFReal ((A c).toEuclideanLin x)
        (lam⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ)) b := rfl

/-- Closed form of the Gaussian likelihood density for `0 < λ`. -/
theorem gaussianLikelihoodPDF_eq {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    gaussianLikelihoodPDF A b x c lam =
      (lam / (2 * Real.pi)) ^ ((m : ℝ) / 2) *
        Real.exp (-(lam / 2) * ‖(A c).toEuclideanLin x - b‖ ^ 2) := by
  rw [gaussianLikelihoodPDF_apply, TauCeti.Probability.multivariateGaussianPDFReal_def]
  simp only [Fintype.card_fin, Matrix.det_smul, Matrix.det_one, mul_one,
    inv_smul_one (inv_pos.mpr hlam).ne', inv_inv, map_smul, LinearMap.smul_apply,
    toEuclideanLin_one_apply, inner_smul_right, real_inner_self_eq_norm_sq, norm_sub_rev b]
  have hpi : 0 < 2 * Real.pi := by positivity
  have hpow : (2 * Real.pi) ^ (-(m : ℝ) / 2) * (lam⁻¹ ^ m) ^ (-(1 : ℝ) / 2) =
      (lam / (2 * Real.pi)) ^ ((m : ℝ) / 2) := by
    rw [inv_pow, ← Real.rpow_natCast lam m, Real.inv_rpow (by positivity),
      ← Real.rpow_mul (by positivity), show (m : ℝ) * (-(1 : ℝ) / 2) = -((m : ℝ) / 2) by ring,
      show -(m : ℝ) / 2 = -((m : ℝ) / 2) by ring, Real.rpow_neg hlam.le, inv_inv,
      Real.rpow_neg hpi.le, Real.div_rpow hlam.le hpi.le]
    ring
  rw [hpow]; congr 2; ring

/-- For fixed `0 < λ` and `b`, maximizing the Gaussian likelihood over `(x, c)` on any set `S` is
equivalent to minimizing the squared residual `‖A_c x - b‖²` on `S`. -/
theorem isMaxOn_gaussianLikelihoodPDF_iff_isMinOn_sq {m n : ℕ}
    (A : ℝ → Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {lam : ℝ} (hlam : 0 < lam) (S : Set (EuclideanSpace ℝ (Fin n) × ℝ))
    (p₀ : EuclideanSpace ℝ (Fin n) × ℝ) :
    IsMaxOn (fun p ↦ gaussianLikelihoodPDF A b p.1 p.2 lam) S p₀ ↔
      IsMinOn (fun p ↦ ‖(A p.2).toEuclideanLin p.1 - b‖ ^ 2) S p₀ := by
  have hfn : (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ gaussianLikelihoodPDF A b p.1 p.2 lam) =
      fun p ↦ (lam / (2 * Real.pi)) ^ ((m : ℝ) / 2) *
        Real.exp (-(lam / 2) * ‖(A p.2).toEuclideanLin p.1 - b‖ ^ 2) :=
    funext fun p ↦ gaussianLikelihoodPDF_eq A b p.1 p.2 hlam
  rw [hfn]
  exact isMaxOn_const_mul_exp_neg_mul_iff_isMinOn (by positivity) (by positivity) _ S p₀

end ExtendedObservationAndLikelihood

/-! ### 2. Priors, Hyperpriors, and Full Joint Posterior -/

section PriorsAndJointPosterior

/-- Precision-weighted squared norm `‖x‖²_{S_x⁻¹} = ⟪x, S_x⁻¹ x⟫` for prior covariance `S_x`. -/
def weightedNormSq {n : ℕ} (S_x : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪x, S_x⁻¹.toEuclideanLin x⟫

/-- Definitional unfolding of `ProbabilityTheory.BayesianCT.weightedNormSq`. -/
@[grind =]
theorem weightedNormSq_def {n : ℕ} (S_x : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : weightedNormSq S_x x = ⟪x, S_x⁻¹.toEuclideanLin x⟫ := rfl

/-- Evaluation of `weightedNormSq` at zero. -/
@[simp, grind =]
theorem weightedNormSq_zero {n : ℕ} (S_x : Matrix (Fin n) (Fin n) ℝ) :
    weightedNormSq S_x 0 = 0 := by rw [weightedNormSq_def, map_zero, inner_zero_right]

/-- Specialization of `weightedNormSq` at the identity covariance `S_x = 1`. -/
@[simp, grind =]
theorem weightedNormSq_one {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    weightedNormSq (1 : Matrix (Fin n) (Fin n) ℝ) x = ‖x‖ ^ 2 := by
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ)⁻¹ = 1 := Matrix.inv_eq_right_inv (mul_one 1)
  rw [weightedNormSq_def, h1, toEuclideanLin_one_apply, real_inner_self_eq_norm_sq]

/-- Nonnegativity of `weightedNormSq` for positive-definite `S_x`. -/
theorem weightedNormSq_nonneg {n : ℕ} {S_x : Matrix (Fin n) (Fin n) ℝ}
    (hS : S_x.PosDef) (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ weightedNormSq S_x x := by
  rw [weightedNormSq_def]
  exact (Matrix.isPositive_toEuclideanLin_iff.mpr hS.inv.posSemidef).inner_nonneg_right x

/-- Strict positivity of `weightedNormSq` on nonzero vectors for positive-definite `S_x`. -/
theorem weightedNormSq_pos {n : ℕ} {S_x : Matrix (Fin n) (Fin n) ℝ}
    (hS : S_x.PosDef) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) : 0 < weightedNormSq S_x x := by
  have hx' : x.ofLp ≠ 0 := fun h ↦ hx ((WithLp.ofLp_injective 2) h)
  have hdot : weightedNormSq S_x x = star x.ofLp ⬝ᵥ (S_x⁻¹ *ᵥ x.ofLp) := by
    simp only [weightedNormSq_def, PiLp.inner_apply, Matrix.toLpLin_apply,
      RCLike.inner_apply, conj_trivial, star_trivial, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hdot]; exact hS.inv.dotProduct_mulVec_pos hx'

/-- Measurability of `weightedNormSq S_x`. -/
@[fun_prop]
theorem measurable_weightedNormSq {n : ℕ} (S_x : Matrix (Fin n) (Fin n) ℝ) :
    Measurable (weightedNormSq S_x) :=
  (continuous_id.inner
    (LinearMap.continuous_of_finiteDimensional S_x⁻¹.toEuclideanLin)).measurable

/-- Closed-form density of the Gaussian reconstruction prior `N(0, δ⁻¹ S_x)` for `0 < δ` and
positive-definite `S_x`. -/
theorem gaussianPriorPDF_eq {n : ℕ} {S_x : Matrix (Fin n) (Fin n) ℝ}
    (hS : S_x.PosDef) {δ : ℝ} (hδ : 0 < δ) (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.Probability.multivariateGaussianPDFReal 0 (δ⁻¹ • S_x) x =
      (2 * Real.pi) ^ (-(n : ℝ) / 2) * S_x.det ^ (-(1 : ℝ) / 2) *
        δ ^ ((n : ℝ) / 2) * Real.exp (-(δ / 2) * weightedNormSq S_x x) := by
  have hdetS : 0 < S_x.det := hS.det_pos
  have hinv : (δ⁻¹ • S_x)⁻¹ = δ • S_x⁻¹ := by
    simpa [Units.smul_def] using
      Matrix.inv_smul' S_x (Units.mk0 δ⁻¹ (inv_pos.mpr hδ).ne') hdetS.ne'.isUnit
  have hpow : (δ⁻¹ ^ n * S_x.det) ^ (-(1 : ℝ) / 2) =
      S_x.det ^ (-(1 : ℝ) / 2) * δ ^ ((n : ℝ) / 2) := by
    rw [Real.mul_rpow (by positivity) hdetS.le, inv_pow, ← Real.rpow_natCast δ n,
      Real.inv_rpow (by positivity), ← Real.rpow_mul hδ.le,
      show (n : ℝ) * (-(1 : ℝ) / 2) = -((n : ℝ) / 2) by ring,
      Real.rpow_neg hδ.le, inv_inv, mul_comm]
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  rw [Matrix.det_smul, Fintype.card_fin, sub_zero, hinv, hpow]
  simp only [map_smul, LinearMap.smul_apply, inner_smul_right, ← weightedNormSq_def]
  rw [show -(δ * weightedNormSq S_x x) / 2 = -(δ / 2) * weightedNormSq S_x x by ring]
  ring

/-- Full joint Bayesian density `π(b | x, c, λ) π(x | δ) π(c) π(δ) π(λ)` at `z = (x, c, λ, δ)`,
guarded to vanish outside `0 < λ ∧ 0 < δ`. -/
def jointBayesDensity {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (S_x : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (μ_c σ_c α_lam β_lam α_δ β_δ : ℝ) (z : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ) : ℝ :=
  if 0 < z.2.2.1 ∧ 0 < z.2.2.2 then
    gaussianLikelihoodPDF A b z.1 z.2.1 z.2.2.1 *
      TauCeti.Probability.multivariateGaussianPDFReal 0 (z.2.2.2⁻¹ • S_x) z.1 *
      ProbabilityTheory.gaussianPDFReal μ_c ⟨σ_c ^ 2, sq_nonneg σ_c⟩ z.2.1 *
      ProbabilityTheory.gammaPDFReal α_δ β_δ z.2.2.2 *
      ProbabilityTheory.gammaPDFReal α_lam β_lam z.2.2.1
  else 0

/-- Definitional unfolding of `ProbabilityTheory.BayesianCT.jointBayesDensity`. -/
theorem jointBayesDensity_def {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (S_x : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (μ_c σ_c α_lam β_lam α_δ β_δ : ℝ) (z : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ) :
    jointBayesDensity A S_x b μ_c σ_c α_lam β_lam α_δ β_δ z =
      if 0 < z.2.2.1 ∧ 0 < z.2.2.2 then
        gaussianLikelihoodPDF A b z.1 z.2.1 z.2.2.1 *
          TauCeti.Probability.multivariateGaussianPDFReal 0 (z.2.2.2⁻¹ • S_x) z.1 *
          ProbabilityTheory.gaussianPDFReal μ_c ⟨σ_c ^ 2, sq_nonneg σ_c⟩ z.2.1 *
          ProbabilityTheory.gammaPDFReal α_δ β_δ z.2.2.2 *
          ProbabilityTheory.gammaPDFReal α_lam β_lam z.2.2.1
      else 0 := rfl

/-- Evaluation of `jointBayesDensity` on the positive-precision quadrant `0 < λ ∧ 0 < δ`. -/
@[simp, grind =]
theorem jointBayesDensity_of_pos {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (S_x : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (μ_c σ_c α_lam β_lam α_δ β_δ : ℝ) {z : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ}
    (hlam : 0 < z.2.2.1) (hδ : 0 < z.2.2.2) :
    jointBayesDensity A S_x b μ_c σ_c α_lam β_lam α_δ β_δ z =
      gaussianLikelihoodPDF A b z.1 z.2.1 z.2.2.1 *
        TauCeti.Probability.multivariateGaussianPDFReal 0 (z.2.2.2⁻¹ • S_x) z.1 *
        ProbabilityTheory.gaussianPDFReal μ_c ⟨σ_c ^ 2, sq_nonneg σ_c⟩ z.2.1 *
        ProbabilityTheory.gammaPDFReal α_δ β_δ z.2.2.2 *
        ProbabilityTheory.gammaPDFReal α_lam β_lam z.2.2.1 := by
  rw [jointBayesDensity_def, ite_eq_left ⟨hlam, hδ⟩]

/-- Vanishing of `jointBayesDensity` outside the positive-precision quadrant. -/
@[simp, grind =]
theorem jointBayesDensity_of_not_pos {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (S_x : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (μ_c σ_c α_lam β_lam α_δ β_δ : ℝ) {z : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ}
    (h : ¬ (0 < z.2.2.1 ∧ 0 < z.2.2.2)) :
    jointBayesDensity A S_x b μ_c σ_c α_lam β_lam α_δ β_δ z = 0 := by
  rw [jointBayesDensity_def, ite_eq_right h]

/-- Unnormalized joint posterior kernel of `(x, c, λ, δ)` given `b`, guarded to vanish outside
`0 < λ ∧ 0 < δ`. -/
def posteriorKernel {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (S_x : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (μ_c σ_c α_lam β_lam α_δ β_δ : ℝ) (z : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ) : ℝ :=
  if 0 < z.2.2.1 ∧ 0 < z.2.2.2 then
    z.2.2.1 ^ ((m : ℝ) / 2 + α_lam - 1) * z.2.2.2 ^ ((n : ℝ) / 2 + α_δ - 1) *
      Real.exp (-z.2.2.1 * ((1 / 2) * ‖(A z.2.1).toEuclideanLin z.1 - b‖ ^ 2 + β_lam) -
        z.2.2.2 * ((1 / 2) * weightedNormSq S_x z.1 + β_δ) -
        (z.2.1 - μ_c) ^ 2 / (2 * σ_c ^ 2))
  else 0

/-- Definitional unfolding of `ProbabilityTheory.BayesianCT.posteriorKernel`. -/
theorem posteriorKernel_def {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (S_x : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (μ_c σ_c α_lam β_lam α_δ β_δ : ℝ) (z : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ) :
    posteriorKernel A S_x b μ_c σ_c α_lam β_lam α_δ β_δ z =
      if 0 < z.2.2.1 ∧ 0 < z.2.2.2 then
        z.2.2.1 ^ ((m : ℝ) / 2 + α_lam - 1) * z.2.2.2 ^ ((n : ℝ) / 2 + α_δ - 1) *
          Real.exp (-z.2.2.1 * ((1 / 2) * ‖(A z.2.1).toEuclideanLin z.1 - b‖ ^ 2 + β_lam) -
            z.2.2.2 * ((1 / 2) * weightedNormSq S_x z.1 + β_δ) -
            (z.2.1 - μ_c) ^ 2 / (2 * σ_c ^ 2))
      else 0 := rfl

/-- Evaluation of `posteriorKernel` on the positive-precision quadrant `0 < λ ∧ 0 < δ`. -/
@[simp, grind =]
theorem posteriorKernel_of_pos {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (S_x : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (μ_c σ_c α_lam β_lam α_δ β_δ : ℝ) {z : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ}
    (hlam : 0 < z.2.2.1) (hδ : 0 < z.2.2.2) :
    posteriorKernel A S_x b μ_c σ_c α_lam β_lam α_δ β_δ z =
      z.2.2.1 ^ ((m : ℝ) / 2 + α_lam - 1) * z.2.2.2 ^ ((n : ℝ) / 2 + α_δ - 1) *
        Real.exp (-z.2.2.1 * ((1 / 2) * ‖(A z.2.1).toEuclideanLin z.1 - b‖ ^ 2 + β_lam) -
          z.2.2.2 * ((1 / 2) * weightedNormSq S_x z.1 + β_δ) -
          (z.2.1 - μ_c) ^ 2 / (2 * σ_c ^ 2)) := by
  rw [posteriorKernel_def, ite_eq_left ⟨hlam, hδ⟩]

/-- Vanishing of `posteriorKernel` outside the positive-precision quadrant. -/
@[simp, grind =]
theorem posteriorKernel_of_not_pos {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (S_x : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (μ_c σ_c α_lam β_lam α_δ β_δ : ℝ) {z : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ}
    (h : ¬ (0 < z.2.2.1 ∧ 0 < z.2.2.2)) :
    posteriorKernel A S_x b μ_c σ_c α_lam β_lam α_δ β_δ z = 0 := by
  rw [posteriorKernel_def, ite_eq_right h]

/-- Everywhere nonnegativity of `posteriorKernel`. -/
theorem posteriorKernel_nonneg {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (S_x : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (μ_c σ_c α_lam β_lam α_δ β_δ : ℝ) (z : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ) :
    0 ≤ posteriorKernel A S_x b μ_c σ_c α_lam β_lam α_δ β_δ z := by
  by_cases h : 0 < z.2.2.1 ∧ 0 < z.2.2.2
  · rw [posteriorKernel_of_pos A S_x b μ_c σ_c α_lam β_lam α_δ β_δ h.1 h.2]
    have h1 := h.1; have h2 := h.2; positivity
  · rw [posteriorKernel_of_not_pos A S_x b μ_c σ_c α_lam β_lam α_δ β_δ h]

/-- Strict positivity of `posteriorKernel` on the positive-precision quadrant. -/
theorem posteriorKernel_pos {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (S_x : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (μ_c σ_c α_lam β_lam α_δ β_δ : ℝ) {z : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ}
    (hlam : 0 < z.2.2.1) (hδ : 0 < z.2.2.2) :
    0 < posteriorKernel A S_x b μ_c σ_c α_lam β_lam α_δ β_δ z := by
  rw [posteriorKernel_of_pos A S_x b μ_c σ_c α_lam β_lam α_δ β_δ hlam hδ]; positivity

/-- Prior normalizing prefactor independent of `(x, c, λ, δ, b)` relating `jointBayesDensity`
to `posteriorKernel`. -/
def priorNormConst (m n : ℕ) (S_x : Matrix (Fin n) (Fin n) ℝ)
    (σ_c α_lam β_lam α_δ β_δ : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-((m : ℝ) + (n : ℝ)) / 2) * S_x.det ^ (-(1 : ℝ) / 2) *
    (Real.sqrt (2 * Real.pi) * σ_c)⁻¹ * (β_δ ^ α_δ / Real.Gamma α_δ) *
    (β_lam ^ α_lam / Real.Gamma α_lam)

/-- Definitional unfolding of `ProbabilityTheory.BayesianCT.priorNormConst`. -/
theorem priorNormConst_def (m n : ℕ) (S_x : Matrix (Fin n) (Fin n) ℝ)
    (σ_c α_lam β_lam α_δ : ℝ) :
    priorNormConst m n S_x σ_c α_lam β_lam α_δ = fun β_δ ↦
      (2 * Real.pi) ^ (-((m : ℝ) + (n : ℝ)) / 2) * S_x.det ^ (-(1 : ℝ) / 2) *
        (Real.sqrt (2 * Real.pi) * σ_c)⁻¹ * (β_δ ^ α_δ / Real.Gamma α_δ) *
        (β_lam ^ α_lam / Real.Gamma α_lam) := rfl

/-- Evaluation form of `ProbabilityTheory.BayesianCT.priorNormConst`. -/
@[simp, grind =]
theorem priorNormConst_apply (m n : ℕ) (S_x : Matrix (Fin n) (Fin n) ℝ)
    (σ_c α_lam β_lam α_δ β_δ : ℝ) :
    priorNormConst m n S_x σ_c α_lam β_lam α_δ β_δ =
      (2 * Real.pi) ^ (-((m : ℝ) + (n : ℝ)) / 2) * S_x.det ^ (-(1 : ℝ) / 2) *
        (Real.sqrt (2 * Real.pi) * σ_c)⁻¹ * (β_δ ^ α_δ / Real.Gamma α_δ) *
        (β_lam ^ α_lam / Real.Gamma α_lam) := rfl

/-- Strict positivity of `priorNormConst` under positive prior/hyperprior parameters. -/
theorem priorNormConst_pos (m n : ℕ) {S_x : Matrix (Fin n) (Fin n) ℝ} (hS : S_x.PosDef)
    {σ_c α_lam β_lam α_δ β_δ : ℝ} (hσ : 0 < σ_c) (hα_lam : 0 < α_lam) (hβ_lam : 0 < β_lam)
    (hα_δ : 0 < α_δ) (hβ_δ : 0 < β_δ) :
    0 < priorNormConst m n S_x σ_c α_lam β_lam α_δ β_δ := by
  have hdet : 0 < S_x.det := hS.det_pos
  have hG1 : 0 < Real.Gamma α_δ := Real.Gamma_pos_of_pos hα_δ
  have hG2 : 0 < Real.Gamma α_lam := Real.Gamma_pos_of_pos hα_lam
  rw [priorNormConst_apply]; positivity

/-- Exact Bayes proportionality: `jointBayesDensity` factors globally as
`priorNormConst * posteriorKernel`. -/
theorem jointBayesDensity_eq_priorNormConst_mul_posteriorKernel {m n : ℕ}
    (A : ℝ → Matrix (Fin m) (Fin n) ℝ) {S_x : Matrix (Fin n) (Fin n) ℝ} (hS : S_x.PosDef)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c : ℝ) {σ_c : ℝ} (hσ : 0 < σ_c)
    (α_lam β_lam α_δ β_δ : ℝ) (z : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ) :
    jointBayesDensity A S_x b μ_c σ_c α_lam β_lam α_δ β_δ z =
      priorNormConst m n S_x σ_c α_lam β_lam α_δ β_δ *
        posteriorKernel A S_x b μ_c σ_c α_lam β_lam α_δ β_δ z := by
  by_cases h : 0 < z.2.2.1 ∧ 0 < z.2.2.2
  · rcases h with ⟨hlam, hδ⟩
    have hpi : 0 < 2 * Real.pi := by positivity
    have hg : ProbabilityTheory.gaussianPDFReal μ_c ⟨σ_c ^ 2, sq_nonneg σ_c⟩ z.2.1 =
        (Real.sqrt (2 * Real.pi) * σ_c)⁻¹ * Real.exp (-(z.2.1 - μ_c) ^ 2 / (2 * σ_c ^ 2)) := by
      change (Real.sqrt (2 * Real.pi * σ_c ^ 2))⁻¹ *
        Real.exp (-(z.2.1 - μ_c) ^ 2 / (2 * σ_c ^ 2)) = _
      rw [Real.sqrt_mul hpi.le, Real.sqrt_sq hσ.le]
    rw [jointBayesDensity_of_pos A S_x b μ_c σ_c α_lam β_lam α_δ β_δ hlam hδ,
      posteriorKernel_of_pos A S_x b μ_c σ_c α_lam β_lam α_δ β_δ hlam hδ,
      gaussianLikelihoodPDF_eq A b z.1 z.2.1 hlam, gaussianPriorPDF_eq hS hδ z.1, hg,
      TauCeti.Probability.gammaPDFReal_of_nonneg hδ.le,
      TauCeti.Probability.gammaPDFReal_of_nonneg hlam.le, priorNormConst_apply]
    have hlik_pow : (z.2.2.1 / (2 * Real.pi)) ^ ((m : ℝ) / 2) =
        (2 * Real.pi) ^ (-(m : ℝ) / 2) * z.2.2.1 ^ ((m : ℝ) / 2) := by
      rw [Real.div_rpow hlam.le hpi.le, show -(m : ℝ) / 2 = -((m : ℝ) / 2) by ring,
        Real.rpow_neg hpi.le]; ring
    have hpi_pow : (2 * Real.pi) ^ (-(m : ℝ) / 2) * (2 * Real.pi) ^ (-(n : ℝ) / 2) =
        (2 * Real.pi) ^ (-((m : ℝ) + (n : ℝ)) / 2) := by
      rw [← Real.rpow_add hpi]; congr 1; ring
    have hlam_pow : z.2.2.1 ^ ((m : ℝ) / 2) * z.2.2.1 ^ (α_lam - 1) =
        z.2.2.1 ^ ((m : ℝ) / 2 + α_lam - 1) := by
      rw [← Real.rpow_add hlam]; congr 1; ring
    have hδ_pow : z.2.2.2 ^ ((n : ℝ) / 2) * z.2.2.2 ^ (α_δ - 1) =
        z.2.2.2 ^ ((n : ℝ) / 2 + α_δ - 1) := by
      rw [← Real.rpow_add hδ]; congr 1; ring
    rw [hlik_pow]
    calc (2 * Real.pi) ^ (-(m : ℝ) / 2) * z.2.2.1 ^ ((m : ℝ) / 2) *
            Real.exp (-(z.2.2.1 / 2) * ‖(A z.2.1).toEuclideanLin z.1 - b‖ ^ 2) *
          ((2 * Real.pi) ^ (-(n : ℝ) / 2) * S_x.det ^ (-(1 : ℝ) / 2) * z.2.2.2 ^ ((n : ℝ) / 2) *
            Real.exp (-(z.2.2.2 / 2) * weightedNormSq S_x z.1)) *
          ((Real.sqrt (2 * Real.pi) * σ_c)⁻¹ * Real.exp (-(z.2.1 - μ_c) ^ 2 / (2 * σ_c ^ 2))) *
          (β_δ ^ α_δ / Real.Gamma α_δ * z.2.2.2 ^ (α_δ - 1) * Real.exp (-(β_δ * z.2.2.2))) *
          (β_lam ^ α_lam / Real.Gamma α_lam * z.2.2.1 ^ (α_lam - 1) *
            Real.exp (-(β_lam * z.2.2.1)))
        = ((2 * Real.pi) ^ (-(m : ℝ) / 2) * (2 * Real.pi) ^ (-(n : ℝ) / 2)) *
            S_x.det ^ (-(1 : ℝ) / 2) * (Real.sqrt (2 * Real.pi) * σ_c)⁻¹ *
            (β_δ ^ α_δ / Real.Gamma α_δ) * (β_lam ^ α_lam / Real.Gamma α_lam) *
            (z.2.2.1 ^ ((m : ℝ) / 2) * z.2.2.1 ^ (α_lam - 1)) *
            (z.2.2.2 ^ ((n : ℝ) / 2) * z.2.2.2 ^ (α_δ - 1)) *
            (Real.exp (-(z.2.2.1 / 2) * ‖(A z.2.1).toEuclideanLin z.1 - b‖ ^ 2) *
              Real.exp (-(z.2.2.2 / 2) * weightedNormSq S_x z.1) *
              Real.exp (-(z.2.1 - μ_c) ^ 2 / (2 * σ_c ^ 2)) *
              Real.exp (-(β_δ * z.2.2.2)) * Real.exp (-(β_lam * z.2.2.1))) := by ring
      _ = _ := by
        rw [hpi_pow, hlam_pow, hδ_pow]; simp only [← Real.exp_add]
        have hexp : -(z.2.2.1 / 2) * ‖(A z.2.1).toEuclideanLin z.1 - b‖ ^ 2 +
            -(z.2.2.2 / 2) * weightedNormSq S_x z.1 + -(z.2.1 - μ_c) ^ 2 / (2 * σ_c ^ 2) +
            -(β_δ * z.2.2.2) + -(β_lam * z.2.2.1) =
            -z.2.2.1 * ((1 / 2) * ‖(A z.2.1).toEuclideanLin z.1 - b‖ ^ 2 + β_lam) -
            z.2.2.2 * ((1 / 2) * weightedNormSq S_x z.1 + β_δ) -
            (z.2.1 - μ_c) ^ 2 / (2 * σ_c ^ 2) := by ring
        rw [hexp]; ring
  · rw [jointBayesDensity_of_not_pos A S_x b μ_c σ_c α_lam β_lam α_δ β_δ h,
      posteriorKernel_of_not_pos A S_x b μ_c σ_c α_lam β_lam α_δ β_δ h, mul_zero]

/-- Measurability of `posteriorKernel` for any measurable forward family `A`. -/
theorem measurable_posteriorKernel {m n : ℕ} {A : ℝ → Matrix (Fin m) (Fin n) ℝ} (hA : Measurable A)
    (S_x : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (μ_c σ_c α_lam β_lam α_δ β_δ : ℝ) :
    Measurable (posteriorKernel A S_x b μ_c σ_c α_lam β_lam α_δ β_δ) := by
  have hx : Measurable (fun z : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ ↦ z.1) := measurable_fst
  have hc : Measurable (fun z : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ ↦ z.2.1) :=
    measurable_fst.comp measurable_snd
  have hlam : Measurable (fun z : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ ↦ z.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hδ : Measurable (fun z : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ ↦ z.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hAx := measurable_toEuclideanLin_apply (hA.comp hc) hx
  have hwn : Measurable (fun z : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ ↦
      weightedNormSq S_x z.1) := (measurable_weightedNormSq S_x).comp hx
  have hset : MeasurableSet
      {z : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ | 0 < z.2.2.1 ∧ 0 < z.2.2.2} :=
    (measurableSet_lt measurable_const hlam).inter (measurableSet_lt measurable_const hδ)
  refine Measurable.ite hset ?_ measurable_const
  refine ((hlam.pow_const _).mul (hδ.pow_const _)).mul (Real.measurable_exp.comp ?_)
  exact ((hlam.neg.mul (((hAx.sub measurable_const).norm.pow_const 2).const_mul (1 / 2)
    |>.add measurable_const)).sub (hδ.mul ((hwn.const_mul (1 / 2)).add measurable_const))).sub
    (((hc.sub measurable_const).pow_const 2).div_const _)

private lemma posteriorKernel_le_priorProduct {m n : ℕ}
    (A : ℝ → Matrix (Fin m) (Fin n) ℝ) {S_x : Matrix (Fin n) (Fin n) ℝ} (hS : S_x.PosDef)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c : ℝ) {σ_c α_lam β_lam α_δ β_δ : ℝ}
    (hσ : 0 < σ_c) (hα_lam : 0 < α_lam) (hβ_lam : 0 < β_lam)
    (hα_δ : 0 < α_δ) (hβ_δ : 0 < β_δ)
    {z : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ} (hlam : 0 < z.2.2.1) (hδ : 0 < z.2.2.2) :
    posteriorKernel A S_x b μ_c σ_c α_lam β_lam α_δ β_δ z ≤
      ((priorNormConst m n S_x σ_c α_lam β_lam α_δ β_δ)⁻¹ *
        ((2 * Real.pi) ^ (-(m : ℝ) / 2) *
          (Real.Gamma ((m : ℝ) / 2 + α_lam) /
            (Real.Gamma α_lam * β_lam ^ ((m : ℝ) / 2))))) *
      (TauCeti.Probability.multivariateGaussianPDFReal 0 (z.2.2.2⁻¹ • S_x) z.1 *
        (gaussianPDFReal μ_c ⟨σ_c ^ 2, sq_nonneg σ_c⟩ z.2.1 *
          (gammaPDFReal ((m : ℝ) / 2 + α_lam) β_lam z.2.2.1 *
            gammaPDFReal α_δ β_δ z.2.2.2))) := by
  set a_lam : ℝ := (m : ℝ) / 2 + α_lam
  have ha_lam : 0 < a_lam := by positivity
  set v_c : ℝ≥0 := ⟨σ_c ^ 2, sq_nonneg σ_c⟩
  have hP := priorNormConst_pos m n hS hσ hα_lam hβ_lam hα_δ hβ_δ
  have hlik_le : gaussianLikelihoodPDF A b z.1 z.2.1 z.2.2.1 ≤
      (2 * Real.pi) ^ (-(m : ℝ) / 2) * z.2.2.1 ^ ((m : ℝ) / 2) := by
    rw [gaussianLikelihoodPDF_eq A b z.1 z.2.1 hlam]
    have hpi : 0 < 2 * Real.pi := by positivity
    have hexp : Real.exp (-(z.2.2.1 / 2) * ‖(A z.2.1).toEuclideanLin z.1 - b‖ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
    calc (z.2.2.1 / (2 * Real.pi)) ^ ((m : ℝ) / 2) *
          Real.exp (-(z.2.2.1 / 2) * ‖(A z.2.1).toEuclideanLin z.1 - b‖ ^ 2)
        ≤ (z.2.2.1 / (2 * Real.pi)) ^ ((m : ℝ) / 2) * 1 :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = (2 * Real.pi) ^ (-(m : ℝ) / 2) * z.2.2.1 ^ ((m : ℝ) / 2) := by
          rw [mul_one, Real.div_rpow hlam.le hpi.le,
            show -(m : ℝ) / 2 = -((m : ℝ) / 2) by ring, Real.rpow_neg hpi.le]; ring
  have hgam_shift : z.2.2.1 ^ ((m : ℝ) / 2) * gammaPDFReal α_lam β_lam z.2.2.1 =
      (Real.Gamma a_lam / (Real.Gamma α_lam * β_lam ^ ((m : ℝ) / 2))) *
        gammaPDFReal a_lam β_lam z.2.2.1 := by
    rw [TauCeti.Probability.gammaPDFReal_of_nonneg hlam.le,
      TauCeti.Probability.gammaPDFReal_of_nonneg hlam.le,
      show a_lam - 1 = (m : ℝ) / 2 + (α_lam - 1) by simp only [a_lam]; ring,
      Real.rpow_add hlam, show a_lam = (m : ℝ) / 2 + α_lam from rfl, Real.rpow_add hβ_lam]
    have hG1 := (Real.Gamma_pos_of_pos ha_lam).ne'
    have hG2 := (Real.Gamma_pos_of_pos hα_lam).ne'
    have hb1 := (Real.rpow_pos_of_pos hβ_lam ((m : ℝ) / 2)).ne'
    field_simp
  have hjb := jointBayesDensity_eq_priorNormConst_mul_posteriorKernel
    A hS b μ_c hσ α_lam β_lam α_δ β_δ z
  have hker_eq : posteriorKernel A S_x b μ_c σ_c α_lam β_lam α_δ β_δ z =
      (priorNormConst m n S_x σ_c α_lam β_lam α_δ β_δ)⁻¹ *
        jointBayesDensity A S_x b μ_c σ_c α_lam β_lam α_δ β_δ z := by
    rw [hjb, inv_mul_cancel_left₀ hP.ne']
  rw [hker_eq, jointBayesDensity_of_pos A S_x b μ_c σ_c α_lam β_lam α_δ β_δ hlam hδ]
  have hp_nn := TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 (z.2.2.2⁻¹ • S_x) z.1
  have hg_nn := gaussianPDFReal_nonneg μ_c v_c z.2.1
  have hgam0_nn := gammaPDFReal_nonneg hα_lam hβ_lam z.2.2.1
  have hgam2_nn := gammaPDFReal_nonneg hα_δ hβ_δ z.2.2.2
  have hrest_nn : 0 ≤ (priorNormConst m n S_x σ_c α_lam β_lam α_δ β_δ)⁻¹ *
      (TauCeti.Probability.multivariateGaussianPDFReal 0 (z.2.2.2⁻¹ • S_x) z.1 *
        gaussianPDFReal μ_c v_c z.2.1 * gammaPDFReal α_δ β_δ z.2.2.2 *
        gammaPDFReal α_lam β_lam z.2.2.1) := by positivity
  calc (priorNormConst m n S_x σ_c α_lam β_lam α_δ β_δ)⁻¹ *
        (gaussianLikelihoodPDF A b z.1 z.2.1 z.2.2.1 *
          TauCeti.Probability.multivariateGaussianPDFReal 0 (z.2.2.2⁻¹ • S_x) z.1 *
          gaussianPDFReal μ_c v_c z.2.1 * gammaPDFReal α_δ β_δ z.2.2.2 *
          gammaPDFReal α_lam β_lam z.2.2.1)
      = gaussianLikelihoodPDF A b z.1 z.2.1 z.2.2.1 *
          ((priorNormConst m n S_x σ_c α_lam β_lam α_δ β_δ)⁻¹ *
            (TauCeti.Probability.multivariateGaussianPDFReal 0 (z.2.2.2⁻¹ • S_x) z.1 *
              gaussianPDFReal μ_c v_c z.2.1 * gammaPDFReal α_δ β_δ z.2.2.2 *
              gammaPDFReal α_lam β_lam z.2.2.1)) := by ring
    _ ≤ ((2 * Real.pi) ^ (-(m : ℝ) / 2) * z.2.2.1 ^ ((m : ℝ) / 2)) *
          ((priorNormConst m n S_x σ_c α_lam β_lam α_δ β_δ)⁻¹ *
            (TauCeti.Probability.multivariateGaussianPDFReal 0 (z.2.2.2⁻¹ • S_x) z.1 *
              gaussianPDFReal μ_c v_c z.2.1 * gammaPDFReal α_δ β_δ z.2.2.2 *
              gammaPDFReal α_lam β_lam z.2.2.1)) :=
        mul_le_mul_of_nonneg_right hlik_le hrest_nn
    _ = (priorNormConst m n S_x σ_c α_lam β_lam α_δ β_δ)⁻¹ *
          (2 * Real.pi) ^ (-(m : ℝ) / 2) *
          (z.2.2.1 ^ ((m : ℝ) / 2) * gammaPDFReal α_lam β_lam z.2.2.1) *
          TauCeti.Probability.multivariateGaussianPDFReal 0 (z.2.2.2⁻¹ • S_x) z.1 *
          gaussianPDFReal μ_c v_c z.2.1 * gammaPDFReal α_δ β_δ z.2.2.2 := by ring
    _ = _ := by rw [hgam_shift]; simp only [a_lam, v_c]; ring

/-- Finite upper bound on the lower Lebesgue integral of `posteriorKernel` for any forward map `A`,
positive-definite `S_x`, positive prior/hyperprior parameters, and any `b`. -/
theorem lintegral_posteriorKernel_ne_top {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    {S_x : Matrix (Fin n) (Fin n) ℝ} (hS : S_x.PosDef)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c : ℝ) {σ_c α_lam β_lam α_δ β_δ : ℝ}
    (hσ : 0 < σ_c) (hα_lam : 0 < α_lam) (hβ_lam : 0 < β_lam)
    (hα_δ : 0 < α_δ) (hβ_δ : 0 < β_δ) :
    ∫⁻ z, ENNReal.ofReal
      (posteriorKernel A S_x b μ_c σ_c α_lam β_lam α_δ β_δ z) ∂volume ≠ ⊤ := by
  set a_lam : ℝ := (m : ℝ) / 2 + α_lam
  have ha_lam : 0 < a_lam := by positivity
  set v_c : ℝ≥0 := ⟨σ_c ^ 2, sq_nonneg σ_c⟩
  have hv_c : v_c ≠ 0 := fun h0 ↦ (pow_ne_zero 2 hσ.ne') (congrArg NNReal.toReal h0)
  have hP := priorNormConst_pos m n hS hσ hα_lam hβ_lam hα_δ hβ_δ
  set C_maj : ℝ := (priorNormConst m n S_x σ_c α_lam β_lam α_δ β_δ)⁻¹ *
    ((2 * Real.pi) ^ (-(m : ℝ) / 2) *
      (Real.Gamma a_lam / (Real.Gamma α_lam * β_lam ^ ((m : ℝ) / 2))))
  have hC_pos : 0 < C_maj := by
    have hG1 : 0 < Real.Gamma a_lam := Real.Gamma_pos_of_pos ha_lam
    have hG2 : 0 < Real.Gamma α_lam := Real.Gamma_pos_of_pos hα_lam
    positivity
  let priorXENN : EuclideanSpace ℝ (Fin n) × ℝ → ℝ≥0∞ := fun p ↦
    if 0 < p.2 then
      ENNReal.ofReal ((2 * Real.pi) ^ (-(n : ℝ) / 2) * S_x.det ^ (-(1 : ℝ) / 2) *
        p.2 ^ ((n : ℝ) / 2) * Real.exp (-(p.2 / 2) * weightedNormSq S_x p.1))
    else 0
  have hpriorX_meas : Measurable priorXENN :=
    Measurable.ite (measurableSet_lt measurable_const measurable_snd)
      (Measurable.ennreal_ofReal (((measurable_snd.pow_const _).const_mul _).mul
        (Real.measurable_exp.comp (((measurable_snd.div_const 2).neg).mul
          ((measurable_weightedNormSq S_x).comp measurable_fst)))))
      measurable_const
  have hpriorX_int : ∀ δ : ℝ, ∫⁻ x, priorXENN (x, δ) ∂volume ≤ 1 := fun δ ↦ by
    by_cases hδ : 0 < δ
    · have heq : (fun x ↦ priorXENN (x, δ)) =
          TauCeti.Probability.multivariateGaussianPDF 0 (δ⁻¹ • S_x) := by
        ext x; simp only [priorXENN, ite_eq_left hδ,
          TauCeti.Probability.multivariateGaussianPDF_def, gaussianPriorPDF_eq hS hδ x]
      rw [heq, ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
        ← TauCeti.Probability.multivariateGaussian_eq_withDensity
          (hS.smul (inv_pos.mpr hδ)) 0, measure_univ]
    · simp [priorXENN, hδ]
  have hg1_meas : Measurable (gammaPDF a_lam β_lam) := (measurable_gammaPDFReal _ _).ennreal_ofReal
  have hg2_meas : Measurable (gammaPDF α_δ β_δ) := (measurable_gammaPDFReal _ _).ennreal_ofReal
  let maj : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ → ℝ≥0∞ := fun z ↦
    priorXENN (z.1, z.2.2.2) *
      (gaussianPDF μ_c v_c z.2.1 * (gammaPDF a_lam β_lam z.2.2.1 * gammaPDF α_δ β_δ z.2.2.2))
  have hmaj_meas : Measurable maj :=
    (hpriorX_meas.comp (measurable_fst.prodMk
      (measurable_snd.comp (measurable_snd.comp measurable_snd)))).mul
      (((measurable_gaussianPDF μ_c v_c).comp (measurable_fst.comp measurable_snd)).mul
        ((hg1_meas.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))).mul
          (hg2_meas.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
  have hle_pt : ∀ z : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ,
      ENNReal.ofReal (posteriorKernel A S_x b μ_c σ_c α_lam β_lam α_δ β_δ z) ≤
        ENNReal.ofReal C_maj * maj z := fun z ↦ by
    by_cases h : 0 < z.2.2.1 ∧ 0 < z.2.2.2
    · rcases h with ⟨hlam, hδ⟩
      have hp_nn := TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 (z.2.2.2⁻¹ • S_x) z.1
      have hg_nn := gaussianPDFReal_nonneg μ_c v_c z.2.1
      have hgam1_nn := gammaPDFReal_nonneg ha_lam hβ_lam z.2.2.1
      have hker_le : posteriorKernel A S_x b μ_c σ_c α_lam β_lam α_δ β_δ z ≤
          C_maj * (TauCeti.Probability.multivariateGaussianPDFReal 0 (z.2.2.2⁻¹ • S_x) z.1 *
            (gaussianPDFReal μ_c v_c z.2.1 *
              (gammaPDFReal a_lam β_lam z.2.2.1 * gammaPDFReal α_δ β_δ z.2.2.2))) :=
        posteriorKernel_le_priorProduct A hS b μ_c hσ hα_lam hβ_lam hα_δ hβ_δ hlam hδ
      refine (ENNReal.ofReal_le_ofReal hker_le).trans_eq ?_
      simp only [maj, priorXENN, ite_eq_left hδ, ← gaussianPriorPDF_eq hS hδ z.1,
        gaussianPDF_def, gammaPDF]
      rw [ENNReal.ofReal_mul hC_pos.le, ENNReal.ofReal_mul hp_nn,
        ENNReal.ofReal_mul hg_nn, ENNReal.ofReal_mul hgam1_nn]
    · rw [posteriorKernel_of_not_pos A S_x b μ_c σ_c α_lam β_lam α_δ β_δ h, ENNReal.ofReal_zero]
      exact bot_le
  have hmaj_int : ∫⁻ z, maj z ∂volume ≤ 1 := by
    rw [Measure.volume_eq_prod (EuclideanSpace ℝ (Fin n)) (ℝ × ℝ × ℝ),
      lintegral_prod_symm _ hmaj_meas.aemeasurable]
    have hinner : ∀ w : ℝ × ℝ × ℝ, (∫⁻ x, maj (x, w) ∂volume) ≤
        gaussianPDF μ_c v_c w.1 *
          (gammaPDF a_lam β_lam w.2.1 * gammaPDF α_δ β_δ w.2.2) := fun w ↦ by
      have hm_slice : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ priorXENN (x, w.2.2)) :=
        hpriorX_meas.comp (measurable_id.prodMk measurable_const)
      simp only [maj]
      rw [lintegral_mul_const _ hm_slice]
      exact mul_le_of_le_one_left' (hpriorX_int w.2.2)
    refine (lintegral_mono hinner).trans_eq ?_
    let g23 : ℝ × ℝ → ℝ≥0∞ := fun p ↦ gammaPDF a_lam β_lam p.1 * gammaPDF α_δ β_δ p.2
    have hg23_meas : Measurable g23 :=
      (hg1_meas.comp measurable_fst).mul (hg2_meas.comp measurable_snd)
    have h23 : ∫⁻ p : ℝ × ℝ, g23 p ∂volume = 1 := by
      rw [Measure.volume_eq_prod ℝ ℝ, lintegral_prod _ hg23_meas.aemeasurable]
      simp_rw [g23, lintegral_const_mul _ hg2_meas, lintegral_gammaPDF_eq_one hα_δ hβ_δ,
        mul_one, lintegral_gammaPDF_eq_one ha_lam hβ_lam]
    have h123_meas : Measurable (fun w : ℝ × (ℝ × ℝ) ↦ gaussianPDF μ_c v_c w.1 * g23 w.2) :=
      ((measurable_gaussianPDF μ_c v_c).comp measurable_fst).mul (hg23_meas.comp measurable_snd)
    change ∫⁻ w : ℝ × (ℝ × ℝ), gaussianPDF μ_c v_c w.1 * g23 w.2 ∂volume = 1
    rw [Measure.volume_eq_prod ℝ (ℝ × ℝ), lintegral_prod _ h123_meas.aemeasurable]
    simp_rw [lintegral_const_mul _ hg23_meas, h23, mul_one, lintegral_gaussianPDF_eq_one μ_c hv_c]
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := C_maj))
    (ne_top_of_le_ne_top ENNReal.one_ne_top hmaj_int)) ?_
  exact (lintegral_mono hle_pt).trans_eq (lintegral_const_mul _ hmaj_meas)

/-- Unconditional Bochner integrability of `posteriorKernel` on
`EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ`. -/
theorem integrable_posteriorKernel {m n : ℕ} {A : ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hA : Measurable A) {S_x : Matrix (Fin n) (Fin n) ℝ} (hS : S_x.PosDef)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c : ℝ) {σ_c α_lam β_lam α_δ β_δ : ℝ}
    (hσ : 0 < σ_c) (hα_lam : 0 < α_lam) (hβ_lam : 0 < β_lam)
    (hα_δ : 0 < α_δ) (hβ_δ : 0 < β_δ) :
    Integrable (posteriorKernel A S_x b μ_c σ_c α_lam β_lam α_δ β_δ) volume := by
  refine ⟨(measurable_posteriorKernel hA S_x b μ_c σ_c α_lam β_lam α_δ β_δ).aestronglyMeasurable,
    ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _
    (posteriorKernel_nonneg A S_x b μ_c σ_c α_lam β_lam α_δ β_δ))]
  exact (lintegral_posteriorKernel_ne_top A hS b μ_c hσ hα_lam hβ_lam hα_δ hβ_δ).lt_top

/-- Strict positivity of the lower Lebesgue integral of `posteriorKernel`. -/
theorem lintegral_posteriorKernel_pos {m n : ℕ} {A : ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hA : Measurable A) (S_x : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (μ_c σ_c α_lam β_lam α_δ β_δ : ℝ) :
    0 < ∫⁻ z, ENNReal.ofReal
      (posteriorKernel A S_x b μ_c σ_c α_lam β_lam α_δ β_δ z) ∂volume := by
  rw [lintegral_pos_iff_support
    (measurable_posteriorKernel hA S_x b μ_c σ_c α_lam β_lam α_δ β_δ).ennreal_ofReal]
  let U : Set (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ) :=
    Set.univ ×ˢ (Set.univ ×ˢ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)))
  have hU_open : IsOpen U := isOpen_univ.prod (isOpen_univ.prod (isOpen_Ioi.prod isOpen_Ioi))
  have hU_ne : U.Nonempty := ⟨(0, 0, 1, 1), by simp [U]⟩
  have hU_sub : U ⊆ Function.support (fun z ↦ ENNReal.ofReal
      (posteriorKernel A S_x b μ_c σ_c α_lam β_lam α_δ β_δ z)) := fun z hz ↦ by
    simp only [U, Set.mem_prod, Set.mem_univ, Set.mem_Ioi, true_and] at hz
    rw [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact posteriorKernel_pos A S_x b μ_c σ_c α_lam β_lam α_δ β_δ hz.1 hz.2
  exact (hU_open.measure_pos volume hU_ne).trans_le (measure_mono hU_sub)

/-- Normalizing partition constant `Z(b) = ∫ posteriorKernel(z) dz` of the joint posterior. -/
def posteriorPartitionZ {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (S_x : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (μ_c σ_c α_lam β_lam α_δ β_δ : ℝ) : ℝ :=
  ∫ z, posteriorKernel A S_x b μ_c σ_c α_lam β_lam α_δ β_δ z ∂volume

/-- Definitional unfolding of `ProbabilityTheory.BayesianCT.posteriorPartitionZ`. -/
theorem posteriorPartitionZ_def {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (S_x : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c α_lam β_lam : ℝ) :
    posteriorPartitionZ A S_x b μ_c σ_c α_lam β_lam = fun α_δ β_δ ↦
      ∫ z, posteriorKernel A S_x b μ_c σ_c α_lam β_lam α_δ β_δ z ∂volume := rfl

/-- Evaluation form of `ProbabilityTheory.BayesianCT.posteriorPartitionZ`. -/
@[simp, grind =]
theorem posteriorPartitionZ_apply {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (S_x : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (μ_c σ_c α_lam β_lam α_δ β_δ : ℝ) :
    posteriorPartitionZ A S_x b μ_c σ_c α_lam β_lam α_δ β_δ =
      ∫ z, posteriorKernel A S_x b μ_c σ_c α_lam β_lam α_δ β_δ z ∂volume := rfl

/-- Exact bridge `ENNReal.ofReal (posteriorPartitionZ ...) = ∫⁻ ofReal (posteriorKernel ...)`. -/
theorem ofReal_posteriorPartitionZ_eq_lintegral {m n : ℕ}
    {A : ℝ → Matrix (Fin m) (Fin n) ℝ} (hA : Measurable A)
    {S_x : Matrix (Fin n) (Fin n) ℝ} (hS : S_x.PosDef) (b : EuclideanSpace ℝ (Fin m)) (μ_c : ℝ)
    {σ_c α_lam β_lam α_δ β_δ : ℝ} (hσ : 0 < σ_c) (hα_lam : 0 < α_lam) (hβ_lam : 0 < β_lam)
    (hα_δ : 0 < α_δ) (hβ_δ : 0 < β_δ) :
    ENNReal.ofReal (posteriorPartitionZ A S_x b μ_c σ_c α_lam β_lam α_δ β_δ) =
      ∫⁻ z, ENNReal.ofReal
        (posteriorKernel A S_x b μ_c σ_c α_lam β_lam α_δ β_δ z) ∂volume :=
  ofReal_integral_eq_lintegral_ofReal
    (integrable_posteriorKernel hA hS b μ_c hσ hα_lam hβ_lam hα_δ hβ_δ)
    (ae_of_all _ (posteriorKernel_nonneg A S_x b μ_c σ_c α_lam β_lam α_δ β_δ))

/-- Strict positivity of `posteriorPartitionZ`. -/
theorem posteriorPartitionZ_pos {m n : ℕ} {A : ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hA : Measurable A) {S_x : Matrix (Fin n) (Fin n) ℝ} (hS : S_x.PosDef)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c : ℝ) {σ_c α_lam β_lam α_δ β_δ : ℝ}
    (hσ : 0 < σ_c) (hα_lam : 0 < α_lam) (hβ_lam : 0 < β_lam)
    (hα_δ : 0 < α_δ) (hβ_δ : 0 < β_δ) :
    0 < posteriorPartitionZ A S_x b μ_c σ_c α_lam β_lam α_δ β_δ := by
  rw [← ENNReal.ofReal_pos,
    ofReal_posteriorPartitionZ_eq_lintegral hA hS b μ_c hσ hα_lam hβ_lam hα_δ hβ_δ]
  exact lintegral_posteriorKernel_pos hA S_x b μ_c σ_c α_lam β_lam α_δ β_δ

/-- Full normalized joint posterior measure on `EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ`. -/
def posteriorMeasure {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (S_x : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (μ_c σ_c α_lam β_lam α_δ β_δ : ℝ) :
    Measure (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ) :=
  ProbabilityTheory.normalizedDensityMeasure MeasureTheory.volume
    (fun z ↦ ENNReal.ofReal (posteriorKernel A S_x b μ_c σ_c α_lam β_lam α_δ β_δ z))

/-- Definitional unfolding of `ProbabilityTheory.BayesianCT.posteriorMeasure`. -/
theorem posteriorMeasure_def {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (S_x : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (μ_c σ_c α_lam β_lam α_δ β_δ : ℝ) :
    posteriorMeasure A S_x b μ_c σ_c α_lam β_lam α_δ β_δ =
      ProbabilityTheory.normalizedDensityMeasure MeasureTheory.volume
        (fun z ↦ ENNReal.ofReal (posteriorKernel A S_x b μ_c σ_c α_lam β_lam α_δ β_δ z)) := rfl

/-- Measurable-set evaluation of `posteriorMeasure`. -/
@[simp, grind =]
theorem posteriorMeasure_apply {m n : ℕ} (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (S_x : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (μ_c σ_c α_lam β_lam α_δ β_δ : ℝ)
    {s : Set (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ)} (hs : MeasurableSet s) :
    posteriorMeasure A S_x b μ_c σ_c α_lam β_lam α_δ β_δ s =
      (∫⁻ z, ENNReal.ofReal
        (posteriorKernel A S_x b μ_c σ_c α_lam β_lam α_δ β_δ z) ∂volume)⁻¹ *
      ∫⁻ z in s, ENNReal.ofReal
        (posteriorKernel A S_x b μ_c σ_c α_lam β_lam α_δ β_δ z) ∂volume := by
  rw [posteriorMeasure_def, normalizedDensityMeasure_apply _ _ hs]

/-- Unconditional properness: for any measurable forward operator `A`, positive-definite `S_x`,
positive prior/hyperprior parameters, and arbitrary observation `b`, `posteriorMeasure` is a
probability measure. -/
theorem isProbabilityMeasure_posteriorMeasure {m n : ℕ} {A : ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hA : Measurable A) {S_x : Matrix (Fin n) (Fin n) ℝ} (hS : S_x.PosDef)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c : ℝ) {σ_c α_lam β_lam α_δ β_δ : ℝ}
    (hσ : 0 < σ_c) (hα_lam : 0 < α_lam) (hβ_lam : 0 < β_lam)
    (hα_δ : 0 < α_δ) (hβ_δ : 0 < β_δ) :
    IsProbabilityMeasure (posteriorMeasure A S_x b μ_c σ_c α_lam β_lam α_δ β_δ) :=
  ProbabilityTheory.isProbabilityMeasure_normalizedDensityMeasure
    (lintegral_posteriorKernel_pos hA S_x b μ_c σ_c α_lam β_lam α_δ β_δ)
    (lintegral_posteriorKernel_ne_top A hS b μ_c hσ hα_lam hβ_lam hα_δ hβ_δ)

/-- Normalizing `jointBayesDensity` yields the exact same posterior measure as normalizing
`posteriorKernel`. -/
theorem normalizedDensityMeasure_jointBayesDensity_eq_posteriorMeasure {m n : ℕ}
    {A : ℝ → Matrix (Fin m) (Fin n) ℝ} {S_x : Matrix (Fin n) (Fin n) ℝ} (hS : S_x.PosDef)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c : ℝ) {σ_c α_lam β_lam α_δ β_δ : ℝ}
    (hσ : 0 < σ_c) (hα_lam : 0 < α_lam) (hβ_lam : 0 < β_lam)
    (hα_δ : 0 < α_δ) (hβ_δ : 0 < β_δ) :
    ProbabilityTheory.normalizedDensityMeasure MeasureTheory.volume
      (fun z ↦ ENNReal.ofReal (jointBayesDensity A S_x b μ_c σ_c α_lam β_lam α_δ β_δ z)) =
      posteriorMeasure A S_x b μ_c σ_c α_lam β_lam α_δ β_δ :=
  normalizedDensityMeasure_ofReal_const_mul
    (priorNormConst_pos m n hS hσ hα_lam hβ_lam hα_δ hβ_δ)
    (jointBayesDensity_eq_priorNormConst_mul_posteriorKernel A hS b μ_c hσ α_lam β_lam α_δ β_δ)

end PriorsAndJointPosterior

end ProbabilityTheory.BayesianCT
