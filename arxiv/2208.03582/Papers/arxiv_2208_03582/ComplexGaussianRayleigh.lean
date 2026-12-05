module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emre Arslan, Fatih Kilinc, Sultangali
   Arzykulov, Ali Tugberk Dogukan, Abdulkadir Celik, Ertugrul Basar, Ahmad M. Eltawil,
   "Reconfigurable Intelligent Surface Enabled Over-the-Air Uplink Non-orthogonal Multiple
   Access", arXiv:2208.03582 (v1), https://arxiv.org/abs/2208.03582. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Transforms
public import TauCeti.Probability.Distributions.Chi.Moments
public import TauCeti.Probability.Distributions.Exponential.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Circularly Symmetric Complex Gaussian and Rayleigh Foundations

This module formalizes the scalar circularly symmetric complex Gaussian distribution
$\mathcal{CN}(0, \sigma^2)$ on `ℂ` and its associated Rayleigh modulus distribution on
canonical `TauCeti.Probability` and `Mathlib` carriers, covering all nonnegative variance
parameters `0 ≤ sigmaSq` (including the degenerate point-mass regime `sigmaSq = 0`).

## Main declarations

* `complexGaussianCov`, `complexGaussianLaw`: the `1 × 1` complex covariance matrix and the
  induced circularly symmetric complex Gaussian probability measure on `ℂ`.
* `map_re_im_complexGaussianLaw`, `hasLaw_re_complexGaussianLaw`, `hasLaw_im_complexGaussianLaw`,
  `indepFun_re_im_complexGaussianLaw`: coordinate splitting into independent centered real
  Gaussians of variance `sigmaSq / 2`.
* `map_norm_complexGaussianLaw`, `map_norm_sq_complexGaussianLaw`: identification of the
  modulus as a two-degree Rayleigh (`chiMeasure 2`) law for `0 < sigmaSq` and of the squared
  modulus as a scaled rate-one exponential law for `0 ≤ sigmaSq`.
* Exact moments and variances for `0 ≤ sigmaSq`: complex mean and pseudocovariance (`0`),
  coordinate variances (`sigmaSq / 2`) and covariance (`0`), second modulus moment (`sigmaSq`),
  Rayleigh mean (`Real.sqrt sigmaSq * Real.sqrt (Real.pi / 4)`), Rayleigh variance
  (`sigmaSq * (1 - Real.pi / 4)`), third modulus moment
  (`3 * sigmaSq * Real.sqrt sigmaSq * Real.sqrt Real.pi / 4`), and fourth modulus moment
  (`2 * sigmaSq ^ 2`).
* `charFunDual_complexGaussianLaw`, `map_const_mul_complexGaussianLaw`,
  `hasLaw_unit_mul_of_indepFun`, `nullSingletonClass_complexGaussianLaw`,
  `hasLaw_phaseCancel_mul_right`: characteristic function, deterministic and independent random
  unit-circle rotational invariance, and phase-cancellation invariance for products of
  independent complex Gaussian variables.

## Source correspondence

* E. Arslan et al., "Reconfigurable Intelligent Surface Enabled Over-the-Air Uplink
  Non-orthogonal Multiple Access", arXiv:2208.03582v1, Section II (channel and noise models
  $\mathcal{CN}(0, \sigma^2)$ and coherent phase alignment) and Section III / Appendices A–C
  (Rayleigh moments and rotational phase invariance of $E_m$, $B_n$, and $C_m$).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ComplexOrder RealInnerProductSpace Matrix

namespace Papers.arxiv_2208_03582

/-! ### Covariance matrix and measure definition -/

/-- The `1 × 1` Hermitian covariance matrix `(sigmaSq : ℂ)` on `Unit` for a scalar circularly
symmetric complex Gaussian `CN(0, sigmaSq)`. -/
def complexGaussianCov (sigmaSq : ℝ) : Matrix Unit Unit ℂ :=
  Matrix.of fun _ _ ↦ (sigmaSq : ℂ)

/-- Entry evaluation for `complexGaussianCov`. -/
@[simp]
theorem complexGaussianCov_apply (sigmaSq : ℝ) (i j : Unit) :
    complexGaussianCov sigmaSq i j = (sigmaSq : ℂ) :=
  rfl

/-- Zero variance gives the zero covariance matrix. -/
@[simp]
theorem complexGaussianCov_zero : complexGaussianCov 0 = 0 := by
  ext i j
  simp

/-- For nonnegative `sigmaSq`, `complexGaussianCov sigmaSq` is Hermitian positive
semidefinite. -/
theorem posSemidef_complexGaussianCov {sigmaSq : ℝ} (h : 0 ≤ sigmaSq) :
    (complexGaussianCov sigmaSq).PosSemidef := by
  have heq : complexGaussianCov sigmaSq = fun _ _ : Unit ↦ (sigmaSq : ℂ) := by
    ext i j
    rfl
  rw [heq]
  exact TauCeti.posSemidef_const_of_nonneg (R := ℂ) (α := Unit)
    (RCLike.nonneg_iff.mpr ⟨h, rfl⟩ : (0 : ℂ) ≤ (sigmaSq : ℂ))

/-- The circularly symmetric complex Gaussian distribution `CN(0, sigmaSq)` on `ℂ`, defined as
the coordinate pushforward of `TauCeti.Probability.properComplexGaussianMeasure` on `Unit → ℂ`. -/
def complexGaussianLaw (sigmaSq : ℝ) : Measure ℂ :=
  (TauCeti.Probability.properComplexGaussianMeasure (fun _ : Unit ↦ (0 : ℂ))
    (complexGaussianCov sigmaSq)).map (fun f ↦ f ())

/-- Unfolding lemma for `complexGaussianLaw`. -/
theorem complexGaussianLaw_def (sigmaSq : ℝ) :
    complexGaussianLaw sigmaSq =
      (TauCeti.Probability.properComplexGaussianMeasure (fun _ : Unit ↦ (0 : ℂ))
        (complexGaussianCov sigmaSq)).map (fun f ↦ f ()) :=
  rfl

/-- `complexGaussianLaw sigmaSq` is a probability measure for every real parameter `sigmaSq`. -/
@[simp]
instance isProbabilityMeasure_complexGaussianLaw (sigmaSq : ℝ) :
    IsProbabilityMeasure (complexGaussianLaw sigmaSq) := by
  rw [complexGaussianLaw_def]
  infer_instance

/-- `complexGaussianLaw sigmaSq` is a Gaussian measure on `ℂ` regarded as a real Banach
space. -/
instance isGaussian_complexGaussianLaw (sigmaSq : ℝ) :
    IsGaussian (complexGaussianLaw sigmaSq) := by
  rw [complexGaussianLaw_def]
  exact isGaussian_map (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit ↦ ℂ) ())

/-- At zero variance, `complexGaussianLaw 0` is the Dirac point mass at `0`. -/
@[simp]
theorem complexGaussianLaw_zero : complexGaussianLaw 0 = Measure.dirac 0 := by
  rw [complexGaussianLaw_def, complexGaussianCov_zero,
    TauCeti.Probability.properComplexGaussianMeasure_zero,
    Measure.map_dirac' (measurable_pi_apply ())]

private lemma not_posSemidef_complexGaussianCov_of_neg {sigmaSq : ℝ} (h : sigmaSq < 0) :
    ¬ (complexGaussianCov sigmaSq).PosSemidef := by
  intro hpos
  have hdiag : (0 : ℂ) ≤ complexGaussianCov sigmaSq () () := hpos.diag_nonneg
  exact absurd (RCLike.nonneg_iff.mp hdiag).1 (not_le.mpr h)

private lemma complexGaussianLaw_of_neg {sigmaSq : ℝ} (h : sigmaSq < 0) :
    complexGaussianLaw sigmaSq = Measure.dirac 0 := by
  rw [complexGaussianLaw_def,
    TauCeti.Probability.properComplexGaussianMeasure_of_not_posSemidef _
      (not_posSemidef_complexGaussianCov_of_neg h),
    Measure.map_dirac' (measurable_pi_apply ())]

/-! ### Coordinate and modulus laws -/

/-- The real and imaginary parts of `complexGaussianLaw sigmaSq` (`0 ≤ sigmaSq`) have the
product law of two independent centered real Gaussians with variance `sigmaSq / 2`. -/
theorem map_re_im_complexGaussianLaw {sigmaSq : ℝ} (h : 0 ≤ sigmaSq) :
    (complexGaussianLaw sigmaSq).map (fun z : ℂ ↦ (z.re, z.im)) =
      (gaussianReal 0 (sigmaSq / 2).toNNReal).prod (gaussianReal 0 (sigmaSq / 2).toNNReal) := by
  rw [complexGaussianLaw_def, Measure.map_map (by fun_prop) (by fun_prop)]
  simpa [Function.comp_def] using
    TauCeti.Probability.map_re_im_sub_eval_properComplexGaussianMeasure
      (fun _ : Unit ↦ (0 : ℂ)) (posSemidef_complexGaussianCov h) ()

/-- The real part under `complexGaussianLaw sigmaSq` (`0 ≤ sigmaSq`) has law
`gaussianReal 0 (sigmaSq / 2).toNNReal`. -/
theorem hasLaw_re_complexGaussianLaw {sigmaSq : ℝ} (h : 0 ≤ sigmaSq) :
    HasLaw (fun z : ℂ ↦ z.re) (gaussianReal 0 (sigmaSq / 2).toNNReal)
      (complexGaussianLaw sigmaSq) := by
  have hpair : HasLaw (fun z : ℂ ↦ (z.re, z.im))
      ((gaussianReal 0 (sigmaSq / 2).toNNReal).prod (gaussianReal 0 (sigmaSq / 2).toNNReal))
      (complexGaussianLaw sigmaSq) :=
    ⟨by fun_prop, map_re_im_complexGaussianLaw h⟩
  simpa [Function.comp_def] using
    (measurePreserving_fst (μ := gaussianReal 0 (sigmaSq / 2).toNNReal)
      (ν := gaussianReal 0 (sigmaSq / 2).toNNReal)).hasLaw.comp hpair

/-- The imaginary part under `complexGaussianLaw sigmaSq` (`0 ≤ sigmaSq`) has law
`gaussianReal 0 (sigmaSq / 2).toNNReal`. -/
theorem hasLaw_im_complexGaussianLaw {sigmaSq : ℝ} (h : 0 ≤ sigmaSq) :
    HasLaw (fun z : ℂ ↦ z.im) (gaussianReal 0 (sigmaSq / 2).toNNReal)
      (complexGaussianLaw sigmaSq) := by
  have hpair : HasLaw (fun z : ℂ ↦ (z.re, z.im))
      ((gaussianReal 0 (sigmaSq / 2).toNNReal).prod (gaussianReal 0 (sigmaSq / 2).toNNReal))
      (complexGaussianLaw sigmaSq) :=
    ⟨by fun_prop, map_re_im_complexGaussianLaw h⟩
  simpa [Function.comp_def] using
    (measurePreserving_snd (μ := gaussianReal 0 (sigmaSq / 2).toNNReal)
      (ν := gaussianReal 0 (sigmaSq / 2).toNNReal)).hasLaw.comp hpair

/-- The real and imaginary parts are independent under `complexGaussianLaw sigmaSq`
(`0 ≤ sigmaSq`). -/
theorem indepFun_re_im_complexGaussianLaw {sigmaSq : ℝ} (h : 0 ≤ sigmaSq) :
    IndepFun (fun z : ℂ ↦ z.re) (fun z : ℂ ↦ z.im) (complexGaussianLaw sigmaSq) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop),
    map_re_im_complexGaussianLaw h, (hasLaw_re_complexGaussianLaw h).map_eq,
    (hasLaw_im_complexGaussianLaw h).map_eq]

/-- For strictly positive variance `0 < sigmaSq`, the modulus `‖z‖` under
`complexGaussianLaw sigmaSq` has the Rayleigh (`chiMeasure 2`) law with scale
`Real.sqrt (sigmaSq / 2)`. -/
theorem map_norm_complexGaussianLaw {sigmaSq : ℝ} (h : 0 < sigmaSq) :
    (complexGaussianLaw sigmaSq).map (fun z : ℂ ↦ ‖z‖) =
      TauCeti.Probability.chiMeasure 2 (Real.sqrt (sigmaSq / 2)) := by
  rw [complexGaussianLaw_def, Measure.map_map (by fun_prop) (by fun_prop)]
  simpa [Function.comp_def] using
    TauCeti.Probability.map_norm_sub_eval_properComplexGaussianMeasure
      (fun _ : Unit ↦ (0 : ℂ)) (posSemidef_complexGaussianCov h.le) () (by simpa using h)

/-- For all `0 ≤ sigmaSq`, the squared modulus `‖z‖ ^ 2` under `complexGaussianLaw sigmaSq`
has the law of `sigmaSq * X` where `X ~ expMeasure 1`. -/
theorem map_norm_sq_complexGaussianLaw {sigmaSq : ℝ} (h : 0 ≤ sigmaSq) :
    (complexGaussianLaw sigmaSq).map (fun z : ℂ ↦ ‖z‖ ^ 2) =
      (expMeasure 1).map (fun x : ℝ ↦ sigmaSq * x) := by
  rw [complexGaussianLaw_def, Measure.map_map (by fun_prop) (by fun_prop)]
  simpa [Function.comp_def] using
    TauCeti.Probability.map_norm_sq_sub_eval_properComplexGaussianMeasure
      (fun _ : Unit ↦ (0 : ℂ)) (posSemidef_complexGaussianCov h) ()

/-! ### Exact moments and variances -/

/-- Every finite absolute moment of `id : ℂ → ℂ` is finite under `complexGaussianLaw sigmaSq`. -/
theorem memLp_complexGaussianLaw (sigmaSq : ℝ) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp id p (complexGaussianLaw sigmaSq) :=
  IsGaussian.memLp_id (complexGaussianLaw sigmaSq) p hp

/-- Every finite moment of `‖z‖` is finite under `complexGaussianLaw sigmaSq`. -/
theorem memLp_norm_complexGaussianLaw (sigmaSq : ℝ) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun z : ℂ ↦ ‖z‖) p (complexGaussianLaw sigmaSq) :=
  (memLp_complexGaussianLaw sigmaSq p hp).norm

/-- The complex mean of `complexGaussianLaw sigmaSq` is zero. -/
@[simp]
theorem integral_complexGaussianLaw (sigmaSq : ℝ) :
    ∫ z : ℂ, z ∂complexGaussianLaw sigmaSq = 0 := by
  rw [complexGaussianLaw_def, integral_map (measurable_pi_apply ()).aemeasurable (by fun_prop)]
  have hid : Integrable id (TauCeti.Probability.properComplexGaussianMeasure
      (fun _ : Unit ↦ (0 : ℂ)) (complexGaussianCov sigmaSq)) :=
    IsGaussian.integrable_id
  have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit ↦ ℂ) ()).integral_comp_id_comm
    hid
  simpa using hproj

/-- The complex pseudocovariance `E[Z^2]` of `complexGaussianLaw sigmaSq` is zero. -/
@[simp]
theorem integral_sq_complexGaussianLaw (sigmaSq : ℝ) :
    ∫ z : ℂ, z ^ 2 ∂complexGaussianLaw sigmaSq = 0 := by
  by_cases h : 0 ≤ sigmaSq
  · rw [complexGaussianLaw_def, integral_map (measurable_pi_apply ()).aemeasurable (by fun_prop)]
    have hpseudo := TauCeti.Probability.integral_mul_sub_properComplexGaussianMeasure
      (fun _ : Unit ↦ (0 : ℂ)) (posSemidef_complexGaussianCov h) () ()
    simpa [pow_two] using hpseudo
  · rw [complexGaussianLaw_of_neg (lt_of_not_ge h), integral_dirac]
    simp

/-- The mean of the real part under `complexGaussianLaw sigmaSq` is zero. -/
@[simp]
theorem integral_re_complexGaussianLaw (sigmaSq : ℝ) :
    ∫ z : ℂ, z.re ∂complexGaussianLaw sigmaSq = 0 := by
  have h := Complex.reCLM.integral_comp_id_comm
    (IsGaussian.integrable_id (μ := complexGaussianLaw sigmaSq))
  simpa using h

/-- The mean of the imaginary part under `complexGaussianLaw sigmaSq` is zero. -/
@[simp]
theorem integral_im_complexGaussianLaw (sigmaSq : ℝ) :
    ∫ z : ℂ, z.im ∂complexGaussianLaw sigmaSq = 0 := by
  have h := Complex.imCLM.integral_comp_id_comm
    (IsGaussian.integrable_id (μ := complexGaussianLaw sigmaSq))
  simpa using h

/-- The variance of the real part under `complexGaussianLaw sigmaSq` (`0 ≤ sigmaSq`) is
`sigmaSq / 2`. -/
@[simp]
theorem variance_re_complexGaussianLaw {sigmaSq : ℝ} (h : 0 ≤ sigmaSq) :
    variance (fun z : ℂ ↦ z.re) (complexGaussianLaw sigmaSq) = sigmaSq / 2 := by
  rw [(hasLaw_re_complexGaussianLaw h).variance_eq, variance_id_gaussianReal,
    Real.coe_toNNReal _ (by positivity)]

/-- The variance of the imaginary part under `complexGaussianLaw sigmaSq` (`0 ≤ sigmaSq`) is
`sigmaSq / 2`. -/
@[simp]
theorem variance_im_complexGaussianLaw {sigmaSq : ℝ} (h : 0 ≤ sigmaSq) :
    variance (fun z : ℂ ↦ z.im) (complexGaussianLaw sigmaSq) = sigmaSq / 2 := by
  rw [(hasLaw_im_complexGaussianLaw h).variance_eq, variance_id_gaussianReal,
    Real.coe_toNNReal _ (by positivity)]

/-- The covariance between the real and imaginary parts under `complexGaussianLaw sigmaSq` is
zero. -/
@[simp]
theorem covariance_re_im_complexGaussianLaw (sigmaSq : ℝ) :
    cov[fun z : ℂ ↦ z.re, fun z : ℂ ↦ z.im; complexGaussianLaw sigmaSq] = 0 := by
  by_cases h : 0 ≤ sigmaSq
  · have hre : MemLp (fun z : ℂ ↦ z.re) 2 (complexGaussianLaw sigmaSq) :=
      (memLp_complexGaussianLaw sigmaSq 2 (by simp)).continuousLinearMap_comp Complex.reCLM
    have him : MemLp (fun z : ℂ ↦ z.im) 2 (complexGaussianLaw sigmaSq) :=
      (memLp_complexGaussianLaw sigmaSq 2 (by simp)).continuousLinearMap_comp Complex.imCLM
    exact (indepFun_re_im_complexGaussianLaw h).covariance_eq_zero hre him
  · rw [complexGaussianLaw_of_neg (lt_of_not_ge h)]
    simp [covariance]

/-- The second modulus moment `E[‖Z‖^2]` under `complexGaussianLaw sigmaSq` (`0 ≤ sigmaSq`) is
`sigmaSq`. -/
@[simp]
theorem integral_norm_sq_complexGaussianLaw {sigmaSq : ℝ} (h : 0 ≤ sigmaSq) :
    ∫ z : ℂ, ‖z‖ ^ 2 ∂complexGaussianLaw sigmaSq = sigmaSq := by
  rw [complexGaussianLaw_def, integral_map (measurable_pi_apply ()).aemeasurable (by fun_prop)]
  simpa using TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure
    (fun _ : Unit ↦ (0 : ℂ)) (posSemidef_complexGaussianCov h) ()

/-- The Rayleigh mean `E[‖Z‖]` under `complexGaussianLaw sigmaSq` (`0 ≤ sigmaSq`), written as
`Real.sqrt sigmaSq * Real.sqrt Real.pi / 2`. -/
theorem integral_norm_complexGaussianLaw_eq {sigmaSq : ℝ} (h : 0 ≤ sigmaSq) :
    ∫ z : ℂ, ‖z‖ ∂complexGaussianLaw sigmaSq = Real.sqrt sigmaSq * Real.sqrt Real.pi / 2 := by
  rcases h.eq_or_lt with rfl | hpos
  · simp
  · have hmap : ∫ z : ℂ, ‖z‖ ∂complexGaussianLaw sigmaSq =
        ∫ x : ℝ, x ∂TauCeti.Probability.chiMeasure 2 (Real.sqrt (sigmaSq / 2)) := by
      rw [← map_norm_complexGaussianLaw hpos, integral_map (by fun_prop) (by fun_prop)]
    rw [hmap, TauCeti.Probability.integral_id_chiMeasure (by norm_num)
      (Real.sqrt_pos.mpr (by positivity))]
    have hgamma : Real.Gamma ((2 + 1 : ℝ) / 2) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
      rw [show (2 + 1 : ℝ) / 2 = (1 / 2 : ℝ) + 1 by norm_num,
        Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    have hgamma2 : Real.Gamma ((2 : ℝ) / 2) = 1 := by
      rw [div_self two_ne_zero, Real.Gamma_one]
    have hsqrt : Real.sqrt (sigmaSq / 2) * Real.sqrt 2 = Real.sqrt sigmaSq := by
      rw [← Real.sqrt_mul (by positivity)]
      ring_nf
    rw [hgamma, hgamma2, div_one, hsqrt]
    ring

/-- The Rayleigh mean `E[‖Z‖]` under `complexGaussianLaw sigmaSq` (`0 ≤ sigmaSq`), written as
`Real.sqrt sigmaSq * Real.sqrt (Real.pi / 4)`. -/
theorem integral_norm_complexGaussianLaw {sigmaSq : ℝ} (h : 0 ≤ sigmaSq) :
    ∫ z : ℂ, ‖z‖ ∂complexGaussianLaw sigmaSq =
      Real.sqrt sigmaSq * Real.sqrt (Real.pi / 4) := by
  rw [integral_norm_complexGaussianLaw_eq h]
  have hpi : Real.sqrt (Real.pi / 4) = Real.sqrt Real.pi / 2 := by
    rw [Real.sqrt_div Real.pi_nonneg, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hpi]
  ring

/-- The Rayleigh variance `Var[‖Z‖]` under `complexGaussianLaw sigmaSq` (`0 ≤ sigmaSq`) is
`sigmaSq * (1 - Real.pi / 4)`. -/
theorem variance_norm_complexGaussianLaw {sigmaSq : ℝ} (h : 0 ≤ sigmaSq) :
    variance (fun z : ℂ ↦ ‖z‖) (complexGaussianLaw sigmaSq) =
      sigmaSq * (1 - Real.pi / 4) := by
  have hLp : MemLp (fun z : ℂ ↦ ‖z‖) 2 (complexGaussianLaw sigmaSq) :=
    memLp_norm_complexGaussianLaw sigmaSq 2 (by simp)
  rw [variance_eq_sub hLp]
  simp only [Pi.pow_apply, integral_norm_sq_complexGaussianLaw h,
    integral_norm_complexGaussianLaw_eq h]
  rw [div_pow, mul_pow, Real.sq_sqrt h, Real.sq_sqrt Real.pi_nonneg]
  ring

/-- The third modulus moment `E[‖Z‖^3]` under `complexGaussianLaw sigmaSq` (`0 ≤ sigmaSq`) is
`3 * sigmaSq * Real.sqrt sigmaSq * Real.sqrt Real.pi / 4`. -/
theorem integral_norm_cube_complexGaussianLaw {sigmaSq : ℝ} (h : 0 ≤ sigmaSq) :
    ∫ z : ℂ, ‖z‖ ^ 3 ∂complexGaussianLaw sigmaSq =
      3 * sigmaSq * Real.sqrt sigmaSq * Real.sqrt Real.pi / 4 := by
  rcases h.eq_or_lt with rfl | hpos
  · simp
  · have hmap : ∫ z : ℂ, ‖z‖ ^ 3 ∂complexGaussianLaw sigmaSq =
        ∫ x : ℝ, x ^ 3 ∂TauCeti.Probability.chiMeasure 2 (Real.sqrt (sigmaSq / 2)) := by
      rw [← map_norm_complexGaussianLaw hpos, integral_map (by fun_prop) (by fun_prop)]
    rw [hmap, TauCeti.Probability.integral_pow_chiMeasure (by norm_num)
      (Real.sqrt_pos.mpr (by positivity)) 3]
    have hgamma : Real.Gamma ((2 + (3 : ℕ) : ℝ) / 2) = (3 / 4 : ℝ) * Real.sqrt Real.pi := by
      rw [show (2 + (3 : ℕ) : ℝ) / 2 = (3 / 2 : ℝ) + 1 by norm_num,
        Real.Gamma_add_one (by norm_num),
        show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num,
        Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
      ring
    have hgamma2 : Real.Gamma ((2 : ℝ) / 2) = 1 := by
      rw [div_self two_ne_zero, Real.Gamma_one]
    have hpow2 : (2 : ℝ) ^ ((3 : ℕ) / 2 : ℝ) = (Real.sqrt 2) ^ 3 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hsqrt3 : (Real.sqrt (sigmaSq / 2)) ^ 3 * (Real.sqrt 2) ^ 3 =
        sigmaSq * Real.sqrt sigmaSq := by
      rw [← mul_pow, ← Real.sqrt_mul (by positivity), show sigmaSq / 2 * 2 = sigmaSq by ring,
        pow_succ, Real.sq_sqrt h]
    rw [hgamma, hgamma2, div_one, hpow2,
      show (Real.sqrt (sigmaSq / 2)) ^ 3 * (Real.sqrt 2) ^ 3 * (3 / 4 * Real.sqrt Real.pi) =
        ((Real.sqrt (sigmaSq / 2)) ^ 3 * (Real.sqrt 2) ^ 3) * (3 / 4 * Real.sqrt Real.pi) by ring,
      hsqrt3]
    ring

/-- The fourth modulus moment `E[‖Z‖^4]` under `complexGaussianLaw sigmaSq` (`0 ≤ sigmaSq`) is
`2 * sigmaSq ^ 2`. -/
theorem integral_norm_pow_four_complexGaussianLaw {sigmaSq : ℝ} (h : 0 ≤ sigmaSq) :
    ∫ z : ℂ, ‖z‖ ^ 4 ∂complexGaussianLaw sigmaSq = 2 * sigmaSq ^ 2 := by
  have hmap := congrArg (fun ν : Measure ℝ ↦ ∫ x, x ^ 2 ∂ν) (map_norm_sq_complexGaussianLaw h)
  rw [integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)] at hmap
  have hpow4 : (fun z : ℂ ↦ ‖z‖ ^ 4) = fun z : ℂ ↦ (‖z‖ ^ 2) ^ 2 := by
    ext z
    ring
  have hmul : (fun x : ℝ ↦ (sigmaSq * x) ^ 2) = fun x : ℝ ↦ sigmaSq ^ 2 * x ^ 2 := by
    ext x
    ring
  rw [hpow4, hmap, hmul, integral_const_mul, TauCeti.Probability.integral_pow_expMeasure one_pos 2]
  ring

/-! ### Characteristic function, rotational invariance, and phase cancellation -/

/-- The dual characteristic function of `complexGaussianLaw sigmaSq` (`0 ≤ sigmaSq`) at
`InnerProductSpace.toDual ℝ ℂ w` is `Complex.exp (-((‖w‖ ^ 2 * sigmaSq / 4 : ℝ) : ℂ))`. -/
theorem charFunDual_complexGaussianLaw {sigmaSq : ℝ} (h : 0 ≤ sigmaSq) (w : ℂ) :
    charFunDual (complexGaussianLaw sigmaSq) (InnerProductSpace.toDual ℝ ℂ w) =
      Complex.exp (-((‖w‖ ^ 2 * sigmaSq / 4 : ℝ) : ℂ)) := by
  rw [charFunDual_eq_charFun_map_one, complexGaussianLaw_def,
    Measure.map_map (by fun_prop) (by fun_prop)]
  let q : Unit → ℂ := fun _ ↦ w
  have hfun : ((InnerProductSpace.toDual ℝ ℂ w : ℂ → ℝ) ∘ fun f : Unit → ℂ ↦ f ()) =
      fun z : Unit → ℂ ↦ (star q ⬝ᵥ z).re := by
    ext z
    rw [Function.comp_apply, InnerProductSpace.toDual_apply_eq_toDualMap_apply]
    change ⟪w, z ()⟫ = (star q ⬝ᵥ z).re
    rw [Complex.inner]
    simp [q]
    ring
  rw [hfun, TauCeti.Probability.charFun_map_re_dotProduct_properComplexGaussianMeasure
    (fun _ : Unit ↦ (0 : ℂ)) q (posSemidef_complexGaussianCov h) 1]
  have hquad : (star q ⬝ᵥ (complexGaussianCov sigmaSq *ᵥ q)).re = ‖w‖ ^ 2 * sigmaSq := by
    simp only [q, dotProduct, Matrix.mulVec, complexGaussianCov_apply, Finset.univ_unique,
      PUnit.default_eq_unit, Finset.sum_singleton, Pi.star_apply, Complex.star_def]
    rw [mul_comm (starRingEnd ℂ w), mul_assoc, Complex.mul_conj', mul_comm]
    norm_cast
  rw [hquad]
  simp only [dotProduct, mul_zero, Finset.sum_const_zero, Complex.zero_re, Complex.ofReal_zero,
    zero_mul, zero_sub]
  congr 1
  push_cast
  ring

/-- Multiplying by a unit complex scalar `u` (`‖u‖ = 1`) preserves `complexGaussianLaw sigmaSq`. -/
theorem map_const_mul_complexGaussianLaw {sigmaSq : ℝ} {u : ℂ} (hu : ‖u‖ = 1) :
    (complexGaussianLaw sigmaSq).map (fun z ↦ u * z) = complexGaussianLaw sigmaSq := by
  rw [complexGaussianLaw_def, Measure.map_map (by fun_prop) (by fun_prop)]
  have hrot := TauCeti.Probability.properComplexGaussianMeasure_centered_rotation
    (complexGaussianCov sigmaSq) hu
  have hcomp : ((fun z : ℂ ↦ u * z) ∘ fun f : Unit → ℂ ↦ f ()) =
      (fun f : Unit → ℂ ↦ f ()) ∘ fun z : Unit → ℂ ↦ u • z := by
    ext z
    simp
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop)]
  change Measure.map (fun f ↦ f ())
      (Measure.map (fun z ↦ u • z)
        (TauCeti.Probability.properComplexGaussianMeasure 0 (complexGaussianCov sigmaSq))) = _
  rw [hrot]
  rfl

/-- If `Z ~ CN(0, sigmaSq)` and `U` is an independent `P`-a.e. measurable random variable with
`‖U ω‖ = 1` almost everywhere, then `U * Z ~ CN(0, sigmaSq)`. -/
theorem hasLaw_unit_mul_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U Z : Ω → ℂ} {sigmaSq : ℝ}
    (hZ : HasLaw Z (complexGaussianLaw sigmaSq) P)
    (hIndep : IndepFun U Z P) (hU : AEMeasurable U P) (hu : ∀ᵐ ω ∂P, ‖U ω‖ = 1) :
    HasLaw (fun ω ↦ U ω * Z ω) (complexGaussianLaw sigmaSq) P := by
  have _ := hZ.isProbabilityMeasure
  have _ : IsProbabilityMeasure (P.map U) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hU MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  refine ⟨hU.mul hZ.aemeasurable, ?_⟩
  have hprod : P.map (fun ω ↦ (U ω, Z ω)) = (P.map U).prod (complexGaussianLaw sigmaSq) := by
    rw [hIndep.map_prod_eq_prod_map_map hU hZ.aemeasurable, hZ.map_eq]
  have hmap : P.map (fun ω ↦ U ω * Z ω) =
      ((P.map U).prod (complexGaussianLaw sigmaSq)).map (fun p : ℂ × ℂ ↦ p.1 * p.2) := by
    rw [← hprod, AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hU.prodMk hZ.aemeasurable)]
    rfl
  rw [hmap]
  have hu' : ∀ᵐ u ∂(P.map U), ‖u‖ = 1 :=
    (ae_map_iff hU (measurableSet_eq_fun continuous_norm.measurable measurable_const)).2 hu
  ext s hs
  have hmul_meas : MeasurableSet ((fun p : ℂ × ℂ ↦ p.1 * p.2) ⁻¹' s) :=
    (by fun_prop : Measurable fun p : ℂ × ℂ ↦ p.1 * p.2) hs
  rw [Measure.map_apply (by fun_prop) hs,
    ← one_mul (((P.map U).prod (complexGaussianLaw sigmaSq)) _),
    ← lintegral_indicator_const hmul_meas 1,
    lintegral_prod _ (measurable_const.indicator hmul_meas).aemeasurable]
  have hinner : (fun u : ℂ ↦ ∫⁻ z : ℂ, Set.indicator
      ((fun p : ℂ × ℂ ↦ p.1 * p.2) ⁻¹' s) (fun _ ↦ (1 : ℝ≥0∞)) (u, z)
      ∂complexGaussianLaw sigmaSq) =ᵐ[P.map U] fun _ ↦ complexGaussianLaw sigmaSq s := by
    filter_upwards [hu'] with u hu_pt
    have hind : (fun z : ℂ ↦ Set.indicator ((fun p : ℂ × ℂ ↦ p.1 * p.2) ⁻¹' s)
        (fun _ ↦ (1 : ℝ≥0∞)) (u, z)) =
        Set.indicator ((fun z : ℂ ↦ u * z) ⁻¹' s) (fun _ ↦ 1) :=
      rfl
    have hmul_u : MeasurableSet ((fun z : ℂ ↦ u * z) ⁻¹' s) :=
      (by fun_prop : Measurable fun z : ℂ ↦ u * z) hs
    rw [hind, lintegral_indicator_const hmul_u 1, one_mul,
      ← Measure.map_apply (by fun_prop) hs, map_const_mul_complexGaussianLaw hu_pt]
  rw [lintegral_congr_ae hinner, lintegral_const, measure_univ, mul_one]

/-- For strictly positive variance `0 < sigmaSq`, `complexGaussianLaw sigmaSq` assigns zero
measure to every singleton. -/
theorem nullSingletonClass_complexGaussianLaw {sigmaSq : ℝ} (h : 0 < sigmaSq) :
    NullSingletonClass (complexGaussianLaw sigmaSq) := by
  refine ⟨fun z ↦ ?_⟩
  have hv : (sigmaSq / 2).toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]
    positivity
  have hre_null : NullSingletonClass (gaussianReal 0 (sigmaSq / 2).toNNReal) :=
    nullSingletonClass_gaussianReal hv
  have hsingleton : (complexGaussianLaw sigmaSq).map (fun w : ℂ ↦ w.re) {z.re} = 0 :=
    (hasLaw_re_complexGaussianLaw h.le).map_eq.symm ▸ measure_singleton z.re
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton z.re)] at hsingleton
  exact measure_mono_null (fun w hw ↦ by simp [Set.mem_singleton_iff.mp hw]) hsingleton

private noncomputable def unitInvPhase (z : ℂ) : ℂ :=
  if z = 0 then 1 else (‖z‖ : ℂ) / z

private lemma norm_unitInvPhase (z : ℂ) : ‖unitInvPhase z‖ = 1 := by
  by_cases hz : z = 0
  · simp [unitInvPhase, hz]
  · simp [unitInvPhase, hz]

private lemma measurable_unitInvPhase : Measurable unitInvPhase := by
  unfold unitInvPhase
  exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)

private lemma phaseCancel_mul_eq_unitInvPhase_mul_norm {z1 z2 : ℂ}
    (hz1 : z1 ≠ 0) (hz2 : z2 ≠ 0) :
    (if z1 * z2 = 0 then (1 : ℂ) else Complex.exp (-Complex.I * (Complex.arg (z1 * z2) : ℂ))) *
      z2 = unitInvPhase z1 * (‖z2‖ : ℂ) := by
  have hprod : z1 * z2 ≠ 0 := mul_ne_zero hz1 hz2
  rw [ite_eq_right hprod]
  have hpolar : (‖z1 * z2‖ : ℂ) * Complex.exp ((Complex.arg (z1 * z2) : ℂ) * Complex.I) =
      z1 * z2 :=
    Complex.norm_mul_exp_arg_mul_I (z1 * z2)
  have hnorm_ne : (‖z1 * z2‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hprod)
  have hexp : Complex.exp (-Complex.I * (Complex.arg (z1 * z2) : ℂ)) =
      (‖z1 * z2‖ : ℂ) / (z1 * z2) := by
    rw [show -Complex.I * (Complex.arg (z1 * z2) : ℂ) =
      -((Complex.arg (z1 * z2) : ℂ) * Complex.I) by ring, Complex.exp_neg]
    have h1 : Complex.exp ((Complex.arg (z1 * z2) : ℂ) * Complex.I) =
        (z1 * z2) / (‖z1 * z2‖ : ℂ) :=
      (eq_div_iff hnorm_ne).mpr (by rw [mul_comm, hpolar])
    rw [h1, inv_div]
  rw [hexp, norm_mul, Complex.ofReal_mul]
  simp only [unitInvPhase, ite_eq_right hz1]
  field_simp

private lemma unitInvPhase_const_mul {w z1 : ℂ} (hw : ‖w‖ = 1) (hz1 : z1 ≠ 0) :
    unitInvPhase (w * z1) = w⁻¹ * unitInvPhase z1 := by
  have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (by simp [hw])
  have hne : w * z1 ≠ 0 := mul_ne_zero hw_ne hz1
  simp only [unitInvPhase, ite_eq_right hne, ite_eq_right hz1, norm_mul, hw, one_mul]
  field_simp

private lemma map_phaseCancel_prod_eq {s1Sq s2Sq : ℝ} (hs1 : 0 < s1Sq) (hs2 : 0 < s2Sq) :
    ((complexGaussianLaw s1Sq).prod (complexGaussianLaw s2Sq)).map
      (fun p : ℂ × ℂ ↦ (if p.1 * p.2 = 0 then (1 : ℂ)
        else Complex.exp (-Complex.I * (Complex.arg (p.1 * p.2) : ℂ))) * p.2) =
      complexGaussianLaw s2Sq := by
  let μ1 := complexGaussianLaw s1Sq
  let μ2 := complexGaussianLaw s2Sq
  have _ := nullSingletonClass_complexGaussianLaw hs1
  have _ := nullSingletonClass_complexGaussianLaw hs2
  have hae1 : ∀ᵐ z1 ∂μ1, z1 ≠ 0 := Measure.ae_ne μ1 0
  have hae2 : ∀ᵐ z2 ∂μ2, z2 ≠ 0 := Measure.ae_ne μ2 0
  have hcongr :
      (fun p : ℂ × ℂ ↦ (if p.1 * p.2 = 0 then (1 : ℂ)
        else Complex.exp (-Complex.I * (Complex.arg (p.1 * p.2) : ℂ))) * p.2) =ᵐ[μ1.prod μ2]
      fun p : ℂ × ℂ ↦ unitInvPhase p.1 * (‖p.2‖ : ℂ) := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ1) (ν := μ2)).ae hae1,
      (Measure.quasiMeasurePreserving_snd (μ := μ1) (ν := μ2)).ae hae2] with p hp1 hp2
    exact phaseCancel_mul_eq_unitInvPhase_mul_norm hp1 hp2
  rw [Measure.map_congr hcongr]
  have hmeas_main : Measurable fun p : ℂ × ℂ ↦ unitInvPhase p.1 * (‖p.2‖ : ℂ) :=
    (measurable_unitInvPhase.comp measurable_fst).mul
      (Complex.continuous_ofReal.measurable.comp (continuous_norm.measurable.comp measurable_snd))
  ext s hs
  have hmain_s : MeasurableSet ((fun p : ℂ × ℂ ↦ unitInvPhase p.1 * (‖p.2‖ : ℂ)) ⁻¹' s) :=
    hmeas_main hs
  rw [Measure.map_apply hmeas_main hs, ← one_mul ((μ1.prod μ2) _),
    ← lintegral_indicator_const hmain_s 1]
  have hind_meas : Measurable (Set.indicator
      ((fun p : ℂ × ℂ ↦ unitInvPhase p.1 * (‖p.2‖ : ℂ)) ⁻¹' s) (fun _ ↦ (1 : ℝ≥0∞))) :=
    measurable_const.indicator hmain_s
  rw [lintegral_prod_symm _ hind_meas.aemeasurable]
  have hswap : (fun z2 : ℂ ↦ ∫⁻ z1 : ℂ, Set.indicator
      ((fun p : ℂ × ℂ ↦ unitInvPhase p.1 * (‖p.2‖ : ℂ)) ⁻¹' s) (fun _ ↦ (1 : ℝ≥0∞)) (z1, z2)
      ∂μ1) =ᵐ[μ2]
      fun z2 : ℂ ↦ ∫⁻ z1 : ℂ, Set.indicator
        ((fun p : ℂ × ℂ ↦ unitInvPhase p.1 * p.2) ⁻¹' s) (fun _ ↦ (1 : ℝ≥0∞)) (z1, z2)
        ∂μ1 := by
    filter_upwards [hae2] with z2 hz2
    let w : ℂ := (‖z2‖ : ℂ) / z2
    have hnorm_c : (‖z2‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz2)
    have hw_norm : ‖w‖ = 1 := by
      simp [w, norm_ne_zero_iff.mpr hz2]
    have hmap_w : μ1.map (fun z1 ↦ w * z1) = μ1 :=
      map_const_mul_complexGaussianLaw hw_norm
    have hind_meas1 : Measurable fun z1 : ℂ ↦ Set.indicator
        ((fun p : ℂ × ℂ ↦ unitInvPhase p.1 * (‖p.2‖ : ℂ)) ⁻¹' s)
        (fun _ ↦ (1 : ℝ≥0∞)) (z1, z2) :=
      hind_meas.comp (measurable_id.prodMk measurable_const)
    conv_lhs => rw [← hmap_w, lintegral_map hind_meas1 (by fun_prop)]
    refine lintegral_congr_ae ?_
    filter_upwards [hae1] with z1 hz1
    have hprod_eq : unitInvPhase (w * z1) * (‖z2‖ : ℂ) = unitInvPhase z1 * z2 := by
      rw [unitInvPhase_const_mul hw_norm hz1]
      have hw_inv : w⁻¹ * (‖z2‖ : ℂ) = z2 := by
        simp only [w, inv_div]
        exact div_mul_cancel₀ z2 hnorm_c
      rw [mul_assoc, mul_comm (unitInvPhase z1), ← mul_assoc, hw_inv, mul_comm z2]
    classical
    simp only [Set.indicator_apply, Set.mem_preimage, hprod_eq]
  rw [lintegral_congr_ae hswap]
  have hmeas_mul : Measurable fun p : ℂ × ℂ ↦ unitInvPhase p.1 * p.2 :=
    (measurable_unitInvPhase.comp measurable_fst).mul measurable_snd
  have hind_mul_meas : Measurable (Set.indicator
      ((fun p : ℂ × ℂ ↦ unitInvPhase p.1 * p.2) ⁻¹' s) (fun _ ↦ (1 : ℝ≥0∞))) :=
    measurable_const.indicator (hmeas_mul hs)
  rw [← lintegral_prod_symm _ hind_mul_meas.aemeasurable,
    lintegral_prod _ hind_mul_meas.aemeasurable]
  have hinner : ∀ z1 : ℂ, ∫⁻ z2 : ℂ, Set.indicator
      ((fun p : ℂ × ℂ ↦ unitInvPhase p.1 * p.2) ⁻¹' s) (fun _ ↦ (1 : ℝ≥0∞)) (z1, z2) ∂μ2 =
      μ2 s := by
    intro z1
    have hind : (fun z2 : ℂ ↦ Set.indicator
        ((fun p : ℂ × ℂ ↦ unitInvPhase p.1 * p.2) ⁻¹' s) (fun _ ↦ (1 : ℝ≥0∞)) (z1, z2)) =
        Set.indicator ((fun z2 : ℂ ↦ unitInvPhase z1 * z2) ⁻¹' s) (fun _ ↦ 1) :=
      rfl
    have hmul_z1 : MeasurableSet ((fun z2 : ℂ ↦ unitInvPhase z1 * z2) ⁻¹' s) :=
      (by fun_prop : Measurable fun z2 : ℂ ↦ unitInvPhase z1 * z2) hs
    rw [hind, lintegral_indicator_const hmul_z1 1, one_mul,
      ← Measure.map_apply (by fun_prop) hs,
      map_const_mul_complexGaussianLaw (norm_unitInvPhase z1)]
  simp_rw [hinner]
  rw [lintegral_const, measure_univ, mul_one]

/-- If `Z1 ~ CN(0, s1Sq)` and `Z2 ~ CN(0, s2Sq)` are independent (`0 ≤ s1Sq`, `0 ≤ s2Sq`), then
multiplying `Z2` by the phase-canceling unit factor `exp (-I * arg (Z1 * Z2))` (equal to `1`
when `Z1 * Z2 = 0`) preserves the `CN(0, s2Sq)` law. -/
theorem hasLaw_phaseCancel_mul_right {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z1 Z2 : Ω → ℂ} {s1Sq s2Sq : ℝ}
    (hZ1 : HasLaw Z1 (complexGaussianLaw s1Sq) P) (hs1 : 0 ≤ s1Sq)
    (hZ2 : HasLaw Z2 (complexGaussianLaw s2Sq) P) (hs2 : 0 ≤ s2Sq)
    (hIndep : IndepFun Z1 Z2 P) :
    HasLaw (fun ω ↦ (if Z1 ω * Z2 ω = 0 then (1 : ℂ)
      else Complex.exp (-Complex.I * (Complex.arg (Z1 ω * Z2 ω) : ℂ))) * Z2 ω)
      (complexGaussianLaw s2Sq) P := by
  have _ := hZ2.isProbabilityMeasure
  rcases hs2.eq_or_lt with rfl | hs2_pos
  · have hZ2_zero : Z2 =ᵐ[P] fun _ ↦ 0 := (complexGaussianLaw_zero ▸ hZ2).ae_eq_of_dirac
    have hae : (fun ω ↦ (if Z1 ω * Z2 ω = 0 then (1 : ℂ)
        else Complex.exp (-Complex.I * (Complex.arg (Z1 ω * Z2 ω) : ℂ))) * Z2 ω) =ᵐ[P]
        fun _ ↦ 0 := by
      filter_upwards [hZ2_zero] with ω hω
      simp [hω]
    exact complexGaussianLaw_zero ▸ hasLaw_dirac_of_ae_eq hae
  rcases hs1.eq_or_lt with rfl | hs1_pos
  · have hZ1_zero : Z1 =ᵐ[P] fun _ ↦ 0 := (complexGaussianLaw_zero ▸ hZ1).ae_eq_of_dirac
    have hae : (fun ω ↦ (if Z1 ω * Z2 ω = 0 then (1 : ℂ)
        else Complex.exp (-Complex.I * (Complex.arg (Z1 ω * Z2 ω) : ℂ))) * Z2 ω) =ᵐ[P] Z2 := by
      filter_upwards [hZ1_zero] with ω hω
      simp [hω]
    exact hZ2.congr hae
  have hprod : HasLaw (fun ω ↦ (Z1 ω, Z2 ω))
      ((complexGaussianLaw s1Sq).prod (complexGaussianLaw s2Sq)) P :=
    hIndep.hasLaw_prod hZ1 hZ2
  have hmeas : Measurable (fun p : ℂ × ℂ ↦ (if p.1 * p.2 = 0 then (1 : ℂ)
      else Complex.exp (-Complex.I * (Complex.arg (p.1 * p.2) : ℂ))) * p.2) := by
    refine Measurable.mul (Measurable.ite ?_ measurable_const ?_) measurable_snd
    · exact (measurable_fst.mul measurable_snd) (measurableSet_singleton 0)
    · exact Complex.continuous_exp.measurable.comp
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
          (Complex.measurable_arg.comp (measurable_fst.mul measurable_snd))))
  have hf : HasLaw (fun p : ℂ × ℂ ↦ (if p.1 * p.2 = 0 then (1 : ℂ)
      else Complex.exp (-Complex.I * (Complex.arg (p.1 * p.2) : ℂ))) * p.2)
      (complexGaussianLaw s2Sq) ((complexGaussianLaw s1Sq).prod (complexGaussianLaw s2Sq)) :=
    ⟨hmeas.aemeasurable, map_phaseCancel_prod_eq hs1_pos hs2_pos⟩
  exact hf.fun_comp hprod

/-- Symmetric phase-cancellation invariance on the left factor: if `Z1 ~ CN(0, s1Sq)` and
`Z2 ~ CN(0, s2Sq)` are independent (`0 ≤ s1Sq`, `0 ≤ s2Sq`), then multiplying `Z1` by
`exp (-I * arg (Z1 * Z2))` (equal to `1` when `Z1 * Z2 = 0`) preserves `CN(0, s1Sq)`. -/
theorem hasLaw_phaseCancel_mul_left {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z1 Z2 : Ω → ℂ} {s1Sq s2Sq : ℝ}
    (hZ1 : HasLaw Z1 (complexGaussianLaw s1Sq) P) (hs1 : 0 ≤ s1Sq)
    (hZ2 : HasLaw Z2 (complexGaussianLaw s2Sq) P) (hs2 : 0 ≤ s2Sq)
    (hIndep : IndepFun Z1 Z2 P) :
    HasLaw (fun ω ↦ (if Z1 ω * Z2 ω = 0 then (1 : ℂ)
      else Complex.exp (-Complex.I * (Complex.arg (Z1 ω * Z2 ω) : ℂ))) * Z1 ω)
      (complexGaussianLaw s1Sq) P := by
  simpa only [mul_comm (Z1 _)] using
    hasLaw_phaseCancel_mul_right hZ2 hs2 hZ1 hs1 hIndep.symm

/-! ### Random-variable `HasLaw` projections -/

section RandomVariable

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℂ} {sigmaSq : ℝ}

/-- Real-part law for a random variable `Z ~ CN(0, sigmaSq)` (`0 ≤ sigmaSq`). -/
theorem hasLaw_re_of_hasLaw_complexGaussianLaw
    (hZ : HasLaw Z (complexGaussianLaw sigmaSq) P) (h : 0 ≤ sigmaSq) :
    HasLaw (fun ω ↦ (Z ω).re) (gaussianReal 0 (sigmaSq / 2).toNNReal) P :=
  (hasLaw_re_complexGaussianLaw h).fun_comp hZ

/-- Imaginary-part law for a random variable `Z ~ CN(0, sigmaSq)` (`0 ≤ sigmaSq`). -/
theorem hasLaw_im_of_hasLaw_complexGaussianLaw
    (hZ : HasLaw Z (complexGaussianLaw sigmaSq) P) (h : 0 ≤ sigmaSq) :
    HasLaw (fun ω ↦ (Z ω).im) (gaussianReal 0 (sigmaSq / 2).toNNReal) P :=
  (hasLaw_im_complexGaussianLaw h).fun_comp hZ

/-- Independence of real and imaginary parts for `Z ~ CN(0, sigmaSq)` (`0 ≤ sigmaSq`). -/
theorem indepFun_re_im_of_hasLaw_complexGaussianLaw
    (hZ : HasLaw Z (complexGaussianLaw sigmaSq) P) (h : 0 ≤ sigmaSq) :
    IndepFun (fun ω ↦ (Z ω).re) (fun ω ↦ (Z ω).im) P := by
  have _ := hZ.isProbabilityMeasure
  change (Complex.re ∘ Z) ⟂ᵢ[P] (Complex.im ∘ Z)
  rw [indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)]
  have hpair : P.map (fun ω ↦ ((Complex.re ∘ Z) ω, (Complex.im ∘ Z) ω)) =
      (complexGaussianLaw sigmaSq).map (fun z : ℂ ↦ (z.re, z.im)) := by
    rw [← hZ.map_eq, AEMeasurable.map_map_of_aemeasurable (by fun_prop) hZ.aemeasurable]
    rfl
  rw [hpair, map_re_im_complexGaussianLaw h]
  congr 1
  · exact (hasLaw_re_of_hasLaw_complexGaussianLaw hZ h).map_eq.symm
  · exact (hasLaw_im_of_hasLaw_complexGaussianLaw hZ h).map_eq.symm

/-- Rayleigh modulus law for `Z ~ CN(0, sigmaSq)` with `0 < sigmaSq`. -/
theorem hasLaw_norm_of_hasLaw_complexGaussianLaw
    (hZ : HasLaw Z (complexGaussianLaw sigmaSq) P) (h : 0 < sigmaSq) :
    HasLaw (fun ω ↦ ‖Z ω‖) (TauCeti.Probability.chiMeasure 2 (Real.sqrt (sigmaSq / 2))) P :=
  (HasLaw.mk (by fun_prop) (map_norm_complexGaussianLaw h)).fun_comp hZ

/-- Scaled exponential squared-modulus law for `Z ~ CN(0, sigmaSq)` with `0 ≤ sigmaSq`. -/
theorem hasLaw_norm_sq_of_hasLaw_complexGaussianLaw
    (hZ : HasLaw Z (complexGaussianLaw sigmaSq) P) (h : 0 ≤ sigmaSq) :
    HasLaw (fun ω ↦ ‖Z ω‖ ^ 2) ((expMeasure 1).map (fun x : ℝ ↦ sigmaSq * x)) P :=
  (HasLaw.mk (by fun_prop) (map_norm_sq_complexGaussianLaw h)).fun_comp hZ

/-- Finite `L^p` moments (`p ≠ ∞`) for `Z ~ CN(0, sigmaSq)`. -/
theorem memLp_of_hasLaw_complexGaussianLaw
    (hZ : HasLaw Z (complexGaussianLaw sigmaSq) P) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp Z p P :=
  hZ.memLp (memLp_complexGaussianLaw sigmaSq p hp)

/-- Finite `L^p` moments (`p ≠ ∞`) for `‖Z‖` when `Z ~ CN(0, sigmaSq)`. -/
theorem memLp_norm_of_hasLaw_complexGaussianLaw
    (hZ : HasLaw Z (complexGaussianLaw sigmaSq) P) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun ω ↦ ‖Z ω‖) p P :=
  (memLp_of_hasLaw_complexGaussianLaw hZ p hp).norm

/-- Zero complex mean for `Z ~ CN(0, sigmaSq)`. -/
theorem integral_of_hasLaw_complexGaussianLaw
    (hZ : HasLaw Z (complexGaussianLaw sigmaSq) P) :
    ∫ ω, Z ω ∂P = 0 := by
  rw [hZ.integral_eq, integral_complexGaussianLaw]

/-- Zero pseudocovariance `E[Z^2] = 0` for `Z ~ CN(0, sigmaSq)`. -/
theorem integral_sq_of_hasLaw_complexGaussianLaw
    (hZ : HasLaw Z (complexGaussianLaw sigmaSq) P) :
    ∫ ω, Z ω ^ 2 ∂P = 0 := by
  have hcomp : (fun ω ↦ Z ω ^ 2) = (fun z : ℂ ↦ z ^ 2) ∘ Z := rfl
  rw [hcomp, hZ.integral_comp (by fun_prop), integral_sq_complexGaussianLaw]

/-- Zero real-part mean for `Z ~ CN(0, sigmaSq)`. -/
theorem integral_re_of_hasLaw_complexGaussianLaw
    (hZ : HasLaw Z (complexGaussianLaw sigmaSq) P) :
    ∫ ω, (Z ω).re ∂P = 0 := by
  have hcomp : (fun ω ↦ (Z ω).re) = Complex.re ∘ Z := rfl
  rw [hcomp, hZ.integral_comp (by fun_prop), integral_re_complexGaussianLaw]

/-- Zero imaginary-part mean for `Z ~ CN(0, sigmaSq)`. -/
theorem integral_im_of_hasLaw_complexGaussianLaw
    (hZ : HasLaw Z (complexGaussianLaw sigmaSq) P) :
    ∫ ω, (Z ω).im ∂P = 0 := by
  have hcomp : (fun ω ↦ (Z ω).im) = Complex.im ∘ Z := rfl
  rw [hcomp, hZ.integral_comp (by fun_prop), integral_im_complexGaussianLaw]

/-- Real-part variance `sigmaSq / 2` for `Z ~ CN(0, sigmaSq)` (`0 ≤ sigmaSq`). -/
theorem variance_re_of_hasLaw_complexGaussianLaw
    (hZ : HasLaw Z (complexGaussianLaw sigmaSq) P) (h : 0 ≤ sigmaSq) :
    variance (fun ω ↦ (Z ω).re) P = sigmaSq / 2 := by
  rw [(hasLaw_re_of_hasLaw_complexGaussianLaw hZ h).variance_eq,
    ← (hasLaw_re_complexGaussianLaw h).variance_eq, variance_re_complexGaussianLaw h]

/-- Imaginary-part variance `sigmaSq / 2` for `Z ~ CN(0, sigmaSq)` (`0 ≤ sigmaSq`). -/
theorem variance_im_of_hasLaw_complexGaussianLaw
    (hZ : HasLaw Z (complexGaussianLaw sigmaSq) P) (h : 0 ≤ sigmaSq) :
    variance (fun ω ↦ (Z ω).im) P = sigmaSq / 2 := by
  rw [(hasLaw_im_of_hasLaw_complexGaussianLaw hZ h).variance_eq,
    ← (hasLaw_im_complexGaussianLaw h).variance_eq, variance_im_complexGaussianLaw h]

/-- Zero covariance between real and imaginary parts for `Z ~ CN(0, sigmaSq)`. -/
theorem covariance_re_im_of_hasLaw_complexGaussianLaw
    (hZ : HasLaw Z (complexGaussianLaw sigmaSq) P) :
    cov[fun ω ↦ (Z ω).re, fun ω ↦ (Z ω).im; P] = 0 := by
  rw [hZ.covariance_fun_comp (by fun_prop) (by fun_prop), covariance_re_im_complexGaussianLaw]

/-- Second modulus moment `E[‖Z‖^2] = sigmaSq` for `Z ~ CN(0, sigmaSq)` (`0 ≤ sigmaSq`). -/
theorem integral_norm_sq_of_hasLaw_complexGaussianLaw
    (hZ : HasLaw Z (complexGaussianLaw sigmaSq) P) (h : 0 ≤ sigmaSq) :
    ∫ ω, ‖Z ω‖ ^ 2 ∂P = sigmaSq := by
  have hcomp : (fun ω ↦ ‖Z ω‖ ^ 2) = (fun z : ℂ ↦ ‖z‖ ^ 2) ∘ Z := rfl
  rw [hcomp, hZ.integral_comp (by fun_prop), integral_norm_sq_complexGaussianLaw h]

/-- Rayleigh mean `E[‖Z‖] = Real.sqrt sigmaSq * Real.sqrt (Real.pi / 4)` for
`Z ~ CN(0, sigmaSq)` (`0 ≤ sigmaSq`). -/
theorem integral_norm_of_hasLaw_complexGaussianLaw
    (hZ : HasLaw Z (complexGaussianLaw sigmaSq) P) (h : 0 ≤ sigmaSq) :
    ∫ ω, ‖Z ω‖ ∂P = Real.sqrt sigmaSq * Real.sqrt (Real.pi / 4) := by
  have hcomp : (fun ω ↦ ‖Z ω‖) = (fun z : ℂ ↦ ‖z‖) ∘ Z := rfl
  rw [hcomp, hZ.integral_comp (by fun_prop), integral_norm_complexGaussianLaw h]

/-- Rayleigh mean `E[‖Z‖] = Real.sqrt sigmaSq * Real.sqrt Real.pi / 2` for
`Z ~ CN(0, sigmaSq)` (`0 ≤ sigmaSq`). -/
theorem integral_norm_of_hasLaw_complexGaussianLaw_eq
    (hZ : HasLaw Z (complexGaussianLaw sigmaSq) P) (h : 0 ≤ sigmaSq) :
    ∫ ω, ‖Z ω‖ ∂P = Real.sqrt sigmaSq * Real.sqrt Real.pi / 2 := by
  have hcomp : (fun ω ↦ ‖Z ω‖) = (fun z : ℂ ↦ ‖z‖) ∘ Z := rfl
  rw [hcomp, hZ.integral_comp (by fun_prop), integral_norm_complexGaussianLaw_eq h]

/-- Rayleigh variance `Var[‖Z‖] = sigmaSq * (1 - Real.pi / 4)` for `Z ~ CN(0, sigmaSq)`
(`0 ≤ sigmaSq`). -/
theorem variance_norm_of_hasLaw_complexGaussianLaw
    (hZ : HasLaw Z (complexGaussianLaw sigmaSq) P) (h : 0 ≤ sigmaSq) :
    variance (fun ω ↦ ‖Z ω‖) P = sigmaSq * (1 - Real.pi / 4) := by
  have hnorm : HasLaw (fun ω ↦ ‖Z ω‖) ((complexGaussianLaw sigmaSq).map (fun z : ℂ ↦ ‖z‖)) P :=
    (HasLaw.mk (by fun_prop) rfl).fun_comp hZ
  have hnorm_id : HasLaw (fun z : ℂ ↦ ‖z‖)
      ((complexGaussianLaw sigmaSq).map (fun z : ℂ ↦ ‖z‖)) (complexGaussianLaw sigmaSq) :=
    ⟨by fun_prop, rfl⟩
  rw [hnorm.variance_eq, ← hnorm_id.variance_eq, variance_norm_complexGaussianLaw h]

/-- Third modulus moment `E[‖Z‖^3] = 3 * sigmaSq * Real.sqrt sigmaSq * Real.sqrt Real.pi / 4`
for `Z ~ CN(0, sigmaSq)` (`0 ≤ sigmaSq`). -/
theorem integral_norm_cube_of_hasLaw_complexGaussianLaw
    (hZ : HasLaw Z (complexGaussianLaw sigmaSq) P) (h : 0 ≤ sigmaSq) :
    ∫ ω, ‖Z ω‖ ^ 3 ∂P = 3 * sigmaSq * Real.sqrt sigmaSq * Real.sqrt Real.pi / 4 := by
  have hcomp : (fun ω ↦ ‖Z ω‖ ^ 3) = (fun z : ℂ ↦ ‖z‖ ^ 3) ∘ Z := rfl
  rw [hcomp, hZ.integral_comp (by fun_prop), integral_norm_cube_complexGaussianLaw h]

/-- Fourth modulus moment `E[‖Z‖^4] = 2 * sigmaSq ^ 2` for `Z ~ CN(0, sigmaSq)`
(`0 ≤ sigmaSq`). -/
theorem integral_norm_pow_four_of_hasLaw_complexGaussianLaw
    (hZ : HasLaw Z (complexGaussianLaw sigmaSq) P) (h : 0 ≤ sigmaSq) :
    ∫ ω, ‖Z ω‖ ^ 4 ∂P = 2 * sigmaSq ^ 2 := by
  have hcomp : (fun ω ↦ ‖Z ω‖ ^ 4) = (fun z : ℂ ↦ ‖z‖ ^ 4) ∘ Z := rfl
  rw [hcomp, hZ.integral_comp (by fun_prop), integral_norm_pow_four_complexGaussianLaw h]

end RandomVariable

end Papers.arxiv_2208_03582
