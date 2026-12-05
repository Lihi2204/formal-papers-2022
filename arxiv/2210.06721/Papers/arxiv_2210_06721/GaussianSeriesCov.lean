module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Daniel Abreu, "Local maxima of white
   noise spectrograms and Gaussian Entire Functions", arXiv:2210.06721,
   https://arxiv.org/abs/2210.06721, DOI: https://doi.org/10.1007/s00041-022-09979-7. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_06721.GaussianEntire
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# Proper Complex Gaussian Series Laws and Bargmann–Fock Covariances

This module formalizes infinite-series proper complex Gaussian laws over `whiteNoiseMeasure`,
independent-sum closure for centered proper complex Gaussian vectors, and exact Bargmann–Fock
reproducing-kernel and derivative covariance identities for the Gaussian Entire Function and its
Chern-raised fields in Luis Daniel Abreu, *Local maxima of white noise spectrograms and Gaussian
Entire Functions* (`arXiv:2210.06721`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2210.06721».seriesCov`, `Papers.«arxiv-2210.06721».posSemidef_seriesCov`,
  `Papers.«arxiv-2210.06721».hasLaw_add_of_indep_properComplexGaussian`,
  `Papers.«arxiv-2210.06721».hasLaw_tsum_properComplexGaussian`,
  `Papers.«arxiv-2210.06721».hasLaw_tsum_properComplexGaussian_of_rapidDecay`: infinite-series
  proper complex Gaussian law and independent-sum closure.
* `Papers.«arxiv-2210.06721».fockCoef0`, `Papers.«arxiv-2210.06721».fockCoef1`,
  `Papers.«arxiv-2210.06721».fockCoef2`, `Papers.«arxiv-2210.06721».holDerivCoef1`,
  `Papers.«arxiv-2210.06721».holDerivCoef2`: Bargmann–Fock basis and holomorphic derivative
  coefficients with rapid decay and exact covariance identities.

## Source correspondence

* Section 2.2 and Section 3 (`21136FIN.tex:440-530`): Bargmann–Fock reproducing kernels and
  holomorphic derivative covariances.
* Section 4 (`21136FIN.tex:640-760`): Chern-raised Bargmann–Fock orthogonality and variance
  identities.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open TauCeti TauCeti.Probability
open scoped ComplexConjugate ComplexOrder ENNReal NNReal BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2210_06721

/-! ### 1. Infinite-Series Proper Complex Gaussian Law and Independent Sums -/

/-- Covariance matrix `C_{ij} = ∑' k, v k i * conj (v k j)` of an infinite complex Gaussian series
with deterministic coefficient vectors `v : ℕ → ι → ℂ`. -/
def seriesCov {ι : Type*} (v : ℕ → ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ ∑' k : ℕ, v k i * conj (v k j)

/-- Unapplied definitional unfolding of `seriesCov`. -/
theorem seriesCov_def {ι : Type*} (v : ℕ → ι → ℂ) :
    seriesCov v = Matrix.of fun i j ↦ ∑' k : ℕ, v k i * conj (v k j) := by rfl

/-- Entrywise evaluation of `seriesCov`. -/
@[simp, grind =]
theorem seriesCov_apply {ι : Type*} (v : ℕ → ι → ℂ) (i j : ι) :
    seriesCov v i j = ∑' k : ℕ, v k i * conj (v k j) := by rfl

/-- Cauchy–Schwarz summability: if `u` and `w` are square-summable, then `k ↦ u k * conj (w k)` is
summable. -/
theorem summable_mul_conj_of_summable_norm_sq {u w : ℕ → ℂ}
    (hu : Summable (fun k : ℕ ↦ ‖u k‖ ^ 2)) (hw : Summable (fun k : ℕ ↦ ‖w k‖ ^ 2)) :
    Summable (fun k : ℕ ↦ u k * conj (w k)) := by
  refine Summable.of_norm_bounded ((hu.add hw).mul_left ((2 : ℝ)⁻¹)) fun k ↦ ?_
  rw [norm_mul, Complex.norm_conj]
  have h := sq_nonneg (‖u k‖ - ‖w k‖)
  linarith

/-- Rapid polynomial decay implies square-summability. -/
theorem summable_norm_sq_of_rapidDecay {u : ℕ → ℂ}
    (hu : ∀ N : ℕ, Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ N * ‖u k‖)) :
    Summable (fun k : ℕ ↦ ‖u k‖ ^ 2) := by
  have h1 : Summable (fun k : ℕ ↦ ‖u k‖) := by simpa using hu 0
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp h1.tendsto_atTop_zero 1 zero_lt_one
  let C : ℝ := max 1 (∑ k ∈ Finset.range K, ‖u k‖)
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) (h1.mul_left C)
  rw [sq]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  by_cases hk : k < K
  · exact (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hk)).trans
      (le_max_right _ _)
  · have h := hK k (not_lt.mp hk)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h
    exact h.le.trans (le_max_left _ _)

private lemma mul_conj_eq_ofReal_norm_sq (z : ℂ) : z * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj', Complex.ofReal_pow]

/-- The series covariance matrix `seriesCov v` is Hermitian positive semidefinite whenever every
coordinate sequence `k ↦ v k i` is square-summable. -/
theorem posSemidef_seriesCov {ι : Type*} [Finite ι] {v : ℕ → ι → ℂ}
    (hv : ∀ i : ι, Summable (fun k : ℕ ↦ ‖v k i‖ ^ 2)) :
    (seriesCov v).PosSemidef := by
  have := Fintype.ofFinite ι
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, seriesCov_apply, RCLike.star_def]
    change Complex.conjCLE (∑' k : ℕ, v k j * conj (v k i)) = ∑' k : ℕ, v k i * conj (v k j)
    rw [Complex.conjCLE.map_tsum]
    exact tsum_congr fun k ↦ by simp [mul_comm]
  · have hsum_ij :
        ∀ i j : ι, Summable (fun k : ℕ ↦ conj (x i) * (v k i * conj (v k j)) * x j) :=
      fun i j ↦ ((summable_mul_conj_of_summable_norm_sq (hv i) (hv j)).mul_left _).mul_right _
    have hquad : star x ⬝ᵥ (seriesCov v) *ᵥ x =
        ∑' k : ℕ, ((‖∑ i : ι, conj (x i) * v k i‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, seriesCov_apply]
      calc ∑ i : ι, conj (x i) * ∑ j : ι, (∑' k : ℕ, v k i * conj (v k j)) * x j
          = ∑ i : ι, ∑ j : ι, ∑' k : ℕ, conj (x i) * (v k i * conj (v k j)) * x j := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← tsum_mul_right, ← tsum_mul_left]
            exact tsum_congr fun k ↦ by ring
        _ = ∑' k : ℕ, ∑ i : ι, ∑ j : ι, conj (x i) * (v k i * conj (v k j)) * x j := by
            rw [Summable.tsum_finsetSum fun i _ ↦
              summable_sum fun j _ ↦ hsum_ij i j]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Summable.tsum_finsetSum fun j _ ↦ hsum_ij i j]
        _ = ∑' k : ℕ, ((‖∑ i : ι, conj (x i) * v k i‖ ^ 2 : ℝ) : ℂ) := by
            refine tsum_congr fun k ↦ ?_
            rw [← mul_conj_eq_ofReal_norm_sq, map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [map_mul, Complex.conj_conj]; ring
    rw [hquad]
    have hnorm_sum : Summable (fun k : ℕ ↦ ‖∑ i : ι, conj (x i) * v k i‖ ^ 2) := by
      have hterm : Summable (fun k : ℕ ↦ ∑ i : ι, ∑ j : ι,
          conj (x i) * (v k i * conj (v k j)) * x j) :=
        summable_sum fun i _ ↦ summable_sum fun j _ ↦ hsum_ij i j
      refine (Complex.reCLM.summable hterm).congr fun k ↦ ?_
      have hre : (∑ i : ι, ∑ j : ι, conj (x i) * (v k i * conj (v k j)) * x j) =
          ((‖∑ i : ι, conj (x i) * v k i‖ ^ 2 : ℝ) : ℂ) := by
        rw [← mul_conj_eq_ofReal_norm_sq, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [map_mul, Complex.conj_conj]; ring
      rw [Complex.reCLM_apply, hre, Complex.ofReal_re]
    rw [← Complex.ofReal_tsum, Complex.nonneg_iff]
    exact ⟨by simpa using tsum_nonneg fun k ↦ sq_nonneg _, by simp⟩

/-- The mean of a standard circularly symmetric complex Gaussian coordinate is `0`. -/
theorem integral_id_stdComplexGaussianMeasure :
    ∫ z : ℂ, z ∂stdComplexGaussianMeasure = 0 := by
  have heval_cont : Continuous (fun w : Fin 1 → ℂ ↦ w 0) := continuous_apply 0
  rw [stdComplexGaussianMeasure_def,
    integral_map (f := fun z : ℂ ↦ z) heval_cont.aemeasurable continuous_id.aestronglyMeasurable]
  have hint : Integrable (fun w : Fin 1 → ℂ ↦ w)
      (properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1) :=
    (IsGaussian.memLp_id (properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1) 1 (by simp)).integrable
      le_rfl
  change ∫ w : Fin 1 → ℂ, (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)) w
      ∂properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1 = 0
  rw [ContinuousLinearMap.integral_comp_comm _ hint,
    integral_id_properComplexGaussianMeasure]
  rfl

/-- Every coordinate `a ↦ a k` is integrable under `whiteNoiseMeasure`. -/
theorem integrable_eval_whiteNoiseMeasure (k : ℕ) :
    Integrable (fun a : ℕ → ℂ ↦ a k) whiteNoiseMeasure := by
  have hint_std : Integrable (id : ℂ → ℂ) stdComplexGaussianMeasure := by
    have heval_cont : Continuous (fun w : Fin 1 → ℂ ↦ w 0) := continuous_apply 0
    rw [stdComplexGaussianMeasure_def]
    refine (integrable_map_measure continuous_id.aestronglyMeasurable
      heval_cont.aemeasurable).mpr ?_
    have hint1 : Integrable (id : (Fin 1 → ℂ) → (Fin 1 → ℂ))
        (properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1) :=
      (IsGaussian.memLp_id (properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1) 1 (by simp)).integrable
        le_rfl
    exact hint1.norm.mono' heval_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun w ↦ norm_le_pi_norm w 0)
  have hlaw := hasLaw_eval_whiteNoiseMeasure k
  rw [← hlaw.map_eq] at hint_std
  exact (integrable_map_measure continuous_id.aestronglyMeasurable hlaw.aemeasurable).mp hint_std

/-- Every coordinate `a ↦ a k` has mean `0` under `whiteNoiseMeasure`. -/
theorem integral_eval_whiteNoiseMeasure (k : ℕ) :
    ∫ a : ℕ → ℂ, a k ∂whiteNoiseMeasure = 0 := by
  have hlaw := hasLaw_eval_whiteNoiseMeasure k
  have h := integral_map hlaw.aemeasurable (f := id) continuous_id.aestronglyMeasurable
  rw [hlaw.map_eq] at h
  exact h.symm.trans integral_id_stdComplexGaussianMeasure

/-- Pairwise `L²` orthonormality of complex white noise coordinates:
`∫ a, a k * conj (a l) ∂whiteNoiseMeasure = if k = l then 1 else 0`. -/
theorem integral_eval_mul_conj_eval_whiteNoiseMeasure (k l : ℕ) :
    ∫ a : ℕ → ℂ, a k * conj (a l) ∂whiteNoiseMeasure = if k = l then 1 else 0 := by
  by_cases hkl : k = l
  · subst hkl
    simp only [↓reduceIte]
    have hmul : (fun a : ℕ → ℂ ↦ a k * conj (a k)) = fun a ↦ ((‖a k‖ ^ 2 : ℝ) : ℂ) :=
      funext fun a ↦ mul_conj_eq_ofReal_norm_sq (a k)
    rw [hmul, integral_complex_ofReal]
    have hlaw := hasLaw_eval_whiteNoiseMeasure k
    have h := integral_map hlaw.aemeasurable (f := fun z : ℂ ↦ ‖z‖ ^ 2)
      (continuous_norm.pow 2).aestronglyMeasurable
    rw [hlaw.map_eq, integral_norm_sq_stdComplexGaussianMeasure] at h
    exact congrArg ((↑) : ℝ → ℂ) h.symm
  · simp only [hkl, ↓reduceIte]
    have hind : IndepFun (fun a : ℕ → ℂ ↦ a k) (fun a : ℕ → ℂ ↦ conj (a l)) whiteNoiseMeasure :=
      (iIndepFun_eval_whiteNoiseMeasure.indepFun hkl).comp measurable_id
        Complex.continuous_conj.measurable
    rw [hind.integral_fun_mul_eq_mul_integral
      (measurable_pi_apply k).aestronglyMeasurable
      (Complex.continuous_conj.measurable.comp (measurable_pi_apply l)).aestronglyMeasurable,
      integral_eval_whiteNoiseMeasure k, zero_mul]

private lemma complexGaussianRealCovariance_add {ι : Type*} (C₁ C₂ : Matrix ι ι ℂ) :
    complexGaussianRealCovariance (C₁ + C₂) =
      complexGaussianRealCovariance C₁ + complexGaussianRealCovariance C₂ := by
  ext i j
  cases i <;> cases j <;>
    simp [complexGaussianRealCovariance_inl_inl, complexGaussianRealCovariance_inl_inr,
      complexGaussianRealCovariance_inr_inl, complexGaussianRealCovariance_inr_inr, add_div]
  ring

/-- The sum of two independent centered proper complex Gaussian vectors has proper complex
Gaussian law with covariance equal to the sum of their covariances. -/
theorem hasLaw_add_of_indep_properComplexGaussian {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι]
    {Z₀ Z₁ : Ω → ι → ℂ} {Λ₀ Λ₁ : Matrix ι ι ℂ}
    (hZ₀ : HasLaw Z₀ (properComplexGaussianMeasure 0 Λ₀) P)
    (hZ₁ : HasLaw Z₁ (properComplexGaussianMeasure 0 Λ₁) P)
    (hind : IndepFun Z₀ Z₁ P) (hΛ₀ : Λ₀.PosSemidef) (hΛ₁ : Λ₁.PosSemidef) :
    HasLaw (fun ω ↦ Z₀ ω + Z₁ ω) (properComplexGaussianMeasure 0 (Λ₀ + Λ₁)) P := by
  have hm : AEMeasurable (fun ω ↦ Z₀ ω + Z₁ ω) P := hZ₀.aemeasurable.add hZ₁.aemeasurable
  refine ⟨hm, ?_⟩
  let e := complexToRealEuclidean ι
  have he_meas : Measurable (e : (ι → ℂ) → EuclideanSpace ℝ (ι ⊕ ι)) := e.continuous.measurable
  have hS01 : (complexGaussianRealCovariance (Λ₀ + Λ₁)).PosSemidef :=
    (posSemidef_complexGaussianRealCovariance_iff (Λ₀ + Λ₁)).2 (hΛ₀.add hΛ₁)
  have hmap_e : (P.map (fun ω ↦ Z₀ ω + Z₁ ω)).map e =
      multivariateGaussian (e 0) (complexGaussianRealCovariance (Λ₀ + Λ₁)) := by
    refine Measure.ext_of_charFun (funext fun t ↦ ?_)
    let φ : EuclideanSpace ℝ (ι ⊕ ι) → ℂ := fun x ↦ Complex.exp (↑⟪x, t⟫_ℝ * Complex.I)
    have hφ_cont : Continuous φ :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
          continuous_const)
    have hφ_meas : Measurable (fun z : ι → ℂ ↦ φ (e z)) :=
      hφ_cont.measurable.comp he_meas
    have hlhs : charFun ((P.map (fun ω ↦ Z₀ ω + Z₁ ω)).map e) t =
        ∫ ω : Ω, φ (e (Z₀ ω)) * φ (e (Z₁ ω)) ∂P := by
      rw [charFun_apply, AEMeasurable.map_map_of_aemeasurable he_meas.aemeasurable hm,
        integral_map (he_meas.comp_aemeasurable hm) hφ_cont.aestronglyMeasurable]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      simp only [Function.comp_apply, φ, map_add, inner_add_left, Complex.ofReal_add, add_mul,
        Complex.exp_add]
    have hchar_Z : ∀ (Z : Ω → ι → ℂ) (Λ : Matrix ι ι ℂ),
        HasLaw Z (properComplexGaussianMeasure 0 Λ) P → Λ.PosSemidef →
        ∫ ω : Ω, φ (e (Z ω)) ∂P =
          Complex.exp (↑⟪t, e 0⟫_ℝ * Complex.I -
            (t ⬝ᵥ (complexGaussianRealCovariance Λ) *ᵥ t : ℝ) / 2) := by
      intro Z Λ hZ hΛ
      have h1 : ∫ ω : Ω, φ (e (Z ω)) ∂P = charFun ((P.map Z).map e) t := by
        rw [charFun_apply,
          AEMeasurable.map_map_of_aemeasurable he_meas.aemeasurable hZ.aemeasurable,
          integral_map (he_meas.comp_aemeasurable hZ.aemeasurable) hφ_cont.aestronglyMeasurable]
        rfl
      rw [h1, hZ.map_eq, map_complexToRealEuclidean_properComplexGaussianMeasure]
      exact charFun_multivariateGaussian
        ((posSemidef_complexGaussianRealCovariance_iff Λ).2 hΛ) t
    have hind_φ : IndepFun (fun ω ↦ φ (e (Z₀ ω))) (fun ω ↦ φ (e (Z₁ ω))) P :=
      hind.comp hφ_meas hφ_meas
    rw [hlhs, hind_φ.integral_fun_mul_eq_mul_integral
        (hφ_meas.comp_aemeasurable hZ₀.aemeasurable).aestronglyMeasurable
        (hφ_meas.comp_aemeasurable hZ₁.aemeasurable).aestronglyMeasurable,
      hchar_Z Z₀ Λ₀ hZ₀ hΛ₀, hchar_Z Z₁ Λ₁ hZ₁ hΛ₁,
      charFun_multivariateGaussian hS01 t, ← Complex.exp_add]
    congr 1
    have he0 : e 0 = 0 := map_zero e
    have hquad : t ⬝ᵥ (complexGaussianRealCovariance (Λ₀ + Λ₁)) *ᵥ t =
        t ⬝ᵥ (complexGaussianRealCovariance Λ₀) *ᵥ t +
          t ⬝ᵥ (complexGaussianRealCovariance Λ₁) *ᵥ t := by
      rw [complexGaussianRealCovariance_add, Matrix.add_mulVec, dotProduct_add]
    rw [he0, inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, zero_sub, zero_sub,
      hquad, Complex.ofReal_add]
    ring
  have hinv := congrArg (Measure.map e.symm) hmap_e
  rw [Measure.map_map e.symm.continuous.measurable he_meas] at hinv
  simpa [e, properComplexGaussianMeasure_def] using hinv

/-- Infinite-series proper complex Gaussian law: if `k ↦ ‖v k i‖ ^ 2` is summable for every
`i : ι` and `k ↦ a k * v k i` is almost surely summable under `whiteNoiseMeasure`, then
`a ↦ (i ↦ ∑' k, a k * v k i)` has law `properComplexGaussianMeasure 0 (seriesCov v)`. -/
theorem hasLaw_tsum_properComplexGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : ℕ → ι → ℂ} (hv_l2 : ∀ i : ι, Summable (fun k : ℕ ↦ ‖v k i‖ ^ 2))
    (ha_sum : ∀ᵐ a ∂whiteNoiseMeasure, ∀ i : ι, Summable (fun k : ℕ ↦ a k * v k i)) :
    HasLaw (fun (a : ℕ → ℂ) (i : ι) ↦ ∑' k : ℕ, a k * v k i)
      (properComplexGaussianMeasure 0 (seriesCov v)) whiteNoiseMeasure := by
  let Z : (ℕ → ℂ) → ι → ℂ := fun a i ↦ ∑' k : ℕ, a k * v k i
  let ZN : ℕ → (ℕ → ℂ) → ι → ℂ := fun N a i ↦ ∑ k ∈ Finset.range N, a k * v k i
  have hZ_meas : Measurable Z :=
    Measurable.of_eval fun i ↦ by
      simpa only [whiteNoisePairing_apply] using measurable_whiteNoisePairing (fun k ↦ v k i)
  have hZN_meas : ∀ N : ℕ, Measurable (ZN N) := fun N ↦
    Measurable.of_eval fun i ↦
      Finset.measurable_sum _ fun k _ ↦ (measurable_pi_apply k).mul measurable_const
  refine ⟨hZ_meas.aemeasurable, ?_⟩
  let e := complexToRealEuclidean ι
  have he_meas : Measurable (e : (ι → ℂ) → EuclideanSpace ℝ (ι ⊕ ι)) := e.continuous.measurable
  let covN : ℕ → Matrix ι ι ℂ := fun N ↦
    Matrix.of fun i j ↦ ∑ k ∈ Finset.range N, v k i * conj (v k j)
  have hZN_law : ∀ N : ℕ,
      HasLaw (ZN N) (properComplexGaussianMeasure 0 (covN N)) whiteNoiseMeasure := by
    intro N
    have hpi : HasLaw (fun a (k : Fin N) ↦ a k)
        (properComplexGaussianMeasure (0 : Fin N → ℂ) 1) whiteNoiseMeasure := by
      rw [properComplexGaussianMeasure_zero_one_eq_pi (Fin N)]
      exact (iIndepFun_eval_whiteNoiseMeasure.precomp Fin.val_injective).hasLaw_pi
        fun k ↦ hasLaw_eval_whiteNoiseMeasure k.1
    let L : Matrix ι (Fin N) ℂ := Matrix.of fun i k ↦ v k.1 i
    have haff := hpi.affine_properComplexGaussianMeasure Matrix.PosSemidef.one L 0
    have hfun : (fun a : ℕ → ℂ ↦ L *ᵥ (fun k : Fin N ↦ a k.1) + 0) = ZN N := by
      funext a i
      simp only [Pi.add_apply, Pi.zero_apply, add_zero, Matrix.mulVec, dotProduct, L,
        Matrix.of_apply, ZN, Fin.sum_univ_eq_sum_range (fun k ↦ v k i * a k)]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    have hcov : L * (1 : Matrix (Fin N) (Fin N) ℂ) * Lᴴ = covN N := by
      ext i j
      rw [Matrix.mul_one]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, L, Matrix.of_apply,
        RCLike.star_def, covN, Fin.sum_univ_eq_sum_range (fun k ↦ v k i * conj (v k j))]
    rw [hfun, hcov, Matrix.mulVec_zero, add_zero] at haff
    exact haff
  have hmap_e : (whiteNoiseMeasure.map Z).map e =
      multivariateGaussian (e 0) (complexGaussianRealCovariance (seriesCov v)) := by
    refine Measure.ext_of_charFun (funext fun t ↦ ?_)
    have hlim_rhs : Tendsto (fun N : ℕ ↦ charFun ((whiteNoiseMeasure.map (ZN N)).map e) t) atTop
        (𝓝 (charFun (multivariateGaussian (e 0)
          (complexGaussianRealCovariance (seriesCov v))) t)) := by
      have hchar_N : ∀ N : ℕ, charFun ((whiteNoiseMeasure.map (ZN N)).map e) t =
          Complex.exp (↑(⟪t, e 0⟫_ℝ) * Complex.I -
            (t ⬝ᵥ (complexGaussianRealCovariance (covN N)) *ᵥ t : ℝ) / 2) := fun N ↦ by
        rw [(hZN_law N).map_eq, map_complexToRealEuclidean_properComplexGaussianMeasure]
        have hpsd : (covN N).PosSemidef := by
          let L : Matrix ι (Fin N) ℂ := Matrix.of fun i k ↦ v k.1 i
          have hcov : L * (1 : Matrix (Fin N) (Fin N) ℂ) * Lᴴ = covN N := by
            ext i j
            rw [Matrix.mul_one]
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, L, Matrix.of_apply,
              RCLike.star_def, covN, Fin.sum_univ_eq_sum_range (fun k ↦ v k i * conj (v k j))]
          rw [← hcov]
          exact Matrix.PosSemidef.one.mul_mul_conjTranspose_same L
        exact charFun_multivariateGaussian
          ((posSemidef_complexGaussianRealCovariance_iff (covN N)).2 hpsd) t
      have hchar_lim : charFun (multivariateGaussian (e 0)
            (complexGaussianRealCovariance (seriesCov v))) t =
          Complex.exp (↑(⟪t, e 0⟫_ℝ) * Complex.I -
            (t ⬝ᵥ (complexGaussianRealCovariance (seriesCov v)) *ᵥ t : ℝ) / 2) :=
        charFun_multivariateGaussian
          ((posSemidef_complexGaussianRealCovariance_iff (seriesCov v)).2
            (posSemidef_seriesCov hv_l2)) t
      simp_rw [hchar_N, hchar_lim]
      have hcov_lim : Tendsto covN atTop (𝓝 (seriesCov v)) := by
        let ofLM : (ι → ι → ℂ) →ₗ[ℂ] Matrix ι ι ℂ :=
          { toFun := Matrix.of
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        have hcov_pi : Tendsto (fun N (i j : ι) ↦ ∑ k ∈ Finset.range N, v k i * conj (v k j))
            atTop (𝓝 (fun i j ↦ ∑' k : ℕ, v k i * conj (v k j))) :=
          tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦
            (summable_mul_conj_of_summable_norm_sq (hv_l2 i) (hv_l2 j)).hasSum.tendsto_sum_nat
        exact ofLM.continuous_of_finiteDimensional.continuousAt.tendsto.comp hcov_pi
      have hrcov_lim : Tendsto (fun N ↦ complexGaussianRealCovariance (covN N)) atTop
          (𝓝 (complexGaussianRealCovariance (seriesCov v))) :=
        continuous_complexGaussianRealCovariance.continuousAt.tendsto.comp hcov_lim
      have hquad_lim : Tendsto (fun N ↦ t ⬝ᵥ (complexGaussianRealCovariance (covN N)) *ᵥ t) atTop
          (𝓝 (t ⬝ᵥ (complexGaussianRealCovariance (seriesCov v)) *ᵥ t)) := by
        let q : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ →ₗ[ℝ] ℝ :=
          { toFun := fun S ↦ t ⬝ᵥ S *ᵥ t
            map_add' := fun S₁ S₂ ↦ by rw [Matrix.add_mulVec, dotProduct_add]
            map_smul' := fun r S ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }
        exact q.continuous_of_finiteDimensional.continuousAt.tendsto.comp hrcov_lim
      exact Complex.continuous_exp.continuousAt.tendsto.comp
        (tendsto_const_nhds.sub
          ((Complex.continuous_ofReal.continuousAt.tendsto.comp hquad_lim).div_const 2))
    have hlim_lhs : Tendsto (fun N : ℕ ↦ charFun ((whiteNoiseMeasure.map (ZN N)).map e) t) atTop
        (𝓝 (charFun ((whiteNoiseMeasure.map Z).map e) t)) := by
      let φ : EuclideanSpace ℝ (ι ⊕ ι) → ℂ := fun x ↦ Complex.exp (↑⟪x, t⟫_ℝ * Complex.I)
      have hφ_cont : Continuous φ :=
        Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
            continuous_const)
      have hlhs_N : ∀ N : ℕ, charFun ((whiteNoiseMeasure.map (ZN N)).map e) t =
          ∫ a : ℕ → ℂ, φ (e (ZN N a)) ∂whiteNoiseMeasure := fun N ↦ by
        rw [charFun_apply, Measure.map_map he_meas (hZN_meas N),
          integral_map (he_meas.comp (hZN_meas N)).aemeasurable hφ_cont.aestronglyMeasurable]
        rfl
      have hlhs_Z : charFun ((whiteNoiseMeasure.map Z).map e) t =
          ∫ a : ℕ → ℂ, φ (e (Z a)) ∂whiteNoiseMeasure := by
        rw [charFun_apply, Measure.map_map he_meas hZ_meas,
          integral_map (he_meas.comp hZ_meas).aemeasurable hφ_cont.aestronglyMeasurable]
        rfl
      simp_rw [hlhs_N, hlhs_Z]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun N ↦ (hφ_cont.measurable.comp (he_meas.comp (hZN_meas N))).aestronglyMeasurable)
        (integrable_const (1 : ℝ))
        (fun N ↦ Filter.Eventually.of_forall fun a ↦ by
          simp [φ, Complex.norm_exp_ofReal_mul_I])
        (ha_sum.mono fun a ha ↦ ?_)
      have hZN_lim : Tendsto (fun N : ℕ ↦ ZN N a) atTop (𝓝 (Z a)) :=
        tendsto_pi_nhds.mpr fun i ↦ (ha i).hasSum.tendsto_sum_nat
      exact (hφ_cont.comp e.continuous).continuousAt.tendsto.comp hZN_lim
    exact tendsto_nhds_unique hlim_lhs hlim_rhs
  have hinv := congrArg (Measure.map e.symm) hmap_e
  rw [Measure.map_map e.symm.continuous.measurable he_meas] at hinv
  simpa [e, properComplexGaussianMeasure_def] using hinv

/-- Convenient specialization of `hasLaw_tsum_properComplexGaussian` for rapidly decaying
coefficient sequences `v : ℕ → ι → ℂ`. -/
theorem hasLaw_tsum_properComplexGaussian_of_rapidDecay {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : ℕ → ι → ℂ} (hv : ∀ (i : ι) (N : ℕ), Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ N * ‖v k i‖)) :
    HasLaw (fun (a : ℕ → ℂ) (i : ι) ↦ ∑' k : ℕ, a k * v k i)
      (properComplexGaussianMeasure 0 (seriesCov v)) whiteNoiseMeasure := by
  have hv_l2 : ∀ i : ι, Summable (fun k : ℕ ↦ ‖v k i‖ ^ 2) := fun i ↦
    summable_norm_sq_of_rapidDecay (hv i)
  have ha_sum : ∀ᵐ a ∂whiteNoiseMeasure, ∀ i : ι, Summable (fun k : ℕ ↦ a k * v k i) :=
    ae_isTemperedSeq_whiteNoiseMeasure.mono fun a ha i ↦
      summable_whiteNoisePairing_of_isTemperedSeq ha (hv i)
  exact hasLaw_tsum_properComplexGaussian hv_l2 ha_sum

/-! ### 2. Exact Bargmann–Fock Series and Covariance Identities -/

/-- Holomorphic Bargmann–Fock monomial coefficient `φ₀(z, k) = z^k / √(k!)`. -/
def fockCoef0 (z : ℂ) (k : ℕ) : ℂ :=
  z ^ k / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)

/-- Unapplied definitional unfolding of `fockCoef0`. -/
theorem fockCoef0_def (z : ℂ) :
    fockCoef0 z = fun k : ℕ ↦ z ^ k / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ) := by rfl

/-- Pointwise evaluation of `fockCoef0`. -/
@[simp, grind =]
theorem fockCoef0_apply (z : ℂ) (k : ℕ) :
    fockCoef0 z k = z ^ k / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ) := by rfl

/-- First Chern-raised Bargmann–Fock coefficient `φ₁(z, k) = (k z^{k-1} - conj z * z^k) / √(k!)`. -/
def fockCoef1 (z : ℂ) (k : ℕ) : ℂ :=
  ((k : ℂ) * z ^ (k - 1) - conj z * z ^ k) / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)

/-- Unapplied definitional unfolding of `fockCoef1`. -/
theorem fockCoef1_def (z : ℂ) :
    fockCoef1 z = fun k : ℕ ↦
      ((k : ℂ) * z ^ (k - 1) - conj z * z ^ k) / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ) := by
  rfl

/-- Pointwise evaluation of `fockCoef1`. -/
@[simp, grind =]
theorem fockCoef1_apply (z : ℂ) (k : ℕ) :
    fockCoef1 z k =
      ((k : ℂ) * z ^ (k - 1) - conj z * z ^ k) / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ) := by rfl

/-- Second Chern-raised Bargmann–Fock coefficient
`φ₂(z, k) = (k (k - 1) z^{k-2} - 2 conj z * k z^{k-1} + conj z ^ 2 * z^k) / √(k!)`. -/
def fockCoef2 (z : ℂ) (k : ℕ) : ℂ :=
  ((k : ℂ) * ((k : ℂ) - 1) * z ^ (k - 2) - 2 * conj z * ((k : ℂ) * z ^ (k - 1)) +
    conj z ^ 2 * z ^ k) / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)

/-- Unapplied definitional unfolding of `fockCoef2`. -/
theorem fockCoef2_def (z : ℂ) :
    fockCoef2 z = fun k : ℕ ↦
      ((k : ℂ) * ((k : ℂ) - 1) * z ^ (k - 2) - 2 * conj z * ((k : ℂ) * z ^ (k - 1)) +
        conj z ^ 2 * z ^ k) / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ) := by rfl

/-- Pointwise evaluation of `fockCoef2`. -/
@[simp, grind =]
theorem fockCoef2_apply (z : ℂ) (k : ℕ) :
    fockCoef2 z k =
      ((k : ℂ) * ((k : ℂ) - 1) * z ^ (k - 2) - 2 * conj z * ((k : ℂ) * z ^ (k - 1)) +
        conj z ^ 2 * z ^ k) / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ) := by rfl

/-- First holomorphic derivative coefficient `d₁(z, k) = k z^{k-1} / √(k!)`. -/
def holDerivCoef1 (z : ℂ) (k : ℕ) : ℂ :=
  (k : ℂ) * z ^ (k - 1) / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)

/-- Unapplied definitional unfolding of `holDerivCoef1`. -/
theorem holDerivCoef1_def (z : ℂ) :
    holDerivCoef1 z = fun k : ℕ ↦
      (k : ℂ) * z ^ (k - 1) / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ) := by rfl

/-- Pointwise evaluation of `holDerivCoef1`. -/
@[simp, grind =]
theorem holDerivCoef1_apply (z : ℂ) (k : ℕ) :
    holDerivCoef1 z k =
      (k : ℂ) * z ^ (k - 1) / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ) := by rfl

/-- Second holomorphic derivative coefficient `d₂(z, k) = k (k - 1) z^{k-2} / √(k!)`. -/
def holDerivCoef2 (z : ℂ) (k : ℕ) : ℂ :=
  (k : ℂ) * ((k : ℂ) - 1) * z ^ (k - 2) / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)

/-- Unapplied definitional unfolding of `holDerivCoef2`. -/
theorem holDerivCoef2_def (z : ℂ) :
    holDerivCoef2 z = fun k : ℕ ↦
      (k : ℂ) * ((k : ℂ) - 1) * z ^ (k - 2) / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ) := by rfl

/-- Pointwise evaluation of `holDerivCoef2`. -/
@[simp, grind =]
theorem holDerivCoef2_apply (z : ℂ) (k : ℕ) :
    holDerivCoef2 z k =
      (k : ℂ) * ((k : ℂ) - 1) * z ^ (k - 2) / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ) := by rfl

/-- Rapid decay of `fockCoef0 z`. -/
theorem rapidDecay_fockCoef0 (z : ℂ) (N : ℕ) :
    Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ N * ‖fockCoef0 z k‖) := by
  refine (summable_pow_mul_pow_div_sqrt_factorial N (norm_nonneg z)).congr fun k ↦ ?_
  have hsf : 0 < Real.sqrt (k.factorial : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k))
  simp only [fockCoef0_apply, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hsf.le]
  ring

/-- Rapid decay of `holDerivCoef1 z`. -/
theorem rapidDecay_holDerivCoef1 (z : ℂ) (N : ℕ) :
    Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ N * ‖holDerivCoef1 z k‖) := by
  let R : ℝ := ‖z‖ + 1
  have hR1 : 1 ≤ R := by dsimp only [R]; linarith [norm_nonneg z]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    (summable_pow_mul_pow_div_sqrt_factorial (N + 1) (zero_le_one.trans hR1))
  have hsf : 0 < Real.sqrt (k.factorial : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k))
  simp only [holDerivCoef1_apply, norm_div, norm_mul, norm_pow, Complex.norm_natCast,
    Complex.norm_real, Real.norm_of_nonneg hsf.le]
  have hzR : ‖z‖ ^ (k - 1) ≤ R ^ k :=
    (pow_le_pow_left₀ (norm_nonneg z) (by dsimp only [R]; linarith) (k - 1)).trans
      (pow_le_pow_right₀ hR1 (Nat.sub_le k 1))
  have hk1 : (k : ℝ) ≤ (k : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
  calc ((k : ℝ) + 1) ^ N * ((k : ℝ) * ‖z‖ ^ (k - 1) / Real.sqrt (k.factorial : ℝ))
      ≤ ((k : ℝ) + 1) ^ N * (((k : ℝ) + 1) * R ^ k / Real.sqrt (k.factorial : ℝ)) := by gcongr
    _ = ((k : ℝ) + 1) ^ (N + 1) * R ^ k / Real.sqrt (k.factorial : ℝ) := by rw [pow_succ]; ring

/-- Rapid decay of `holDerivCoef2 z`. -/
theorem rapidDecay_holDerivCoef2 (z : ℂ) (N : ℕ) :
    Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ N * ‖holDerivCoef2 z k‖) := by
  let R : ℝ := ‖z‖ + 1
  have hR1 : 1 ≤ R := by dsimp only [R]; linarith [norm_nonneg z]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    (summable_pow_mul_pow_div_sqrt_factorial (N + 2) (zero_le_one.trans hR1))
  have hsf : 0 < Real.sqrt (k.factorial : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k))
  simp only [holDerivCoef2_apply, norm_div, norm_mul, norm_pow, Complex.norm_natCast,
    Complex.norm_real, Real.norm_of_nonneg hsf.le]
  have hk_sub : ‖(k : ℂ) - 1‖ ≤ (k : ℝ) + 1 :=
    (norm_sub_le _ _).trans (by simp)
  have hzR : ‖z‖ ^ (k - 2) ≤ R ^ k :=
    (pow_le_pow_left₀ (norm_nonneg z) (by dsimp only [R]; linarith) (k - 2)).trans
      (pow_le_pow_right₀ hR1 (Nat.sub_le k 2))
  have hk1 : (k : ℝ) ≤ (k : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
  calc ((k : ℝ) + 1) ^ N * ((k : ℝ) * ‖(k : ℂ) - 1‖ * ‖z‖ ^ (k - 2) / Real.sqrt (k.factorial : ℝ))
      ≤ ((k : ℝ) + 1) ^ N *
          (((k : ℝ) + 1) * ((k : ℝ) + 1) * R ^ k / Real.sqrt (k.factorial : ℝ)) := by gcongr
    _ = ((k : ℝ) + 1) ^ (N + 2) * R ^ k / Real.sqrt (k.factorial : ℝ) := by
        rw [pow_succ, pow_succ]; ring

/-- Rapid decay of `fockCoef1 z`. -/
theorem rapidDecay_fockCoef1 (z : ℂ) (N : ℕ) :
    Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ N * ‖fockCoef1 z k‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    ((rapidDecay_holDerivCoef1 z N).add ((rapidDecay_fockCoef0 z N).mul_left ‖z‖))
  have heq : fockCoef1 z k = holDerivCoef1 z k - conj z * fockCoef0 z k := by
    simp [fockCoef1_apply, holDerivCoef1_apply, fockCoef0_apply]; ring
  rw [heq]
  have hle : ‖holDerivCoef1 z k - conj z * fockCoef0 z k‖ ≤
      ‖holDerivCoef1 z k‖ + ‖z‖ * ‖fockCoef0 z k‖ := by
    simpa [norm_mul, Complex.norm_conj] using
      norm_sub_le (holDerivCoef1 z k) (conj z * fockCoef0 z k)
  calc ((k : ℝ) + 1) ^ N * ‖holDerivCoef1 z k - conj z * fockCoef0 z k‖
      ≤ ((k : ℝ) + 1) ^ N * (‖holDerivCoef1 z k‖ + ‖z‖ * ‖fockCoef0 z k‖) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = ((k : ℝ) + 1) ^ N * ‖holDerivCoef1 z k‖ +
          ‖z‖ * (((k : ℝ) + 1) ^ N * ‖fockCoef0 z k‖) := by ring

/-- Rapid decay of `fockCoef2 z`. -/
theorem rapidDecay_fockCoef2 (z : ℂ) (N : ℕ) :
    Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ N * ‖fockCoef2 z k‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    (((rapidDecay_holDerivCoef2 z N).add
      ((rapidDecay_holDerivCoef1 z N).mul_left (2 * ‖z‖))).add
      ((rapidDecay_fockCoef0 z N).mul_left (‖z‖ ^ 2)))
  have heq : fockCoef2 z k =
      holDerivCoef2 z k - 2 * conj z * holDerivCoef1 z k + conj z ^ 2 * fockCoef0 z k := by
    simp [fockCoef2_apply, holDerivCoef2_apply, holDerivCoef1_apply, fockCoef0_apply]; ring
  rw [heq]
  have hle : ‖holDerivCoef2 z k - 2 * conj z * holDerivCoef1 z k + conj z ^ 2 * fockCoef0 z k‖ ≤
      ‖holDerivCoef2 z k‖ + 2 * ‖z‖ * ‖holDerivCoef1 z k‖ + ‖z‖ ^ 2 * ‖fockCoef0 z k‖ := by
    calc ‖holDerivCoef2 z k - 2 * conj z * holDerivCoef1 z k + conj z ^ 2 * fockCoef0 z k‖
        ≤ ‖holDerivCoef2 z k - 2 * conj z * holDerivCoef1 z k‖ + ‖conj z ^ 2 * fockCoef0 z k‖ :=
          norm_add_le _ _
      _ ≤ (‖holDerivCoef2 z k‖ + ‖2 * conj z * holDerivCoef1 z k‖) +
            ‖conj z ^ 2 * fockCoef0 z k‖ := by
          gcongr
          exact norm_sub_le _ _
      _ = ‖holDerivCoef2 z k‖ + 2 * ‖z‖ * ‖holDerivCoef1 z k‖ + ‖z‖ ^ 2 * ‖fockCoef0 z k‖ := by
          simp
  calc ((k : ℝ) + 1) ^ N *
        ‖holDerivCoef2 z k - 2 * conj z * holDerivCoef1 z k + conj z ^ 2 * fockCoef0 z k‖
      ≤ ((k : ℝ) + 1) ^ N *
          (‖holDerivCoef2 z k‖ + 2 * ‖z‖ * ‖holDerivCoef1 z k‖ + ‖z‖ ^ 2 * ‖fockCoef0 z k‖) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = ((k : ℝ) + 1) ^ N * ‖holDerivCoef2 z k‖ +
          2 * ‖z‖ * (((k : ℝ) + 1) ^ N * ‖holDerivCoef1 z k‖) +
          ‖z‖ ^ 2 * (((k : ℝ) + 1) ^ N * ‖fockCoef0 z k‖) := by ring

private lemma summable_exp_term (x : ℂ) : Summable (fun k : ℕ ↦ x ^ k / (k.factorial : ℂ)) :=
  NormedSpace.expSeries_div_summable (𝔸 := ℂ) x

private lemma tsum_exp_term (x : ℂ) :
    ∑' k : ℕ, x ^ k / (k.factorial : ℂ) = Complex.exp x := by
  rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]

private lemma summable_natCast_mul_exp_term (x : ℂ) :
    Summable (fun k : ℕ ↦ (k : ℂ) * x ^ k / (k.factorial : ℂ)) := by
  rw [← summable_nat_add_iff (k := 1)]
  refine ((summable_exp_term x).mul_left x).congr fun n ↦ ?_
  have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
  field_simp [hn1]

private lemma tsum_natCast_mul_exp_term (x : ℂ) :
    ∑' k : ℕ, (k : ℂ) * x ^ k / (k.factorial : ℂ) = x * Complex.exp x := by
  rw [(summable_natCast_mul_exp_term x).tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, zero_div, zero_add]
  have hcongr : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * x ^ (n + 1) / ((n + 1).factorial : ℂ)) =
      fun n ↦ x * (x ^ n / (n.factorial : ℂ)) := funext fun n ↦ by
    have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    field_simp [hn1]
  rw [hcongr, tsum_mul_left, tsum_exp_term]

private lemma summable_falling2_mul_exp_term (x : ℂ) :
    Summable (fun k : ℕ ↦ (k : ℂ) * ((k : ℂ) - 1) * x ^ k / (k.factorial : ℂ)) := by
  rw [← summable_nat_add_iff (k := 2)]
  refine ((summable_exp_term x).mul_left (x ^ 2)).congr fun n ↦ ?_
  have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hn2 : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (n + 1))
  rw [show (n + 2).factorial = (n + 2) * ((n + 1) * n.factorial) from by
    rw [Nat.factorial_succ, Nat.factorial_succ]]
  push_cast
  have hsub : ((n : ℂ) + 2) - 1 = (n : ℂ) + 1 := by ring
  rw [hsub, pow_add]
  field_simp [hn1, hn2]

private lemma tsum_falling2_mul_exp_term (x : ℂ) :
    ∑' k : ℕ, (k : ℂ) * ((k : ℂ) - 1) * x ^ k / (k.factorial : ℂ) = x ^ 2 * Complex.exp x := by
  rw [(summable_falling2_mul_exp_term x).tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, zero_div, zero_add]
  rw [((summable_nat_add_iff 1).2 (summable_falling2_mul_exp_term x)).tsum_eq_zero_add]
  simp only [zero_add, Nat.cast_one, sub_self, mul_zero, zero_mul, zero_div, zero_add]
  have hcongr : (fun n : ℕ ↦ ((n + 1 + 1 : ℕ) : ℂ) * (((n + 1 + 1 : ℕ) : ℂ) - 1) *
        x ^ (n + 1 + 1) / ((n + 1 + 1).factorial : ℂ)) =
      fun n ↦ x ^ 2 * (x ^ n / (n.factorial : ℂ)) := funext fun n ↦ by
    have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hn2 : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (n + 1))
    rw [show (n + 1 + 1).factorial = (n + 2) * ((n + 1) * n.factorial) from by
      rw [Nat.factorial_succ, Nat.factorial_succ]]
    push_cast
    have hsub : ((n : ℂ) + 1 + 1) - 1 = (n : ℂ) + 1 := by ring
    rw [hsub, pow_add, pow_add, pow_one, sq]
    field_simp [hn1, hn2]; ring
  rw [hcongr, tsum_mul_left, tsum_exp_term]

private lemma sqrt_fac_mul_conj_sqrt_fac (k : ℕ) :
    ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ) * conj ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ) =
      (k.factorial : ℂ) := by
  rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _),
    Complex.ofReal_natCast]

/-- Reproducing kernel identity for the zeroth Landau level:
`∑' k, fockCoef0 z k * conj (fockCoef0 w k) = exp (z * conj w)`. -/
theorem tsum_fockCoef0_mul_conj (z w : ℂ) :
    ∑' k : ℕ, fockCoef0 z k * conj (fockCoef0 w k) = Complex.exp (z * conj w) := by
  have hterm : (fun k : ℕ ↦ fockCoef0 z k * conj (fockCoef0 w k)) =
      fun k : ℕ ↦ (z * conj w) ^ k / (k.factorial : ℂ) := funext fun k ↦ by
    simp only [fockCoef0_apply, map_div₀, map_pow, div_mul_div_comm, sqrt_fac_mul_conj_sqrt_fac,
      mul_pow]
  rw [hterm, tsum_exp_term]

/-- Holomorphic first-derivative covariance
`∑' k, d₁(z, k) * conj (d₁(w, k)) = (1 + z w̄) exp(z w̄)`. -/
theorem tsum_holDerivCoef1_mul_conj (z w : ℂ) :
    ∑' k : ℕ, holDerivCoef1 z k * conj (holDerivCoef1 w k) =
      (1 + z * conj w) * Complex.exp (z * conj w) := by
  have hsum : Summable (fun k : ℕ ↦ holDerivCoef1 z k * conj (holDerivCoef1 w k)) :=
    summable_mul_conj_of_summable_norm_sq
      (summable_norm_sq_of_rapidDecay (rapidDecay_holDerivCoef1 z))
      (summable_norm_sq_of_rapidDecay (rapidDecay_holDerivCoef1 w))
  rw [hsum.tsum_eq_zero_add]
  have h0 : holDerivCoef1 z 0 * conj (holDerivCoef1 w 0) = 0 := by
    simp [holDerivCoef1_apply]
  rw [h0, zero_add]
  have hcongr : (fun n : ℕ ↦ holDerivCoef1 z (n + 1) * conj (holDerivCoef1 w (n + 1))) =
      fun n : ℕ ↦ (z * conj w) ^ n / (n.factorial : ℂ) +
        (n : ℂ) * (z * conj w) ^ n / (n.factorial : ℂ) := funext fun n ↦ by
    simp only [holDerivCoef1_apply, Nat.add_sub_cancel, map_div₀, map_mul, map_pow,
      Complex.conj_natCast, div_mul_div_comm, sqrt_fac_mul_conj_sqrt_fac]
    have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    rw [Nat.factorial_succ, Nat.cast_mul, mul_pow]
    push_cast
    field_simp [hn1]; ring
  rw [hcongr, (summable_exp_term _).tsum_add (summable_natCast_mul_exp_term _),
    tsum_exp_term, tsum_natCast_mul_exp_term]
  ring

/-- Cross-correlation `∑' k, d₁(z, k) * conj (φ₀(w, k)) = conj w * exp(z w̄)`. -/
theorem tsum_holDerivCoef1_mul_conj_fockCoef0 (z w : ℂ) :
    ∑' k : ℕ, holDerivCoef1 z k * conj (fockCoef0 w k) = conj w * Complex.exp (z * conj w) := by
  have hsum : Summable (fun k : ℕ ↦ holDerivCoef1 z k * conj (fockCoef0 w k)) :=
    summable_mul_conj_of_summable_norm_sq
      (summable_norm_sq_of_rapidDecay (rapidDecay_holDerivCoef1 z))
      (summable_norm_sq_of_rapidDecay (rapidDecay_fockCoef0 w))
  rw [hsum.tsum_eq_zero_add]
  have h0 : holDerivCoef1 z 0 * conj (fockCoef0 w 0) = 0 := by
    simp [holDerivCoef1_apply]
  rw [h0, zero_add]
  have hcongr : (fun n : ℕ ↦ holDerivCoef1 z (n + 1) * conj (fockCoef0 w (n + 1))) =
      fun n : ℕ ↦ conj w * ((z * conj w) ^ n / (n.factorial : ℂ)) := funext fun n ↦ by
    simp only [holDerivCoef1_apply, fockCoef0_apply, Nat.add_sub_cancel, map_div₀, map_pow,
      div_mul_div_comm, sqrt_fac_mul_conj_sqrt_fac]
    have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ, mul_pow]
    field_simp [hn1]
  rw [hcongr, tsum_mul_left, tsum_exp_term]

/-- Cross-correlation `∑' k, d₂(z, k) * conj (φ₀(w, k)) = conj w ^ 2 * exp(z w̄)`. -/
theorem tsum_holDerivCoef2_mul_conj_fockCoef0 (z w : ℂ) :
    ∑' k : ℕ, holDerivCoef2 z k * conj (fockCoef0 w k) = conj w ^ 2 * Complex.exp (z * conj w) := by
  have hsum : Summable (fun k : ℕ ↦ holDerivCoef2 z k * conj (fockCoef0 w k)) :=
    summable_mul_conj_of_summable_norm_sq
      (summable_norm_sq_of_rapidDecay (rapidDecay_holDerivCoef2 z))
      (summable_norm_sq_of_rapidDecay (rapidDecay_fockCoef0 w))
  rw [hsum.tsum_eq_zero_add]
  have h0 : holDerivCoef2 z 0 * conj (fockCoef0 w 0) = 0 := by
    simp [holDerivCoef2_apply]
  rw [h0, zero_add, ((summable_nat_add_iff 1).2 hsum).tsum_eq_zero_add]
  have h1 : holDerivCoef2 z (0 + 1) * conj (fockCoef0 w (0 + 1)) = 0 := by
    simp [holDerivCoef2_apply]
  rw [h1, zero_add]
  have hcongr : (fun n : ℕ ↦ holDerivCoef2 z (n + 1 + 1) * conj (fockCoef0 w (n + 1 + 1))) =
      fun n : ℕ ↦ conj w ^ 2 * ((z * conj w) ^ n / (n.factorial : ℂ)) := funext fun n ↦ by
    simp only [holDerivCoef2_apply, fockCoef0_apply, map_div₀, map_pow,
      div_mul_div_comm, sqrt_fac_mul_conj_sqrt_fac]
    have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hn2 : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (n + 1))
    rw [show (n + 1 + 1) - 2 = n from by omega,
      show (n + 1 + 1).factorial = (n + 2) * ((n + 1) * n.factorial) from by
        rw [Nat.factorial_succ, Nat.factorial_succ]]
    push_cast
    have hsub : ((n : ℂ) + 1 + 1) - 1 = (n : ℂ) + 1 := by ring
    rw [hsub, pow_add, pow_add, pow_one, mul_pow, sq]
    field_simp [hn1, hn2]; ring
  rw [hcongr, tsum_mul_left, tsum_exp_term]

/-- Cross-correlation `∑' k, d₁(z, k) * conj (d₂(w, k)) = z * (2 + z w̄) * exp(z w̄)`. -/
theorem tsum_holDerivCoef1_mul_conj_holDerivCoef2 (z w : ℂ) :
    ∑' k : ℕ, holDerivCoef1 z k * conj (holDerivCoef2 w k) =
      z * (2 + z * conj w) * Complex.exp (z * conj w) := by
  have hsum : Summable (fun k : ℕ ↦ holDerivCoef1 z k * conj (holDerivCoef2 w k)) :=
    summable_mul_conj_of_summable_norm_sq
      (summable_norm_sq_of_rapidDecay (rapidDecay_holDerivCoef1 z))
      (summable_norm_sq_of_rapidDecay (rapidDecay_holDerivCoef2 w))
  rw [hsum.tsum_eq_zero_add]
  have h0 : holDerivCoef1 z 0 * conj (holDerivCoef2 w 0) = 0 := by
    simp [holDerivCoef1_apply]
  rw [h0, zero_add, ((summable_nat_add_iff 1).2 hsum).tsum_eq_zero_add]
  have h1 : holDerivCoef1 z (0 + 1) * conj (holDerivCoef2 w (0 + 1)) = 0 := by
    simp [holDerivCoef2_apply]
  rw [h1, zero_add]
  have hcongr : (fun n : ℕ ↦ holDerivCoef1 z (n + 1 + 1) * conj (holDerivCoef2 w (n + 1 + 1))) =
      fun n : ℕ ↦ (2 * z) * ((z * conj w) ^ n / (n.factorial : ℂ)) +
        z * ((n : ℂ) * (z * conj w) ^ n / (n.factorial : ℂ)) := funext fun n ↦ by
    simp only [holDerivCoef1_apply, holDerivCoef2_apply, map_div₀, map_mul, map_sub, map_pow,
      map_one, Complex.conj_natCast, div_mul_div_comm, sqrt_fac_mul_conj_sqrt_fac]
    have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hn2 : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (n + 1))
    rw [show (n + 1 + 1) - 1 = n + 1 from by omega, show (n + 1 + 1) - 2 = n from by omega,
      show (n + 1 + 1).factorial = (n + 2) * ((n + 1) * n.factorial) from by
        rw [Nat.factorial_succ, Nat.factorial_succ]]
    push_cast
    have hsub : ((n : ℂ) + 1 + 1) - 1 = (n : ℂ) + 1 := by ring
    rw [hsub, pow_succ, mul_pow]
    field_simp [hn1, hn2]; ring
  rw [hcongr, ((summable_exp_term _).mul_left _).tsum_add
      ((summable_natCast_mul_exp_term _).mul_left _),
    tsum_mul_left, tsum_mul_left, tsum_exp_term, tsum_natCast_mul_exp_term]
  ring

/-- Holomorphic second-derivative covariance
`∑' k, d₂(z, k) * conj (d₂(w, k)) = (2 + 4 (z w̄) + (z w̄)^2) * exp(z w̄)`. -/
theorem tsum_holDerivCoef2_mul_conj (z w : ℂ) :
    ∑' k : ℕ, holDerivCoef2 z k * conj (holDerivCoef2 w k) =
      (2 + 4 * (z * conj w) + (z * conj w) ^ 2) * Complex.exp (z * conj w) := by
  have hsum : Summable (fun k : ℕ ↦ holDerivCoef2 z k * conj (holDerivCoef2 w k)) :=
    summable_mul_conj_of_summable_norm_sq
      (summable_norm_sq_of_rapidDecay (rapidDecay_holDerivCoef2 z))
      (summable_norm_sq_of_rapidDecay (rapidDecay_holDerivCoef2 w))
  rw [hsum.tsum_eq_zero_add]
  have h0 : holDerivCoef2 z 0 * conj (holDerivCoef2 w 0) = 0 := by
    simp [holDerivCoef2_apply]
  rw [h0, zero_add, ((summable_nat_add_iff 1).2 hsum).tsum_eq_zero_add]
  have h1 : holDerivCoef2 z (0 + 1) * conj (holDerivCoef2 w (0 + 1)) = 0 := by
    simp [holDerivCoef2_apply]
  rw [h1, zero_add]
  have hcongr : (fun n : ℕ ↦ holDerivCoef2 z (n + 1 + 1) * conj (holDerivCoef2 w (n + 1 + 1))) =
      fun n : ℕ ↦ 2 * ((z * conj w) ^ n / (n.factorial : ℂ)) +
        (4 * ((n : ℂ) * (z * conj w) ^ n / (n.factorial : ℂ)) +
          (n : ℂ) * ((n : ℂ) - 1) * (z * conj w) ^ n / (n.factorial : ℂ)) := funext fun n ↦ by
    simp only [holDerivCoef2_apply, map_div₀, map_mul, map_sub, map_pow, map_one,
      Complex.conj_natCast, div_mul_div_comm, sqrt_fac_mul_conj_sqrt_fac]
    have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hn2 : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (n + 1))
    rw [show (n + 1 + 1) - 2 = n from by omega,
      show (n + 1 + 1).factorial = (n + 2) * ((n + 1) * n.factorial) from by
        rw [Nat.factorial_succ, Nat.factorial_succ]]
    push_cast
    have hsub : ((n : ℂ) + 1 + 1) - 1 = (n : ℂ) + 1 := by ring
    rw [hsub, mul_pow]
    field_simp [hn1, hn2]; ring
  rw [hcongr,
    ((summable_exp_term _).mul_left 2).tsum_add
      (((summable_natCast_mul_exp_term _).mul_left 4).add (summable_falling2_mul_exp_term _)),
    ((summable_natCast_mul_exp_term _).mul_left 4).tsum_add (summable_falling2_mul_exp_term _),
    tsum_mul_left, tsum_mul_left, tsum_exp_term, tsum_natCast_mul_exp_term,
    tsum_falling2_mul_exp_term]
  ring

private lemma tsum_fockCoef0_mul_conj_holDerivCoef1 (z w : ℂ) :
    ∑' k : ℕ, fockCoef0 z k * conj (holDerivCoef1 w k) = z * Complex.exp (z * conj w) := by
  have h := congrArg Complex.conjCLE (tsum_holDerivCoef1_mul_conj_fockCoef0 w z)
  rw [Complex.conjCLE.map_tsum] at h
  have hterm : (fun k : ℕ ↦ fockCoef0 z k * conj (holDerivCoef1 w k)) =
      fun k ↦ Complex.conjCLE (holDerivCoef1 w k * conj (fockCoef0 z k)) := funext fun k ↦ by
    simp [mul_comm]
  rw [hterm, h]
  simp only [Complex.conjCLE_apply, map_mul, Complex.conj_conj, ← Complex.exp_conj]
  rw [mul_comm (conj w) z]

private lemma tsum_fockCoef0_mul_conj_holDerivCoef2 (z w : ℂ) :
    ∑' k : ℕ, fockCoef0 z k * conj (holDerivCoef2 w k) = z ^ 2 * Complex.exp (z * conj w) := by
  have h := congrArg Complex.conjCLE (tsum_holDerivCoef2_mul_conj_fockCoef0 w z)
  rw [Complex.conjCLE.map_tsum] at h
  have hterm : (fun k : ℕ ↦ fockCoef0 z k * conj (holDerivCoef2 w k)) =
      fun k ↦ Complex.conjCLE (holDerivCoef2 w k * conj (fockCoef0 z k)) := funext fun k ↦ by
    simp [mul_comm]
  rw [hterm, h]
  simp only [Complex.conjCLE_apply, map_mul, map_pow, Complex.conj_conj, ← Complex.exp_conj]
  rw [mul_comm (conj w) z]

/-- Cross-correlation `∑' k, d₂(z, k) * conj (d₁(w, k)) = conj w * (2 + z w̄) * exp(z w̄)`. -/
theorem tsum_holDerivCoef2_mul_conj_holDerivCoef1 (z w : ℂ) :
    ∑' k : ℕ, holDerivCoef2 z k * conj (holDerivCoef1 w k) =
      conj w * (2 + z * conj w) * Complex.exp (z * conj w) := by
  have h := congrArg Complex.conjCLE (tsum_holDerivCoef1_mul_conj_holDerivCoef2 w z)
  rw [Complex.conjCLE.map_tsum] at h
  have hterm : (fun k : ℕ ↦ holDerivCoef2 z k * conj (holDerivCoef1 w k)) =
      fun k ↦ Complex.conjCLE (holDerivCoef1 w k * conj (holDerivCoef2 z k)) := funext fun k ↦ by
    simp [mul_comm]
  rw [hterm, h]
  simp only [Complex.conjCLE_apply, map_mul, map_add, map_ofNat, Complex.conj_conj,
    ← Complex.exp_conj]
  rw [mul_comm (conj w) z]

/-- First Landau-level reproducing kernel identity:
`∑' k, fockCoef1 z k * conj (fockCoef1 w k) = (1 - ‖z - w‖²) * exp (z * conj w)`. -/
theorem tsum_fockCoef1_mul_conj (z w : ℂ) :
    ∑' k : ℕ, fockCoef1 z k * conj (fockCoef1 w k) =
      ((1 - ‖z - w‖ ^ 2 : ℝ) : ℂ) * Complex.exp (z * conj w) := by
  have h11 := summable_mul_conj_of_summable_norm_sq
    (summable_norm_sq_of_rapidDecay (rapidDecay_holDerivCoef1 z))
    (summable_norm_sq_of_rapidDecay (rapidDecay_holDerivCoef1 w))
  have h10 := summable_mul_conj_of_summable_norm_sq
    (summable_norm_sq_of_rapidDecay (rapidDecay_holDerivCoef1 z))
    (summable_norm_sq_of_rapidDecay (rapidDecay_fockCoef0 w))
  have h01 := summable_mul_conj_of_summable_norm_sq
    (summable_norm_sq_of_rapidDecay (rapidDecay_fockCoef0 z))
    (summable_norm_sq_of_rapidDecay (rapidDecay_holDerivCoef1 w))
  have h00 := summable_mul_conj_of_summable_norm_sq
    (summable_norm_sq_of_rapidDecay (rapidDecay_fockCoef0 z))
    (summable_norm_sq_of_rapidDecay (rapidDecay_fockCoef0 w))
  have hexp : (fun k : ℕ ↦ fockCoef1 z k * conj (fockCoef1 w k)) =
      fun k ↦ (holDerivCoef1 z k * conj (holDerivCoef1 w k) -
          w * (holDerivCoef1 z k * conj (fockCoef0 w k))) +
        (-conj z * (fockCoef0 z k * conj (holDerivCoef1 w k)) +
          conj z * w * (fockCoef0 z k * conj (fockCoef0 w k))) := funext fun k ↦ by
    have hz : fockCoef1 z k = holDerivCoef1 z k - conj z * fockCoef0 z k := by
      simp [fockCoef1_apply, holDerivCoef1_apply, fockCoef0_apply]; ring
    have hw : fockCoef1 w k = holDerivCoef1 w k - conj w * fockCoef0 w k := by
      simp [fockCoef1_apply, holDerivCoef1_apply, fockCoef0_apply]; ring
    rw [hz, hw, map_sub, map_mul, Complex.conj_conj]; ring
  rw [hexp, (h11.sub (h10.mul_left w)).tsum_add ((h01.mul_left (-conj z)).add (h00.mul_left _)),
    h11.tsum_sub (h10.mul_left w), (h01.mul_left (-conj z)).tsum_add (h00.mul_left _),
    tsum_mul_left, tsum_mul_left, tsum_mul_left,
    tsum_holDerivCoef1_mul_conj, tsum_holDerivCoef1_mul_conj_fockCoef0,
    tsum_fockCoef0_mul_conj_holDerivCoef1, tsum_fockCoef0_mul_conj]
  rw [Complex.ofReal_sub, Complex.ofReal_one, ← mul_conj_eq_ofReal_norm_sq (z - w), map_sub]
  ring

private lemma real_tsum_norm_sq_of_complex {u : ℕ → ℂ} {r : ℝ}
    (h : ∑' k : ℕ, u k * conj (u k) = (r : ℂ)) :
    ∑' k : ℕ, ‖u k‖ ^ 2 = r := by
  apply Complex.ofReal_injective
  rw [← h, Complex.ofReal_tsum]
  exact tsum_congr fun k ↦ (mul_conj_eq_ofReal_norm_sq (u k)).symm

/-- Pointwise Bargmann–Fock norm squared `∑' k, ‖fockCoef0 z k‖ ^ 2 = Real.exp (‖z‖ ^ 2)`. -/
theorem tsum_norm_fockCoef0_sq (z : ℂ) :
    ∑' k : ℕ, ‖fockCoef0 z k‖ ^ 2 = Real.exp (‖z‖ ^ 2) := by
  refine real_tsum_norm_sq_of_complex ?_
  rw [tsum_fockCoef0_mul_conj, mul_conj_eq_ofReal_norm_sq, Complex.ofReal_exp]

/-- Pointwise Bargmann–Fock norm squared `∑' k, ‖fockCoef1 z k‖ ^ 2 = Real.exp (‖z‖ ^ 2)`. -/
theorem tsum_norm_fockCoef1_sq (z : ℂ) :
    ∑' k : ℕ, ‖fockCoef1 z k‖ ^ 2 = Real.exp (‖z‖ ^ 2) := by
  refine real_tsum_norm_sq_of_complex ?_
  rw [tsum_fockCoef1_mul_conj, sub_self, norm_zero, zero_pow two_ne_zero, sub_zero,
    Complex.ofReal_one, one_mul, mul_conj_eq_ofReal_norm_sq, Complex.ofReal_exp]

/-- Pointwise Bargmann–Fock norm squared `∑' k, ‖fockCoef2 z k‖ ^ 2 = 2 * Real.exp (‖z‖ ^ 2)`. -/
theorem tsum_norm_fockCoef2_sq (z : ℂ) :
    ∑' k : ℕ, ‖fockCoef2 z k‖ ^ 2 = 2 * Real.exp (‖z‖ ^ 2) := by
  refine real_tsum_norm_sq_of_complex ?_
  have h22 := summable_mul_conj_of_summable_norm_sq
    (summable_norm_sq_of_rapidDecay (rapidDecay_holDerivCoef2 z))
    (summable_norm_sq_of_rapidDecay (rapidDecay_holDerivCoef2 z))
  have h21 := summable_mul_conj_of_summable_norm_sq
    (summable_norm_sq_of_rapidDecay (rapidDecay_holDerivCoef2 z))
    (summable_norm_sq_of_rapidDecay (rapidDecay_holDerivCoef1 z))
  have h20 := summable_mul_conj_of_summable_norm_sq
    (summable_norm_sq_of_rapidDecay (rapidDecay_holDerivCoef2 z))
    (summable_norm_sq_of_rapidDecay (rapidDecay_fockCoef0 z))
  have h12 := summable_mul_conj_of_summable_norm_sq
    (summable_norm_sq_of_rapidDecay (rapidDecay_holDerivCoef1 z))
    (summable_norm_sq_of_rapidDecay (rapidDecay_holDerivCoef2 z))
  have h11 := summable_mul_conj_of_summable_norm_sq
    (summable_norm_sq_of_rapidDecay (rapidDecay_holDerivCoef1 z))
    (summable_norm_sq_of_rapidDecay (rapidDecay_holDerivCoef1 z))
  have h10 := summable_mul_conj_of_summable_norm_sq
    (summable_norm_sq_of_rapidDecay (rapidDecay_holDerivCoef1 z))
    (summable_norm_sq_of_rapidDecay (rapidDecay_fockCoef0 z))
  have h02 := summable_mul_conj_of_summable_norm_sq
    (summable_norm_sq_of_rapidDecay (rapidDecay_fockCoef0 z))
    (summable_norm_sq_of_rapidDecay (rapidDecay_holDerivCoef2 z))
  have h01 := summable_mul_conj_of_summable_norm_sq
    (summable_norm_sq_of_rapidDecay (rapidDecay_fockCoef0 z))
    (summable_norm_sq_of_rapidDecay (rapidDecay_holDerivCoef1 z))
  have h00 := summable_mul_conj_of_summable_norm_sq
    (summable_norm_sq_of_rapidDecay (rapidDecay_fockCoef0 z))
    (summable_norm_sq_of_rapidDecay (rapidDecay_fockCoef0 z))
  have hexp : (fun k : ℕ ↦ fockCoef2 z k * conj (fockCoef2 z k)) =
      fun k ↦ ((holDerivCoef2 z k * conj (holDerivCoef2 z k) +
          (-2 * z) * (holDerivCoef2 z k * conj (holDerivCoef1 z k))) +
        (z ^ 2 * (holDerivCoef2 z k * conj (fockCoef0 z k)) +
          (-2 * conj z) * (holDerivCoef1 z k * conj (holDerivCoef2 z k)))) +
        (((4 * conj z * z) * (holDerivCoef1 z k * conj (holDerivCoef1 z k)) +
          (-2 * conj z * z ^ 2) * (holDerivCoef1 z k * conj (fockCoef0 z k))) +
        ((conj z ^ 2 * (fockCoef0 z k * conj (holDerivCoef2 z k)) +
          (-2 * conj z ^ 2 * z) * (fockCoef0 z k * conj (holDerivCoef1 z k))) +
          (conj z ^ 2 * z ^ 2) * (fockCoef0 z k * conj (fockCoef0 z k)))) := funext fun k ↦ by
    have h2 : fockCoef2 z k = holDerivCoef2 z k - 2 * conj z * holDerivCoef1 z k +
        conj z ^ 2 * fockCoef0 z k := by
      simp [fockCoef2_apply, holDerivCoef2_apply, holDerivCoef1_apply, fockCoef0_apply]; ring
    rw [h2]
    simp only [map_add, map_sub, map_mul, map_pow, Complex.conj_conj, map_ofNat]
    ring
  rw [hexp,
    ((h22.add (h21.mul_left _)).add ((h20.mul_left _).add (h12.mul_left _))).tsum_add
      (((h11.mul_left _).add (h10.mul_left _)).add
        (((h02.mul_left _).add (h01.mul_left _)).add (h00.mul_left _))),
    (h22.add (h21.mul_left _)).tsum_add ((h20.mul_left _).add (h12.mul_left _)),
    h22.tsum_add (h21.mul_left _), (h20.mul_left _).tsum_add (h12.mul_left _),
    ((h11.mul_left _).add (h10.mul_left _)).tsum_add
      (((h02.mul_left _).add (h01.mul_left _)).add (h00.mul_left _)),
    (h11.mul_left _).tsum_add (h10.mul_left _),
    ((h02.mul_left _).add (h01.mul_left _)).tsum_add (h00.mul_left _),
    (h02.mul_left _).tsum_add (h01.mul_left _)]
  simp only [tsum_mul_left, tsum_holDerivCoef2_mul_conj, tsum_holDerivCoef2_mul_conj_holDerivCoef1,
    tsum_holDerivCoef2_mul_conj_fockCoef0, tsum_holDerivCoef1_mul_conj_holDerivCoef2,
    tsum_holDerivCoef1_mul_conj, tsum_holDerivCoef1_mul_conj_fockCoef0,
    tsum_fockCoef0_mul_conj_holDerivCoef2, tsum_fockCoef0_mul_conj_holDerivCoef1,
    tsum_fockCoef0_mul_conj]
  rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_exp, ← mul_conj_eq_ofReal_norm_sq]
  ring

/-- Pointwise orthogonality `∑' k, fockCoef1 z k * conj (fockCoef2 z k) = 0`. -/
theorem tsum_fockCoef1_mul_conj_fockCoef2 (z : ℂ) :
    ∑' k : ℕ, fockCoef1 z k * conj (fockCoef2 z k) = 0 := by
  have h12 := summable_mul_conj_of_summable_norm_sq
    (summable_norm_sq_of_rapidDecay (rapidDecay_holDerivCoef1 z))
    (summable_norm_sq_of_rapidDecay (rapidDecay_holDerivCoef2 z))
  have h11 := summable_mul_conj_of_summable_norm_sq
    (summable_norm_sq_of_rapidDecay (rapidDecay_holDerivCoef1 z))
    (summable_norm_sq_of_rapidDecay (rapidDecay_holDerivCoef1 z))
  have h10 := summable_mul_conj_of_summable_norm_sq
    (summable_norm_sq_of_rapidDecay (rapidDecay_holDerivCoef1 z))
    (summable_norm_sq_of_rapidDecay (rapidDecay_fockCoef0 z))
  have h02 := summable_mul_conj_of_summable_norm_sq
    (summable_norm_sq_of_rapidDecay (rapidDecay_fockCoef0 z))
    (summable_norm_sq_of_rapidDecay (rapidDecay_holDerivCoef2 z))
  have h01 := summable_mul_conj_of_summable_norm_sq
    (summable_norm_sq_of_rapidDecay (rapidDecay_fockCoef0 z))
    (summable_norm_sq_of_rapidDecay (rapidDecay_holDerivCoef1 z))
  have h00 := summable_mul_conj_of_summable_norm_sq
    (summable_norm_sq_of_rapidDecay (rapidDecay_fockCoef0 z))
    (summable_norm_sq_of_rapidDecay (rapidDecay_fockCoef0 z))
  have hexp : (fun k : ℕ ↦ fockCoef1 z k * conj (fockCoef2 z k)) =
      fun k ↦ (holDerivCoef1 z k * conj (holDerivCoef2 z k) +
          (-2 * z) * (holDerivCoef1 z k * conj (holDerivCoef1 z k)) +
          z ^ 2 * (holDerivCoef1 z k * conj (fockCoef0 z k))) +
        ((-conj z) * (fockCoef0 z k * conj (holDerivCoef2 z k)) +
          (2 * conj z * z) * (fockCoef0 z k * conj (holDerivCoef1 z k)) +
          (-conj z * z ^ 2) * (fockCoef0 z k * conj (fockCoef0 z k))) := funext fun k ↦ by
    have h1 : fockCoef1 z k = holDerivCoef1 z k - conj z * fockCoef0 z k := by
      simp [fockCoef1_apply, holDerivCoef1_apply, fockCoef0_apply]; ring
    have h2 : fockCoef2 z k = holDerivCoef2 z k - 2 * conj z * holDerivCoef1 z k +
        conj z ^ 2 * fockCoef0 z k := by
      simp [fockCoef2_apply, holDerivCoef2_apply, holDerivCoef1_apply, fockCoef0_apply]; ring
    rw [h1, h2]
    simp only [map_add, map_sub, map_mul, map_pow, Complex.conj_conj, map_ofNat]
    ring
  rw [hexp,
    ((h12.add (h11.mul_left _)).add (h10.mul_left _)).tsum_add
      (((h02.mul_left _).add (h01.mul_left _)).add (h00.mul_left _)),
    (h12.add (h11.mul_left _)).tsum_add (h10.mul_left _), h12.tsum_add (h11.mul_left _),
    ((h02.mul_left _).add (h01.mul_left _)).tsum_add (h00.mul_left _),
    (h02.mul_left _).tsum_add (h01.mul_left _)]
  simp only [tsum_mul_left, tsum_holDerivCoef1_mul_conj_holDerivCoef2, tsum_holDerivCoef1_mul_conj,
    tsum_holDerivCoef1_mul_conj_fockCoef0, tsum_fockCoef0_mul_conj_holDerivCoef2,
    tsum_fockCoef0_mul_conj_holDerivCoef1, tsum_fockCoef0_mul_conj]
  ring

/-- Pointwise orthogonality `∑' k, fockCoef1 z k * conj (fockCoef0 z k) = 0`. -/
theorem tsum_fockCoef1_mul_conj_fockCoef0 (z : ℂ) :
    ∑' k : ℕ, fockCoef1 z k * conj (fockCoef0 z k) = 0 := by
  have h10 := summable_mul_conj_of_summable_norm_sq
    (summable_norm_sq_of_rapidDecay (rapidDecay_holDerivCoef1 z))
    (summable_norm_sq_of_rapidDecay (rapidDecay_fockCoef0 z))
  have h00 := summable_mul_conj_of_summable_norm_sq
    (summable_norm_sq_of_rapidDecay (rapidDecay_fockCoef0 z))
    (summable_norm_sq_of_rapidDecay (rapidDecay_fockCoef0 z))
  have hexp : (fun k : ℕ ↦ fockCoef1 z k * conj (fockCoef0 z k)) =
      fun k ↦ holDerivCoef1 z k * conj (fockCoef0 z k) -
        conj z * (fockCoef0 z k * conj (fockCoef0 z k)) := funext fun k ↦ by
    have h1 : fockCoef1 z k = holDerivCoef1 z k - conj z * fockCoef0 z k := by
      simp [fockCoef1_apply, holDerivCoef1_apply, fockCoef0_apply]; ring
    rw [h1]; ring
  rw [hexp, h10.tsum_sub (h00.mul_left _), tsum_mul_left,
    tsum_holDerivCoef1_mul_conj_fockCoef0, tsum_fockCoef0_mul_conj]
  ring

/-- Pointwise orthogonality `∑' k, fockCoef1 z k * conj (-fockCoef0 z k) = 0`. -/
theorem tsum_fockCoef1_mul_conj_neg_fockCoef0 (z : ℂ) :
    ∑' k : ℕ, fockCoef1 z k * conj (-fockCoef0 z k) = 0 := by
  simp only [map_neg, mul_neg, tsum_neg, tsum_fockCoef1_mul_conj_fockCoef0, neg_zero]

/-- Pointwise orthogonality `∑' k, fockCoef2 z k * conj (fockCoef0 z k) = 0`. -/
theorem tsum_fockCoef2_mul_conj_fockCoef0 (z : ℂ) :
    ∑' k : ℕ, fockCoef2 z k * conj (fockCoef0 z k) = 0 := by
  have h20 := summable_mul_conj_of_summable_norm_sq
    (summable_norm_sq_of_rapidDecay (rapidDecay_holDerivCoef2 z))
    (summable_norm_sq_of_rapidDecay (rapidDecay_fockCoef0 z))
  have h10 := summable_mul_conj_of_summable_norm_sq
    (summable_norm_sq_of_rapidDecay (rapidDecay_holDerivCoef1 z))
    (summable_norm_sq_of_rapidDecay (rapidDecay_fockCoef0 z))
  have h00 := summable_mul_conj_of_summable_norm_sq
    (summable_norm_sq_of_rapidDecay (rapidDecay_fockCoef0 z))
    (summable_norm_sq_of_rapidDecay (rapidDecay_fockCoef0 z))
  have hexp : (fun k : ℕ ↦ fockCoef2 z k * conj (fockCoef0 z k)) =
      fun k ↦ (holDerivCoef2 z k * conj (fockCoef0 z k) +
          (-2 * conj z) * (holDerivCoef1 z k * conj (fockCoef0 z k))) +
        conj z ^ 2 * (fockCoef0 z k * conj (fockCoef0 z k)) := funext fun k ↦ by
    have h2 : fockCoef2 z k = holDerivCoef2 z k - 2 * conj z * holDerivCoef1 z k +
        conj z ^ 2 * fockCoef0 z k := by
      simp [fockCoef2_apply, holDerivCoef2_apply, holDerivCoef1_apply, fockCoef0_apply]; ring
    rw [h2]; ring
  rw [hexp, (h20.add (h10.mul_left _)).tsum_add (h00.mul_left _), h20.tsum_add (h10.mul_left _),
    tsum_mul_left, tsum_mul_left, tsum_holDerivCoef2_mul_conj_fockCoef0,
    tsum_holDerivCoef1_mul_conj_fockCoef0, tsum_fockCoef0_mul_conj]
  ring

/-- Pointwise orthogonality `∑' k, fockCoef2 z k * conj (-fockCoef0 z k) = 0`. -/
theorem tsum_fockCoef2_mul_conj_neg_fockCoef0 (z : ℂ) :
    ∑' k : ℕ, fockCoef2 z k * conj (-fockCoef0 z k) = 0 := by
  simp only [map_neg, mul_neg, tsum_neg, tsum_fockCoef2_mul_conj_fockCoef0, neg_zero]

/-- Pointwise holomorphic first-derivative variance
`∑' k, ‖holDerivCoef1 z k‖ ^ 2 = (1 + ‖z‖ ^ 2) * Real.exp (‖z‖ ^ 2)`. -/
theorem tsum_norm_holDerivCoef1_sq (z : ℂ) :
    ∑' k : ℕ, ‖holDerivCoef1 z k‖ ^ 2 = (1 + ‖z‖ ^ 2) * Real.exp (‖z‖ ^ 2) := by
  refine real_tsum_norm_sq_of_complex ?_
  rw [tsum_holDerivCoef1_mul_conj, mul_conj_eq_ofReal_norm_sq, Complex.ofReal_mul,
    Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_exp]

/-- Pointwise holomorphic second-derivative variance
`∑' k, ‖holDerivCoef2 z k‖ ^ 2 = (2 + 4 * ‖z‖ ^ 2 + ‖z‖ ^ 4) * Real.exp (‖z‖ ^ 2)`. -/
theorem tsum_norm_holDerivCoef2_sq (z : ℂ) :
    ∑' k : ℕ, ‖holDerivCoef2 z k‖ ^ 2 =
      (2 + 4 * ‖z‖ ^ 2 + ‖z‖ ^ 4) * Real.exp (‖z‖ ^ 2) := by
  refine real_tsum_norm_sq_of_complex ?_
  rw [tsum_holDerivCoef2_mul_conj, mul_conj_eq_ofReal_norm_sq, Complex.ofReal_mul,
    Complex.ofReal_exp]
  push_cast
  ring

end Papers.arxiv_2210_06721
