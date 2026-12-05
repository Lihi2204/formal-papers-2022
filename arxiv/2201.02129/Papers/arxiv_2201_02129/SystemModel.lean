module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kusuma Priya P., Pavan Reddy M., Abhinav
   Kumar, "Spectral and Energy Efficient User Pairing for RIS-assisted Uplink NOMA Systems with
   Imperfect Phase Compensation", arXiv:2201.02129 (v1), https://arxiv.org/abs/2201.02129.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.StrongLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# RIS-Assisted Uplink NOMA System Model and Asymptotic Phase-Error Analysis

Formalization of Section 2 of `arXiv:2201.02129v1`:

1. Uniform square planar array (USPA) response vectors on `EuclideanSpace ℂ (Fin (m * m))`
   and verification that their squared norm equals the element count `m * m`.
2. Cascaded user–RIS–BS channel factorization under phase-compensated RIS reflection matrices
   with additive phase errors `θErr : Fin N → ℝ`.
3. Probabilistic limit of the normalized phase-error sum via the strong law of large numbers
   (`ProbabilityTheory.strong_law_ae`) and exact evaluation of the uniform phase-error
   expectation against `TauCeti.Probability.uniformMeasure` as `Real.sinc δ ^ 2`.
4. Effective CSI, OMA/NOMA SINRs, achievable rates (`rateOMA`, `rateNOMA1`, `rateNOMA2`),
   achievable sum rate (`asrNOMA`), and energy efficiency (`eeNOMA`), together with the closed-form
   sum-rate identity and monotonicity properties.

## Main declarations

* `uspaArrayResponse`, `normSq_uspaArrayResponse`: USPA array response vector and norm identity.
* `risReflectionMatrix`, `risBsChannelMatrix`, `risChannel_mulVec`,
  `normSq_risChannel_mulVec`: RIS reflection matrix and exact cascaded channel norm squared.
* `integral_sin_uniformMeasure_zero`, `integral_cos_uniformMeasure_eq_sinc`,
  `integral_cexp_uniformMeasure_eq_sinc`, `phaseErrorAvg_tendsto_sinc_sq`: uniform phase-error
  expectation identities and SLLN convergence to `Real.sinc δ ^ 2`.
* `channelStateInfo`, `channelStateInfo_eq_ideal_sinr`: effective user CSI and ideal-phase SINR
  correspondence.
* `sinrOMA`, `sinrNOMA1`, `sinrNOMA2`, `rateOMA`, `rateNOMA1`, `rateNOMA2`, `asrNOMA`,
  `eeNOMA`, `asrNOMA_eq_logb`: SINR, rate, ASR, and EE formulas and sum-rate identity.

## Source correspondence

* `main.tex`:
  - Eq. `\eqref{eqn:hi}`, `\eqref{eqn:hr}`, `\eqref{normsq}`: `uspaArrayResponse`,
    `normSq_uspaArrayResponse`, `risReflectionMatrix`, `risBsChannelMatrix`,
    `risChannel_mulVec`, `normSq_risChannel_mulVec`.
  - Eq. `\eqref{sum}`: `integral_sin_uniformMeasure_zero`,
    `integral_cos_uniformMeasure_eq_sinc`, `integral_cexp_uniformMeasure_eq_sinc`,
    `phaseErrorAvg_tendsto_sinc_sq`.
  - Eq. `\eqref{gammacsi}`, `\eqref{eqn:ro}`, `\eqref{eqn:r1}`, `\eqref{eqn:r2}`,
    `\eqref{eqn:ASR}`: `channelStateInfo`, `channelStateInfo_eq_ideal_sinr`, `sinrOMA`,
    `sinrNOMA1`, `sinrNOMA2`, `rateOMA`, `rateNOMA1`, `rateNOMA2`, `asrNOMA`, `eeNOMA`,
    `asrNOMA_eq_logb`.

## Formalization Notes

None for the equations formalized in this module (see `README.md#formalization-notes` for
the minor trigonometric repetition in the display formula for the USPA phase exponent, which does
not affect unit-modulus norm calculations).
-/

public section

noncomputable section

open Complex Finset Filter MeasureTheory ProbabilityTheory Real
open scoped Function Matrix Topology

namespace Papers.arxiv_2201_02129

/-! ### 1. USPA Array Response Vectors and Cascaded RIS Channel -/

/-- A unit-modulus uniform square planar array (USPA) response vector with `m * m` elements,
indexed by `(x, y) ∈ Fin m × Fin m` via `finProdFinEquiv`. -/
def uspaArrayResponse (m : ℕ) (φ : Fin m × Fin m → ℝ) :
    EuclideanSpace ℂ (Fin (m * m)) :=
  (WithLp.equiv 2 (Fin (m * m) → ℂ)).symm fun k ↦
    Complex.exp (Complex.I * (φ (finProdFinEquiv.symm k) : ℂ))

/-- Definitional equality for `uspaArrayResponse`. -/
theorem uspaArrayResponse_def (m : ℕ) (φ : Fin m × Fin m → ℝ) :
    uspaArrayResponse m φ =
      (WithLp.equiv 2 (Fin (m * m) → ℂ)).symm fun k ↦
        Complex.exp (Complex.I * (φ (finProdFinEquiv.symm k) : ℂ)) := by
  rfl

/-- Component evaluation of `uspaArrayResponse`. -/
@[simp]
theorem uspaArrayResponse_apply (m : ℕ) (φ : Fin m × Fin m → ℝ) (k : Fin (m * m)) :
    uspaArrayResponse m φ k = Complex.exp (Complex.I * (φ (finProdFinEquiv.symm k) : ℂ)) := by
  rfl

/-- Each entry of a USPA array response vector has unit norm. -/
theorem norm_uspaArrayResponse_apply (m : ℕ) (φ : Fin m × Fin m → ℝ) (k : Fin (m * m)) :
    ‖uspaArrayResponse m φ k‖ = 1 := by
  rw [uspaArrayResponse_apply]
  simp

/-- The squared Euclidean norm of an `m × m` USPA array response vector equals `m * m`. -/
theorem normSq_uspaArrayResponse (m : ℕ) (φ : Fin m × Fin m → ℝ) :
    ‖uspaArrayResponse m φ‖ ^ 2 = ((m * m : ℕ) : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [norm_uspaArrayResponse_apply, one_pow, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

/-- Diagonal RIS reflection matrix `diag(exp(j θ₁), ..., exp(j θ_N))` from element phases
`θ : Fin N → ℝ`. -/
def risReflectionMatrix {N : ℕ} (θ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun k ↦ Complex.exp (Complex.I * (θ k : ℂ))

/-- Definitional equality for `risReflectionMatrix`. -/
theorem risReflectionMatrix_def {N : ℕ} (θ : Fin N → ℝ) :
    risReflectionMatrix θ = Matrix.diagonal fun k ↦ Complex.exp (Complex.I * (θ k : ℂ)) := by
  rfl

/-- Diagonal entry evaluation for `risReflectionMatrix`. -/
@[simp]
theorem risReflectionMatrix_apply {N : ℕ} (θ : Fin N → ℝ) (i j : Fin N) :
    risReflectionMatrix θ i j = if i = j then Complex.exp (Complex.I * (θ i : ℂ)) else 0 := by
  rw [risReflectionMatrix_def, Matrix.diagonal_apply]

/-- User-to-RIS channel vector `h_i = β_i • a_N` as a coordinate vector in `Fin N → ℂ`. -/
def userRisChannel {N : ℕ} (β : ℂ) (aIn : EuclideanSpace ℂ (Fin N)) : Fin N → ℂ :=
  fun k ↦ β * aIn k

/-- Definitional equality for `userRisChannel`. -/
theorem userRisChannel_def {N : ℕ} (β : ℂ) (aIn : EuclideanSpace ℂ (Fin N)) :
    userRisChannel β aIn = fun k ↦ β * aIn k := by
  rfl

/-- Coordinate evaluation of `userRisChannel`. -/
@[simp]
theorem userRisChannel_apply {N : ℕ} (β : ℂ) (aIn : EuclideanSpace ℂ (Fin N)) (k : Fin N) :
    userRisChannel β aIn k = β * aIn k := by
  rfl

/-- RIS-to-BS channel matrix `h_R = α · a_N · a_Mᴴ` of size `N × M`. -/
def risBsChannelMatrix {N M : ℕ} (α : ℂ) (aOut : EuclideanSpace ℂ (Fin N))
    (aBS : EuclideanSpace ℂ (Fin M)) : Matrix (Fin N) (Fin M) ℂ :=
  Matrix.of fun r c ↦ α * aOut r * star (aBS c)

/-- Definitional equality for `risBsChannelMatrix`. -/
theorem risBsChannelMatrix_def {N M : ℕ} (α : ℂ) (aOut : EuclideanSpace ℂ (Fin N))
    (aBS : EuclideanSpace ℂ (Fin M)) :
    risBsChannelMatrix α aOut aBS = Matrix.of fun r c ↦ α * aOut r * star (aBS c) := by
  rfl

/-- Entry evaluation for `risBsChannelMatrix`. -/
@[simp]
theorem risBsChannelMatrix_apply {N M : ℕ} (α : ℂ) (aOut : EuclideanSpace ℂ (Fin N))
    (aBS : EuclideanSpace ℂ (Fin M)) (r : Fin N) (c : Fin M) :
    risBsChannelMatrix α aOut aBS r c = α * aOut r * star (aBS c) := by
  rfl

/-- Under RIS phase compensation `exp (I * θ k) * aIn k * star (aOut k) = 1` with additive
phase error `θErr`, the cascaded channel vector `h_Rᴴ *ᵥ (Θ̃ *ᵥ h_i)` equals
`(star α * β * ∑ k, exp (I * θErr k)) • aBS`. -/
theorem risChannel_mulVec {N M : ℕ} (α β : ℂ)
    (aIn aOut : EuclideanSpace ℂ (Fin N)) (aBS : EuclideanSpace ℂ (Fin M))
    (θ θErr : Fin N → ℝ)
    (hAlign : ∀ k : Fin N, Complex.exp (Complex.I * (θ k : ℂ)) * aIn k * star (aOut k) = 1) :
    (risBsChannelMatrix α aOut aBS)ᴴ *ᵥ
      (risReflectionMatrix (fun k ↦ θ k + θErr k) *ᵥ userRisChannel β aIn) =
      fun c ↦ star α * β * (∑ k : Fin N, Complex.exp (Complex.I * (θErr k : ℂ))) * aBS c := by
  ext c
  have hvec :
      risReflectionMatrix (fun k ↦ θ k + θErr k) *ᵥ userRisChannel β aIn =
        fun k ↦ Complex.exp (Complex.I * ((θ k + θErr k : ℝ) : ℂ)) * (β * aIn k) := by
    ext k
    rw [risReflectionMatrix_def, Matrix.mulVec_diagonal, userRisChannel_apply]
  rw [hvec]
  simp only [Matrix.mulVec, Matrix.conjTranspose_apply, risBsChannelMatrix_apply,
    dotProduct, star_mul, star_star]
  have hterm : ∀ k : Fin N,
      aBS c * (star (aOut k) * star α) *
          (Complex.exp (Complex.I * ((θ k + θErr k : ℝ) : ℂ)) * (β * aIn k)) =
        star α * β * aBS c * Complex.exp (Complex.I * (θErr k : ℂ)) := by
    intro k
    have hexp :
        Complex.exp (Complex.I * ((θ k + θErr k : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (θ k : ℂ)) * Complex.exp (Complex.I * (θErr k : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp]
    have hcalc :
        aBS c * (star (aOut k) * star α) *
            (Complex.exp (Complex.I * (θ k : ℂ)) * Complex.exp (Complex.I * (θErr k : ℂ)) *
              (β * aIn k)) =
          star α * β * aBS c * Complex.exp (Complex.I * (θErr k : ℂ)) *
            (Complex.exp (Complex.I * (θ k : ℂ)) * aIn k * star (aOut k)) := by
      ring
    rw [hcalc, hAlign k, mul_one]
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, ← Finset.mul_sum]
  ring

/-- Squared Euclidean norm of the cascaded RIS channel vector:
`‖h_Rᴴ (Θ̃ h_i)‖² = |α * β|² * ‖aBS‖² * ‖∑ k, exp(j θErr k)‖²`. -/
theorem normSq_risChannel_mulVec {N M : ℕ} (α β : ℂ)
    (aIn aOut : EuclideanSpace ℂ (Fin N)) (aBS : EuclideanSpace ℂ (Fin M))
    (θ θErr : Fin N → ℝ)
    (hAlign : ∀ k : Fin N, Complex.exp (Complex.I * (θ k : ℂ)) * aIn k * star (aOut k) = 1) :
    ‖(WithLp.equiv 2 (Fin M → ℂ)).symm
      ((risBsChannelMatrix α aOut aBS)ᴴ *ᵥ
        (risReflectionMatrix (fun k ↦ θ k + θErr k) *ᵥ userRisChannel β aIn))‖ ^ 2 =
      ‖α * β‖ ^ 2 * ‖aBS‖ ^ 2 * ‖∑ k : Fin N, Complex.exp (Complex.I * (θErr k : ℂ))‖ ^ 2 := by
  rw [risChannel_mulVec α β aIn aOut aBS θ θErr hAlign, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  simp only [WithLp.equiv_symm_apply, norm_mul, norm_star, mul_pow]
  rw [← Finset.mul_sum]
  ring

/-- USPA specialization of `normSq_risChannel_mulVec` with `M = m * m`:
`‖h_Rᴴ (Θ̃ h_i)‖² = |α * β|² * (m * m) * ‖∑ k, exp(j θErr k)‖²`. -/
theorem normSq_risChannel_mulVec_uspa {N m : ℕ} (α β : ℂ)
    (aIn aOut : EuclideanSpace ℂ (Fin N)) (φBS : Fin m × Fin m → ℝ)
    (θ θErr : Fin N → ℝ)
    (hAlign : ∀ k : Fin N, Complex.exp (Complex.I * (θ k : ℂ)) * aIn k * star (aOut k) = 1) :
    ‖(WithLp.equiv 2 (Fin (m * m) → ℂ)).symm
      ((risBsChannelMatrix α aOut (uspaArrayResponse m φBS))ᴴ *ᵥ
        (risReflectionMatrix (fun k ↦ θ k + θErr k) *ᵥ userRisChannel β aIn))‖ ^ 2 =
      ‖α * β‖ ^ 2 * ((m * m : ℕ) : ℝ) *
        ‖∑ k : Fin N, Complex.exp (Complex.I * (θErr k : ℂ))‖ ^ 2 := by
  rw [normSq_risChannel_mulVec α β aIn aOut (uspaArrayResponse m φBS) θ θErr hAlign,
    normSq_uspaArrayResponse]

/-! ### 2. Uniform Phase-Error Expectation and Strong Law of Large Numbers -/

/-- The expectation of `sin` under the uniform phase-error law on `[-δ, δ]` vanishes (`0 < δ`). -/
theorem integral_sin_uniformMeasure_zero {δ : ℝ} (hδ : 0 < δ) :
    ∫ x : ℝ, Real.sin x ∂(TauCeti.Probability.uniformMeasure (-δ) δ) = 0 := by
  have hle : -δ ≤ δ := by linarith
  rw [TauCeti.Probability.integral_uniformMeasure hle, smul_eq_mul]
  have hint : ∫ x in (-δ)..δ, Real.sin x = 0 := by
    rw [integral_sin, Real.cos_neg, sub_self]
  rw [hint, mul_zero]

/-- The expectation of `cos` under the uniform phase-error law on `[-δ, δ]` equals `Real.sinc δ`
(`0 < δ`). -/
theorem integral_cos_uniformMeasure_eq_sinc {δ : ℝ} (hδ : 0 < δ) :
    ∫ x : ℝ, Real.cos x ∂(TauCeti.Probability.uniformMeasure (-δ) δ) = Real.sinc δ := by
  have hle : -δ ≤ δ := by linarith
  rw [TauCeti.Probability.integral_uniformMeasure hle, smul_eq_mul, integral_cos, Real.sin_neg,
    Real.sinc_of_ne_zero hδ.ne']
  field_simp [hδ.ne']

/-- The complex exponential expectation `𝔼[exp(j θ̂)]` under the uniform law on `[-δ, δ]`
equals `(Real.sinc δ : ℂ)` (`0 < δ`). -/
theorem integral_cexp_uniformMeasure_eq_sinc {δ : ℝ} (hδ : 0 < δ) :
    ∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ)) ∂(TauCeti.Probability.uniformMeasure (-δ) δ) =
      (Real.sinc δ : ℂ) := by
  let μ := TauCeti.Probability.uniformMeasure (-δ) δ
  have hcos_real : Integrable Real.cos μ :=
    TauCeti.Probability.integrable_uniformMeasure
      (Continuous.integrableOn_Ioc (by fun_prop))
  have hsin_real : Integrable Real.sin μ :=
    TauCeti.Probability.integrable_uniformMeasure
      (Continuous.integrableOn_Ioc (by fun_prop))
  have hcos_int : Integrable (fun x : ℝ ↦ (Real.cos x : ℂ)) μ :=
    TauCeti.Probability.integrable_uniformMeasure
      (Continuous.integrableOn_Ioc (by fun_prop))
  have hsin_int : Integrable (fun x : ℝ ↦ Complex.I * (Real.sin x : ℂ)) μ :=
    TauCeti.Probability.integrable_uniformMeasure
      (Continuous.integrableOn_Ioc (by fun_prop))
  have heq : (fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ))) =
      fun x : ℝ ↦ (Real.cos x : ℂ) + Complex.I * (Real.sin x : ℂ) := by
    ext x
    rw [mul_comm Complex.I (x : ℂ), Complex.exp_mul_I]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  have hclm1 :
      (∫ x : ℝ, Complex.ofRealCLM (Real.cos x) ∂μ) = Complex.ofRealCLM (∫ x : ℝ, Real.cos x ∂μ) :=
    Complex.ofRealCLM.integral_comp_comm hcos_real
  have hclm2 :
      (∫ x : ℝ, Complex.ofRealCLM (Real.sin x) ∂μ) = Complex.ofRealCLM (∫ x : ℝ, Real.sin x ∂μ) :=
    Complex.ofRealCLM.integral_comp_comm hsin_real
  rw [heq, integral_add hcos_int hsin_int, integral_const_mul]
  change (∫ x : ℝ, Complex.ofRealCLM (Real.cos x) ∂μ) +
      Complex.I * (∫ x : ℝ, Complex.ofRealCLM (Real.sin x) ∂μ) = (Real.sinc δ : ℂ)
  rw [hclm1, hclm2, Complex.ofRealCLM_apply, Complex.ofRealCLM_apply]
  dsimp only [μ]
  rw [integral_cos_uniformMeasure_eq_sinc hδ, integral_sin_uniformMeasure_zero hδ]
  simp

/-- Strong law of large numbers for the RIS phase-error sum: if `(θErr k)` are pairwise
independent random variables with common law `uniformMeasure (-δ) δ` for `0 < δ` (or almost
surely `0` when `δ = 0`), then almost surely `‖N⁻¹ ∑_{k<N} exp(j θErr k)‖² → sinc(δ)²` as
`N → ∞`. -/
theorem phaseErrorAvg_tendsto_sinc_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {δ : ℝ} (hδ : 0 ≤ δ) (θErr : ℕ → Ω → ℝ)
    (hIndep : Pairwise ((· ⟂ᵢ[P] ·) on θErr))
    (hLaw : (δ = 0 → ∀ n, ∀ᵐ ω ∂P, θErr n ω = 0) ∧
      (0 < δ → ∀ n, HasLaw (θErr n) (TauCeti.Probability.uniformMeasure (-δ) δ) P)) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦
        ‖((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, Complex.exp (Complex.I * (θErr k ω : ℂ))‖ ^ 2)
      atTop (𝓝 (Real.sinc δ ^ 2)) := by
  rcases hδ.eq_or_lt with rfl | hδ_pos
  · have hAll : ∀ᵐ ω ∂P, ∀ n : ℕ, θErr n ω = 0 := ae_all_iff.mpr (hLaw.1 rfl)
    filter_upwards [hAll] with ω hω
    have hlim : Tendsto (fun N : ℕ ↦ ‖((N : ℂ)⁻¹) * (N : ℂ)‖ ^ 2) atTop (𝓝 (1 : ℝ)) := by
      have hev : (fun N : ℕ ↦ ‖((N : ℂ)⁻¹) * (N : ℂ)‖ ^ 2) =ᶠ[atTop] fun _ ↦ (1 : ℝ) := by
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [inv_mul_cancel₀ hN0, norm_one, one_pow]
      exact tendsto_const_nhds.congr' hev.symm
    have hcongr : (fun N : ℕ ↦
        ‖((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, Complex.exp (Complex.I * (θErr k ω : ℂ))‖ ^ 2) =
        fun N : ℕ ↦ ‖((N : ℂ)⁻¹) * (N : ℂ)‖ ^ 2 := by
      ext N
      simp [hω]
    rw [hcongr, Real.sinc_zero, one_pow]
    exact hlim
  · let φ : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * (x : ℂ))
    have hφ_meas : Measurable φ := by fun_prop
    let Z : ℕ → Ω → ℂ := fun n ω ↦ φ (θErr n ω)
    have hLawZ : ∀ n, HasLaw (θErr n) (TauCeti.Probability.uniformMeasure (-δ) δ) P :=
      hLaw.2 hδ_pos
    have hMeasZ : ∀ n, AEMeasurable (Z n) P := fun n ↦
      hφ_meas.comp_aemeasurable (hLawZ n).aemeasurable
    have hIntZ : Integrable (Z 0) P := by
      refine Integrable.of_bound (hMeasZ 0).aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ ?_)
      simp [Z, φ]
    have hIndepZ : Pairwise ((· ⟂ᵢ[P] ·) on Z) := fun i j hij ↦
      (hIndep hij).comp hφ_meas hφ_meas
    have hIdentZ : ∀ i, IdentDistrib (Z i) (Z 0) P P := fun i ↦
      ((hLawZ i).identDistrib (hLawZ 0)).comp hφ_meas
    have hExpZ : (∫ ω, Z 0 ω ∂P) = (Real.sinc δ : ℂ) := by
      have hmap : Measure.map (θErr 0) P = TauCeti.Probability.uniformMeasure (-δ) δ :=
        (hLawZ 0).map_eq
      change ∫ ω, φ (θErr 0 ω) ∂P = (Real.sinc δ : ℂ)
      rw [← integral_map (hLawZ 0).aemeasurable hφ_meas.aestronglyMeasurable, hmap]
      exact integral_cexp_uniformMeasure_eq_sinc hδ_pos
    have hslln := ProbabilityTheory.strong_law_ae Z hIntZ hIndepZ hIdentZ
    filter_upwards [hslln] with ω hω
    rw [hExpZ] at hω
    have hcont : Continuous (fun z : ℂ ↦ ‖z‖ ^ 2) := by fun_prop
    have ht := (hcont.tendsto (Real.sinc δ : ℂ)).comp hω
    have hnorm : ‖(Real.sinc δ : ℂ)‖ ^ 2 = Real.sinc δ ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hnorm] at ht
    refine ht.congr fun N ↦ ?_
    simp only [Function.comp_apply, Z, φ]
    congr 1
    rw [Complex.real_smul]
    simp

/-! ### 3. CSI, SINR, Achievable Rates, and ASR Identity -/

/-- Effective channel state information `γ_i^CSI = P_t * |α * β_i|^2 * N^2 * M / (I + σ^2)`. -/
def channelStateInfo (Pt I σSq : ℝ) (N M : ℕ) (α β : ℂ) : ℝ :=
  Pt * (‖α * β‖ ^ 2 * ((N : ℝ) ^ 2 * (M : ℝ))) / (I + σSq)

/-- Definitional equality for `channelStateInfo`. -/
theorem channelStateInfo_def (Pt I σSq : ℝ) (N M : ℕ) (α β : ℂ) :
    channelStateInfo Pt I σSq N M α β =
      Pt * (‖α * β‖ ^ 2 * ((N : ℝ) ^ 2 * (M : ℝ))) / (I + σSq) := by
  rw [channelStateInfo]

/-- Under zero phase error (`θErr = 0`), `channelStateInfo` equals the ideal-phase SINR
`P_t * ‖h_Rᴴ (Θ h_i)‖^2 / (I + σ^2)`. -/
theorem channelStateInfo_eq_ideal_sinr {N m : ℕ} (Pt I σSq : ℝ) (α β : ℂ)
    (aIn aOut : EuclideanSpace ℂ (Fin N)) (φBS : Fin m × Fin m → ℝ) (θ : Fin N → ℝ)
    (hAlign : ∀ k : Fin N, Complex.exp (Complex.I * (θ k : ℂ)) * aIn k * star (aOut k) = 1) :
    channelStateInfo Pt I σSq N (m * m) α β =
      Pt * ‖(WithLp.equiv 2 (Fin (m * m) → ℂ)).symm
        ((risBsChannelMatrix α aOut (uspaArrayResponse m φBS))ᴴ *ᵥ
          (risReflectionMatrix θ *ᵥ userRisChannel β aIn))‖ ^ 2 / (I + σSq) := by
  have h0 : risReflectionMatrix θ = risReflectionMatrix (fun k ↦ θ k + (0 : ℝ)) := by
    simp [risReflectionMatrix_def]
  rw [h0, normSq_risChannel_mulVec_uspa α β aIn aOut φBS θ (fun _ ↦ 0) hAlign, channelStateInfo_def]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Complex.norm_natCast, Nat.cast_mul]
  ring

/-- OMA received SINR `γ_i^OMA = γ_i^CSI * sinc(δ)^2`. -/
def sinrOMA (γ δ : ℝ) : ℝ :=
  γ * Real.sinc δ ^ 2

/-- Definitional equality for `sinrOMA`. -/
theorem sinrOMA_def (γ δ : ℝ) : sinrOMA γ δ = γ * Real.sinc δ ^ 2 := by
  rw [sinrOMA]

/-- Strong user NOMA SINR `γ₁^NOMA = α₁ γ₁ sinc(δ)^2 / (1 + α₂ γ₂ sinc(δ)^2)`. -/
def sinrNOMA1 (γ₁ γ₂ δ α₁ α₂ : ℝ) : ℝ :=
  (α₁ * γ₁ * Real.sinc δ ^ 2) / (1 + α₂ * γ₂ * Real.sinc δ ^ 2)

/-- Definitional equality for `sinrNOMA1`. -/
theorem sinrNOMA1_def (γ₁ γ₂ δ α₁ α₂ : ℝ) :
    sinrNOMA1 γ₁ γ₂ δ α₁ α₂ =
      (α₁ * γ₁ * Real.sinc δ ^ 2) / (1 + α₂ * γ₂ * Real.sinc δ ^ 2) := by
  rw [sinrNOMA1]

/-- Weak user NOMA SINR `γ₂^NOMA = α₂ γ₂ sinc(δ)^2`. -/
def sinrNOMA2 (γ₂ δ α₂ : ℝ) : ℝ :=
  α₂ * γ₂ * Real.sinc δ ^ 2

/-- Definitional equality for `sinrNOMA2`. -/
theorem sinrNOMA2_def (γ₂ δ α₂ : ℝ) : sinrNOMA2 γ₂ δ α₂ = α₂ * γ₂ * Real.sinc δ ^ 2 := by
  rw [sinrNOMA2]

/-- OMA achievable data rate `R_i^OMA = (1/2) * log₂(1 + γ_i^CSI * sinc(δ)^2)`. -/
def rateOMA (γ δ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.logb 2 (1 + sinrOMA γ δ)

/-- Definitional equality for `rateOMA`. -/
theorem rateOMA_def (γ δ : ℝ) : rateOMA γ δ = (1 / 2 : ℝ) * Real.logb 2 (1 + sinrOMA γ δ) := by
  rw [rateOMA]

/-- Strong user NOMA achievable rate `R₁^NOMA = log₂(1 + γ₁^NOMA)`. -/
def rateNOMA1 (γ₁ γ₂ δ α₁ α₂ : ℝ) : ℝ :=
  Real.logb 2 (1 + sinrNOMA1 γ₁ γ₂ δ α₁ α₂)

/-- Definitional equality for `rateNOMA1`. -/
theorem rateNOMA1_def (γ₁ γ₂ δ α₁ α₂ : ℝ) :
    rateNOMA1 γ₁ γ₂ δ α₁ α₂ = Real.logb 2 (1 + sinrNOMA1 γ₁ γ₂ δ α₁ α₂) := by
  rw [rateNOMA1]

/-- Weak user NOMA achievable rate `R₂^NOMA = log₂(1 + γ₂^NOMA)`. -/
def rateNOMA2 (γ₂ δ α₂ : ℝ) : ℝ :=
  Real.logb 2 (1 + sinrNOMA2 γ₂ δ α₂)

/-- Definitional equality for `rateNOMA2`. -/
theorem rateNOMA2_def (γ₂ δ α₂ : ℝ) :
    rateNOMA2 γ₂ δ α₂ = Real.logb 2 (1 + sinrNOMA2 γ₂ δ α₂) := by
  rw [rateNOMA2]

/-- Achievable sum rate `ASR = R₁^NOMA + R₂^NOMA`. -/
def asrNOMA (γ₁ γ₂ δ α₁ α₂ : ℝ) : ℝ :=
  rateNOMA1 γ₁ γ₂ δ α₁ α₂ + rateNOMA2 γ₂ δ α₂

/-- Definitional equality for `asrNOMA`. -/
theorem asrNOMA_def (γ₁ γ₂ δ α₁ α₂ : ℝ) :
    asrNOMA γ₁ γ₂ δ α₁ α₂ = rateNOMA1 γ₁ γ₂ δ α₁ α₂ + rateNOMA2 γ₂ δ α₂ := by
  rw [asrNOMA]

/-- Energy efficiency `EE = ASR / (α₁ + α₂)`. -/
def eeNOMA (γ₁ γ₂ δ α₁ α₂ : ℝ) : ℝ :=
  asrNOMA γ₁ γ₂ δ α₁ α₂ / (α₁ + α₂)

/-- Definitional equality for `eeNOMA`. -/
theorem eeNOMA_def (γ₁ γ₂ δ α₁ α₂ : ℝ) :
    eeNOMA γ₁ γ₂ δ α₁ α₂ = asrNOMA γ₁ γ₂ δ α₁ α₂ / (α₁ + α₂) := by
  rw [eeNOMA]

/-- Closed-form sum-rate identity:
`R₁^NOMA + R₂^NOMA = log₂(1 + (α₁ γ₁ + α₂ γ₂) * sinc(δ)^2)` whenever the denominators and
arguments of the logarithms are positive (`0 ≤ γ₁, γ₂, α₁, α₂`). -/
theorem asrNOMA_eq_logb {γ₁ γ₂ δ α₁ α₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) :
    asrNOMA γ₁ γ₂ δ α₁ α₂ =
      Real.logb 2 (1 + (α₁ * γ₁ + α₂ * γ₂) * Real.sinc δ ^ 2) := by
  have hs : 0 ≤ Real.sinc δ ^ 2 := sq_nonneg _
  have hden : 0 < 1 + α₂ * γ₂ * Real.sinc δ ^ 2 := by positivity
  have harg2 : 0 < 1 + sinrNOMA2 γ₂ δ α₂ := by rw [sinrNOMA2_def]; exact hden
  have harg1 : 0 < 1 + sinrNOMA1 γ₁ γ₂ δ α₁ α₂ := by
    rw [sinrNOMA1_def]
    positivity
  have hprod : (1 + sinrNOMA1 γ₁ γ₂ δ α₁ α₂) * (1 + sinrNOMA2 γ₂ δ α₂) =
      1 + (α₁ * γ₁ + α₂ * γ₂) * Real.sinc δ ^ 2 := by
    rw [sinrNOMA1_def, sinrNOMA2_def]
    field_simp [hden.ne']
    ring
  rw [asrNOMA_def, rateNOMA1_def, rateNOMA2_def, ← Real.logb_mul harg1.ne' harg2.ne', hprod]

/-- Monotonicity of `rateOMA` when `0 ≤ γ₁ ≤ γ₂` (`0 ≤ sinc δ ^ 2`). -/
theorem rateOMA_le_rateOMA {γ₁ γ₂ δ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ ≤ γ₂) :
    rateOMA γ₁ δ ≤ rateOMA γ₂ δ := by
  have hs : 0 ≤ Real.sinc δ ^ 2 := sq_nonneg _
  have h1 : 0 < 1 + sinrOMA γ₁ δ := by rw [sinrOMA_def]; positivity
  rw [rateOMA_def, rateOMA_def]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine Real.logb_le_logb_of_le one_lt_two h1 ?_
  rw [sinrOMA_def, sinrOMA_def]
  gcongr

/-- Monotonicity of `rateNOMA1` in `α₁` (fixed `α₂ ≥ 0`). -/
theorem rateNOMA1_le_of_le_left {γ₁ γ₂ δ α₁ α₁' α₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    (hα₁ : 0 ≤ α₁) (hα₁' : α₁ ≤ α₁') (hα₂ : 0 ≤ α₂) :
    rateNOMA1 γ₁ γ₂ δ α₁ α₂ ≤ rateNOMA1 γ₁ γ₂ δ α₁' α₂ := by
  have hs : 0 ≤ Real.sinc δ ^ 2 := sq_nonneg _
  have hden : 0 < 1 + α₂ * γ₂ * Real.sinc δ ^ 2 := by positivity
  have harg : 0 < 1 + sinrNOMA1 γ₁ γ₂ δ α₁ α₂ := by rw [sinrNOMA1_def]; positivity
  rw [rateNOMA1_def, rateNOMA1_def]
  refine Real.logb_le_logb_of_le one_lt_two harg ?_
  rw [sinrNOMA1_def, sinrNOMA1_def]
  gcongr

/-- Antitonicity of `rateNOMA1` in `α₂` (fixed `α₁ ≥ 0`). -/
theorem rateNOMA1_le_of_le_right {γ₁ γ₂ δ α₁ α₂ α₂' : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hα₂' : α₂ ≤ α₂') :
    rateNOMA1 γ₁ γ₂ δ α₁ α₂' ≤ rateNOMA1 γ₁ γ₂ δ α₁ α₂ := by
  have hs : 0 ≤ Real.sinc δ ^ 2 := sq_nonneg _
  have hα₂'_nn : 0 ≤ α₂' := hα₂.trans hα₂'
  have hden : 0 < 1 + α₂ * γ₂ * Real.sinc δ ^ 2 := by positivity
  have hden' : 0 < 1 + α₂' * γ₂ * Real.sinc δ ^ 2 := by positivity
  have harg' : 0 < 1 + sinrNOMA1 γ₁ γ₂ δ α₁ α₂' := by rw [sinrNOMA1_def]; positivity
  rw [rateNOMA1_def, rateNOMA1_def]
  refine Real.logb_le_logb_of_le one_lt_two harg' ?_
  rw [sinrNOMA1_def, sinrNOMA1_def]
  gcongr

/-- Monotonicity of `rateNOMA2` in `α₂`. -/
theorem rateNOMA2_le_of_le {γ₂ δ α₂ α₂' : ℝ} (hγ₂ : 0 ≤ γ₂) (hα₂ : 0 ≤ α₂)
    (hα₂' : α₂ ≤ α₂') :
    rateNOMA2 γ₂ δ α₂ ≤ rateNOMA2 γ₂ δ α₂' := by
  have hs : 0 ≤ Real.sinc δ ^ 2 := sq_nonneg _
  have harg : 0 < 1 + sinrNOMA2 γ₂ δ α₂ := by rw [sinrNOMA2_def]; positivity
  rw [rateNOMA2_def, rateNOMA2_def]
  refine Real.logb_le_logb_of_le one_lt_two harg ?_
  rw [sinrNOMA2_def, sinrNOMA2_def]
  gcongr

end Papers.arxiv_2201_02129

end
