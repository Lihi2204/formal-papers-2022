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

public import Papers.arxiv_2211_13006.GaussianPropagation
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Noise-Perturbed Pseudo-Likelihood Score for Quantized, 1-Bit, and Linear Measurements

This module proves the main theoretical results of Meng and Kabashima (2022):
* the closed-form gradient formula for the noise-perturbed pseudo-likelihood score
  `∇_{x̃} log p_{β_t}(y ∣ x̃) = Aᵀ G(β_t, y, A, x̃)` under memoryless scalar quantization,
* the direct Appendix A eq. (19) marginalization bridge `p(y ∣ x̃) = ∫ p(y ∣ x) p(x ∣ x̃) dx`
  connecting `IsUninformativePrior` (Assumption 1) to both the quantized and linear
  pseudo-likelihoods,
* its specialization to 1-bit sign measurements `y = sign(A x + n)`, and
* the unquantized linear limit `Aᵀ (σ² I + β_t² A Aᵀ)⁻¹ (y - A x̃)` for general sensing matrices
  `A`, together with its diagonal simplification `Aᵀ G_linear` when `A` is row-orthogonal.

## Main declarations

* `Papers.arxiv_2211_13006.quantizedCondLikelihood` and
  `quantizedJointProb_eq_integral_of_uninformativePrior`: conditional likelihood `p(y ∣ x)` and
  Appendix A eq. (19) integral representation under `IsUninformativePrior`.
* `Papers.arxiv_2211_13006.quantizedJointProb_eq_pseudoLikelihood`: Appendix C factorization of
  the joint quantization probability into `quantizedPseudoLikelihood` under Assumptions 1 and 2.
* `Papers.arxiv_2211_13006.quantizedPseudoLikelihood` and `quantizedScoreVec`: the
  noise-perturbed pseudo-likelihood and score vector `G(β, y, A, x̃)`.
* `Papers.arxiv_2211_13006.theorem_noise_likelihood_score`,
  `theorem_noise_likelihood_score_quantizer`, and
  `theorem_noise_likelihood_score_of_uninformativePrior`: exact gradient identity
  `gradient (fun x ↦ Real.log (P.real ...)) x̃ = Aᵀ G` under Assumptions 1 and 2.
* `Papers.arxiv_2211_13006.oneBitScoreVec` and `corollary_noise_likelihood_score_1bit`:
  1-bit sign specialization in terms of the standard normal CDF `Φ`.
* `Papers.arxiv_2211_13006.linearPseudoLikelihood`,
  `linearCondLikelihood_integral_eq_pseudoLikelihood`,
  `linearMeasurement_pdf_eq_pseudoLikelihood`, `linearDiagScoreVec`,
  `corollary_noise_likelihood_score_linear`, and `corollary_noise_likelihood_score_linear_diag`:
  unquantized linear pseudo-likelihood density identification, eq. (19) marginalization, and
  score for general `A` and its diagonal form when `IsRowOrthogonal A`.

## Source correspondence

* `iclr2023_conference.tex` (`arXiv:2211.13006v4`):
  Theorem 1 (`iclr2023_conference.tex:218-235`, eqs. (11)–(13)), Corollary 1
  (`iclr2023_conference.tex:238-253`, eqs. (14)–(15)), Corollary 2
  (`iclr2023_conference.tex:256-273`, eqs. (16)–(18)), and Appendices A, C, and D
  (including eq. (19) at `iclr2023_conference.tex:442-444`).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Real Matrix Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2211_13006

section GaussianKernelAndIntegral

/-- Extended Gaussian boundary value `exp(-t² / 2)` for `t ∈ [-∞, +∞]`, vanishing at `±∞`. -/
noncomputable def extendedExpNegHalfSq : EReal → ℝ
  | ⊥ => 0
  | ⊤ => 0
  | (t : ℝ) => Real.exp (-t ^ 2 / 2)

@[simp]
theorem extendedExpNegHalfSq_bot : extendedExpNegHalfSq ⊥ = 0 := by
  rfl

@[simp]
theorem extendedExpNegHalfSq_top : extendedExpNegHalfSq ⊤ = 0 := by
  rfl

@[simp]
theorem extendedExpNegHalfSq_coe (t : ℝ) :
    extendedExpNegHalfSq (t : EReal) = Real.exp (-t ^ 2 / 2) := by
  rfl

/-- Oriented extended-real Gaussian integral `∫_a^b exp(-t² / 2) dt` for `a, b ∈ [-∞, +∞]`,
defined as `√(2π) (Φ(b) - Φ(a))`. -/
noncomputable def extendedGaussianIntegral (a b : EReal) : ℝ :=
  Real.sqrt (2 * π) * (stdNormCDF b - stdNormCDF a)

/-- Unfolding lemma for `extendedGaussianIntegral`. -/
theorem extendedGaussianIntegral_def (a b : EReal) :
    extendedGaussianIntegral a b = Real.sqrt (2 * π) * (stdNormCDF b - stdNormCDF a) := by
  rfl

/-- On finite real endpoints `a, b : ℝ`, `extendedGaussianIntegral` equals the interval integral
`∫ t in a..b, exp(-t² / 2) dt`. -/
theorem extendedGaussianIntegral_coe_coe (a b : ℝ) :
    extendedGaussianIntegral (a : EReal) (b : EReal) = ∫ t in a..b, Real.exp (-t ^ 2 / 2) := by
  rw [extendedGaussianIntegral_def, stdNormCDF_sub_eq_intervalIntegral, ← mul_assoc,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', one_mul]

/-- From `-∞` to a finite `b : ℝ`, `extendedGaussianIntegral` equals
`∫ t in Iic b, exp(-t² / 2)`. -/
theorem extendedGaussianIntegral_bot_coe (b : ℝ) :
    extendedGaussianIntegral ⊥ (b : EReal) = ∫ t in Iic b, Real.exp (-t ^ 2 / 2) := by
  rw [extendedGaussianIntegral_def, stdNormCDF_bot, sub_zero, stdNormCDF_coe_eq_integral,
    ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', one_mul]

/-- From a finite `a : ℝ` to `+∞`, `extendedGaussianIntegral` equals
`∫ t in Iic (-a), exp(-t² / 2)`. -/
theorem extendedGaussianIntegral_coe_top (a : ℝ) :
    extendedGaussianIntegral (a : EReal) ⊤ = ∫ t in Iic (-a), Real.exp (-t ^ 2 / 2) := by
  have h1 := stdNormCDF_coe_add_neg a
  have hsub : stdNormCDF ⊤ - stdNormCDF (a : EReal) = stdNormCDF ((-a : ℝ) : EReal) := by
    rw [stdNormCDF_top]
    linarith
  rw [extendedGaussianIntegral_def, hsub, stdNormCDF_coe_eq_integral, ← mul_assoc,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', one_mul]

/-- Fundamental theorem of calculus for `stdNormCDF`:
`(d/dr) Φ(r) = (√(2π))⁻¹ exp(-r² / 2)`. -/
theorem hasDerivAt_stdNormCDF (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ stdNormCDF (x : EReal))
      ((√(2 * π))⁻¹ * Real.exp (-r ^ 2 / 2)) r := by
  have hcont : Continuous (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2)) := by fun_prop
  have hint : HasDerivAt (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2 / 2))
      (Real.exp (-r ^ 2 / 2)) r :=
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 r)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have hfun : (fun x : ℝ ↦ stdNormCDF (x : EReal)) =
      fun x : ℝ ↦ stdNormCDF ((0 : ℝ) : EReal) +
        (√(2 * π))⁻¹ * ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2 / 2) := by
    funext x
    have hsub := stdNormCDF_sub_eq_intervalIntegral 0 x
    linarith
  rw [hfun]
  exact (hint.const_mul (√(2 * π))⁻¹).const_add (stdNormCDF ((0 : ℝ) : EReal))

/-- Relating the oriented integral `∫_{l̃}^{ũ} exp(-t² / 2) dt` to the interval probability
`Φ(-ũ) - Φ(-l̃)`:
`∫_{l̃}^{ũ} exp(-t² / 2) dt = - √(2π) (Φ(-ũ) - Φ(-l̃))`. -/
theorem extendedGaussianIntegral_lTilde_uTilde (zHat : ℝ) (l u : EReal) (s : ℝ) :
    extendedGaussianIntegral (lTilde zHat l s) (uTilde zHat u s) =
      -(Real.sqrt (2 * π) * (stdNormCDF (-uTilde zHat u s) - stdNormCDF (-lTilde zHat l s))) := by
  rw [extendedGaussianIntegral_def]
  have hsym : ∀ w : EReal, stdNormCDF (-w) = 1 - stdNormCDF w := by
    intro w
    cases w using EReal.rec
    · simp
    · rename_i r
      rw [← EReal.coe_neg]
      have := stdNormCDF_coe_add_neg r
      linarith
    · simp
  rw [hsym (uTilde zHat u s), hsym (lTilde zHat l s)]
  ring

/-- Derivative of `z ↦ Φ(-ũ(z)) - Φ(-l̃(z))` with respect to `z = a^T x̃`:
`(d/dz)[Φ(-ũ(z)) - Φ(-l̃(z))] = (√(2π) s)⁻¹ (exp(-l̃(z)² / 2) - exp(-ũ(z)² / 2))`. -/
theorem hasDerivAt_cdf_diff (l u : EReal) (s : ℝ) (z : ℝ) :
    HasDerivAt (fun w : ℝ ↦ stdNormCDF (-uTilde w u s) - stdNormCDF (-lTilde w l s))
      ((√(2 * π) * s)⁻¹ *
        (extendedExpNegHalfSq (lTilde z l s) - extendedExpNegHalfSq (uTilde z u s))) z := by
  have hu : HasDerivAt (fun w : ℝ ↦ stdNormCDF (-uTilde w u s))
      (-((√(2 * π) * s)⁻¹ * extendedExpNegHalfSq (uTilde z u s))) z := by
    cases u using EReal.rec
    · simp only [uTilde_bot, EReal.neg_top, stdNormCDF_bot]
      simpa using hasDerivAt_const z (0 : ℝ)
    · rename_i b
      have harg : ∀ w : ℝ, -uTilde w (b : EReal) s = (((b - w) / s : ℝ) : EReal) := by
        intro w
        rw [uTilde_coe, ← EReal.coe_neg]
        congr 1
        ring
      have hinner : HasDerivAt (fun w : ℝ ↦ (b - w) / s) (-s⁻¹) z := by
        have h1 : HasDerivAt (fun w : ℝ ↦ b - w) (-1 : ℝ) z := by
          simpa using (hasDerivAt_id z).const_sub b
        simpa [div_eq_mul_inv] using h1.div_const s
      have hcomp := (hasDerivAt_stdNormCDF ((b - z) / s)).comp z hinner
      have hfun : (fun w : ℝ ↦ stdNormCDF (-uTilde w (b : EReal) s)) =
          (fun x : ℝ ↦ stdNormCDF (x : EReal)) ∘ (fun w : ℝ ↦ (b - w) / s) :=
        funext fun w ↦ congrArg stdNormCDF (harg w)
      rw [hfun]
      convert hcomp using 1
      rw [uTilde_coe, extendedExpNegHalfSq_coe]
      have hsq : -((b - z) / s) ^ 2 / 2 = -((z - b) / s) ^ 2 / 2 := by ring
      rw [hsq, mul_inv]
      ring
    · simp only [uTilde_top, EReal.neg_bot, stdNormCDF_top]
      simpa using hasDerivAt_const z (1 : ℝ)
  have hl : HasDerivAt (fun w : ℝ ↦ stdNormCDF (-lTilde w l s))
      (-((√(2 * π) * s)⁻¹ * extendedExpNegHalfSq (lTilde z l s))) z := by
    cases l using EReal.rec
    · simp only [lTilde_bot, EReal.neg_top, stdNormCDF_bot]
      simpa using hasDerivAt_const z (0 : ℝ)
    · rename_i a
      have harg : ∀ w : ℝ, -lTilde w (a : EReal) s = (((a - w) / s : ℝ) : EReal) := by
        intro w
        rw [lTilde_coe, ← EReal.coe_neg]
        congr 1
        ring
      have hinner : HasDerivAt (fun w : ℝ ↦ (a - w) / s) (-s⁻¹) z := by
        have h1 : HasDerivAt (fun w : ℝ ↦ a - w) (-1 : ℝ) z := by
          simpa using (hasDerivAt_id z).const_sub a
        simpa [div_eq_mul_inv] using h1.div_const s
      have hcomp := (hasDerivAt_stdNormCDF ((a - z) / s)).comp z hinner
      have hfun : (fun w : ℝ ↦ stdNormCDF (-lTilde w (a : EReal) s)) =
          (fun x : ℝ ↦ stdNormCDF (x : EReal)) ∘ (fun w : ℝ ↦ (a - w) / s) :=
        funext fun w ↦ congrArg stdNormCDF (harg w)
      rw [hfun]
      convert hcomp using 1
      rw [lTilde_coe, extendedExpNegHalfSq_coe]
      have hsq : -((a - z) / s) ^ 2 / 2 = -((z - a) / s) ^ 2 / 2 := by ring
      rw [hsq, mul_inv]
      ring
    · simp only [lTilde_top, EReal.neg_bot, stdNormCDF_top]
      simpa using hasDerivAt_const z (1 : ℝ)
  convert hu.sub hl using 1
  ring

end GaussianKernelAndIntegral

section QuantizedScore

/-- Inner product `⟪rowVec A m, x⟫` equals the `m`-th entry `(A.toEuclideanLin x) m`. -/
theorem inner_rowVec_eq_toEuclideanLin {M N : Type*} [Fintype N] [DecidableEq N]
    (A : Matrix M N ℝ) (m : M) (x : EuclideanSpace ℝ N) :
    ⟪rowVec A m, x⟫ = (A.toEuclideanLin x) m := by
  simp [rowVec_def, PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, mul_comm]

/-- Weighted sum of row vectors `∑ m, g m • rowVec A m` equals `Aᵀ.toEuclideanLin g`. -/
theorem sum_smul_rowVec_eq_transpose {M N : Type*} [Fintype M] [DecidableEq M]
    (A : Matrix M N ℝ) (g : EuclideanSpace ℝ M) :
    ∑ m : M, g m • rowVec A m = Aᵀ.toEuclideanLin g := by
  ext n
  simp [rowVec_def, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, mul_comm]

/-- Single-measurement noise-perturbed pseudo-likelihood
`p(y_m ∣ ẑ_m = a_m^T x̃) = Φ(-ũ_{y_m}) - Φ(-l̃_{y_m})`. -/
noncomputable def quantizedBinProb {N : Type*} [Fintype N] (β σ : ℝ) (l u : EReal)
    (a : EuclideanSpace ℝ N) (xTilde : EuclideanSpace ℝ N) : ℝ :=
  let s := effectiveNoiseStd β σ a
  stdNormCDF (-uTilde ⟪a, xTilde⟫ u s) - stdNormCDF (-lTilde ⟪a, xTilde⟫ l s)

/-- Unfolding lemma for `quantizedBinProb`. -/
theorem quantizedBinProb_def {N : Type*} [Fintype N] (β σ : ℝ) (l u : EReal)
    (a : EuclideanSpace ℝ N) (xTilde : EuclideanSpace ℝ N) :
    quantizedBinProb β σ l u a xTilde =
      stdNormCDF (-uTilde ⟪a, xTilde⟫ u (effectiveNoiseStd β σ a)) -
        stdNormCDF (-lTilde ⟪a, xTilde⟫ l (effectiveNoiseStd β σ a)) := by
  rfl

/-- For `l < u` and `0 < effectiveNoiseVar β σ a`, the single-measurement pseudo-likelihood
`quantizedBinProb` is strictly positive at every `x̃`. -/
theorem quantizedBinProb_pos {N : Type*} [Fintype N] (β : ℝ) {σ : ℝ}
    {l u : EReal} (hlu : l < u) (a : EuclideanSpace ℝ N)
    (hvar : 0 < effectiveNoiseVar β σ a) (xTilde : EuclideanSpace ℝ N) :
    0 < quantizedBinProb β σ l u a xTilde := by
  have hs := effectiveNoiseStd_pos_of_var_pos hvar
  rw [quantizedBinProb_def]
  have hlt := uTilde_lt_lTilde (zHat := ⟪a, xTilde⟫) hlu hs
  generalize uTilde ⟪a, xTilde⟫ u (effectiveNoiseStd β σ a) = ut at hlt ⊢
  generalize lTilde ⟪a, xTilde⟫ l (effectiveNoiseStd β σ a) = lt at hlt ⊢
  cases ut using EReal.rec <;> cases lt using EReal.rec
  · exact (lt_irrefl _ hlt).elim
  · rename_i r
    rw [EReal.neg_bot, stdNormCDF_top, ← EReal.coe_neg]
    linarith [stdNormCDF_coe_lt_one (-r)]
  · simp
  · exact (not_lt_of_ge bot_le hlt).elim
  · rename_i r₁ r₂
    rw [EReal.coe_lt_coe_iff] at hlt
    rw [← EReal.coe_neg, ← EReal.coe_neg, stdNormCDF_sub_eq_intervalIntegral]
    refine mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) ?_
    exact intervalIntegral.intervalIntegral_pos_of_pos
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t ^ 2 / 2)).intervalIntegrable _ _)
      (fun _ ↦ Real.exp_pos _) (by linarith)
  · rename_i r
    rw [EReal.neg_top, stdNormCDF_bot, sub_zero, ← EReal.coe_neg]
    exact stdNormCDF_coe_pos (-r)
  · exact (not_lt_of_ge le_top hlt).elim
  · exact (not_lt_of_ge le_top hlt).elim
  · exact (lt_irrefl _ hlt).elim

/-- Factorized noise-perturbed pseudo-likelihood
`p_β(y ∣ x̃) = ∏_{m} (Φ(-ũ_{y_m}) - Φ(-l̃_{y_m}))` across measurement coordinates. -/
noncomputable def quantizedPseudoLikelihood {M N : Type*} [Fintype M] [Fintype N]
    (β σ : ℝ) (l u : M → EReal) (A : Matrix M N ℝ) (xTilde : EuclideanSpace ℝ N) : ℝ :=
  ∏ m : M, quantizedBinProb β σ (l m) (u m) (rowVec A m) xTilde

/-- Unfolding lemma for `quantizedPseudoLikelihood`. -/
theorem quantizedPseudoLikelihood_def {M N : Type*} [Fintype M] [Fintype N]
    (β σ : ℝ) (l u : M → EReal) (A : Matrix M N ℝ) (xTilde : EuclideanSpace ℝ N) :
    quantizedPseudoLikelihood β σ l u A xTilde =
      ∏ m : M, quantizedBinProb β σ (l m) (u m) (rowVec A m) xTilde := by
  rfl

/-- `m`-th coordinate `g_m` of the noise-perturbed pseudo-likelihood score vector `G(β, y, A, x̃)`:
`(exp(-ũ_{y_m}² / 2) - exp(-l̃_{y_m}² / 2)) / (s_m ∫_{l̃_{y_m}}^{ũ_{y_m}} exp(-t² / 2) dt)`. -/
noncomputable def quantizedScoreCoord {N : Type*} [Fintype N] (β σ : ℝ) (l u : EReal)
    (a xTilde : EuclideanSpace ℝ N) : ℝ :=
  let s := effectiveNoiseStd β σ a
  let ut := uTilde ⟪a, xTilde⟫ u s
  let lt := lTilde ⟪a, xTilde⟫ l s
  (extendedExpNegHalfSq ut - extendedExpNegHalfSq lt) / (s * extendedGaussianIntegral lt ut)

/-- Unfolding lemma for `quantizedScoreCoord`. -/
theorem quantizedScoreCoord_def {N : Type*} [Fintype N] (β σ : ℝ) (l u : EReal)
    (a xTilde : EuclideanSpace ℝ N) :
    quantizedScoreCoord β σ l u a xTilde =
      (extendedExpNegHalfSq (uTilde ⟪a, xTilde⟫ u (effectiveNoiseStd β σ a)) -
        extendedExpNegHalfSq (lTilde ⟪a, xTilde⟫ l (effectiveNoiseStd β σ a))) /
      (effectiveNoiseStd β σ a *
        extendedGaussianIntegral (lTilde ⟪a, xTilde⟫ l (effectiveNoiseStd β σ a))
          (uTilde ⟪a, xTilde⟫ u (effectiveNoiseStd β σ a))) := by
  rfl

/-- Noise-perturbed pseudo-likelihood score vector `G(β, y, A, x̃) ∈ ℝ^M`. -/
noncomputable def quantizedScoreVec {M N : Type*} [Fintype N]
    (β σ : ℝ) (l u : M → EReal) (A : Matrix M N ℝ)
    (xTilde : EuclideanSpace ℝ N) : EuclideanSpace ℝ M :=
  WithLp.toLp 2 fun m ↦ quantizedScoreCoord β σ (l m) (u m) (rowVec A m) xTilde

@[simp]
theorem quantizedScoreVec_apply {M N : Type*} [Fintype N]
    (β σ : ℝ) (l u : M → EReal) (A : Matrix M N ℝ)
    (xTilde : EuclideanSpace ℝ N) (m : M) :
    quantizedScoreVec β σ l u A xTilde m =
      quantizedScoreCoord β σ (l m) (u m) (rowVec A m) xTilde := by
  rfl

/-- Single-measurement log-pseudo-likelihood gradient:
`∇_{x̃} log p(y_m ∣ ẑ_m = a^T x̃) = g_m a`. -/
theorem hasGradientAt_log_quantizedBinProb {N : Type*} [Fintype N]
    (β : ℝ) {σ : ℝ} {l u : EReal} (hlu : l < u) (a : EuclideanSpace ℝ N)
    (hvar : 0 < effectiveNoiseVar β σ a) (xTilde : EuclideanSpace ℝ N) :
    HasGradientAt (fun x ↦ Real.log (quantizedBinProb β σ l u a x))
      (quantizedScoreCoord β σ l u a xTilde • a) xTilde := by
  have hs := effectiveNoiseStd_pos_of_var_pos hvar
  have hpos := quantizedBinProb_pos β hlu a hvar xTilde
  have hinner : HasFDerivAt (fun x : EuclideanSpace ℝ N ↦ ⟪a, x⟫)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ N) a) xTilde :=
    (innerSL ℝ a).hasFDerivAt
  have hprob : HasFDerivAt (fun x ↦ quantizedBinProb β σ l u a x)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ N)
        (((√(2 * π) * effectiveNoiseStd β σ a)⁻¹ *
          (extendedExpNegHalfSq (lTilde ⟪a, xTilde⟫ l (effectiveNoiseStd β σ a)) -
            extendedExpNegHalfSq (uTilde ⟪a, xTilde⟫ u (effectiveNoiseStd β σ a)))) • a))
      xTilde := by
    have hcomp := (hasDerivAt_cdf_diff l u (effectiveNoiseStd β σ a) ⟪a, xTilde⟫).comp_hasFDerivAt
      xTilde hinner
    have hfun : (fun x : EuclideanSpace ℝ N ↦ quantizedBinProb β σ l u a x) =
        (fun w ↦ stdNormCDF (-uTilde w u (effectiveNoiseStd β σ a)) -
          stdNormCDF (-lTilde w l (effectiveNoiseStd β σ a))) ∘
          (fun x : EuclideanSpace ℝ N ↦ ⟪a, x⟫) :=
      funext fun x ↦ quantizedBinProb_def β σ l u a x
    rw [hfun]
    convert hcomp using 1
    ext v
    simp only [FunLike.coe_smul, Pi.smul_apply,
      InnerProductSpace.toDual_apply_apply, inner_smul_left, conj_trivial, smul_eq_mul]
  have hlog := HasFDerivAt.log hprob hpos.ne'
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hlog using 1
  rw [← map_smul, quantizedScoreCoord_def, quantizedBinProb_def]
  congr 1
  rw [← smul_assoc]
  congr 1
  rw [smul_eq_mul]
  have hint_eq := extendedGaussianIntegral_lTilde_uTilde ⟪a, xTilde⟫ l u (effectiveNoiseStd β σ a)
  set s := effectiveNoiseStd β σ a
  set c := Real.sqrt (2 * π)
  set p := stdNormCDF (-uTilde ⟪a, xTilde⟫ u s) - stdNormCDF (-lTilde ⟪a, xTilde⟫ l s)
  set el := extendedExpNegHalfSq (lTilde ⟪a, xTilde⟫ l s)
  set eu := extendedExpNegHalfSq (uTilde ⟪a, xTilde⟫ u s)
  have hp : p ≠ 0 := hpos.ne'
  have hc : c ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hs0 : s ≠ 0 := hs.ne'
  rw [hint_eq]
  field_simp
  ring

/-- Conditional likelihood `p(y ∣ x) = ℙ(∀ m, l_m ≤ (A x + n)_m < u_m)` given latent signal `x`
under additive Gaussian measurement noise `n ~ N(0, σ² I_M)` (Appendix A, eq. (19)). -/
noncomputable def quantizedCondLikelihood {M N : Type*} [Fintype M] [Fintype N] [DecidableEq M]
    [DecidableEq N] (σ : ℝ) (l u : M → EReal) (A : Matrix M N ℝ)
    (x : EuclideanSpace ℝ N) : ℝ :=
  (multivariateGaussian (0 : EuclideanSpace ℝ M) (σ ^ 2 • (1 : Matrix M M ℝ))).real
    {n | ∀ m, l m ≤ ((A.toEuclideanLin x + n) m : EReal) ∧
      ((A.toEuclideanLin x + n) m : EReal) < u m}

/-- Unfolding lemma for `quantizedCondLikelihood`. -/
theorem quantizedCondLikelihood_def {M N : Type*} [Fintype M] [Fintype N] [DecidableEq M]
    [DecidableEq N] (σ : ℝ) (l u : M → EReal) (A : Matrix M N ℝ)
    (x : EuclideanSpace ℝ N) :
    quantizedCondLikelihood σ l u A x =
      (multivariateGaussian (0 : EuclideanSpace ℝ M) (σ ^ 2 • (1 : Matrix M M ℝ))).real
        {n | ∀ m, l m ≤ ((A.toEuclideanLin x + n) m : EReal) ∧
          ((A.toEuclideanLin x + n) m : EReal) < u m} := by
  rfl

/-- Appendix A eq. (19) marginalization bridge under Assumption 1 (`IsUninformativePrior`):
for `β ≠ 0` and any normalized conditional prior density `pCond` satisfying
`IsUninformativePrior pCond β xTilde` with `∫ x, pCond x ∂volume = 1`, the marginal integral
`∫ x, p(y ∣ x) p(x ∣ x̃) dx` equals the joint quantization probability
`P.real {ω | ∀ m, l_m ≤ (A (x̃ + β w) + n)_m < u_m}` whenever `w ~ N(0, I_N)` and
`n ~ N(0, σ² I_M)` are independent (including the noiseless case `σ = 0` and general `A`). -/
theorem quantizedJointProb_eq_integral_of_uninformativePrior
    {Ω M N : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N]
    {β : ℝ} (hβ : β ≠ 0) {σ : ℝ} {l u : M → EReal} {A : Matrix M N ℝ}
    {w : Ω → EuclideanSpace ℝ N} {n : Ω → EuclideanSpace ℝ M}
    (hw : HasLaw w (stdGaussian (EuclideanSpace ℝ N)) P)
    (hn : HasLaw n (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix M M ℝ))) P)
    (hindep : w ⟂ᵢ[P] n) {pCond : EuclideanSpace ℝ N → ℝ} {xTilde : EuclideanSpace ℝ N}
    (hpri : IsUninformativePrior pCond β xTilde)
    (hint : ∫ x : EuclideanSpace ℝ N, pCond x ∂(volume : Measure (EuclideanSpace ℝ N)) = 1) :
    ∫ x : EuclideanSpace ℝ N, quantizedCondLikelihood σ l u A x * pCond x
        ∂(volume : Measure (EuclideanSpace ℝ N)) =
      P.real {ω | ∀ m, l m ≤ ((A.toEuclideanLin (perturbedSignal xTilde β w ω) + n ω) m : EReal) ∧
        ((A.toEuclideanLin (perturbedSignal xTilde β w ω) + n ω) m : EReal) < u m} := by
  have : IsProbabilityMeasure P := hw.isProbabilityMeasure
  let S : Matrix N N ℝ := β ^ 2 • (1 : Matrix N N ℝ)
  have hS : S.PosDef := Matrix.PosDef.one.smul (sq_pos_of_ne_zero hβ)
  let μX : Measure (EuclideanSpace ℝ N) := multivariateGaussian xTilde S
  let μN : Measure (EuclideanSpace ℝ M) :=
    multivariateGaussian (0 : EuclideanSpace ℝ M) (σ ^ 2 • (1 : Matrix M M ℝ))
  have hp_eq : ∀ x : EuclideanSpace ℝ N,
      pCond x = TauCeti.Probability.multivariateGaussianPDFReal xTilde S x :=
    isUninformativePrior_eq_gaussianPDF_of_integral_eq_one hβ xTilde hpri hint
  let f : EuclideanSpace ℝ N → ℝ≥0 := fun x ↦
    ⟨TauCeti.Probability.multivariateGaussianPDFReal xTilde S x,
      TauCeti.Probability.multivariateGaussianPDFReal_nonneg xTilde S x⟩
  have hf_meas : Measurable f :=
    (TauCeti.Probability.measurable_multivariateGaussianPDFReal xTilde S).subtype_mk
  have hf_coe : (fun x ↦ (f x : ℝ≥0∞)) = TauCeti.Probability.multivariateGaussianPDF xTilde S := by
    funext x
    rw [TauCeti.Probability.multivariateGaussianPDF_def]
    exact (ENNReal.ofReal_eq_coe_nnreal
      (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)).symm
  have hμX : μX = volume.withDensity (fun x ↦ (f x : ℝ≥0∞)) := by
    rw [hf_coe]
    exact TauCeti.Probability.multivariateGaussian_eq_withDensity hS xTilde
  have h_lhs :
      ∫ x : EuclideanSpace ℝ N, quantizedCondLikelihood σ l u A x * pCond x
          ∂(volume : Measure (EuclideanSpace ℝ N)) =
        ∫ x : EuclideanSpace ℝ N, quantizedCondLikelihood σ l u A x ∂μX := by
    rw [hμX, integral_withDensity_eq_integral_smul hf_meas]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [hp_eq x, NNReal.smul_def, smul_eq_mul, mul_comm]
    rfl
  let E : Set (EuclideanSpace ℝ N × EuclideanSpace ℝ M) :=
    {p | ∀ m, l m ≤ ((A.toEuclideanLin p.1 + p.2) m : EReal) ∧
      ((A.toEuclideanLin p.1 + p.2) m : EReal) < u m}
  have hE_meas : MeasurableSet E := by
    have hE_eq : E = ⋂ m : M, {p : EuclideanSpace ℝ N × EuclideanSpace ℝ M |
        l m ≤ ((A.toEuclideanLin p.1 + p.2) m : EReal) ∧
        ((A.toEuclideanLin p.1 + p.2) m : EReal) < u m} := by
      ext p
      simp [E]
    rw [hE_eq]
    refine MeasurableSet.iInter fun m ↦ ?_
    have hm_cont : Continuous (fun p : EuclideanSpace ℝ N × EuclideanSpace ℝ M ↦
        (((A.toEuclideanLin p.1 + p.2) m : ℝ) : EReal)) :=
      continuous_coe_real_ereal.comp
        ((PiLp.continuous_apply 2 (fun _ : M ↦ ℝ) m).comp
          (by fun_prop : Continuous fun p : EuclideanSpace ℝ N × EuclideanSpace ℝ M ↦
            A.toEuclideanLin p.1 + p.2))
    exact (measurableSet_le measurable_const hm_cont.measurable).inter
      (measurableSet_lt hm_cont.measurable measurable_const)
  have h_slice_meas : Measurable (fun x : EuclideanSpace ℝ N ↦ μN (Prod.mk x ⁻¹' E)) := by
    have heq : (fun x : EuclideanSpace ℝ N ↦ μN (Prod.mk x ⁻¹' E)) =
        fun x ↦ ∫⁻ y : EuclideanSpace ℝ M,
          E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y) ∂μN := by
      funext x
      have hpre : MeasurableSet (Prod.mk x ⁻¹' E) := hE_meas.preimage measurable_prodMk_left
      rw [← setLIntegral_one (Prod.mk x ⁻¹' E), ← lintegral_indicator hpre]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : (x, y) ∈ E
      · simp [Set.indicator_of_mem, hy]
      · simp [Set.indicator_of_notMem, hy]
    rw [heq]
    exact Measurable.lintegral_prod_right' (measurable_const.indicator hE_meas)
  have h_prod_real :
      ∫ x : EuclideanSpace ℝ N, quantizedCondLikelihood σ l u A x ∂μX = (μX.prod μN).real E := by
    have h_fubini :
        (μX.prod μN).real E =
          ∫ x : EuclideanSpace ℝ N, (μN (Prod.mk x ⁻¹' E)).toReal ∂μX := by
      rw [measureReal_def, Measure.prod_apply hE_meas,
        ← integral_toReal h_slice_meas.aemeasurable
          (Filter.Eventually.of_forall fun x ↦ measure_lt_top μN _)]
    rw [h_fubini]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    rfl
  have hX_cont : Continuous (fun z : EuclideanSpace ℝ N ↦ xTilde + β • z) := by fun_prop
  have hps : perturbedSignal xTilde β w = (fun z : EuclideanSpace ℝ N ↦ xTilde + β • z) ∘ w :=
    funext fun ω ↦ perturbedSignal_def xTilde β w ω
  have hX_law : HasLaw (perturbedSignal xTilde β w) μX P := by
    rw [hps]
    refine ⟨hX_cont.measurable.comp_aemeasurable hw.aemeasurable, ?_⟩
    rw [← AEMeasurable.map_map_of_aemeasurable hX_cont.aemeasurable hw.aemeasurable, hw.map_eq,
      ← multivariateGaussian_zero_one]
    simpa [μX, S] using TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ N) Matrix.PosSemidef.one xTilde β
  have hXn_indep : perturbedSignal xTilde β w ⟂ᵢ[P] n := by
    rw [hps]
    exact hindep.comp hX_cont.measurable measurable_id
  have hprod_law : HasLaw (fun ω ↦ (perturbedSignal xTilde β w ω, n ω)) (μX.prod μN) P :=
    hXn_indep.hasLaw_prod hX_law hn
  have h_pre : (μX.prod μN).real E =
      P.real {ω | ∀ m, l m ≤ ((A.toEuclideanLin (perturbedSignal xTilde β w ω) + n ω) m : EReal) ∧
        ((A.toEuclideanLin (perturbedSignal xTilde β w ω) + n ω) m : EReal) < u m} := by
    rw [measureReal_def, ← hprod_law.map_eq,
      Measure.map_apply_of_aemeasurable hprod_law.aemeasurable hE_meas, ← measureReal_def]
    rfl
  rw [h_lhs, h_prod_real, h_pre]

/-- Joint-probability factorization for quantized linear measurements under Gaussian signal
perturbation: when `w ~ N(0, I_N)` and `n ~ N(0, σ² I_M)` are independent, `A` is row-orthogonal
(`IsRowOrthogonal A`), and every coordinate has positive effective noise variance
`0 < σ² + β² ‖a_m‖₂²` (covering both `σ ≠ 0` and noiseless `σ = 0` with `β ≠ 0` and nonzero rows),
the joint quantization event probability `ℙ(∀ m, l_m ≤ (A (x̃ + β w) + n)_m < u_m)` factorizes
as `quantizedPseudoLikelihood β σ l u A x̃`. -/
theorem quantizedJointProb_eq_pseudoLikelihood {Ω M N : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N]
    (β : ℝ) {σ : ℝ} {l u : M → EReal} (hlu : ∀ m, l m < u m)
    {A : Matrix M N ℝ} (hA : IsRowOrthogonal A)
    (hvar : ∀ m, 0 < effectiveNoiseVar β σ (rowVec A m))
    {w : Ω → EuclideanSpace ℝ N} {n : Ω → EuclideanSpace ℝ M}
    (hw : HasLaw w (stdGaussian (EuclideanSpace ℝ N)) P)
    (hn : HasLaw n (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix M M ℝ))) P)
    (hindep : w ⟂ᵢ[P] n) (xTilde : EuclideanSpace ℝ N) :
    P.real {ω | ∀ m, l m ≤ ((A.toEuclideanLin (perturbedSignal xTilde β w ω) + n ω) m : EReal) ∧
        ((A.toEuclideanLin (perturbedSignal xTilde β w ω) + n ω) m : EReal) < u m} =
      quantizedPseudoLikelihood β σ l u A xTilde := by
  let f : M → Ω → ℝ := fun m ω ↦ effectiveNoise β A w n ω m
  let S : ∀ m : M, Set ℝ := fun m ↦
    {ε : ℝ | l m ≤ (((A.toEuclideanLin xTilde) m + ε : ℝ) : EReal) ∧
      (((A.toEuclideanLin xTilde) m + ε : ℝ) : EReal) < u m}
  have hS_meas : ∀ m : M, MeasurableSet (S m) := by
    intro m
    change MeasurableSet {ε : ℝ | l m ≤ (((A.toEuclideanLin xTilde) m + ε : ℝ) : EReal) ∧
      (((A.toEuclideanLin xTilde) m + ε : ℝ) : EReal) < u m}
    have hcont : Continuous (fun ε : ℝ ↦ (((A.toEuclideanLin xTilde) m + ε : ℝ) : EReal)) :=
      continuous_coe_real_ereal.comp (continuous_const_add _)
    exact (measurableSet_le measurable_const hcont.measurable).inter
      (measurableSet_lt hcont.measurable measurable_const)
  have hset_eq :
      {ω | ∀ m, l m ≤ ((A.toEuclideanLin (perturbedSignal xTilde β w ω) + n ω) m : EReal) ∧
        ((A.toEuclideanLin (perturbedSignal xTilde β w ω) + n ω) m : EReal) < u m} =
        ⋂ m : M, (f m) ⁻¹' (S m) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, f, S]
    refine forall_congr' fun m ↦ ?_
    have hdec := congrArg (fun v : EuclideanSpace ℝ M ↦ v m)
      (effectiveNoise_decomposition xTilde β A w n ω)
    change (A.toEuclideanLin (perturbedSignal xTilde β w ω) + n ω) m =
      (A.toEuclideanLin xTilde) m + effectiveNoise β A w n ω m at hdec
    rw [hdec]
  have hind := effectiveNoise_coord_iIndepFun β σ hA hw hn hindep
  have hmeas_inter := hind.meas_iInter
    (fun m ↦ ⟨S m, hS_meas m, rfl⟩)
  have hcoord : ∀ m : M,
      P.real ((f m) ⁻¹' (S m)) = quantizedBinProb β σ (l m) (u m) (rowVec A m) xTilde := by
    intro m
    have hlaw := effectiveNoise_coord_hasLaw β σ A hw hn hindep m
    have hpre : P ((f m) ⁻¹' (S m)) =
        gaussianReal 0 (effectiveNoiseVarNNReal β σ (rowVec A m)) (S m) := by
      rw [← hlaw.map_eq, Measure.map_apply_of_aemeasurable hlaw.aemeasurable (hS_meas m)]
    rw [measureReal_def, hpre, ← measureReal_def]
    have hS_eq : S m = {ε : ℝ | l m ≤ ((⟪rowVec A m, xTilde⟫ + ε : ℝ) : EReal) ∧
        ((⟪rowVec A m, xTilde⟫ + ε : ℝ) : EReal) < u m} := by
      ext ε
      simp [S, inner_rowVec_eq_toEuclideanLin]
    have hs_pos := effectiveNoiseStd_pos_of_var_pos (hvar m)
    have hv_eq : effectiveNoiseVarNNReal β σ (rowVec A m) =
        ⟨(effectiveNoiseStd β σ (rowVec A m)) ^ 2, sq_nonneg _⟩ :=
      Subtype.ext ((coe_effectiveNoiseVarNNReal β σ (rowVec A m)).trans
        (effectiveNoiseStd_sq β σ (rowVec A m)).symm)
    rw [hS_eq, hv_eq, gaussianIntervalProb_eq_cdf_sub (hlu m) hs_pos, quantizedBinProb_def,
      inner_rowVec_eq_toEuclideanLin]
  rw [hset_eq, measureReal_def, hmeas_inter, ENNReal.toReal_prod, quantizedPseudoLikelihood_def]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  rw [← measureReal_def, hcoord m]

/-- Appendix A eq. (19) integral factorization under Assumptions 1 and 2:
for `β ≠ 0`, `IsRowOrthogonal A`, positive effective noise variances, `l_m < u_m`, and a
normalized conditional prior `pCond` satisfying `IsUninformativePrior pCond β xTilde`,
`∫ x, p(y ∣ x) p(x ∣ x̃) dx = quantizedPseudoLikelihood β σ l u A x̃`. -/
theorem quantizedCondLikelihood_integral_eq_pseudoLikelihood {M N : Type*} [Fintype M] [Fintype N]
    [DecidableEq M] [DecidableEq N] {β : ℝ} (hβ : β ≠ 0) {σ : ℝ} {l u : M → EReal}
    (hlu : ∀ m, l m < u m) {A : Matrix M N ℝ} (hA : IsRowOrthogonal A)
    (hvar : ∀ m, 0 < effectiveNoiseVar β σ (rowVec A m))
    {pCond : EuclideanSpace ℝ N → ℝ} {xTilde : EuclideanSpace ℝ N}
    (hpri : IsUninformativePrior pCond β xTilde)
    (hint : ∫ x : EuclideanSpace ℝ N, pCond x ∂(volume : Measure (EuclideanSpace ℝ N)) = 1) :
    ∫ x : EuclideanSpace ℝ N, quantizedCondLikelihood σ l u A x * pCond x
        ∂(volume : Measure (EuclideanSpace ℝ N)) =
      quantizedPseudoLikelihood β σ l u A xTilde := by
  let μW := stdGaussian (EuclideanSpace ℝ N)
  let μN := multivariateGaussian (0 : EuclideanSpace ℝ M) (σ ^ 2 • (1 : Matrix M M ℝ))
  let P := μW.prod μN
  have hw : HasLaw (Prod.fst : EuclideanSpace ℝ N × EuclideanSpace ℝ M → EuclideanSpace ℝ N)
      μW P :=
    ⟨measurable_fst.aemeasurable, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  have hn : HasLaw (Prod.snd : EuclideanSpace ℝ N × EuclideanSpace ℝ M → EuclideanSpace ℝ M)
      μN P :=
    ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
  have hindep :
      (Prod.fst : EuclideanSpace ℝ N × EuclideanSpace ℝ M → EuclideanSpace ℝ N) ⟂ᵢ[P] Prod.snd :=
    (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable).mpr (by
        rw [Measure.map_id', Measure.map_fst_prod, Measure.map_snd_prod, measure_univ,
          measure_univ, one_smul, one_smul])
  rw [quantizedJointProb_eq_integral_of_uninformativePrior hβ hw hn hindep hpri hint,
    quantizedJointProb_eq_pseudoLikelihood β hlu hA hvar hw hn hindep xTilde]

/-- Gradient witness for `quantizedPseudoLikelihood`:
`HasGradientAt (fun x ↦ Real.log (quantizedPseudoLikelihood β σ l u A x)) (Aᵀ G) x̃`. -/
theorem hasGradientAt_log_quantizedPseudoLikelihood {M N : Type*} [Fintype M] [Fintype N]
    [DecidableEq M] (β : ℝ) {σ : ℝ} {l u : M → EReal} (hlu : ∀ m, l m < u m)
    (A : Matrix M N ℝ) (hvar : ∀ m, 0 < effectiveNoiseVar β σ (rowVec A m))
    (xTilde : EuclideanSpace ℝ N) :
    HasGradientAt (fun x ↦ Real.log (quantizedPseudoLikelihood β σ l u A x))
      (Aᵀ.toEuclideanLin (quantizedScoreVec β σ l u A xTilde)) xTilde := by
  have hlog_eq : (fun x ↦ Real.log (quantizedPseudoLikelihood β σ l u A x)) =
      ∑ m : M, fun x ↦ Real.log (quantizedBinProb β σ (l m) (u m) (rowVec A m) x) := by
    funext x
    rw [Finset.sum_apply, quantizedPseudoLikelihood_def,
      Real.log_prod fun m _ ↦ (quantizedBinProb_pos β (hlu m) (rowVec A m) (hvar m) x).ne']
  rw [hasGradientAt_iff_hasFDerivAt, hlog_eq, ← sum_smul_rowVec_eq_transpose, map_sum]
  exact HasFDerivAt.sum fun m _ ↦
    (hasGradientAt_log_quantizedBinProb β (hlu m) (rowVec A m) (hvar m) xTilde).hasFDerivAt

/-- Closed-form gradient of the factorized pseudo-likelihood:
`∇_{x̃} log p_{β_t}(y ∣ x̃) = Aᵀ G(β_t, y, A, x̃)`. -/
theorem gradient_log_quantizedPseudoLikelihood {M N : Type*} [Fintype M] [Fintype N]
    [DecidableEq M] (β : ℝ) {σ : ℝ} {l u : M → EReal} (hlu : ∀ m, l m < u m)
    (A : Matrix M N ℝ) (hvar : ∀ m, 0 < effectiveNoiseVar β σ (rowVec A m))
    (xTilde : EuclideanSpace ℝ N) :
    gradient (fun x ↦ Real.log (quantizedPseudoLikelihood β σ l u A x)) xTilde =
      Aᵀ.toEuclideanLin (quantizedScoreVec β σ l u A xTilde) :=
  (hasGradientAt_log_quantizedPseudoLikelihood β hlu A hvar xTilde).gradient

/-- Noise-perturbed pseudo-likelihood score gradient formula: when `w ~ N(0, I_N)` and
`n ~ N(0, σ² I_M)` are independent, `A` is row-orthogonal (`IsRowOrthogonal A`), and every
coordinate has positive effective noise variance `0 < σ² + β² ‖a_m‖₂²`, the log joint quantization
probability `log ℙ(∀ m, l_m ≤ (A (x + β w) + n)_m < u_m)` has gradient `Aᵀ G(β, y, A, x̃)` at
`x̃`. -/
theorem theorem_noise_likelihood_score {Ω M N : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N]
    (β : ℝ) {σ : ℝ} {l u : M → EReal} (hlu : ∀ m, l m < u m)
    {A : Matrix M N ℝ} (hA : IsRowOrthogonal A)
    (hvar : ∀ m, 0 < effectiveNoiseVar β σ (rowVec A m))
    {w : Ω → EuclideanSpace ℝ N} {n : Ω → EuclideanSpace ℝ M}
    (hw : HasLaw w (stdGaussian (EuclideanSpace ℝ N)) P)
    (hn : HasLaw n (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix M M ℝ))) P)
    (hindep : w ⟂ᵢ[P] n) (xTilde : EuclideanSpace ℝ N) :
    gradient (fun x ↦ Real.log (P.real {ω |
        ∀ m, l m ≤ ((A.toEuclideanLin (perturbedSignal x β w ω) + n ω) m : EReal) ∧
          ((A.toEuclideanLin (perturbedSignal x β w ω) + n ω) m : EReal) < u m})) xTilde =
      Aᵀ.toEuclideanLin (quantizedScoreVec β σ l u A xTilde) := by
  have hfun : (fun x : EuclideanSpace ℝ N ↦ Real.log (P.real {ω |
      ∀ m, l m ≤ ((A.toEuclideanLin (perturbedSignal x β w ω) + n ω) m : EReal) ∧
        ((A.toEuclideanLin (perturbedSignal x β w ω) + n ω) m : EReal) < u m})) =
      fun x ↦ Real.log (quantizedPseudoLikelihood β σ l u A x) := by
    funext x
    rw [quantizedJointProb_eq_pseudoLikelihood β hlu hA hvar hw hn hindep x]
  rw [hfun]
  exact gradient_log_quantizedPseudoLikelihood β hlu A hvar xTilde

/-- Noise-perturbed pseudo-likelihood score gradient formula stated directly in terms of a
memoryless scalar quantizer `Q : ScalarQuantizer α` and quantized measurement vector `y : M → α`
satisfying `Q.lower (y m) < Q.upper (y m)`. -/
theorem theorem_noise_likelihood_score_quantizer {Ω M N α : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N]
    (β : ℝ) {σ : ℝ} (Q : ScalarQuantizer α) (y : M → α)
    (hlu : ∀ m, Q.lower (y m) < Q.upper (y m))
    {A : Matrix M N ℝ} (hA : IsRowOrthogonal A)
    (hvar : ∀ m, 0 < effectiveNoiseVar β σ (rowVec A m))
    {w : Ω → EuclideanSpace ℝ N} {n : Ω → EuclideanSpace ℝ M}
    (hw : HasLaw w (stdGaussian (EuclideanSpace ℝ N)) P)
    (hn : HasLaw n (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix M M ℝ))) P)
    (hindep : w ⟂ᵢ[P] n) (xTilde : EuclideanSpace ℝ N) :
    gradient (fun x ↦ Real.log (P.real {ω |
        Q.quantizesVec (A.toEuclideanLin (perturbedSignal x β w ω) + n ω) y})) xTilde =
      Aᵀ.toEuclideanLin
        (quantizedScoreVec β σ (fun m ↦ Q.lower (y m)) (fun m ↦ Q.upper (y m)) A xTilde) := by
  have hset : ∀ x : EuclideanSpace ℝ N,
      {ω | Q.quantizesVec (A.toEuclideanLin (perturbedSignal x β w ω) + n ω) y} =
        {ω | ∀ m, Q.lower (y m) ≤
            ((A.toEuclideanLin (perturbedSignal x β w ω) + n ω) m : EReal) ∧
          ((A.toEuclideanLin (perturbedSignal x β w ω) + n ω) m : EReal) <
            Q.upper (y m)} := by
    intro x
    ext ω
    simp [ScalarQuantizer.quantizesVec_def, ScalarQuantizer.quantizesTo_def]
  simp_rw [hset]
  exact theorem_noise_likelihood_score β hlu hA hvar hw hn hindep xTilde

/-- Noise-perturbed pseudo-likelihood score gradient via Appendix A eq. (19) marginalization:
for any normalized family of conditional prior densities `pCond` satisfying Assumption 1
(`IsUninformativePrior (pCond x') β x'`) with `β ≠ 0`, row-orthogonal `A`, positive effective
noise variances, and `l_m < u_m`,
`∇_{x̃} log (∫ p(y ∣ x) p(x ∣ x̃) dx) = Aᵀ G(β, y, A, x̃)`. -/
theorem theorem_noise_likelihood_score_of_uninformativePrior {M N : Type*} [Fintype M] [Fintype N]
    [DecidableEq M] [DecidableEq N] {β : ℝ} (hβ : β ≠ 0) {σ : ℝ} {l u : M → EReal}
    (hlu : ∀ m, l m < u m) {A : Matrix M N ℝ} (hA : IsRowOrthogonal A)
    (hvar : ∀ m, 0 < effectiveNoiseVar β σ (rowVec A m))
    (pCond : EuclideanSpace ℝ N → EuclideanSpace ℝ N → ℝ)
    (hpri : ∀ x', IsUninformativePrior (pCond x') β x')
    (hint : ∀ x', ∫ x : EuclideanSpace ℝ N, pCond x' x ∂(volume : Measure (EuclideanSpace ℝ N)) = 1)
    (xTilde : EuclideanSpace ℝ N) :
    gradient (fun x' ↦ Real.log (∫ x : EuclideanSpace ℝ N,
        quantizedCondLikelihood σ l u A x * pCond x' x
          ∂(volume : Measure (EuclideanSpace ℝ N)))) xTilde =
      Aᵀ.toEuclideanLin (quantizedScoreVec β σ l u A xTilde) := by
  have hfun : (fun x' : EuclideanSpace ℝ N ↦ Real.log (∫ x : EuclideanSpace ℝ N,
      quantizedCondLikelihood σ l u A x * pCond x' x ∂(volume : Measure (EuclideanSpace ℝ N)))) =
      fun x' ↦ Real.log (quantizedPseudoLikelihood β σ l u A x') := by
    funext x'
    rw [quantizedCondLikelihood_integral_eq_pseudoLikelihood hβ hlu hA hvar (hpri x') (hint x')]
  rw [hfun]
  exact gradient_log_quantizedPseudoLikelihood β hlu A hvar xTilde

end QuantizedScore

section OneBitCorollary

/-- Standardized linear predictor `z̃_m = (a_m^T x̃) / √(σ² + β² ‖a_m‖₂²)` for 1-bit
quantization. -/
noncomputable def oneBitZScore {N : Type*} [Fintype N] (β σ : ℝ)
    (a xTilde : EuclideanSpace ℝ N) : ℝ :=
  ⟪a, xTilde⟫ / effectiveNoiseStd β σ a

/-- `m`-th coordinate of the 1-bit noise-perturbed pseudo-likelihood score vector:
`[(1 + y_m) / (2 Φ(z̃_m)) - (1 - y_m) / (2 (1 - Φ(z̃_m)))] exp(-z̃_m² / 2) /
√(2π (σ² + β² ‖a_m‖₂²))`. -/
noncomputable def oneBitScoreCoord {N : Type*} [Fintype N] (β σ : ℝ) (y : SignBit)
    (a xTilde : EuclideanSpace ℝ N) : ℝ :=
  let zTilde := oneBitZScore β σ a xTilde
  let phi := stdNormCDF (zTilde : EReal)
  ((1 + y.toReal) / (2 * phi) - (1 - y.toReal) / (2 * (1 - phi))) *
    (Real.exp (-zTilde ^ 2 / 2) / Real.sqrt (2 * π * effectiveNoiseVar β σ a))

/-- 1-bit noise-perturbed pseudo-likelihood score vector `G(β, y, A, x̃) ∈ ℝ^M`. -/
noncomputable def oneBitScoreVec {M N : Type*} [Fintype N]
    (β σ : ℝ) (y : M → SignBit) (A : Matrix M N ℝ)
    (xTilde : EuclideanSpace ℝ N) : EuclideanSpace ℝ M :=
  WithLp.toLp 2 fun m ↦ oneBitScoreCoord β σ (y m) (rowVec A m) xTilde

@[simp]
theorem oneBitScoreVec_apply {M N : Type*} [Fintype N]
    (β σ : ℝ) (y : M → SignBit) (A : Matrix M N ℝ)
    (xTilde : EuclideanSpace ℝ N) (m : M) :
    oneBitScoreVec β σ y A xTilde m = oneBitScoreCoord β σ (y m) (rowVec A m) xTilde := by
  rfl

/-- Equivalence of `quantizedScoreCoord` specialized to `signQuantizer` and `oneBitScoreCoord`. -/
theorem quantizedScoreCoord_signQuantizer_eq {N : Type*} [Fintype N]
    (β : ℝ) {σ : ℝ} (y : SignBit) (a : EuclideanSpace ℝ N)
    (hvar : 0 < effectiveNoiseVar β σ a) (xTilde : EuclideanSpace ℝ N) :
    quantizedScoreCoord β σ (signQuantizer.lower y) (signQuantizer.upper y) a xTilde =
      oneBitScoreCoord β σ y a xTilde := by
  have hs := effectiveNoiseStd_pos_of_var_pos hvar
  have hsqrt : Real.sqrt (2 * π * effectiveNoiseVar β σ a) =
      Real.sqrt (2 * π) * effectiveNoiseStd β σ a := by
    rw [effectiveNoiseStd_def, Real.sqrt_mul (by positivity)]
  set zTilde := oneBitZScore β σ a xTilde
  have hz : (⟪a, xTilde⟫ - 0) / effectiveNoiseStd β σ a = zTilde := by
    simp [oneBitZScore, zTilde]
  have hphi_pos : stdNormCDF (zTilde : EReal) ≠ 0 := (stdNormCDF_coe_pos zTilde).ne'
  have hphi_ne_one : 1 - stdNormCDF (zTilde : EReal) ≠ 0 := by
    linarith [stdNormCDF_coe_lt_one zTilde]
  have hc_ne : Real.sqrt (2 * π) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hs_ne : effectiveNoiseStd β σ a ≠ 0 := hs.ne'
  cases y
  · simp only [quantizedScoreCoord, oneBitScoreCoord, signQuantizer_lower_neg,
      signQuantizer_upper_neg, uTilde_coe, lTilde_bot, hz, zTilde, extendedExpNegHalfSq_coe,
      extendedExpNegHalfSq_top, SignBit.toReal_neg,
      extendedGaussianIntegral_def, stdNormCDF_top, hsqrt]
    field_simp
    rw [show stdNormCDF ((oneBitZScore β σ a xTilde : ℝ) : EReal) - 1 =
      -(1 - stdNormCDF ((oneBitZScore β σ a xTilde : ℝ) : EReal)) by ring]
    field_simp
    ring
  · simp only [quantizedScoreCoord, oneBitScoreCoord, signQuantizer_lower_pos,
      signQuantizer_upper_pos, uTilde_top, lTilde_coe, hz, zTilde, extendedExpNegHalfSq_coe,
      extendedExpNegHalfSq_bot, SignBit.toReal_pos,
      extendedGaussianIntegral_def, stdNormCDF_bot, hsqrt]
    field_simp
    ring

/-- Closed-form noise-perturbed pseudo-likelihood score for 1-bit sign measurements: when
`w ~ N(0, I_N)` and `n ~ N(0, σ² I_M)` are independent, `A` is row-orthogonal (`IsRowOrthogonal A`),
and every coordinate has positive effective noise variance `0 < σ² + β² ‖a_m‖₂²`, the gradient of
`log ℙ(signQuantizer.quantizesVec (A (x + β w) + n) y)` equals `Aᵀ G(β, y, A, x̃)` with entries
in terms of `Φ(z̃_m)`. -/
theorem corollary_noise_likelihood_score_1bit {Ω M N : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N]
    (β : ℝ) {σ : ℝ} (y : M → SignBit)
    {A : Matrix M N ℝ} (hA : IsRowOrthogonal A)
    (hvar : ∀ m, 0 < effectiveNoiseVar β σ (rowVec A m))
    {w : Ω → EuclideanSpace ℝ N} {n : Ω → EuclideanSpace ℝ M}
    (hw : HasLaw w (stdGaussian (EuclideanSpace ℝ N)) P)
    (hn : HasLaw n (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix M M ℝ))) P)
    (hindep : w ⟂ᵢ[P] n) (xTilde : EuclideanSpace ℝ N) :
    gradient (fun x ↦ Real.log (P.real {ω |
        signQuantizer.quantizesVec (A.toEuclideanLin (perturbedSignal x β w ω) + n ω) y}))
        xTilde =
      Aᵀ.toEuclideanLin (oneBitScoreVec β σ y A xTilde) := by
  have hlu : ∀ m : M, signQuantizer.lower (y m) < signQuantizer.upper (y m) := by
    intro m
    cases y m
    · simp
    · simp
  rw [theorem_noise_likelihood_score_quantizer β signQuantizer y hlu hA hvar hw hn hindep xTilde]
  congr 1
  ext m
  exact quantizedScoreCoord_signQuantizer_eq β (y m) (rowVec A m) (hvar m) xTilde

end OneBitCorollary

section LinearCorollary

/-- Unquantized linear noise-perturbed pseudo-likelihood density
`p_β(y ∣ x̃) = N(y; A x̃, σ² I_M + β² A Aᵀ)`. -/
noncomputable def linearPseudoLikelihood {M N : Type*} [Fintype M] [Fintype N]
    [DecidableEq M] [DecidableEq N] (β σ : ℝ) (y : EuclideanSpace ℝ M)
    (A : Matrix M N ℝ) (xTilde : EuclideanSpace ℝ N) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal (A.toEuclideanLin xTilde)
    (effectiveNoiseCov β σ A) y

/-- Unfolding lemma for `linearPseudoLikelihood`. -/
theorem linearPseudoLikelihood_def {M N : Type*} [Fintype M] [Fintype N]
    [DecidableEq M] [DecidableEq N] (β σ : ℝ) (y : EuclideanSpace ℝ M)
    (A : Matrix M N ℝ) (xTilde : EuclideanSpace ℝ N) :
    linearPseudoLikelihood β σ y A xTilde =
      TauCeti.Probability.multivariateGaussianPDFReal (A.toEuclideanLin xTilde)
        (effectiveNoiseCov β σ A) y := by
  rfl

/-- Diagonal-case linear pseudo-likelihood score vector `G_linear(β, y, A, x̃)` with `m`-th entry
`(y_m - a_m^T x̃) / (σ² + β² ‖a_m‖₂²)`. -/
noncomputable def linearDiagScoreVec {M N : Type*} [Fintype N] [DecidableEq N]
    (β σ : ℝ) (y : EuclideanSpace ℝ M) (A : Matrix M N ℝ)
    (xTilde : EuclideanSpace ℝ N) : EuclideanSpace ℝ M :=
  WithLp.toLp 2 fun m ↦
    (y m - (A.toEuclideanLin xTilde) m) / effectiveNoiseVar β σ (rowVec A m)

@[simp]
theorem linearDiagScoreVec_apply {M N : Type*} [Fintype N] [DecidableEq N]
    (β σ : ℝ) (y : EuclideanSpace ℝ M) (A : Matrix M N ℝ)
    (xTilde : EuclideanSpace ℝ N) (m : M) :
    linearDiagScoreVec β σ y A xTilde m =
      (y m - (A.toEuclideanLin xTilde) m) / effectiveNoiseVar β σ (rowVec A m) := by
  rfl

/-- Unquantized linear noise-perturbed pseudo-likelihood score for general sensing matrices `A`:
whenever `σ² I_M + β² A Aᵀ` is positive definite (covering `σ ≠ 0` and noiseless full-row-rank
`σ = 0` with `β ≠ 0`), the gradient of the log linear noise-perturbed pseudo-likelihood at `x̃` is
`Aᵀ (σ² I_M + β² A Aᵀ)⁻¹ (y - A x̃)`. -/
theorem corollary_noise_likelihood_score_linear {M N : Type*} [Fintype M] [Fintype N]
    [DecidableEq M] [DecidableEq N] (β : ℝ) {σ : ℝ}
    (y : EuclideanSpace ℝ M) (A : Matrix M N ℝ)
    (hcov : (effectiveNoiseCov β σ A).PosDef) (xTilde : EuclideanSpace ℝ N) :
    gradient (fun x ↦ Real.log (linearPseudoLikelihood β σ y A x)) xTilde =
      Aᵀ.toEuclideanLin
        ((effectiveNoiseCov β σ A)⁻¹.toEuclideanLin (y - A.toEuclideanLin xTilde)) := by
  let covMat := effectiveNoiseCov β σ A
  have hdet : 0 < covMat.det := hcov.det_pos
  have hsymm : covMat⁻¹.IsHermitian := hcov.inv.1
  let L : EuclideanSpace ℝ N →L[ℝ] EuclideanSpace ℝ M := A.toEuclideanLin.toContinuousLinearMap
  let B : EuclideanSpace ℝ M →L[ℝ] EuclideanSpace ℝ M :=
    covMat⁻¹.toEuclideanLin.toContinuousLinearMap
  have hB_symm : ∀ u v : EuclideanSpace ℝ M, ⟪u, B v⟫ = ⟪B u, v⟫ := by
    intro u v
    simp only [B, LinearMap.coe_toContinuousLinearMap', PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial]
    change ∑ i, (covMat⁻¹ *ᵥ v.ofLp) i * u.ofLp i = ∑ i, v.ofLp i * (covMat⁻¹ *ᵥ u.ofLp) i
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : covMat⁻¹ i j = covMat⁻¹ j i := by
      have h := congrFun (congrFun hsymm i) j
      simpa using h.symm
    rw [hij]
    ring
  have hquad : ∀ u₀ : EuclideanSpace ℝ M,
      HasFDerivAt (fun u : EuclideanSpace ℝ M ↦ ⟪u, B u⟫)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ M) ((2 : ℝ) • B u₀)) u₀ := by
    intro u₀
    have hcomp := (hasFDerivAt_id u₀).inner ℝ (B.hasFDerivAt (x := u₀))
    refine hcomp.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, id_eq, fderivInnerCLM_apply,
      InnerProductSpace.toDual_apply_apply, two_smul, inner_add_left]
    rw [real_inner_comm (B u₀) v, hB_symm u₀ v]
  have hu : HasFDerivAt (fun x : EuclideanSpace ℝ N ↦ y - L x) (-L) xTilde := by
    simpa using (L.hasFDerivAt (x := xTilde)).const_sub y
  have hquad_x := (hquad (y - L xTilde)).comp xTilde hu
  let c₀ : ℝ := Real.log ((2 * π) ^ (-(Fintype.card M : ℝ) / 2) * covMat.det ^ (-(1 : ℝ) / 2))
  have hlog_eq : (fun x : EuclideanSpace ℝ N ↦ Real.log (linearPseudoLikelihood β σ y A x)) =
      fun x ↦ c₀ + (-(1 / 2 : ℝ)) * ⟪y - L x, B (y - L x)⟫ := by
    funext x
    rw [linearPseudoLikelihood_def, TauCeti.Probability.multivariateGaussianPDFReal_def]
    have h1 : 0 < (2 * π) ^ (-(Fintype.card M : ℝ) / 2) * covMat.det ^ (-(1 : ℝ) / 2) := by
      positivity
    rw [Real.log_mul h1.ne' (Real.exp_pos _).ne', Real.log_exp]
    dsimp [c₀, L, B, covMat]
    ring
  have hfderiv : HasFDerivAt
      (fun x : EuclideanSpace ℝ N ↦ Real.log (linearPseudoLikelihood β σ y A x))
      ((-(1 / 2 : ℝ)) • ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ M)
        ((2 : ℝ) • B (y - L xTilde))).comp (-L))) xTilde := by
    rw [hlog_eq]
    exact (hquad_x.const_mul (-(1 / 2 : ℝ))).const_add c₀
  have hgrad : HasGradientAt
      (fun x : EuclideanSpace ℝ N ↦ Real.log (linearPseudoLikelihood β σ y A x))
      (Aᵀ.toEuclideanLin (covMat⁻¹.toEuclideanLin (y - A.toEuclideanLin xTilde))) xTilde := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hfderiv using 1
    ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      FunLike.coe_neg, Pi.neg_apply, InnerProductSpace.toDual_apply_apply,
      inner_smul_left, inner_neg_right, conj_trivial, smul_eq_mul, L, B,
      LinearMap.coe_toContinuousLinearMap']
    have hadj : ⟪covMat⁻¹.toEuclideanLin (y - A.toEuclideanLin xTilde), A.toEuclideanLin v⟫ =
        ⟪Aᵀ.toEuclideanLin (covMat⁻¹.toEuclideanLin (y - A.toEuclideanLin xTilde)), v⟫ := by
      let u : M → ℝ := covMat⁻¹ *ᵥ (y - A.toEuclideanLin xTilde).ofLp
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      change ∑ m, (A *ᵥ v.ofLp) m * u m = ∑ n, v.ofLp n * (Aᵀ *ᵥ u) n
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul,
        Matrix.transpose_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      ring
    rw [hadj]
    ring
  exact hgrad.gradient

/-- Diagonal simplification of the unquantized linear pseudo-likelihood score: when `A` is
row-orthogonal (`IsRowOrthogonal A`) and every coordinate has positive effective noise variance
`0 < σ² + β² ‖a_m‖₂²`, the score equals `Aᵀ G_linear(β, y, A, x̃)` with entries
`(y_m - a_m^T x̃) / (σ² + β² ‖a_m‖₂²)`. -/
theorem corollary_noise_likelihood_score_linear_diag {M N : Type*} [Fintype M] [Fintype N]
    [DecidableEq M] [DecidableEq N] (β : ℝ) {σ : ℝ}
    (y : EuclideanSpace ℝ M) {A : Matrix M N ℝ} (hA : IsRowOrthogonal A)
    (hvar : ∀ m, 0 < effectiveNoiseVar β σ (rowVec A m))
    (xTilde : EuclideanSpace ℝ N) :
    gradient (fun x ↦ Real.log (linearPseudoLikelihood β σ y A x)) xTilde =
      Aᵀ.toEuclideanLin (linearDiagScoreVec β σ y A xTilde) := by
  have hcov : (effectiveNoiseCov β σ A).PosDef := hA.effectiveNoiseCov_posDef_of_var_pos hvar
  rw [corollary_noise_likelihood_score_linear β y A hcov xTilde,
    hA.effectiveNoiseCov_inv_eq_diagonal hvar]
  congr 1
  ext m
  change (Matrix.diagonal (fun m ↦ (effectiveNoiseVar β σ (rowVec A m))⁻¹) *ᵥ
    (y - A.toEuclideanLin xTilde).ofLp) m = linearDiagScoreVec β σ y A xTilde m
  rw [Matrix.mulVec_diagonal, linearDiagScoreVec_apply]
  simp only [WithLp.ofLp_sub, Pi.sub_apply]
  ring

/-- Multivariate Gaussian law of unquantized linear measurements under Gaussian signal
perturbation: when `w ~ N(0, I_N)` and `n ~ N(0, σ² I_M)` are independent,
`y = A (x̃ + β w) + n` has law `N(A x̃, σ² I_M + β² A Aᵀ)`. -/
theorem linearMeasurement_hasLaw {Ω M N : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N]
    (β σ : ℝ) (A : Matrix M N ℝ)
    {w : Ω → EuclideanSpace ℝ N} {n : Ω → EuclideanSpace ℝ M}
    (hw : HasLaw w (stdGaussian (EuclideanSpace ℝ N)) P)
    (hn : HasLaw n (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix M M ℝ))) P)
    (hindep : w ⟂ᵢ[P] n) (xTilde : EuclideanSpace ℝ N) :
    HasLaw (fun ω ↦ A.toEuclideanLin (perturbedSignal xTilde β w ω) + n ω)
      (multivariateGaussian (A.toEuclideanLin xTilde) (effectiveNoiseCov β σ A)) P := by
  have heff := effectiveNoise_hasLaw β σ A hw hn hindep
  have hdec : (fun ω ↦ A.toEuclideanLin (perturbedSignal xTilde β w ω) + n ω) =
      fun ω ↦ A.toEuclideanLin xTilde + effectiveNoise β A w n ω :=
    funext fun ω ↦ effectiveNoise_decomposition xTilde β A w n ω
  have hshift : (multivariateGaussian (0 : EuclideanSpace ℝ M) (effectiveNoiseCov β σ A)).map
      (fun u ↦ A.toEuclideanLin xTilde + u) =
      multivariateGaussian (A.toEuclideanLin xTilde) (effectiveNoiseCov β σ A) := by
    have h := TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ M) (effectiveNoiseCov_posSemidef β σ A) (A.toEuclideanLin xTilde) 1
    simpa only [one_smul, smul_zero, add_zero, one_pow] using h
  refine ⟨((continuous_const_add _).measurable.comp_aemeasurable heff.aemeasurable).congr
    (Filter.Eventually.of_forall fun ω ↦ congrFun hdec.symm ω), ?_⟩
  rw [hdec]
  change P.map ((fun u ↦ A.toEuclideanLin xTilde + u) ∘ effectiveNoise β A w n) =
    multivariateGaussian (A.toEuclideanLin xTilde) (effectiveNoiseCov β σ A)
  rw [← AEMeasurable.map_map_of_aemeasurable (continuous_const_add _).aemeasurable
    heff.aemeasurable, heff.map_eq, hshift]

/-- Lebesgue density identification for unquantized linear measurements: whenever
`σ² I_M + β² A Aᵀ` is positive definite and `w ~ N(0, I_N)`, `n ~ N(0, σ² I_M)` are independent,
the PDF of `y = A (x̃ + β w) + n` agrees almost everywhere with
`ENNReal.ofReal ∘ linearPseudoLikelihood β σ · A x̃`. -/
theorem linearMeasurement_pdf_eq_pseudoLikelihood {Ω M N : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N]
    (β : ℝ) {σ : ℝ} (A : Matrix M N ℝ)
    (hcov : (effectiveNoiseCov β σ A).PosDef)
    {w : Ω → EuclideanSpace ℝ N} {n : Ω → EuclideanSpace ℝ M}
    (hw : HasLaw w (stdGaussian (EuclideanSpace ℝ N)) P)
    (hn : HasLaw n (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix M M ℝ))) P)
    (hindep : w ⟂ᵢ[P] n) (xTilde : EuclideanSpace ℝ N) :
    pdf (fun ω ↦ A.toEuclideanLin (perturbedSignal xTilde β w ω) + n ω) P =ᵐ[volume]
      fun y ↦ ENNReal.ofReal (linearPseudoLikelihood β σ y A xTilde) := by
  have hlaw := linearMeasurement_hasLaw β σ A hw hn hindep xTilde
  exact (TauCeti.Probability.pdf_eq_multivariateGaussianPDF_of_hasLaw_multivariateGaussian
    hcov hlaw).mono fun y hy ↦ by
    simpa [TauCeti.Probability.multivariateGaussianPDF_def, linearPseudoLikelihood_def] using hy

/-- Appendix A eq. (19) marginalization bridge for unquantized linear measurements under
Assumption 1 (`IsUninformativePrior`): for `β ≠ 0`, `σ ≠ 0`, and any normalized conditional prior
density `pCond` satisfying `IsUninformativePrior pCond β xTilde` with `∫ x, pCond x ∂volume = 1`,
`∫ x, N(y; A x, σ² I_M) pCond x dx = linearPseudoLikelihood β σ y A xTilde` for all `y`. -/
theorem linearCondLikelihood_integral_eq_pseudoLikelihood {M N : Type*} [Fintype M] [Fintype N]
    [DecidableEq M] [DecidableEq N] {β σ : ℝ} (hβ : β ≠ 0) (hσ : σ ≠ 0)
    (y : EuclideanSpace ℝ M) (A : Matrix M N ℝ) {pCond : EuclideanSpace ℝ N → ℝ}
    (xTilde : EuclideanSpace ℝ N) (hpri : IsUninformativePrior pCond β xTilde)
    (hint : ∫ x : EuclideanSpace ℝ N, pCond x ∂(volume : Measure (EuclideanSpace ℝ N)) = 1) :
    ∫ x : EuclideanSpace ℝ N,
        TauCeti.Probability.multivariateGaussianPDFReal (A.toEuclideanLin x)
          (σ ^ 2 • (1 : Matrix M M ℝ)) y * pCond x ∂(volume : Measure (EuclideanSpace ℝ N)) =
      linearPseudoLikelihood β σ y A xTilde := by
  let R : Matrix M M ℝ := σ ^ 2 • (1 : Matrix M M ℝ)
  let Pmat : Matrix N N ℝ := β ^ 2 • (1 : Matrix N N ℝ)
  have hR : R.PosDef := Matrix.PosDef.one.smul (sq_pos_of_ne_zero hσ)
  have hP : Pmat.PosDef := Matrix.PosDef.one.smul (sq_pos_of_ne_zero hβ)
  have hcov : (effectiveNoiseCov β σ A).PosDef := effectiveNoiseCov_posDef β hσ A
  have hp_eq : ∀ x : EuclideanSpace ℝ N,
      pCond x = TauCeti.Probability.multivariateGaussianPDFReal xTilde Pmat x :=
    isUninformativePrior_eq_gaussianPDF_of_integral_eq_one hβ xTilde hpri hint
  have hp_nonneg : ∀ x : EuclideanSpace ℝ N, 0 ≤ pCond x := fun x ↦ by
    rw [hp_eq x]
    exact TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _
  have hp_meas : Measurable pCond := by
    have hfun : pCond = TauCeti.Probability.multivariateGaussianPDFReal xTilde Pmat :=
      funext hp_eq
    rw [hfun]
    exact TauCeti.Probability.measurable_multivariateGaussianPDFReal xTilde Pmat
  have hp_int : Integrable pCond (volume : Measure (EuclideanSpace ℝ N)) := by
    refine ⟨hp_meas.aestronglyMeasurable, ?_⟩
    have hl : ∫⁻ x : EuclideanSpace ℝ N, ENNReal.ofReal ‖pCond x‖
        ∂(volume : Measure (EuclideanSpace ℝ N)) = 1 := by
      have h1 : (fun x : EuclideanSpace ℝ N ↦ ENNReal.ofReal ‖pCond x‖) =
          TauCeti.Probability.multivariateGaussianPDF xTilde Pmat := by
        funext x
        rw [Real.norm_eq_abs, abs_of_nonneg (hp_nonneg x), hp_eq x,
          TauCeti.Probability.multivariateGaussianPDF_def]
      rw [h1, ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
        ← TauCeti.Probability.multivariateGaussian_eq_withDensity hP xTilde, measure_univ]
    rw [hasFiniteIntegral_iff_norm, hl]
    exact ENNReal.one_lt_top
  let g : EuclideanSpace ℝ M → ℝ := fun y' ↦
    ∫ x : EuclideanSpace ℝ N,
      TauCeti.Probability.multivariateGaussianPDFReal (A.toEuclideanLin x) R y' * pCond x
        ∂(volume : Measure (EuclideanSpace ℝ N))
  let h : EuclideanSpace ℝ M → ℝ := fun y' ↦ linearPseudoLikelihood β σ y' A xTilde
  have hker_cont : Continuous (fun p : EuclideanSpace ℝ N × EuclideanSpace ℝ M ↦
      TauCeti.Probability.multivariateGaussianPDFReal (A.toEuclideanLin p.1) R p.2) := by
    have hfun : (fun p : EuclideanSpace ℝ N × EuclideanSpace ℝ M ↦
        TauCeti.Probability.multivariateGaussianPDFReal (A.toEuclideanLin p.1) R p.2) =
        fun p ↦ (2 * π) ^ (-(Fintype.card M : ℝ) / 2) * R.det ^ (-(1 : ℝ) / 2) *
          Real.exp (-⟪p.2 - A.toEuclideanLin p.1,
            R⁻¹.toEuclideanLin (p.2 - A.toEuclideanLin p.1)⟫ / 2) := by
      funext p
      rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    rw [hfun]
    fun_prop
  let C : ℝ := (2 * π) ^ (-(Fintype.card M : ℝ) / 2) * R.det ^ (-(1 : ℝ) / 2)
  have hC_nonneg : 0 ≤ C :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hR.det_pos.le _)
  have hker_le : ∀ (x : EuclideanSpace ℝ N) (y' : EuclideanSpace ℝ M),
      TauCeti.Probability.multivariateGaussianPDFReal (A.toEuclideanLin x) R y' ≤ C := by
    intro x y'
    have hquad_nn : 0 ≤ ⟪y' - A.toEuclideanLin x,
        R⁻¹.toEuclideanLin (y' - A.toEuclideanLin x)⟫ := by
      have hpsd := hR.inv.posSemidef.dotProduct_mulVec_nonneg (y' - A.toEuclideanLin x).ofLp
      have hdot : ⟪y' - A.toEuclideanLin x,
          R⁻¹.toEuclideanLin (y' - A.toEuclideanLin x)⟫ =
          dotProduct (y' - A.toEuclideanLin x).ofLp
            (R⁻¹ *ᵥ (y' - A.toEuclideanLin x).ofLp) := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact mul_comm _ _
      rw [hdot]
      exact hpsd
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    dsimp only [C]
    calc
      C * Real.exp (-⟪y' - A.toEuclideanLin x,
          R⁻¹.toEuclideanLin (y' - A.toEuclideanLin x)⟫ / 2)
        ≤ C * 1 := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith)) hC_nonneg
      _ = C := mul_one C
  have hg_cont : Continuous g := by
    refine continuous_of_dominated
      (F := fun y' x ↦ TauCeti.Probability.multivariateGaussianPDFReal (A.toEuclideanLin x) R y' *
        pCond x)
      (bound := fun x ↦ C * pCond x) ?_ ?_ (hp_int.const_mul C) ?_
    · intro y'
      exact (((hker_cont.comp (continuous_id.prodMk continuous_const)).measurable).mul
        hp_meas).aestronglyMeasurable
    · intro y'
      refine Filter.Eventually.of_forall fun x ↦ ?_
      have hker_nn : 0 ≤
          TauCeti.Probability.multivariateGaussianPDFReal (A.toEuclideanLin x) R y' :=
        TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hker_nn (hp_nonneg x))]
      exact mul_le_mul_of_nonneg_right (hker_le x y') (hp_nonneg x)
    · refine Filter.Eventually.of_forall fun x ↦ ?_
      exact (hker_cont.comp (continuous_const.prodMk continuous_id)).mul continuous_const
  have hh_cont : Continuous h := by
    have hfun : h = fun y' ↦ (2 * π) ^ (-(Fintype.card M : ℝ) / 2) *
        (effectiveNoiseCov β σ A).det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪y' - A.toEuclideanLin xTilde,
          (effectiveNoiseCov β σ A)⁻¹.toEuclideanLin (y' - A.toEuclideanLin xTilde)⟫ / 2) := by
      funext y'
      rw [show h y' = linearPseudoLikelihood β σ y' A xTilde from rfl,
        linearPseudoLikelihood_def, TauCeti.Probability.multivariateGaussianPDFReal_def]
    rw [hfun]
    fun_prop
  have hg_meas : Measurable g := hg_cont.measurable
  have hh_meas : Measurable h := hh_cont.measurable
  have hwith_eq :
      (volume : Measure (EuclideanSpace ℝ M)).withDensity (fun y' ↦ ENNReal.ofReal (g y')) =
        (volume : Measure (EuclideanSpace ℝ M)).withDensity (fun y' ↦ ENNReal.ofReal (h y')) := by
    ext s hs
    rw [withDensity_apply _ hs, withDensity_apply _ hs]
    let μW := stdGaussian (EuclideanSpace ℝ N)
    let μX : Measure (EuclideanSpace ℝ N) := multivariateGaussian xTilde Pmat
    let μN : Measure (EuclideanSpace ℝ M) := multivariateGaussian (0 : EuclideanSpace ℝ M) R
    let P := μW.prod μN
    have hw : HasLaw (Prod.fst : EuclideanSpace ℝ N × EuclideanSpace ℝ M → EuclideanSpace ℝ N)
        μW P :=
      ⟨measurable_fst.aemeasurable, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
    have hn : HasLaw (Prod.snd : EuclideanSpace ℝ N × EuclideanSpace ℝ M → EuclideanSpace ℝ M)
        μN P :=
      ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
    have hindep :
        (Prod.fst : EuclideanSpace ℝ N × EuclideanSpace ℝ M → EuclideanSpace ℝ N) ⟂ᵢ[P] Prod.snd :=
      (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
        measurable_snd.aemeasurable).mpr (by
          rw [Measure.map_id', Measure.map_fst_prod, Measure.map_snd_prod, measure_univ,
            measure_univ, one_smul, one_smul])
    have hlaw_y := linearMeasurement_hasLaw β σ A hw hn hindep xTilde
    have h_rhs_prob :
        P {ω | A.toEuclideanLin (perturbedSignal xTilde β Prod.fst ω) + Prod.snd ω ∈ s} =
          ∫⁻ y' in s, ENNReal.ofReal (h y') ∂volume := by
      have hmeas_set :
          P {ω | A.toEuclideanLin (perturbedSignal xTilde β Prod.fst ω) + Prod.snd ω ∈ s} =
            (multivariateGaussian (A.toEuclideanLin xTilde) (effectiveNoiseCov β σ A)) s := by
        rw [← hlaw_y.map_eq, Measure.map_apply_of_aemeasurable hlaw_y.aemeasurable hs]
        rfl
      rw [hmeas_set, TauCeti.Probability.multivariateGaussian_eq_withDensity hcov
        (A.toEuclideanLin xTilde), withDensity_apply _ hs,
        TauCeti.Probability.multivariateGaussianPDF_def]
      rfl
    have hX_cont : Continuous (fun z : EuclideanSpace ℝ N ↦ xTilde + β • z) := by fun_prop
    have hps : perturbedSignal xTilde β
        (Prod.fst : EuclideanSpace ℝ N × EuclideanSpace ℝ M → EuclideanSpace ℝ N) =
        (fun z : EuclideanSpace ℝ N ↦ xTilde + β • z) ∘ Prod.fst :=
      funext fun ω ↦ perturbedSignal_def xTilde β Prod.fst ω
    have hX_law : HasLaw (perturbedSignal xTilde β Prod.fst) μX P := by
      rw [hps]
      refine ⟨hX_cont.measurable.comp_aemeasurable hw.aemeasurable, ?_⟩
      rw [← AEMeasurable.map_map_of_aemeasurable hX_cont.aemeasurable hw.aemeasurable, hw.map_eq]
      dsimp only [μW]
      rw [← multivariateGaussian_zero_one]
      simpa [μX, Pmat] using TauCeti.Probability.map_add_smul_multivariateGaussian
        (0 : EuclideanSpace ℝ N) Matrix.PosSemidef.one xTilde β
    have hXn_indep : perturbedSignal xTilde β Prod.fst ⟂ᵢ[P] Prod.snd := by
      rw [hps]
      exact hindep.comp hX_cont.measurable measurable_id
    have hprod_law : HasLaw (fun ω ↦ (perturbedSignal xTilde β Prod.fst ω, Prod.snd ω))
        (μX.prod μN) P :=
      hXn_indep.hasLaw_prod hX_law hn
    let E : Set (EuclideanSpace ℝ N × EuclideanSpace ℝ M) :=
      {p | A.toEuclideanLin p.1 + p.2 ∈ s}
    have hE_meas : MeasurableSet E :=
      hs.preimage (by fun_prop : Continuous fun p : EuclideanSpace ℝ N × EuclideanSpace ℝ M ↦
        A.toEuclideanLin p.1 + p.2).measurable
    have h_lhs_prob :
        P {ω | A.toEuclideanLin (perturbedSignal xTilde β Prod.fst ω) + Prod.snd ω ∈ s} =
          ∫⁻ y' in s, ENNReal.ofReal (g y') ∂volume := by
      have h1 :
          P {ω | A.toEuclideanLin (perturbedSignal xTilde β Prod.fst ω) + Prod.snd ω ∈ s} =
            (μX.prod μN) E := by
        rw [← hprod_law.map_eq, Measure.map_apply_of_aemeasurable hprod_law.aemeasurable hE_meas]
        rfl
      have h_slice : ∀ x : EuclideanSpace ℝ N, μN (Prod.mk x ⁻¹' E) =
          ∫⁻ y' in s, ENNReal.ofReal
            (TauCeti.Probability.multivariateGaussianPDFReal (A.toEuclideanLin x) R y')
            ∂volume := by
        intro x
        have hshift : μN.map (fun n ↦ A.toEuclideanLin x + n) =
            multivariateGaussian (A.toEuclideanLin x) R := by
          simpa [μN] using TauCeti.Probability.map_add_smul_multivariateGaussian
            (0 : EuclideanSpace ℝ M) hR.posSemidef (A.toEuclideanLin x) 1
        have hpre : μN (Prod.mk x ⁻¹' E) =
            (multivariateGaussian (A.toEuclideanLin x) R) s := by
          rw [← hshift, Measure.map_apply (by fun_prop) hs]
          rfl
        rw [hpre, TauCeti.Probability.multivariateGaussian_eq_withDensity hR (A.toEuclideanLin x),
          withDensity_apply _ hs, TauCeti.Probability.multivariateGaussianPDF_def]
      have hp_enn_meas : Measurable (fun x : EuclideanSpace ℝ N ↦ ENNReal.ofReal (pCond x)) :=
        hp_meas.ennreal_ofReal
      have hμX_wd : μX = (volume : Measure (EuclideanSpace ℝ N)).withDensity
          (fun x ↦ ENNReal.ofReal (pCond x)) := by
        dsimp only [μX]
        rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hP xTilde]
        congr 1
        funext x
        rw [TauCeti.Probability.multivariateGaussianPDF_def, hp_eq x]
      have hinner_meas : Measurable (fun x : EuclideanSpace ℝ N ↦ ∫⁻ y' in s,
          ENNReal.ofReal
            (TauCeti.Probability.multivariateGaussianPDFReal (A.toEuclideanLin x) R y')
            ∂volume) :=
        Measurable.lintegral_prod_right' (hker_cont.measurable.ennreal_ofReal)
      have hjoint_meas : AEMeasurable (Function.uncurry fun x y' ↦
          ENNReal.ofReal
            (TauCeti.Probability.multivariateGaussianPDFReal (A.toEuclideanLin x) R y' *
              pCond x))
          ((volume : Measure (EuclideanSpace ℝ N)).prod (volume.restrict s)) :=
        ((hker_cont.measurable.mul (hp_meas.comp measurable_fst)).ennreal_ofReal).aemeasurable
      rw [h1, Measure.prod_apply hE_meas]
      simp_rw [h_slice]
      rw [hμX_wd, lintegral_withDensity_eq_lintegral_mul _ hp_enn_meas hinner_meas]
      simp only [Pi.mul_apply]
      have hmul_eq :
          ∫⁻ x : EuclideanSpace ℝ N, (ENNReal.ofReal (pCond x) *
              ∫⁻ y' in s, ENNReal.ofReal
                (TauCeti.Probability.multivariateGaussianPDFReal (A.toEuclideanLin x) R y')
                ∂volume) ∂volume =
            ∫⁻ x : EuclideanSpace ℝ N, ∫⁻ y' in s,
              ENNReal.ofReal
                (TauCeti.Probability.multivariateGaussianPDFReal (A.toEuclideanLin x) R y' *
                  pCond x) ∂volume ∂volume := by
        refine lintegral_congr fun x ↦ ?_
        have hm_y : Measurable (fun y' : EuclideanSpace ℝ M ↦
            ENNReal.ofReal
              (TauCeti.Probability.multivariateGaussianPDFReal (A.toEuclideanLin x) R y')) :=
          (TauCeti.Probability.measurable_multivariateGaussianPDFReal
            (A.toEuclideanLin x) R).ennreal_ofReal
        rw [← lintegral_const_mul _ hm_y]
        refine lintegral_congr fun y' ↦ ?_
        rw [← ENNReal.ofReal_mul (hp_nonneg x), mul_comm]
      rw [hmul_eq, lintegral_lintegral_swap hjoint_meas]
      refine lintegral_congr fun y' ↦ ?_
      have hint_y : Integrable (fun x : EuclideanSpace ℝ N ↦
          TauCeti.Probability.multivariateGaussianPDFReal (A.toEuclideanLin x) R y' * pCond x)
          (volume : Measure (EuclideanSpace ℝ N)) := by
        refine (hp_int.const_mul C).mono'
          (((hker_cont.comp (continuous_id.prodMk
            continuous_const)).measurable.mul hp_meas).aestronglyMeasurable)
          (.of_forall fun x ↦ ?_)
        have hker_nn : 0 ≤
            TauCeti.Probability.multivariateGaussianPDFReal (A.toEuclideanLin x) R y' :=
          TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hker_nn (hp_nonneg x))]
        exact mul_le_mul_of_nonneg_right (hker_le x y') (hp_nonneg x)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_y
        (.of_forall fun x ↦ mul_nonneg
          (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _) (hp_nonneg x))]
    exact h_lhs_prob.symm.trans h_rhs_prob
  have hae_enn : (fun y' ↦ ENNReal.ofReal (g y')) =ᵐ[volume] fun y' ↦ ENNReal.ofReal (h y') := by
    have h1 := Measure.rnDeriv_withDensity (volume : Measure (EuclideanSpace ℝ M))
      hg_meas.ennreal_ofReal
    have h2 := Measure.rnDeriv_withDensity (volume : Measure (EuclideanSpace ℝ M))
      hh_meas.ennreal_ofReal
    rw [hwith_eq] at h1
    exact h1.symm.trans h2
  have hg_nn : ∀ y', 0 ≤ g y' := fun y' ↦ integral_nonneg fun x ↦ mul_nonneg
    (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _) (hp_nonneg x)
  have hh_nn : ∀ y', 0 ≤ h y' := fun y' ↦
    TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _
  have hae : g =ᵐ[volume] h := hae_enn.mono fun y' hy' ↦ by
    have hto := congrArg ENNReal.toReal hy'
    simpa only [ENNReal.toReal_ofReal (hg_nn y'), ENNReal.toReal_ofReal (hh_nn y')] using hto
  exact congrFun ((Continuous.ae_eq_iff_eq volume hg_cont hh_cont).mp hae) y

end LinearCorollary

end Papers.arxiv_2211_13006
