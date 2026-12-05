module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Belov, Aleksei Kulikov, Yurii
   Lyubarskii, "Gabor frame operator for the Cauchy kernel", arXiv:2212.08915 (v1),
   https://arxiv.org/abs/2212.08915v1, DOI: https://doi.org/10.1090/spmj/1825. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_08915.FrameBounds
public import Papers.arxiv_2212_08915.FrameOperator
public import TauCeti.Analysis.Fourier.L2Multiplier

import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Explicit Cauchy Gabor Frame Operator, Its Inverse, and Corollary 1.3 Bounds

Formalization of Theorem 1.2 (operator formulas for $S$ and $S^{-1}$), Corollary 1.3, and the
Section 3a partial-fraction / cotangent / Fubini derivation from Yurii Belov, Aleksei Kulikov, and
Yurii Lyubarskii, *Gabor frame operator for the Cauchy kernel* (`arXiv:2212.08915v1`,
`main.tex`), under standard Lean axioms.

## Main declarations
- Explicit operator definitions (`Papers.arxiv_2212_08915`):
  `cauchyFrameOperatorFormulaCLM`, `cauchyInvFrameOperatorFormulaCLM`.
- Section 3a partial-fraction & $C_c^\infty$ derivation (`Papers.arxiv_2212_08915`):
  `hasSum_cauchyKernel_partialFraction`, `inner_gaborFrameCLM_hasCompactSupport`,
  `coeFn_gaborFrameCLM_cauchyKernelLp_of_contDiff`.
- Theorem 1.2 (`\label{main2}`, operator identities) (`Papers.arxiv_2212_08915`):
  `gaborFrameCLM_cauchyKernelLp_eq`, `gaborFrameEquiv_symm_cauchyKernelLp_eq`,
  `gaborFrameCLM_cauchyKernelLp_apply`, `gaborFrameEquiv_symm_cauchyKernelLp_apply`,
  `gaborFrameCLM_cauchyKernelLp_eq_of_mul_le_one`,
  `gaborFrameEquiv_symm_cauchyKernelLp_eq_of_mul_le_one`.
- Corollary 1.3 and $\alpha\beta = 1$ sharpness (`Papers.arxiv_2212_08915`):
  `lowerFrameBound_cauchyKernel_real_ge_comb`, `lowerFrameBound_cauchyKernel_real_le_comb`,
  `upperFrameBound_cauchyKernel_real_ge_comb`, `upperFrameBound_cauchyKernel_real_le_comb`,
  `corollary_cauchyKernel_real`, `corollary_cauchyKernel`,
  `corollary_cauchyKernel_sharp_critical`.

## Source correspondence
From `main.tex` (`arXiv:2212.08915v1`):
- Section 3a (cotangent partial-fraction identity and Fourier multiplier derivation):
  `hasSum_cauchyKernel_partialFraction`, `inner_gaborFrameCLM_hasCompactSupport`,
  `coeFn_gaborFrameCLM_cauchyKernelLp_of_contDiff`, `gaborFrameCLM_cauchyKernelLp_eq`.
- Section 1, Theorem 1.2 (`\label{main2}`, frame operator $S$ and inverse $S^{-1}$):
  `cauchyFrameOperatorFormulaCLM`, `cauchyInvFrameOperatorFormulaCLM`,
  `gaborFrameCLM_cauchyKernelLp_eq`, `gaborFrameEquiv_symm_cauchyKernelLp_eq`,
  `gaborFrameCLM_cauchyKernelLp_eq_of_mul_le_one`,
  `gaborFrameEquiv_symm_cauchyKernelLp_eq_of_mul_le_one`.
- Section 1, Corollary 1.3 and critical sharpness (`\alpha\beta = 1`):
  `corollary_cauchyKernel_real`, `corollary_cauchyKernel`,
  `corollary_cauchyKernel_sharp_critical`.

## Formalization Notes
None.
-/

public section
noncomputable section

namespace Papers.arxiv_2212_08915

open MeasureTheory Set Filter Topology Gabor
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate SchwartzMap

/-! ### 1. Explicit frame operator $S$ and inverse frame operator $S^{-1}$ -/
/-- Explicit Section 1 / Section 3a formula for the Cauchy Gabor frame operator on `L²(ℝ, ℂ)`:
`f ↦ (π / α) * (sin ((π / α)(· - i w)))⁻¹ * 𝓕⁻¹ (ĥ • 𝓕 ((sin ((π / α)(· + i w)))⁻¹ * f))`. -/
def cauchyFrameOperatorFormulaCLM (α β w : ℝ) (hα : 0 < α) (hβ : 0 < β) (hw : 0 < w) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  ((Real.pi / α : ℝ) : ℂ) •
    (invSinShiftNegCLM α w hα hw ∘L
      Lp.fourierMultiplierCLM ℂ (cauchyCombSymbolLp α β w hα hβ) ∘L
      invSinShiftPosCLM α w hα hw)
theorem cauchyFrameOperatorFormulaCLM_def (α β w : ℝ) (hα : 0 < α) (hβ : 0 < β) (hw : 0 < w) :
    cauchyFrameOperatorFormulaCLM α β w hα hβ hw =
      ((Real.pi / α : ℝ) : ℂ) •
        (invSinShiftNegCLM α w hα hw ∘L
          Lp.fourierMultiplierCLM ℂ (cauchyCombSymbolLp α β w hα hβ) ∘L
          invSinShiftPosCLM α w hα hw) := by rfl
theorem cauchyFrameOperatorFormulaCLM_apply (α β w : ℝ) (hα : 0 < α) (hβ : 0 < β) (hw : 0 < w)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    cauchyFrameOperatorFormulaCLM α β w hα hβ hw f =
      ((Real.pi / α : ℝ) : ℂ) •
        invSinShiftNegCLM α w hα hw
          (Lp.fourierMultiplierCLM ℂ (cauchyCombSymbolLp α β w hα hβ)
            (invSinShiftPosCLM α w hα hw f)) := by rfl
/-- Explicit Section 1 / Section 3b formula for the inverse frame operator $S^{-1}$ on `L²(ℝ, ℂ)`
when $\alpha\beta \le 1$:
`f ↦ (α / π) * sin ((π / α)(· + i w)) * 𝓕⁻¹ (ĥ⁻¹ • 𝓕 (sin ((π / α)(· - i w)) * f))`. -/
def cauchyInvFrameOperatorFormulaCLM (α β w : ℝ) (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β ≤ 1) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  ((α / Real.pi : ℝ) : ℂ) •
    (sinShiftPosCLM α w ∘L
      Lp.fourierMultiplierCLM ℂ (cauchyCombInvSymbolLp α β w hα hβ hαβ) ∘L
      sinShiftNegCLM α w)
theorem cauchyInvFrameOperatorFormulaCLM_def (α β w : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β ≤ 1) :
    cauchyInvFrameOperatorFormulaCLM α β w hα hβ hαβ =
      ((α / Real.pi : ℝ) : ℂ) •
        (sinShiftPosCLM α w ∘L
          Lp.fourierMultiplierCLM ℂ (cauchyCombInvSymbolLp α β w hα hβ hαβ) ∘L
          sinShiftNegCLM α w) := by rfl
theorem cauchyInvFrameOperatorFormulaCLM_apply (α β w : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β ≤ 1) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    cauchyInvFrameOperatorFormulaCLM α β w hα hβ hαβ f =
      ((α / Real.pi : ℝ) : ℂ) •
        sinShiftPosCLM α w
          (Lp.fourierMultiplierCLM ℂ (cauchyCombInvSymbolLp α β w hα hβ hαβ)
            (sinShiftNegCLM α w f)) := by rfl

/-- Algebraic cancellation
`cauchyFrameOperatorFormulaCLM ∘L cauchyInvFrameOperatorFormulaCLM = id`. -/
theorem cauchyFrameOperatorFormulaCLM_comp_inv (α β w : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β ≤ 1) (hw : 0 < w) :
    cauchyFrameOperatorFormulaCLM α β w hα hβ hw ∘L
        cauchyInvFrameOperatorFormulaCLM α β w hα hβ hαβ =
      ContinuousLinearMap.id ℂ _ := by
  ext1 f
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    cauchyFrameOperatorFormulaCLM_apply, cauchyInvFrameOperatorFormulaCLM_apply,
    map_smul, smul_smul]
  have h1 : invSinShiftPosCLM α w hα hw (sinShiftPosCLM α w
      (Lp.fourierMultiplierCLM ℂ (cauchyCombInvSymbolLp α β w hα hβ hαβ)
        (sinShiftNegCLM α w f))) =
      Lp.fourierMultiplierCLM ℂ (cauchyCombInvSymbolLp α β w hα hβ hαβ)
        (sinShiftNegCLM α w f) :=
    DFunLike.congr_fun (invSinShiftPosCLM_comp_sinShiftPosCLM hα hw) _
  have hmult : Lp.fourierMultiplierCLM ℂ (cauchyCombSymbolLp α β w hα hβ)
      (Lp.fourierMultiplierCLM ℂ (cauchyCombInvSymbolLp α β w hα hβ hαβ)
        (sinShiftNegCLM α w f)) = sinShiftNegCLM α w f := by
    rw [Lp.fourierMultiplierCLM_fourierMultiplierCLM_apply,
      Lp.fourierMultiplierCLM_of_ae_eq_const
        (cauchyCombSymbolLp_smul_cauchyCombInvSymbolLp_ae α β w hα hβ hαβ)]
    simp
  have h2 : invSinShiftNegCLM α w hα hw (sinShiftNegCLM α w f) = f :=
    DFunLike.congr_fun (invSinShiftNegCLM_comp_sinShiftNegCLM hα hw) f
  rw [h1, hmult, h2, show ((α / Real.pi : ℝ) : ℂ) * ((Real.pi / α : ℝ) : ℂ) = 1 by
    push_cast; field_simp [Real.pi_ne_zero, hα.ne'], one_smul]

/-- Algebraic cancellation
`cauchyInvFrameOperatorFormulaCLM ∘L cauchyFrameOperatorFormulaCLM = id`. -/
theorem cauchyInvFrameOperatorFormulaCLM_comp (α β w : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β ≤ 1) (hw : 0 < w) :
    cauchyInvFrameOperatorFormulaCLM α β w hα hβ hαβ ∘L
        cauchyFrameOperatorFormulaCLM α β w hα hβ hw =
      ContinuousLinearMap.id ℂ _ := by
  ext1 f
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    cauchyInvFrameOperatorFormulaCLM_apply, cauchyFrameOperatorFormulaCLM_apply,
    map_smul, smul_smul]
  have h1 : sinShiftNegCLM α w (invSinShiftNegCLM α w hα hw
      (Lp.fourierMultiplierCLM ℂ (cauchyCombSymbolLp α β w hα hβ)
        (invSinShiftPosCLM α w hα hw f))) =
      Lp.fourierMultiplierCLM ℂ (cauchyCombSymbolLp α β w hα hβ)
        (invSinShiftPosCLM α w hα hw f) :=
    DFunLike.congr_fun (sinShiftNegCLM_comp_invSinShiftNegCLM hα hw) _
  have hmult : Lp.fourierMultiplierCLM ℂ (cauchyCombInvSymbolLp α β w hα hβ hαβ)
      (Lp.fourierMultiplierCLM ℂ (cauchyCombSymbolLp α β w hα hβ)
        (invSinShiftPosCLM α w hα hw f)) = invSinShiftPosCLM α w hα hw f := by
    rw [Lp.fourierMultiplierCLM_fourierMultiplierCLM_apply,
      Lp.fourierMultiplierCLM_of_ae_eq_const
        (cauchyCombInvSymbolLp_smul_cauchyCombSymbolLp_ae α β w hα hβ hαβ)]
    simp
  have h2 : sinShiftPosCLM α w (invSinShiftPosCLM α w hα hw f) = f :=
    DFunLike.congr_fun (sinShiftPosCLM_comp_invSinShiftPosCLM hα hw) f
  rw [h1, hmult, h2, show ((Real.pi / α : ℝ) : ℂ) * ((α / Real.pi : ℝ) : ℂ) = 1 by
    push_cast; field_simp [Real.pi_ne_zero, hα.ne'], one_smul]

/-- Inner-product representation of `cauchyFrameOperatorFormulaCLM` via the adjoint of
`invSinShiftNegCLM`:
`⟪φ, cauchyFrameOperatorFormulaCLM f⟫_ℂ =
  (π / α) * ∫ ξ, cauchyCombSymbol α β w ξ *
    ⟪𝓕 (invSinShiftPosCLM φ) ξ, 𝓕 (invSinShiftPosCLM f) ξ⟫`. -/
theorem inner_cauchyFrameOperatorFormulaCLM {α β w : ℝ} (hα : 0 < α) (hβ : 0 < β) (hw : 0 < w)
    (φ f : Lp ℂ 2 (volume : Measure ℝ)) :
    ⟪φ, cauchyFrameOperatorFormulaCLM α β w hα hβ hw f⟫_ℂ =
      ((Real.pi / α : ℝ) : ℂ) * ∫ ξ : ℝ,
        cauchyCombSymbol α β w ξ *
          ⟪(Lp.fourierTransformₗᵢ ℝ ℂ (invSinShiftPosCLM α w hα hw φ) : ℝ → ℂ) ξ,
            (Lp.fourierTransformₗᵢ ℝ ℂ (invSinShiftPosCLM α w hα hw f) : ℝ → ℂ) ξ⟫_ℂ := by
  rw [cauchyFrameOperatorFormulaCLM_apply, inner_smul_right,
    ← ContinuousLinearMap.adjoint_inner_left, adjoint_invSinShiftNegCLM,
    Lp.inner_fourierMultiplierCLM_apply]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [coeFn_cauchyCombSymbolLp α β w hα hβ] with ξ hξ
  rw [hξ]; rfl

/-! ### 2. Partial-fraction and cotangent-series identity -/

/-- Exact partial-fraction and cotangent-series identity (Section 3a):
$$\sum_{k \in \mathbb{Z}} \frac{1}{(t - \alpha k + i w)(x - \alpha k - i w)} =
  \frac{\pi}{\alpha \sin(\frac{\pi}{\alpha}(x - i w))\sin(\frac{\pi}{\alpha}(t + i w))}
  \frac{\sin(\frac{\pi}{\alpha}(x - t - 2 i w))}{x - t - 2 i w}.$$ -/
theorem hasSum_cauchyKernel_partialFraction {α w : ℝ} (hα : 0 < α) (hw : 0 < w) (t x : ℝ) :
    HasSum (fun k : ℤ ↦
        ((t : ℂ) - α * (k : ℂ) + Complex.I * w)⁻¹ *
          ((x : ℂ) - α * (k : ℂ) - Complex.I * w)⁻¹)
      (((Real.pi / α : ℝ) : ℂ) * (sinShiftNeg α w x)⁻¹ * (sinShiftPos α w t)⁻¹ *
        sinDivKernel α (2 * w) (x - t)) := by
  let z₁ : ℂ := ((t : ℂ) + Complex.I * w) / α
  let z₂ : ℂ := ((x : ℂ) - Complex.I * w) / α
  have hz₁ : z₁ ∈ Complex.integerComplement := fun ⟨k, hk⟩ ↦ by
    have him := congrArg Complex.im hk
    simp [z₁, Complex.div_ofReal_im] at him; linarith [div_pos hw hα]
  have hz₂ : z₂ ∈ Complex.integerComplement := fun ⟨k, hk⟩ ↦ by
    have him := congrArg Complex.im hk
    simp only [z₂, Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, mul_zero, Complex.I_im, Complex.ofReal_re, one_mul, zero_add, zero_sub,
      Complex.intCast_im, neg_div] at him
    linarith [div_pos hw hα]
  have hs₁ := TauCeti.hasSum_one_div_sub_intCast_add_one_div_intCast hz₁
  have hs₂ := TauCeti.hasSum_one_div_sub_intCast_add_one_div_intCast hz₂
  have hdiff : ((x : ℂ) - t - 2 * Complex.I * w) ≠ 0 := fun h0 ↦ by
    have him := congrArg Complex.im h0; simp at him; linarith
  have hsum := ((hs₁.sub hs₂).mul_left (α : ℂ)⁻¹).mul_left ((x : ℂ) - t - 2 * Complex.I * w)⁻¹
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hcongr : (fun k : ℤ ↦ ((x : ℂ) - t - 2 * Complex.I * w)⁻¹ *
        ((α : ℂ)⁻¹ * ((1 / (z₁ - k) + 1 / k) - (1 / (z₂ - k) + 1 / k)))) =
      fun k : ℤ ↦ ((t : ℂ) - α * (k : ℂ) + Complex.I * w)⁻¹ *
        ((x : ℂ) - α * (k : ℂ) - Complex.I * w)⁻¹ := by
    ext k
    have ht_ne : (t : ℂ) - α * (k : ℂ) + Complex.I * w ≠ 0 := fun h0 ↦ by
      have him := congrArg Complex.im h0; simp at him; linarith
    have hx_ne : (x : ℂ) - α * (k : ℂ) - Complex.I * w ≠ 0 := fun h0 ↦ by
      have him := congrArg Complex.im h0; simp at him; linarith
    have hzk₁ : z₁ - (k : ℂ) = ((t : ℂ) - α * (k : ℂ) + Complex.I * w) / α := by
      dsimp only [z₁]; field_simp [hαc]; ring
    have hzk₂ : z₂ - (k : ℂ) = ((x : ℂ) - α * (k : ℂ) - Complex.I * w) / α := by
      dsimp only [z₂]; field_simp [hαc]; ring
    rw [hzk₁, hzk₂]; field_simp [hαc, ht_ne, hx_ne, hdiff]; ring
  rw [hcongr] at hsum
  suffices hlim :
      ((x : ℂ) - t - 2 * Complex.I * w)⁻¹ *
        ((α : ℂ)⁻¹ * (Real.pi * Complex.cot (Real.pi * z₁) -
          Real.pi * Complex.cot (Real.pi * z₂))) =
      ((Real.pi / α : ℝ) : ℂ) * (sinShiftNeg α w x)⁻¹ * (sinShiftPos α w t)⁻¹ *
        sinDivKernel α (2 * w) (x - t) by rwa [← hlim]
  let A : ℂ := ((Real.pi / α : ℝ) : ℂ) * ((t : ℂ) + Complex.I * w)
  let B : ℂ := ((Real.pi / α : ℝ) : ℂ) * ((x : ℂ) - Complex.I * w)
  have hsinA_ne : Complex.sin A ≠ 0 := by
    simpa only [A, ← sinShiftPos_apply] using sinShiftPos_ne_zero hα hw t
  have hsinB_ne : Complex.sin B ≠ 0 := by
    simpa only [B, ← sinShiftNeg_apply] using sinShiftNeg_ne_zero hα hw x
  have hA : (Real.pi : ℂ) * z₁ = A := by dsimp only [z₁, A]; push_cast; ring
  have hB : (Real.pi : ℂ) * z₂ = B := by dsimp only [z₂, B]; push_cast; ring
  have hsub : B - A =
      ((Real.pi / α : ℝ) : ℂ) * (((x - t : ℝ) : ℂ) - Complex.I * ((2 * w : ℝ))) := by
    dsimp only [A, B]; push_cast; ring
  rw [hA, hB, Complex.cot_eq_cos_div_sin, Complex.cot_eq_cos_div_sin,
    sinShiftNeg_apply, sinShiftPos_apply, sinDivKernel_apply]
  have hxt : ((x - t : ℝ) : ℂ) - Complex.I * ((2 * w : ℝ) : ℂ) =
      (x : ℂ) - t - 2 * Complex.I * w := by push_cast; ring
  rw [show ((Real.pi / α : ℝ) : ℂ) * (((x - t : ℝ) : ℂ) - Complex.I * ((2 * w : ℝ) : ℂ)) =
      B - A from hsub.symm, Complex.sin_sub, hxt]
  change ((x : ℂ) - t - 2 * Complex.I * w)⁻¹ *
      ((α : ℂ)⁻¹ * (Real.pi * (Complex.cos A / Complex.sin A) -
        Real.pi * (Complex.cos B / Complex.sin B))) =
    ((Real.pi / α : ℝ) : ℂ) * (Complex.sin B)⁻¹ * (Complex.sin A)⁻¹ *
      ((Complex.sin B * Complex.cos A - Complex.cos B * Complex.sin A) /
        ((x : ℂ) - t - 2 * Complex.I * w))
  push_cast; field_simp [hαc, hdiff, hsinA_ne, hsinB_ne]

/-! ### 3. Section 3a $C_c^\infty(\mathbb{R})$ derivation and Fubini / Plancherel identity -/

private lemma exists_bound_Icc_of_hasCompactSupport {f₀ φ₀ : ℝ → ℂ}
    (hf₀ : Continuous f₀) (hcf₀ : HasCompactSupport f₀)
    (hφ₀ : Continuous φ₀) (hcφ₀ : HasCompactSupport φ₀) :
    ∃ (R Mf Mφ : ℝ), 1 ≤ R ∧ 0 ≤ Mf ∧ 0 ≤ Mφ ∧
      (∀ t : ℝ, f₀ t ≠ 0 → |t| ≤ R) ∧ (∀ x : ℝ, φ₀ x ≠ 0 → |x| ≤ R) ∧
      (∀ t : ℝ, ‖f₀ t‖ ≤ Mf) ∧ (∀ x : ℝ, ‖φ₀ x‖ ≤ Mφ) := by
  obtain ⟨Rf, hRf⟩ := (hcf₀.isCompact.isBounded).subset_closedBall (0 : ℝ)
  obtain ⟨Rφ, hRφ⟩ := (hcφ₀.isCompact.isBounded).subset_closedBall (0 : ℝ)
  let R : ℝ := max 1 (max Rf Rφ)
  have hf_supp : ∀ t : ℝ, f₀ t ≠ 0 → |t| ≤ R := fun t ht ↦ by
    have hm := hRf (subset_tsupport f₀ ht)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hm
    exact hm.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hφ_supp : ∀ x : ℝ, φ₀ x ≠ 0 → |x| ≤ R := fun x hx ↦ by
    have hm := hRφ (subset_tsupport φ₀ hx)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hm
    exact hm.trans ((le_max_right _ _).trans (le_max_right _ _))
  have hne : (Set.Icc (-R) R).Nonempty := ⟨0, ⟨by linarith [le_max_left 1 (max Rf Rφ)],
    by linarith [le_max_left 1 (max Rf Rφ)]⟩⟩
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn hne hf₀.norm.continuousOn
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn hne hφ₀.norm.continuousOn
  refine ⟨R, ‖f₀ t₀‖, ‖φ₀ x₀‖, le_max_left 1 _, norm_nonneg _, norm_nonneg _,
    hf_supp, hφ_supp,
    fun t ↦ if ht : f₀ t = 0 then by simp [ht] else ht₀ (abs_le.mp (hf_supp t ht)),
    fun x ↦ if hx : φ₀ x = 0 then by simp [hx] else hx₀ (abs_le.mp (hφ_supp x hx))⟩

private lemma norm_sub_I_mul_ge_abs_im (a : ℂ) : |a.im| ≤ ‖a‖ :=
  Complex.abs_im_le_norm a

private lemma integral_exp_mul_combTerm {α β w : ℝ} (hα : 0 < α) (hw : 0 < w) (m : ℤ) (s : ℝ) :
    ∫ ξ : ℝ, Complex.exp (2 * Real.pi * Complex.I * s * ξ) *
        Set.indicator (Set.Icc (-(2 * α)⁻¹ + β * m) ((2 * α)⁻¹ + β * m))
          (fun x : ℝ ↦ (Real.pi : ℂ) * Complex.exp (4 * Real.pi * w * (x - β * m))) ξ =
      Complex.exp (2 * Real.pi * Complex.I * β * m * s) * sinDivKernel α (2 * w) s := by
  rw [← integral_add_right_eq_self _ (β * m)]
  have hcongr : (fun η : ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * (s : ℂ) * ((η + β * m : ℝ) : ℂ)) *
          Set.indicator (Set.Icc (-(2 * α)⁻¹ + β * m) ((2 * α)⁻¹ + β * m))
            (fun x : ℝ ↦ (Real.pi : ℂ) * Complex.exp (4 * Real.pi * w * (x - β * m)))
            (η + β * m)) =
      fun η : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * β * m * s) *
        (Complex.exp (↑(2 * Real.pi * ⟪η, s⟫_ℝ) * Complex.I) •
          Set.indicator (Set.Icc (-(2 * α)⁻¹) (2 * α)⁻¹)
            (fun u : ℝ ↦ (Real.pi : ℂ) * Complex.exp (2 * Real.pi * ((2 * w : ℝ) : ℂ) * u))
            η) := by
    ext η
    have hmem : η + β * m ∈ Set.Icc (-(2 * α)⁻¹ + β * m) ((2 * α)⁻¹ + β * m) ↔
        η ∈ Set.Icc (-(2 * α)⁻¹) (2 * α)⁻¹ := by
      simp only [Set.mem_Icc]
      exact ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩
    by_cases hη : η ∈ Set.Icc (-(2 * α)⁻¹) (2 * α)⁻¹
    · rw [Set.indicator_of_mem (hmem.mpr hη), Set.indicator_of_mem hη]
      simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
      have hexp1 : Complex.exp (2 * Real.pi * Complex.I * (s : ℂ) * ((η + β * m : ℝ) : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * β * m * s) *
            Complex.exp (↑(2 * Real.pi * (s * η)) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hexp2 : Complex.exp (4 * Real.pi * (w : ℂ) * (((η + β * m : ℝ) : ℂ) - β * m)) =
          Complex.exp (2 * Real.pi * ((2 * w : ℝ) : ℂ) * (η : ℂ)) := by
        congr 1; push_cast; ring
      rw [hexp1, hexp2]; ring_nf
    · rw [Set.indicator_of_notMem (mt hmem.mp hη), Set.indicator_of_notMem hη,
        smul_zero, mul_zero, mul_zero]
  rw [hcongr, integral_const_mul, ← Real.fourierInv_eq',
    fourierInv_sinDivKernelSpectrum hα (by positivity : (2 * w) ≠ 0) s]

private lemma integrable_combTermC (α β w : ℝ) (m : ℤ) :
    Integrable (fun ξ : ℝ ↦ Set.indicator (Set.Icc (-(2 * α)⁻¹ + β * m) ((2 * α)⁻¹ + β * m))
      (fun x : ℝ ↦ (Real.pi : ℂ) * Complex.exp (4 * Real.pi * w * (x - β * m))) ξ)
      (volume : Measure ℝ) := by
  rw [integrable_indicator_iff measurableSet_Icc]
  exact ((by fun_prop : Continuous fun x : ℝ ↦ (Real.pi : ℂ) *
    Complex.exp (4 * Real.pi * w * (x - β * m))).continuousOn.integrableOn_Icc)

private lemma inner_gaborSystemLp_cauchy_eq {α β w : ℝ} (hw : 0 < w)
    {f₀ : ℝ → ℂ} (hf₀ : Continuous f₀) (hcf₀ : HasCompactSupport f₀) (k m : ℤ) :
    ⟪gaborSystemLp (cauchyKernelLp (w : ℂ) (by simpa using hw.ne')) α β (k, m),
      (hf₀.memLp_of_hasCompactSupport (p := 2) hcf₀).toLp f₀⟫_ℂ =
      ∫ t : ℝ, f₀ t * Complex.exp (-2 * Real.pi * Complex.I * β * m * t) *
        ((t : ℂ) - α * (k : ℂ) + Complex.I * w)⁻¹ := by
  have hw' : (w : ℂ).re ≠ 0 := by simpa using hw.ne'
  rw [gaborSystemLp_apply, L2.inner_def]
  refine integral_congr_ae ?_
  have htf := Gabor.coeFn_timeFreqShiftLp_toLp (α * k) (β * m) (memLp_two_cauchyKernel hw')
  rw [← cauchyKernelLp_def (w : ℂ) hw'] at htf
  have hf_ae :=
    (hf₀.memLp_of_hasCompactSupport (p := 2) (μ := (volume : Measure ℝ)) hcf₀).coeFn_toLp
  filter_upwards [htf, hf_ae] with t h1 h2
  rw [RCLike.inner_apply, h1, h2, Gabor.timeFreqShiftFun_apply, cauchyKernel_apply]
  rw [map_mul, ← Complex.exp_conj, map_inv₀, map_sub]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, neg_mul, sub_neg_eq_add]
  rw [show Complex.exp (2 * Real.pi * -Complex.I * ↑(β * ↑m) * ↑t) =
      Complex.exp (-(2 * Real.pi * Complex.I * β * m * t)) by congr 1; push_cast; ring,
    show ((t - α * ↑k : ℝ) : ℂ) + Complex.I * (w : ℂ) =
      (t : ℂ) - α * (k : ℂ) + Complex.I * w by push_cast; ring]
  ring

private lemma inner_gaborSystemLp_cauchy_right_eq {α β w : ℝ} (hw : 0 < w)
    {φ₀ : ℝ → ℂ} (hφ₀ : Continuous φ₀) (hcφ₀ : HasCompactSupport φ₀) (k m : ℤ) :
    ⟪(hφ₀.memLp_of_hasCompactSupport (p := 2) hcφ₀).toLp φ₀,
      gaborSystemLp (cauchyKernelLp (w : ℂ) (by simpa using hw.ne')) α β (k, m)⟫_ℂ =
      ∫ x : ℝ, star (φ₀ x) * Complex.exp (2 * Real.pi * Complex.I * β * m * x) *
        ((x : ℂ) - α * (k : ℂ) - Complex.I * w)⁻¹ := by
  have hw' : (w : ℂ).re ≠ 0 := by simpa using hw.ne'
  rw [gaborSystemLp_apply, L2.inner_def]
  refine integral_congr_ae ?_
  have htf := Gabor.coeFn_timeFreqShiftLp_toLp (α * k) (β * m) (memLp_two_cauchyKernel hw')
  rw [← cauchyKernelLp_def (w : ℂ) hw'] at htf
  have hφ_ae :=
    (hφ₀.memLp_of_hasCompactSupport (p := 2) (μ := (volume : Measure ℝ)) hcφ₀).coeFn_toLp
  filter_upwards [htf, hφ_ae] with x h1 h2
  rw [RCLike.inner_apply, h1, h2, Gabor.timeFreqShiftFun_apply, cauchyKernel_apply,
    Complex.star_def]
  push_cast; ring_nf

private lemma tsum_integral_combTerm_mul {α β w : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {φ : ℝ → ℂ} (hφ : Integrable φ volume) :
    ∑' m : ℤ, ∫ ξ : ℝ,
        Set.indicator (Set.Icc (-(2 * α)⁻¹ + β * m) ((2 * α)⁻¹ + β * m))
          (fun y : ℝ ↦ (Real.pi : ℂ) * Complex.exp (4 * Real.pi * w * (y - β * m))) ξ *
          φ ξ =
      ∫ ξ : ℝ, cauchyCombSymbol α β w ξ * φ ξ := by
  let Mm : ℤ → ℝ → ℂ := fun m ξ ↦
    Set.indicator (Set.Icc (-(2 * α)⁻¹ + β * m) ((2 * α)⁻¹ + β * m))
      (fun x : ℝ ↦ (Real.pi : ℂ) * Complex.exp (4 * Real.pi * w * (x - β * m))) ξ
  have hMm_meas : ∀ m : ℤ, Measurable (Mm m) := fun m ↦
    (by fun_prop : Continuous fun x : ℝ ↦ (Real.pi : ℂ) *
      Complex.exp (4 * Real.pi * w * (x - β * m))).measurable.indicator measurableSet_Icc
  have hzero : ∀ (ξ : ℝ) (m : ℤ),
      m ∉ Finset.Icc ⌊(ξ - (2 * α)⁻¹) / β⌋ ⌈(ξ + (2 * α)⁻¹) / β⌉ → Mm m ξ = 0 :=
    fun ξ m hm ↦ Set.indicator_of_notMem (fun hmem ↦ hm (by
      rw [Finset.mem_Icc]
      have h1 : (ξ - (2 * α)⁻¹) / β ≤ m := (div_le_iff₀ hβ).mpr (by linarith [hmem.2])
      have h2 : (m : ℝ) ≤ (ξ + (2 * α)⁻¹) / β := (le_div_iff₀ hβ).mpr (by linarith [hmem.1])
      exact ⟨Int.cast_le.mp ((Int.floor_le _).trans h1),
        Int.cast_le.mp (h2.trans (Int.le_ceil _))⟩)) _
  have hmeas_m : ∀ m : ℤ, AEStronglyMeasurable (fun ξ : ℝ ↦ Mm m ξ * φ ξ) volume := fun m ↦
    (hMm_meas m).aestronglyMeasurable.mul hφ.aestronglyMeasurable
  have hton_ne_top : (∑' m : ℤ, ∫⁻ ξ : ℝ, ‖Mm m ξ * φ ξ‖ₑ) ≠ ∞ := by
    have hsplit : (fun m : ℤ ↦ ∫⁻ ξ : ℝ, ‖Mm m ξ * φ ξ‖ₑ) =
        fun m : ℤ ↦ ∫⁻ ξ : ℝ, ‖Mm m ξ‖ₑ * ‖φ ξ‖ₑ := by
      ext m; refine lintegral_congr_ae (.of_forall fun ξ ↦ ?_); exact eNorm_mul _ _
    rw [hsplit, ← lintegral_tsum fun m ↦ ?_]
    · refine ne_of_lt ?_
      let C : ℝ := Real.pi * ((⌊(α * β)⁻¹⌋₊ : ℝ) + 2) * Real.exp (2 * Real.pi * |w| / α)
      have hpt : ∀ ξ : ℝ, (∑' m : ℤ, ‖Mm m ξ‖ₑ) * ‖φ ξ‖ₑ ≤ ENNReal.ofReal C * ‖φ ξ‖ₑ :=
        fun ξ ↦ by
          refine mul_le_mul_of_nonneg_right ?_ zero_le
          have hsum_eq : ∑' m : ℤ, ‖Mm m ξ‖ₑ = ENNReal.ofReal (cauchyCombSpectrum α β w ξ) := by
            let s : Finset ℤ := Finset.Icc ⌊(ξ - (2 * α)⁻¹) / β⌋ ⌈(ξ + (2 * α)⁻¹) / β⌉
            have hfin : ∑' m : ℤ, ‖Mm m ξ‖ₑ = ∑ m ∈ s, ENNReal.ofReal ‖Mm m ξ‖ := by
              simp_rw [← ofReal_norm]
              exact tsum_eq_sum fun m hm ↦ by simp [hzero ξ m hm]
            have hreal_eq : ∑ m ∈ s, ‖Mm m ξ‖ = cauchyCombSpectrum α β w ξ := by
              rw [cauchyCombSpectrum_eq_sum_Icc (w := w) hβ (Int.floor_le _) (Int.le_ceil _),
                Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              dsimp only [Mm]
              by_cases hmem : ξ ∈ Set.Icc (-(2 * α)⁻¹ + β * m) ((2 * α)⁻¹ + β * m)
              · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, norm_mul,
                  Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
                  show 4 * (Real.pi : ℂ) * (w : ℂ) * ((ξ : ℂ) - (β : ℂ) * (m : ℂ)) =
                    ((4 * Real.pi * w * (ξ - β * m) : ℝ) : ℂ) by push_cast; rfl,
                  Complex.norm_exp_ofReal]
              · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, norm_zero,
                  mul_zero]
            rw [hfin, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _), hreal_eq]
          exact hsum_eq.symm ▸ ENNReal.ofReal_le_ofReal (cauchyCombSpectrum_le hα hβ ξ)
      calc ∫⁻ ξ : ℝ, ∑' m : ℤ, ‖Mm m ξ‖ₑ * ‖φ ξ‖ₑ
          = ∫⁻ ξ : ℝ, (∑' m : ℤ, ‖Mm m ξ‖ₑ) * ‖φ ξ‖ₑ := by
              congr 1; ext ξ; exact ENNReal.tsum_mul_right
        _ ≤ ∫⁻ ξ : ℝ, ENNReal.ofReal C * ‖φ ξ‖ₑ := lintegral_mono hpt
        _ = ENNReal.ofReal C * ∫⁻ ξ : ℝ, ‖φ ξ‖ₑ := lintegral_const_mul' _ _ (by simp)
        _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hφ.2
    · exact (hMm_meas m).aemeasurable.eNorm.mul hφ.aestronglyMeasurable.eNorm
  rw [← MeasureTheory.integral_tsum hmeas_m hton_ne_top]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  let s : Finset ℤ := Finset.Icc ⌊(ξ - (2 * α)⁻¹) / β⌋ ⌈(ξ + (2 * α)⁻¹) / β⌉
  have hsum_comb : ∑' m : ℤ, Mm m ξ * φ ξ = (∑' m : ℤ, Mm m ξ) * φ ξ := by
    rw [tsum_eq_sum (s := s) fun m hm ↦ by simp [hzero ξ m hm],
      tsum_eq_sum (s := s) fun m hm ↦ hzero ξ m hm, Finset.sum_mul]
  have hsym_eq : ∑' m : ℤ, Mm m ξ = cauchyCombSymbol α β w ξ := by
    rw [cauchyCombSymbol_eq_tsum, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    dsimp only [Mm]
    by_cases hmem : ξ ∈ Set.Icc (-(2 * α)⁻¹ + β * m) ((2 * α)⁻¹ + β * m)
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, mul_zero]
  rw [hsum_comb, hsym_eq]

private lemma norm_inv_sub_mul_add_I_le_inv {α w : ℝ} (hw : 0 < w) (k : ℤ) {t s : ℝ}
    (hs : |s| = w) :
    ‖((t : ℂ) - α * (k : ℂ) + Complex.I * s)⁻¹‖ ≤ w⁻¹ := by
  rw [norm_inv]; refine inv_anti₀ hw ?_
  simpa [Complex.add_im, Complex.sub_im, hs] using
    norm_sub_I_mul_ge_abs_im ((t : ℂ) - α * (k : ℂ) + Complex.I * s)

private lemma norm_inv_sub_mul_add_I_le {α R : ℝ} (hα : 0 < α) {k : ℤ} {K₀ : ℕ}
    (hk : ¬(k.natAbs ≤ K₀)) (hceil : (2 * R) / α ≤ (K₀ : ℝ)) {t s : ℝ} (ht : |t| ≤ R) :
    ‖((t : ℂ) - α * (k : ℂ) + Complex.I * s)⁻¹‖ ≤ ((α / 2) * (k.natAbs : ℝ))⁻¹ := by
  have hkgt : (K₀ : ℝ) < (k.natAbs : ℝ) := by exact_mod_cast not_le.mp hk
  have h2R : 2 * R ≤ α * (k.natAbs : ℝ) :=
    (mul_comm (k.natAbs : ℝ) α) ▸ (div_le_iff₀ hα).mp (hceil.trans hkgt.le)
  have hk_eq : |α * (k : ℝ)| = α * (k.natAbs : ℝ) := by
    rw [abs_mul, abs_of_pos hα, ← Int.cast_abs, ← Int.cast_natCast k.natAbs, Int.natCast_natAbs]
  have htri := abs_sub_abs_le_abs_sub (α * (k : ℝ)) t
  rw [abs_sub_comm, hk_eq] at htri
  have hre : (α / 2) * (k.natAbs : ℝ) ≤ ‖(t : ℂ) - α * (k : ℂ) + Complex.I * s‖ := by
    have hr := Complex.abs_re_le_norm ((t : ℂ) - α * (k : ℂ) + Complex.I * s)
    simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
      Complex.intCast_re, Complex.ofReal_im, Complex.intCast_im, zero_mul, sub_zero,
      Complex.I_re, Complex.I_im, one_mul, add_zero] at hr
    exact (by linarith : (α / 2) * (k.natAbs : ℝ) ≤ |t - α * (k : ℝ)|).trans hr
  have hpos : 0 < (α / 2) * (k.natAbs : ℝ) := by
    have hk0 : 0 < k.natAbs := Nat.lt_of_le_of_lt (Nat.zero_le _) (not_le.mp hk)
    positivity
  rw [norm_inv]; exact inv_anti₀ hpos hre

private lemma integrable_mul_exp_inv_shift {α w : ℝ} (hw : 0 < w) (c s : ℝ) (hs : |s| = w)
    (k : ℤ) {g₀ : ℝ → ℂ} (hg₀ : Integrable g₀ volume) :
    Integrable (fun t : ℝ ↦ g₀ t * Complex.exp (c * Complex.I * t) *
      ((t : ℂ) - α * (k : ℂ) + Complex.I * s)⁻¹) volume := by
  refine (hg₀.mul_bdd (c := w⁻¹) ?_ (.of_forall fun t ↦ ?_)).congr
    (.of_forall fun t ↦ (mul_assoc _ _ _).symm)
  · refine ((by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (c * Complex.I * t)).mul
      (Continuous.inv₀ (by fun_prop) fun t h0 ↦ ?_)).aestronglyMeasurable
    have him := congrArg Complex.im h0
    simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.intCast_im, mul_zero, Complex.intCast_re, zero_mul, add_zero,
      sub_zero, Complex.I_re, Complex.I_im, one_mul, zero_add, Complex.zero_im] at him
    rw [him, abs_zero] at hs
    exact hw.ne' hs.symm
  · rw [norm_mul, show (c : ℂ) * Complex.I * (t : ℂ) = ((c * t : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact norm_inv_sub_mul_add_I_le_inv hw k hs

/-- Section 3a fixed-frequency identity and regular-convolution formula for
compactly supported continuous functions $f_0, \varphi_0$:
- each fixed frequency index $m \in \mathbb{Z}$ sums cleanly inside the integral by the partial
  fraction / cotangent identity (`hasSum_cauchyKernel_partialFraction`) and Fubini's theorem;
- summing over $m \in \mathbb{Z}$ yields
  `⟪φLp, gaborFrameCLM hf fLp⟫ = ⟪φLp, cauchyFrameOperatorFormulaCLM fLp⟫`. -/
theorem inner_gaborFrameCLM_hasCompactSupport {α β w : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β ≤ 1) (hw : 0 < w)
    {f₀ φ₀ : ℝ → ℂ} (hf₀ : Continuous f₀) (hcf₀ : HasCompactSupport f₀)
    (hφ₀ : Continuous φ₀) (hcφ₀ : HasCompactSupport φ₀) :
    let fLp := (hf₀.memLp_of_hasCompactSupport (p := 2) hcf₀).toLp f₀
    let φLp := (hφ₀.memLp_of_hasCompactSupport (p := 2) hcφ₀).toLp φ₀
    let hf := isGaborFrameLp_cauchyKernelLp (w := (w : ℂ)) hα hβ hαβ (by simpa using hw.ne')
    (∀ m : ℤ,
      ∑' k : ℤ, ⟪gaborSystemLp (cauchyKernelLp (w : ℂ) (by simpa using hw.ne')) α β (k, m),
          fLp⟫_ℂ *
        ⟪φLp, gaborSystemLp (cauchyKernelLp (w : ℂ) (by simpa using hw.ne')) α β (k, m)⟫_ℂ =
      ((Real.pi / α : ℝ) : ℂ) * ∫ ξ : ℝ,
        Set.indicator (Set.Icc (-(2 * α)⁻¹ + β * m) ((2 * α)⁻¹ + β * m))
          (fun x : ℝ ↦ (Real.pi : ℂ) * Complex.exp (4 * Real.pi * w * (x - β * m))) ξ *
          ⟪(Lp.fourierTransformₗᵢ ℝ ℂ (invSinShiftPosCLM α w hα hw φLp) : ℝ → ℂ) ξ,
            (Lp.fourierTransformₗᵢ ℝ ℂ (invSinShiftPosCLM α w hα hw fLp) : ℝ → ℂ) ξ⟫_ℂ) ∧
    ⟪φLp, gaborFrameCLM hf fLp⟫_ℂ =
      ⟪φLp, cauchyFrameOperatorFormulaCLM α β w hα hβ hw fLp⟫_ℂ := by
  intro fLp φLp hf
  have hw' : (w : ℂ).re ≠ 0 := by simpa using hw.ne'
  let g := cauchyKernelLp (w : ℂ) hw'
  have hframeSum : HasSum (fun km : ℤ × ℤ ↦
        ⟪gaborSystemLp g α β km, fLp⟫_ℂ * ⟪φLp, gaborSystemLp g α β km⟫_ℂ)
      ⟪φLp, gaborFrameCLM hf fLp⟫_ℂ := by
    have hs := (hasSum_gaborFrameCLM hf fLp).map
      ((innerSL ℂ φLp).toLinearMap.toAddMonoidHom) (ContinuousLinearMap.continuous _)
    exact hs.congr_fun fun km ↦ by dsimp only [g]; simp [inner_smul_right]
  obtain ⟨R, Mf, Mφ, hR1, hMf, hMφ, hf_supp, hφ_supp, hf_bd, hφ_bd⟩ :=
    exists_bound_Icc_of_hasCompactSupport hf₀ hcf₀ hφ₀ hcφ₀
  let u₀ : ℝ → ℂ := fun t ↦ (sinShiftPos α w t)⁻¹ * f₀ t
  let v₀ : ℝ → ℂ := fun x ↦ (sinShiftPos α w x)⁻¹ * φ₀ x
  have hu₀_cont : Continuous u₀ :=
    ((continuous_sinShiftPos α w).inv₀ (sinShiftPos_ne_zero hα hw)).mul hf₀
  have hv₀_cont : Continuous v₀ :=
    ((continuous_sinShiftPos α w).inv₀ (sinShiftPos_ne_zero hα hw)).mul hφ₀
  have hu₀_cs : HasCompactSupport u₀ := hcf₀.mul_left
  have hv₀_cs : HasCompactSupport v₀ := hcφ₀.mul_left
  have hu₀_int : Integrable u₀ volume := hu₀_cont.integrable_of_hasCompactSupport hu₀_cs
  have hv₀_int : Integrable v₀ volume := hv₀_cont.integrable_of_hasCompactSupport hv₀_cs
  have hu₀_mem2 : MemLp u₀ 2 volume := hu₀_cont.memLp_of_hasCompactSupport hu₀_cs
  have hv₀_mem2 : MemLp v₀ 2 volume := hv₀_cont.memLp_of_hasCompactSupport hv₀_cs
  have hu_eq : invSinShiftPosCLM α w hα hw fLp = hu₀_mem2.toLp u₀ := by
    apply Lp.ext
    filter_upwards [coeFn_invSinShiftPosCLM hα hw fLp,
      (hf₀.memLp_of_hasCompactSupport (p := 2) hcf₀).coeFn_toLp, hu₀_mem2.coeFn_toLp]
      with t h1 h2 h3
    rw [h1, h2, h3]
  have hv_eq : invSinShiftPosCLM α w hα hw φLp = hv₀_mem2.toLp v₀ := by
    apply Lp.ext
    filter_upwards [coeFn_invSinShiftPosCLM hα hw φLp,
      (hφ₀.memLp_of_hasCompactSupport (p := 2) hcφ₀).coeFn_toLp, hv₀_mem2.coeFn_toLp]
      with x h1 h2 h3
    rw [h1, h2, h3]
  have hfixed_m : ∀ m : ℤ,
      ∑' k : ℤ, ⟪gaborSystemLp g α β (k, m), fLp⟫_ℂ * ⟪φLp, gaborSystemLp g α β (k, m)⟫_ℂ =
      ((Real.pi / α : ℝ) : ℂ) * ∫ ξ : ℝ,
        Set.indicator (Set.Icc (-(2 * α)⁻¹ + β * m) ((2 * α)⁻¹ + β * m))
          (fun x : ℝ ↦ (Real.pi : ℂ) * Complex.exp (4 * Real.pi * w * (x - β * m))) ξ *
          ⟪(Lp.fourierTransformₗᵢ ℝ ℂ (invSinShiftPosCLM α w hα hw φLp) : ℝ → ℂ) ξ,
            (Lp.fourierTransformₗᵢ ℝ ℂ (invSinShiftPosCLM α w hα hw fLp) : ℝ → ℂ) ξ⟫_ℂ := by
    intro m
    let F : ℤ → ℝ × ℝ → ℂ := fun k p ↦
      (f₀ p.1 * Complex.exp (-2 * Real.pi * Complex.I * β * m * p.1) *
        ((p.1 : ℂ) - α * (k : ℂ) + Complex.I * w)⁻¹) *
      (star (φ₀ p.2) * Complex.exp (2 * Real.pi * Complex.I * β * m * p.2) *
        ((p.2 : ℂ) - α * (k : ℂ) - Complex.I * w)⁻¹)
    have hF_eq : ∀ k : ℤ,
        ⟪gaborSystemLp g α β (k, m), fLp⟫_ℂ * ⟪φLp, gaborSystemLp g α β (k, m)⟫_ℂ =
          ∫ p : ℝ × ℝ, F k p ∂(volume.prod volume) := fun k ↦ by
      rw [inner_gaborSystemLp_cauchy_eq hw hf₀ hcf₀ k m,
        inner_gaborSystemLp_cauchy_right_eq hw hφ₀ hcφ₀ k m, ← integral_prod_mul]
    simp_rw [hF_eq]
    have hF_int : ∀ k : ℤ, Integrable (F k) (volume.prod volume) := fun k ↦ by
      have ha : Integrable (fun t : ℝ ↦
          f₀ t * Complex.exp (-2 * Real.pi * Complex.I * β * m * t) *
            ((t : ℂ) - α * (k : ℂ) + Complex.I * w)⁻¹) volume :=
        (integrable_mul_exp_inv_shift (α := α) hw (-2 * Real.pi * β * m) w (abs_of_pos hw) k
          (hf₀.integrable_of_hasCompactSupport hcf₀)).congr (.of_forall fun t ↦ by
            push_cast; ring_nf)
      have hb : Integrable (fun x : ℝ ↦
          star (φ₀ x) * Complex.exp (2 * Real.pi * Complex.I * β * m * x) *
            ((x : ℂ) - α * (k : ℂ) - Complex.I * w)⁻¹) volume :=
        (integrable_mul_exp_inv_shift (α := α) hw (2 * Real.pi * β * m) (-w)
          (by rw [abs_neg, abs_of_pos hw]) k
          ((continuous_star.comp hφ₀).integrable_of_hasCompactSupport
            (hcφ₀.comp_left (star_zero (R := ℂ))))).congr (.of_forall fun x ↦ by
              dsimp only [Function.comp_apply]; push_cast; ring_nf)
      exact ha.mul_prod hb
    let S : Set (ℝ × ℝ) := Set.Icc (-R) R ×ˢ Set.Icc (-R) R
    have hS_meas : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
    have hS_vol : (volume.prod volume).real S = (2 * R) ^ 2 := by
      rw [Measure.real_def, Measure.prod_prod, Real.volume_Icc]
      simp only [sub_neg_eq_add, show R + R = 2 * R by ring, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 * R), sq]
    let K₀ : ℕ := Nat.ceil ((2 * R) / α) + 1
    let B : ℤ → ℝ := fun k ↦
      if (k.natAbs : ℕ) ≤ K₀ then Mf * Mφ * (w⁻¹ * w⁻¹)
      else Mf * Mφ * ((α / 2) ^ 2)⁻¹ * ((k : ℝ) ^ 2)⁻¹
    have hF_bound : ∀ (k : ℤ) (p : ℝ × ℝ), ‖F k p‖ ≤ (Set.indicator S (fun _ ↦ B k)) p := by
      intro k p
      by_cases hp : p ∈ S
      · rw [Set.indicator_of_mem hp]
        dsimp only [F]
        have hce1 : ‖Complex.exp (-2 * Real.pi * Complex.I * β * m * p.1)‖ = 1 := by
          rw [show -2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) * (m : ℂ) * (p.1 : ℂ) =
            ((-2 * Real.pi * β * m * p.1 : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        have hce2 : ‖Complex.exp (2 * Real.pi * Complex.I * β * m * p.2)‖ = 1 := by
          rw [show 2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) * (m : ℂ) * (p.2 : ℂ) =
            ((2 * Real.pi * β * m * p.2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, hce1, hce2, mul_one, mul_one,
          norm_star]
        have hnorm_fac : ‖f₀ p.1‖ * ‖φ₀ p.2‖ ≤ Mf * Mφ :=
          mul_le_mul (hf_bd p.1) (hφ_bd p.2) (norm_nonneg _) hMf
        have hp2_rw : (p.2 : ℂ) - α * (k : ℂ) - Complex.I * w =
            (p.2 : ℂ) - α * (k : ℂ) + Complex.I * ((-w : ℝ) : ℂ) := by push_cast; ring
        dsimp only [B]; split_ifs with hk
        · have h1 := norm_inv_sub_mul_add_I_le_inv (α := α) hw k (t := p.1) (abs_of_pos hw)
          have h2 : ‖((p.2 : ℂ) - α * (k : ℂ) - Complex.I * w)⁻¹‖ ≤ w⁻¹ := by
            rw [hp2_rw]; exact norm_inv_sub_mul_add_I_le_inv hw k (by rw [abs_neg, abs_of_pos hw])
          calc ‖f₀ p.1‖ * ‖((p.1 : ℂ) - α * (k : ℂ) + Complex.I * w)⁻¹‖ *
                (‖φ₀ p.2‖ * ‖((p.2 : ℂ) - α * (k : ℂ) - Complex.I * w)⁻¹‖)
              = (‖f₀ p.1‖ * ‖φ₀ p.2‖) *
                  (‖((p.1 : ℂ) - α * (k : ℂ) + Complex.I * w)⁻¹‖ *
                   ‖((p.2 : ℂ) - α * (k : ℂ) - Complex.I * w)⁻¹‖) := by ring
            _ ≤ Mf * Mφ * (w⁻¹ * w⁻¹) := by gcongr
        · have hceil : (2 * R) / α ≤ (K₀ : ℝ) := by
            have : (2 * R) / α ≤ ↑(Nat.ceil ((2 * R) / α)) := Nat.le_ceil _
            dsimp only [K₀]; push_cast; linarith
          have hi1 := norm_inv_sub_mul_add_I_le hα hk hceil (s := w) (abs_le.mpr hp.1)
          have hi2 : ‖((p.2 : ℂ) - α * (k : ℂ) - Complex.I * w)⁻¹‖ ≤
              ((α / 2) * (k.natAbs : ℝ))⁻¹ := by
            rw [hp2_rw]; exact norm_inv_sub_mul_add_I_le hα hk hceil (abs_le.mpr hp.2)
          have hksq : (k.natAbs : ℝ) ^ 2 = (k : ℝ) ^ 2 := by
            rw [← Int.cast_natCast k.natAbs]; exact_mod_cast Int.natAbs_sq k
          calc ‖f₀ p.1‖ * ‖((p.1 : ℂ) - α * (k : ℂ) + Complex.I * w)⁻¹‖ *
                (‖φ₀ p.2‖ * ‖((p.2 : ℂ) - α * (k : ℂ) - Complex.I * w)⁻¹‖)
              = (‖f₀ p.1‖ * ‖φ₀ p.2‖) *
                  (‖((p.1 : ℂ) - α * (k : ℂ) + Complex.I * w)⁻¹‖ *
                   ‖((p.2 : ℂ) - α * (k : ℂ) - Complex.I * w)⁻¹‖) := by ring
            _ ≤ Mf * Mφ * (((α / 2) * (k.natAbs : ℝ))⁻¹ * ((α / 2) * (k.natAbs : ℝ))⁻¹) := by
                gcongr
            _ = Mf * Mφ * ((α / 2) ^ 2)⁻¹ * ((k : ℝ) ^ 2)⁻¹ := by rw [← hksq]; ring
      · rw [Set.indicator_of_notMem hp]
        have hzero : f₀ p.1 = 0 ∨ φ₀ p.2 = 0 := by
          by_contra hnz; push Not at hnz
          exact hp ⟨abs_le.mp (hf_supp p.1 hnz.1), abs_le.mp (hφ_supp p.2 hnz.2)⟩
        rcases hzero with h1 | h2 <;> simp [F, *]
    have hB_sum : Summable (fun k : ℤ ↦ ∫ p : ℝ × ℝ, ‖F k p‖ ∂(volume.prod volume)) := by
      have hS_fin : (volume.prod volume) S < ∞ := by
        rw [Measure.prod_prod, Real.volume_Icc]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
      have hle_int : ∀ k : ℤ,
          ∫ p : ℝ × ℝ, ‖F k p‖ ∂(volume.prod volume) ≤ (2 * R) ^ 2 * B k := fun k ↦ by
        calc ∫ p : ℝ × ℝ, ‖F k p‖ ∂(volume.prod volume)
            ≤ ∫ p : ℝ × ℝ, Set.indicator S (fun _ ↦ B k) p ∂(volume.prod volume) :=
              integral_mono (hF_int k).norm
                ((integrable_indicator_iff hS_meas).mpr (integrableOn_const hS_fin.ne))
                (hF_bound k)
          _ = (2 * R) ^ 2 * B k := by
              rw [integral_indicator hS_meas, setIntegral_const, smul_eq_mul, hS_vol]
      have hnat_sq : Summable (fun k : ℤ ↦ ((k : ℝ) ^ 2)⁻¹) := by
        have h2 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) :=
          (Real.summable_one_div_nat_pow.mpr one_lt_two).congr fun n ↦ by simp [one_div]
        exact summable_int_iff_summable_nat_and_neg.mpr ⟨h2, h2.congr fun n ↦ by simp⟩
      have hB_tail : Summable (fun k : ℤ ↦ (2 * R) ^ 2 *
          (Mf * Mφ * ((α / 2) ^ 2)⁻¹ * ((k : ℝ) ^ 2)⁻¹)) :=
        (hnat_sq.mul_left _).mul_left _
      have hdiff_sum : Summable (fun k : ℤ ↦
          (2 * R) ^ 2 * B k - (2 * R) ^ 2 * (Mf * Mφ * ((α / 2) ^ 2)⁻¹ * ((k : ℝ) ^ 2)⁻¹)) := by
        refine summable_of_ne_finset_zero (s := Finset.Icc (-(K₀ : ℤ)) (K₀ : ℤ)) fun k hk ↦ ?_
        have hgt : ¬(k.natAbs ≤ K₀) := fun hle ↦ hk (by rw [Finset.mem_Icc]; omega)
        simp [B, hgt]
      exact ((hB_tail.add hdiff_sum).congr fun k ↦ by ring).of_nonneg_of_le
        (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hle_int
    let Mm : ℝ → ℂ := fun ξ ↦
      Set.indicator (Set.Icc (-(2 * α)⁻¹ + β * m) ((2 * α)⁻¹ + β * m))
        (fun x : ℝ ↦ (Real.pi : ℂ) * Complex.exp (4 * Real.pi * w * (x - β * m))) ξ
    have hsum_F : ∀ p : ℝ × ℝ, ∑' k : ℤ, F k p =
        ((Real.pi / α : ℝ) : ℂ) * (star (v₀ p.2) * u₀ p.1 * ∫ ξ : ℝ,
          Complex.exp (2 * Real.pi * Complex.I * (p.2 - p.1) * ξ) * Mm ξ) := fun p ↦ by
      have hpf := (hasSum_cauchyKernel_partialFraction hα hw p.1 p.2).mul_left
        (f₀ p.1 * star (φ₀ p.2) * Complex.exp (2 * Real.pi * Complex.I * β * m * (p.2 - p.1)))
      have hF_congr : (fun k : ℤ ↦ f₀ p.1 * star (φ₀ p.2) *
            Complex.exp (2 * Real.pi * Complex.I * β * m * (p.2 - p.1)) *
            (((p.1 : ℂ) - α * (k : ℂ) + Complex.I * w)⁻¹ *
              ((p.2 : ℂ) - α * (k : ℂ) - Complex.I * w)⁻¹)) = fun k ↦ F k p := funext fun k ↦ by
        dsimp only [F]
        rw [show (2 * Real.pi * Complex.I * (β : ℂ) * (m : ℂ) * ((p.2 : ℂ) - (p.1 : ℂ))) =
          -2 * Real.pi * Complex.I * (β : ℂ) * (m : ℂ) * (p.1 : ℂ) +
          2 * Real.pi * Complex.I * (β : ℂ) * (m : ℂ) * (p.2 : ℂ) by ring, Complex.exp_add]
        ring
      rw [hF_congr] at hpf
      have hint_comb := integral_exp_mul_combTerm (β := β) hα hw m (p.2 - p.1)
      have hcast : ∀ ξ : ℝ,
          Complex.exp (2 * Real.pi * Complex.I * ((p.2 - p.1 : ℝ) : ℂ) * ξ) =
            Complex.exp (2 * Real.pi * Complex.I * ((p.2 : ℂ) - (p.1 : ℂ)) * ξ) := fun ξ ↦ by
        push_cast; rfl
      simp_rw [hcast] at hint_comb
      rw [hpf.tsum_eq, hint_comb,
        show ((p.2 - p.1 : ℝ) : ℂ) = (p.2 : ℂ) - (p.1 : ℂ) by push_cast; rfl]
      have hstar_sin : (sinShiftNeg α w p.2)⁻¹ = star ((sinShiftPos α w p.2)⁻¹) := by
        rw [star_inv₀, star_sinShiftPos]
      dsimp only [u₀, v₀]; rw [star_mul, hstar_sin]; ring
    rw [MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hB_sum]
    simp_rw [hsum_F, integral_const_mul]
    congr 1
    let G : (ℝ × ℝ) × ℝ → ℂ := fun z ↦ star (v₀ z.1.2) * u₀ z.1.1 *
      (Complex.exp (2 * Real.pi * Complex.I * (z.1.2 - z.1.1) * z.2) * Mm z.2)
    have hG_int : Integrable G ((volume.prod volume).prod volume) := by
      have hmaj : Integrable (fun z : (ℝ × ℝ) × ℝ ↦ (‖u₀ z.1.1‖ * ‖v₀ z.1.2‖) * ‖Mm z.2‖)
          ((volume.prod volume).prod volume) :=
        (hu₀_int.norm.mul_prod hv₀_int.norm).mul_prod (integrable_combTermC α β w m).norm
      have hm1 : Continuous (fun z : (ℝ × ℝ) × ℝ ↦ star (v₀ z.1.2) * u₀ z.1.1 *
          Complex.exp (2 * Real.pi * Complex.I * (z.1.2 - z.1.1) * z.2)) :=
        ((Complex.continuous_conj.comp (hv₀_cont.comp (continuous_snd.comp continuous_fst))).mul
          (hu₀_cont.comp (continuous_fst.comp continuous_fst))).mul (by fun_prop)
      have hm2 : Measurable (fun z : (ℝ × ℝ) × ℝ ↦ Mm z.2) :=
        ((by fun_prop : Continuous fun x : ℝ ↦ (Real.pi : ℂ) *
          Complex.exp (4 * Real.pi * w * (x - β * m))).measurable.indicator
          measurableSet_Icc).comp continuous_snd.measurable
      refine hmaj.mono' ((hm1.aestronglyMeasurable.mul hm2.aestronglyMeasurable).congr
        (.of_forall fun z ↦ by dsimp only [Pi.mul_apply, G]; ring)) (.of_forall fun z ↦ ?_)
      dsimp only [G]
      have hce :
          ‖Complex.exp (2 * Real.pi * Complex.I * ((z.1.2 : ℂ) - (z.1.1 : ℂ)) * (z.2 : ℂ))‖ =
            1 := by
        rw [show 2 * (Real.pi : ℂ) * Complex.I * ((z.1.2 : ℂ) - (z.1.1 : ℂ)) * (z.2 : ℂ) =
          ((2 * Real.pi * (z.1.2 - z.1.1) * z.2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul (star (v₀ z.1.2) * u₀ z.1.1), norm_mul (star (v₀ z.1.2)),
        norm_mul (Complex.exp _), hce, one_mul, norm_star]
      exact le_of_eq (by ring)
    have hpull : (fun p : ℝ × ℝ ↦ star (v₀ p.2) * u₀ p.1 * ∫ ξ : ℝ,
          Complex.exp (2 * Real.pi * Complex.I * (p.2 - p.1) * ξ) * Mm ξ) =
        fun p : ℝ × ℝ ↦ ∫ ξ : ℝ, G (p, ξ) := funext fun p ↦ by rw [← integral_const_mul]
    rw [hpull, integral_integral_swap (f := fun p ξ ↦ G (p, ξ)) hG_int]
    have hinner_eval : (fun ξ : ℝ ↦ ∫ p : ℝ × ℝ, G (p, ξ) ∂(volume.prod volume)) =
        fun ξ : ℝ ↦ Mm ξ * ⟪𝓕 v₀ ξ, 𝓕 u₀ ξ⟫_ℂ := funext fun ξ ↦ by
      have hG_sep : (fun p : ℝ × ℝ ↦ G (p, ξ)) =
          fun p : ℝ × ℝ ↦ Mm ξ * ((u₀ p.1 * Complex.exp (-2 * Real.pi * Complex.I * p.1 * ξ)) *
            star (v₀ p.2 * Complex.exp (-2 * Real.pi * Complex.I * p.2 * ξ))) := funext fun p ↦ by
        have hstar : star (v₀ p.2 * Complex.exp (-2 * Real.pi * Complex.I * p.2 * ξ)) =
            star (v₀ p.2) * Complex.exp (2 * Real.pi * Complex.I * p.2 * ξ) := by
          rw [star_mul, mul_comm (star (Complex.exp _)), Complex.star_def, ← Complex.exp_conj]
          congr 2; simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
          ring
        have hexp : Complex.exp (2 * Real.pi * Complex.I * ((p.2 : ℂ) - (p.1 : ℂ)) * (ξ : ℂ)) =
            Complex.exp (2 * Real.pi * Complex.I * (p.2 : ℂ) * (ξ : ℂ)) *
              Complex.exp (-2 * Real.pi * Complex.I * (p.1 : ℂ) * (ξ : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; ring
        dsimp only [G]; rw [hstar, hexp]; ring
      rw [hG_sep, integral_const_mul,
        integral_prod_mul (fun t : ℝ ↦ u₀ t * Complex.exp (-2 * Real.pi * Complex.I * t * ξ))
          (fun x : ℝ ↦ star (v₀ x * Complex.exp (-2 * Real.pi * Complex.I * x * ξ)))]
      simp_rw [Complex.star_def]
      rw [integral_conj,
        mul_comm (∫ x : ℝ, u₀ x * Complex.exp (-2 * Real.pi * Complex.I * x * ξ))]
      have hFour : ∀ (w₀ : ℝ → ℂ),
          ∫ t : ℝ, w₀ t * Complex.exp (-2 * Real.pi * Complex.I * t * ξ) = 𝓕 w₀ ξ := fun w₀ ↦ by
        rw [Real.fourier_real_eq_integral_exp_smul]
        refine integral_congr_ae (.of_forall fun t ↦ ?_)
        dsimp only; rw [smul_eq_mul, mul_comm (w₀ t)]; congr 2; push_cast; ring
      rw [hFour u₀, hFour v₀, RCLike.inner_apply]; ring
    rw [hinner_eval]
    refine integral_congr_ae ?_
    have hFu_lp := hu₀_int.coeFn_fourier_toLp hu₀_mem2
    have hFv_lp := hv₀_int.coeFn_fourier_toLp hv₀_mem2
    rw [← hu_eq] at hFu_lp
    rw [← hv_eq] at hFv_lp
    filter_upwards [hFu_lp, hFv_lp] with ξ h1 h2
    dsimp only [Mm]; rw [← h1, ← h2]; rfl
  refine ⟨hfixed_m, ?_⟩
  have hswap := (Equiv.prodComm ℤ ℤ).hasSum_iff.mpr hframeSum
  have hsum_iter : ⟪φLp, gaborFrameCLM hf fLp⟫_ℂ =
      ∑' m : ℤ, ∑' k : ℤ,
        ⟪gaborSystemLp g α β (k, m), fLp⟫_ℂ * ⟪φLp, gaborSystemLp g α β (k, m)⟫_ℂ := by
    rw [← hswap.tsum_eq]
    exact hswap.summable.tsum_prod' fun m ↦ hswap.summable.comp_injective fun a b h ↦ by
      injection h
  rw [hsum_iter]
  simp_rw [hfixed_m, tsum_mul_left]
  rw [inner_cauchyFrameOperatorFormulaCLM hα hβ hw φLp fLp]
  congr 1
  exact tsum_integral_combTerm_mul (w := w) hα hβ
    (L2.integrable_inner (𝕜 := ℂ) (Lp.fourierTransformₗᵢ ℝ ℂ (invSinShiftPosCLM α w hα hw φLp))
      (Lp.fourierTransformₗᵢ ℝ ℂ (invSinShiftPosCLM α w hα hw fLp)))

/-! ### 4. Theorem 1.2: Frame operator $S$ and inverse $S^{-1}$ on $L^2(\mathbb{R}, \mathbb{C})$
-/

/-- **Theorem 1.2 (`\label{main2}`, frame operator $S$)**: for $\alpha, \beta, w > 0$ with
$\alpha\beta \le 1$, the Gabor frame operator $S = S^{\alpha,\beta}$ of `cauchyKernelLp (w : ℂ)`
equals `cauchyFrameOperatorFormulaCLM α β w hα hβ hw`. -/
theorem gaborFrameCLM_cauchyKernelLp_eq {α β w : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β ≤ 1) (hw : 0 < w) :
    gaborFrameCLM (isGaborFrameLp_cauchyKernelLp (w := (w : ℂ)) hα hβ hαβ
        (by simpa using hw.ne')) =
      cauchyFrameOperatorFormulaCLM α β w hα hβ hw := by
  let S := gaborFrameCLM
    (isGaborFrameLp_cauchyKernelLp (w := (w : ℂ)) hα hβ hαβ (by simpa using hw.ne'))
  let T := cauchyFrameOperatorFormulaCLM α β w hα hβ hw
  let D : Set (Lp ℂ 2 (volume : Measure ℝ)) :=
    {f | ∃ g : ℝ → ℂ, f =ᵐ[volume] g ∧ HasCompactSupport g ∧ ContDiff ℝ (⊤ : ℕ∞) g}
  have hD_dense : Dense D :=
    MeasureTheory.Lp.dense_hasCompactSupport_contDiff (E := ℝ) (F := ℂ) (μ := volume)
      (p := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top
  have hD_eq : ∀ f ∈ D, S f = T f := by
    intro f ⟨f₀, hf_ae, hcf₀, hdf₀⟩
    have hf_eq : f = (hdf₀.continuous.memLp_of_hasCompactSupport (p := 2) hcf₀).toLp f₀ :=
      Lp.ext (hf_ae.trans (hdf₀.continuous.memLp_of_hasCompactSupport hcf₀).coeFn_toLp.symm)
    have hinner_D : ∀ φ ∈ D, ⟪φ, S f⟫_ℂ = ⟪φ, T f⟫_ℂ := by
      intro φ ⟨φ₀, hφ_ae, hcφ₀, hdφ₀⟩
      have hφ_eq : φ = (hdφ₀.continuous.memLp_of_hasCompactSupport (p := 2) hcφ₀).toLp φ₀ :=
        Lp.ext (hφ_ae.trans (hdφ₀.continuous.memLp_of_hasCompactSupport hcφ₀).coeFn_toLp.symm)
      rw [hf_eq, hφ_eq]
      exact (inner_gaborFrameCLM_hasCompactSupport hα hβ hαβ hw hdf₀.continuous hcf₀
        hdφ₀.continuous hcφ₀).2
    have hsub : Set.univ ⊆ {φ : Lp ℂ 2 (volume : Measure ℝ) | ⟪φ, S f⟫_ℂ = ⟪φ, T f⟫_ℂ} := by
      rw [← hD_dense.closure_eq]
      exact closure_minimal hinner_D (isClosed_eq
        (continuous_id.inner continuous_const) (continuous_id.inner continuous_const))
    have hdiff : ⟪S f - T f, S f⟫_ℂ = ⟪S f - T f, T f⟫_ℂ := hsub (Set.mem_univ (S f - T f))
    rw [← sub_eq_zero, ← inner_sub_right] at hdiff
    have hnorm : ‖S f - T f‖ ^ 2 = 0 := by
      rw [← Complex.ofReal_eq_zero]
      rwa [show ((‖S f - T f‖ ^ 2 : ℝ) : ℂ) = ⟪S f - T f, S f - T f⟫_ℂ from
        Complex.ext (by simp) (by simp)]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))
  have hsub_op : Set.univ ⊆ {f : Lp ℂ 2 (volume : Measure ℝ) | S f = T f} := by
    rw [← hD_dense.closure_eq]
    exact closure_minimal hD_eq (isClosed_eq S.continuous T.continuous)
  ext1 f; exact hsub_op (Set.mem_univ f)

/-- Pointwise evaluation form of `gaborFrameCLM_cauchyKernelLp_eq`. -/
theorem gaborFrameCLM_cauchyKernelLp_apply {α β w : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β ≤ 1) (hw : 0 < w) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    gaborFrameCLM (isGaborFrameLp_cauchyKernelLp (w := (w : ℂ)) hα hβ hαβ
        (by simpa using hw.ne')) f =
      cauchyFrameOperatorFormulaCLM α β w hα hβ hw f :=
  DFunLike.congr_fun (gaborFrameCLM_cauchyKernelLp_eq hα hβ hαβ hw) f

/-- **Theorem 1.2 (`\label{main2}`, inverse frame operator $S^{-1}$)**: for $\alpha, \beta, w > 0$
with $\alpha\beta \le 1$, `(gaborFrameEquiv _).symm` equals
`cauchyInvFrameOperatorFormulaCLM α β w hα hβ hαβ`. -/
theorem gaborFrameEquiv_symm_cauchyKernelLp_eq {α β w : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β ≤ 1) (hw : 0 < w) :
    ((gaborFrameEquiv (isGaborFrameLp_cauchyKernelLp (w := (w : ℂ)) hα hβ hαβ
        (by simpa using hw.ne'))).symm :
      Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) =
      cauchyInvFrameOperatorFormulaCLM α β w hα hβ hαβ := by
  let hf := isGaborFrameLp_cauchyKernelLp (w := (w : ℂ)) hα hβ hαβ (by simpa using hw.ne')
  let S_inv := cauchyInvFrameOperatorFormulaCLM α β w hα hβ hαβ
  let E_inv : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    (gaborFrameEquiv hf).symm
  have hcomp_id : E_inv ∘L cauchyFrameOperatorFormulaCLM α β w hα hβ hw =
      ContinuousLinearMap.id ℂ _ := by
    rw [← gaborFrameCLM_cauchyKernelLp_eq hα hβ hαβ hw]
    ext1 f
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, E_inv,
      ← gaborFrameEquiv_apply _ f]
    exact (gaborFrameEquiv hf).symm_apply_apply f
  calc E_inv = E_inv ∘L ContinuousLinearMap.id ℂ _ := (ContinuousLinearMap.comp_id E_inv).symm
    _ = E_inv ∘L (cauchyFrameOperatorFormulaCLM α β w hα hβ hw ∘L S_inv) := by
        rw [cauchyFrameOperatorFormulaCLM_comp_inv α β w hα hβ hαβ hw]
    _ = (E_inv ∘L cauchyFrameOperatorFormulaCLM α β w hα hβ hw) ∘L S_inv :=
        (ContinuousLinearMap.comp_assoc _ _ _).symm
    _ = S_inv := by rw [hcomp_id, ContinuousLinearMap.id_comp]

/-- Pointwise evaluation form of `gaborFrameEquiv_symm_cauchyKernelLp_eq`. -/
theorem gaborFrameEquiv_symm_cauchyKernelLp_apply {α β w : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β ≤ 1) (hw : 0 < w) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (gaborFrameEquiv (isGaborFrameLp_cauchyKernelLp (w := (w : ℂ)) hα hβ hαβ
        (by simpa using hw.ne'))).symm f =
      cauchyInvFrameOperatorFormulaCLM α β w hα hβ hαβ f :=
  DFunLike.congr_fun (gaborFrameEquiv_symm_cauchyKernelLp_eq hα hβ hαβ hw) f

/-- Direct `α * β ≤ 1` form of Theorem 1.2 (`\label{main2}`, frame operator $S$): alias for
`gaborFrameCLM_cauchyKernelLp_eq`. -/
theorem gaborFrameCLM_cauchyKernelLp_eq_of_mul_le_one {α β w : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β ≤ 1) (hw : 0 < w) :
    gaborFrameCLM (isGaborFrameLp_cauchyKernelLp (w := (w : ℂ)) hα hβ hαβ
        (by simpa using hw.ne')) =
      cauchyFrameOperatorFormulaCLM α β w hα hβ hw :=
  gaborFrameCLM_cauchyKernelLp_eq hα hβ hαβ hw

/-- Direct `α * β ≤ 1` form of Theorem 1.2 (`\label{main2}`, inverse frame operator $S^{-1}$):
alias for `gaborFrameEquiv_symm_cauchyKernelLp_eq`. -/
theorem gaborFrameEquiv_symm_cauchyKernelLp_eq_of_mul_le_one {α β w : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β ≤ 1) (hw : 0 < w) :
    ((gaborFrameEquiv
      (isGaborFrameLp_cauchyKernelLp (w := (w : ℂ)) hα hβ hαβ
        (by simpa using hw.ne'))).symm :
      Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) =
      cauchyInvFrameOperatorFormulaCLM α β w hα hβ hαβ :=
  gaborFrameEquiv_symm_cauchyKernelLp_eq hα hβ hαβ hw

private lemma fourierInv_cauchyCombSymbol_mul_fourier_schwartz {α β w : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hw : 0 < w) {u₀ : ℝ → ℂ}
    (hu₀_cs : HasCompactSupport u₀) (hu₀_cd : ContDiff ℝ (⊤ : ℕ∞) u₀) (x : ℝ) :
    𝓕⁻ (fun ξ : ℝ ↦ cauchyCombSymbol α β w ξ * 𝓕 (hu₀_cs.toSchwartzMap hu₀_cd) ξ) x =
      ((β⁻¹ : ℝ) : ℂ) * ∑' n : ℤ,
        u₀ (x - n / β) * sinDivKernel α (2 * w) (n / β) := by
  let uS : 𝓢(ℝ, ℂ) := hu₀_cs.toSchwartzMap hu₀_cd
  have hu₀_int : Integrable u₀ volume := hu₀_cd.continuous.integrable_of_hasCompactSupport hu₀_cs
  let Mm : ℤ → ℝ → ℂ := fun m ξ ↦
    Set.indicator (Set.Icc (-(2 * α)⁻¹ + β * m) ((2 * α)⁻¹ + β * m))
      (fun y : ℝ ↦ (Real.pi : ℂ) * Complex.exp (4 * Real.pi * w * (y - β * m))) ξ
  have hMm_meas : ∀ m : ℤ, Measurable (Mm m) := fun m ↦
    (by fun_prop : Continuous fun y : ℝ ↦ (Real.pi : ℂ) *
      Complex.exp (4 * Real.pi * w * (y - β * m))).measurable.indicator measurableSet_Icc
  let φ : ℝ → ℂ := fun ξ ↦ Complex.exp (2 * Real.pi * Complex.I * x * ξ) * 𝓕 uS ξ
  have hφ_int : Integrable φ volume := by
    refine ((𝓕 uS).integrable.bdd_mul (c := 1)
      (by fun_prop : Continuous fun ξ : ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * x * ξ)).aestronglyMeasurable
      (.of_forall fun ξ ↦ ?_)).congr (.of_forall fun ξ ↦ rfl)
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (ξ : ℂ) =
      ((2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hK_cd : ContDiff ℝ (⊤ : ℕ∞) (sinDivKernel α (2 * w)) := by
    rw [sinDivKernel_def]
    refine ContDiff.mul ((Complex.contDiff_sin.restrict_scalars ℝ).comp
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.sub contDiff_const))) ?_
    have hw2 : ((2 * w : ℝ) : ℂ).re ≠ 0 := by simpa using (by positivity : 0 < 2 * w).ne'
    exact (Complex.ofRealCLM.contDiff.sub contDiff_const).inv (sub_I_mul_ne_zero hw2)
  let Φ₀ : ℝ → ℂ := fun y ↦ u₀ (x - y / β) * sinDivKernel α (2 * w) (y / β)
  let e : ℝ ≃ₜ ℝ :=
    { toFun := fun y ↦ x - y / β
      invFun := fun t ↦ β * (x - t)
      left_inv := fun y ↦ by field_simp [hβ.ne']; ring
      right_inv := fun t ↦ by field_simp [hβ.ne']; ring }
  have hΦ_cs : HasCompactSupport Φ₀ :=
    (hu₀_cs.comp_isClosedEmbedding e.isClosedEmbedding).mul_right
  have hΦ_cd : ContDiff ℝ (⊤ : ℕ∞) Φ₀ :=
    (hu₀_cd.comp (contDiff_const.sub (contDiff_id.div_const β))).mul
      (hK_cd.comp (contDiff_id.div_const β))
  let Φ : 𝓢(ℝ, ℂ) := hΦ_cs.toSchwartzMap hΦ_cd
  have hterm : ∀ m : ℤ, ∫ ξ : ℝ, Mm m ξ * φ ξ = ((β⁻¹ : ℝ) : ℂ) * 𝓕 Φ (-m) := fun m ↦ by
    let H : ℝ × ℝ → ℂ := fun p ↦
      u₀ p.2 * (Complex.exp (2 * Real.pi * Complex.I * ((x - p.2 : ℝ) : ℂ) * p.1) * Mm m p.1)
    have hH_int : Integrable H (volume.prod volume) := by
      have hmaj : Integrable (fun p : ℝ × ℝ ↦ ‖Mm m p.1‖ * ‖u₀ p.2‖) (volume.prod volume) :=
        (integrable_combTermC α β w m).norm.mul_prod hu₀_int.norm
      have hm1 : Continuous (fun p : ℝ × ℝ ↦
          u₀ p.2 * Complex.exp (2 * Real.pi * Complex.I * ((x - p.2 : ℝ) : ℂ) * p.1)) :=
        (hu₀_cd.continuous.comp continuous_snd).mul (by fun_prop)
      have hm2 : Measurable (fun p : ℝ × ℝ ↦ Mm m p.1) :=
        (hMm_meas m).comp continuous_fst.measurable
      refine hmaj.mono' ((hm1.aestronglyMeasurable.mul hm2.aestronglyMeasurable).congr
        (.of_forall fun p ↦ by dsimp only [Pi.mul_apply, H]; ring)) (.of_forall fun p ↦ ?_)
      dsimp only [H]
      have hce :
          ‖Complex.exp (2 * Real.pi * Complex.I * ((x - p.2 : ℝ) : ℂ) * (p.1 : ℂ))‖ = 1 := by
        rw [show 2 * (Real.pi : ℂ) * Complex.I * ((x - p.2 : ℝ) : ℂ) * (p.1 : ℂ) =
          ((2 * Real.pi * (x - p.2) * p.1 : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, norm_mul, hce, one_mul]; exact le_of_eq (by ring)
    have hpull : (fun ξ : ℝ ↦ Mm m ξ * φ ξ) = fun ξ : ℝ ↦ ∫ t : ℝ, H (ξ, t) :=
      funext fun ξ ↦ by
        dsimp only [φ]
        rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul,
          ← mul_assoc, ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun t ↦ ?_)
        dsimp only [H]
        rw [smul_eq_mul, show (uS : ℝ → ℂ) t = u₀ t from rfl]
        have hexp :
            Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) *
              Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I) =
              Complex.exp (2 * Real.pi * Complex.I * ((x - t : ℝ) : ℂ) * (ξ : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        calc Mm m ξ * Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) *
              (Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I) * u₀ t)
            = u₀ t * ((Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) *
                Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I)) * Mm m ξ) := by ring
          _ = u₀ t * (Complex.exp (2 * Real.pi * Complex.I * ((x - t : ℝ) : ℂ) * (ξ : ℂ)) *
                Mm m ξ) := by rw [hexp]
    have hswap_t : ∫ ξ : ℝ, ∫ t : ℝ, H (ξ, t) =
        ∫ t : ℝ, u₀ t * (Complex.exp (2 * Real.pi * Complex.I * β * m * (x - t)) *
          sinDivKernel α (2 * w) (x - t)) := by
      rw [integral_integral_swap (f := fun ξ t ↦ H (ξ, t)) hH_int]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      dsimp only [H]
      rw [integral_const_mul, integral_exp_mul_combTerm hα hw m (x - t),
        show ((x - t : ℝ) : ℂ) = (x : ℂ) - (t : ℂ) by push_cast; rfl]
    let G : ℝ → ℂ := fun s ↦
      Complex.exp (2 * Real.pi * Complex.I * β * m * s) * (u₀ (x - s) * sinDivKernel α (2 * w) s)
    have hs_eq : (∫ t : ℝ, u₀ t * (Complex.exp (2 * Real.pi * Complex.I * β * m * (x - t)) *
          sinDivKernel α (2 * w) (x - t))) = ∫ s : ℝ, G s := by
      rw [← integral_add_left_eq_self G x, ← integral_neg_eq_self (fun t ↦ G (x + t))]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      dsimp only [G]
      rw [show x - (x + -t) = t by ring, show x + (-t : ℝ) = x - t by ring]
      push_cast; ring
    have hFΦ : 𝓕 Φ (-m) = (β : ℂ) * ∫ s : ℝ, G s := by
      rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
      have hcongr : (fun y : ℝ ↦ Complex.exp (↑(-2 * Real.pi * y * -(m : ℝ)) *
            Complex.I) • (Φ : ℝ → ℂ) y) = fun y : ℝ ↦ G (y / β) := funext fun y ↦ by
        dsimp only [G, Φ]
        rw [smul_eq_mul]
        change Complex.exp _ * (u₀ (x - y / β) * sinDivKernel α (2 * w) (y / β)) = _
        congr 1; congr 1
        push_cast; field_simp [hβ.ne']
      rw [hcongr, Measure.integral_comp_div G β, abs_of_pos hβ, Complex.real_smul]
    rw [hpull, hswap_t, hs_eq, hFΦ, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hβ.ne',
      Complex.ofReal_one, one_mul]
  rw [Real.fourierInv_eq']
  have hcongr : (fun ξ : ℝ ↦ Complex.exp (↑(2 * Real.pi * ⟪ξ, x⟫_ℝ) * Complex.I) •
        (cauchyCombSymbol α β w ξ * 𝓕 uS ξ)) = fun ξ : ℝ ↦ cauchyCombSymbol α β w ξ * φ ξ :=
    funext fun ξ ↦ by
      dsimp only [φ]
      rw [RCLike.inner_apply, conj_trivial, smul_eq_mul,
        show ↑(2 * Real.pi * (x * ξ)) * Complex.I = 2 * Real.pi * Complex.I * x * ξ by
          push_cast; ring]
      ring
  dsimp only [Mm] at hterm
  rw [hcongr, ← tsum_integral_combTerm_mul (w := w) hα hβ hφ_int]
  simp_rw [hterm, tsum_mul_left]
  congr 1
  have hneg : (∑' m : ℤ, (𝓕 Φ) (-(m : ℝ))) = ∑' m : ℤ, (𝓕 Φ) (m : ℝ) := by
    calc ∑' m : ℤ, (𝓕 Φ) (-(m : ℝ))
        = ∑' m : ℤ, (𝓕 Φ) (((-m : ℤ) : ℝ)) := by simp_rw [Int.cast_neg]
      _ = ∑' m : ℤ, (𝓕 Φ) (m : ℝ) := (Equiv.neg ℤ).tsum_eq (fun m : ℤ ↦ (𝓕 Φ) (m : ℝ))
  rw [hneg]
  have hpois := SchwartzMap.tsum_eq_tsum_fourier Φ 0
  have hfour0 : ∀ n : ℤ, fourier n ((0 : ℝ) : UnitAddCircle) = 1 := fun n ↦ by
    rw [fourier_coe_apply]; simp
  simp_rw [zero_add, hfour0, mul_one] at hpois
  exact hpois.symm

/-- **Regular-convolution / Poisson-summation formula for $f_0 \in C_c^\infty(\mathbb{R})$**:
when $f_0 \in C_c^\infty(\mathbb{R})$ (`HasCompactSupport f₀`, `ContDiff ℝ (⊤ : ℕ∞) f₀`) and
$\alpha, \beta, w > 0$ with $\alpha\beta \le 1$, the Gabor frame operator $S f_0$ equals a.e.
the regular Poisson-summed convolution
$$x \mapsto \frac{\pi}{\alpha \beta \sin(\frac{\pi}{\alpha}(x - i w))}
  \sum_{n \in \mathbb{Z}} \frac{f_0(x - n / \beta)}{\sin(\frac{\pi}{\alpha}(x - n / \beta + i w))}
  \frac{\sin(\frac{\pi}{\alpha}(n / \beta - 2 i w))}{n / \beta - 2 i w}.$$ -/
theorem coeFn_gaborFrameCLM_cauchyKernelLp_of_contDiff {α β w : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β ≤ 1) (hw : 0 < w)
    {f₀ : ℝ → ℂ} (hcf₀ : HasCompactSupport f₀) (hdf₀ : ContDiff ℝ (⊤ : ℕ∞) f₀) :
    (⇑(gaborFrameCLM
      (isGaborFrameLp_cauchyKernelLp (w := (w : ℂ)) hα hβ hαβ (by simpa using hw.ne'))
      ((hdf₀.continuous.memLp_of_hasCompactSupport (p := 2) hcf₀).toLp f₀)) : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ ↦ ((Real.pi / α : ℝ) : ℂ) * (sinShiftNeg α w x)⁻¹ *
        ((β⁻¹ : ℝ) : ℂ) * ∑' n : ℤ,
          (sinShiftPos α w (x - n / β))⁻¹ * f₀ (x - n / β) *
            sinDivKernel α (2 * w) (n / β) := by
  let fLp :=
    (hdf₀.continuous.memLp_of_hasCompactSupport (p := 2) (μ := (volume : Measure ℝ)) hcf₀).toLp f₀
  let u₀ : ℝ → ℂ := fun t ↦ (sinShiftPos α w t)⁻¹ * f₀ t
  have hsin_cd : ContDiff ℝ (⊤ : ℕ∞) (sinShiftPos α w) := by
    rw [sinShiftPos_def]
    exact (Complex.contDiff_sin.restrict_scalars ℝ).comp
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.add contDiff_const))
  have hu₀_cd : ContDiff ℝ (⊤ : ℕ∞) u₀ := (hsin_cd.inv (sinShiftPos_ne_zero hα hw)).mul hdf₀
  have hu₀_cs : HasCompactSupport u₀ := hcf₀.mul_left
  let uS : 𝓢(ℝ, ℂ) := hu₀_cs.toSchwartzMap hu₀_cd
  have hu_eq : invSinShiftPosCLM α w hα hw fLp = uS.toLp 2 := by
    apply Lp.ext
    filter_upwards [coeFn_invSinShiftPosCLM hα hw fLp,
      (hdf₀.continuous.memLp_of_hasCompactSupport (p := 2)
        (μ := (volume : Measure ℝ)) hcf₀).coeFn_toLp,
      uS.coeFn_toLp 2 volume] with t h1 h2 h3
    rw [h1, h2, h3]
    rfl
  let g : ℝ → ℂ := fun ξ ↦ cauchyCombSymbol α β w ξ * 𝓕 uS ξ
  let C : ℝ := Real.pi * ((⌊(α * β)⁻¹⌋₊ : ℝ) + 2) * Real.exp (2 * Real.pi * |w| / α)
  have hmeas_sym : AEStronglyMeasurable (cauchyCombSymbol α β w) volume := by
    rw [cauchyCombSymbol_def]
    exact (Complex.continuous_ofReal.measurable.comp
      (measurable_cauchyCombSpectrum hβ)).aestronglyMeasurable
  have hg₁ : Integrable g volume := by
    refine (𝓕 uS).integrable.bdd_mul (c := C) hmeas_sym (.of_forall fun ξ ↦ ?_)
    rw [norm_cauchyCombSymbol]; exact cauchyCombSpectrum_le hα hβ ξ
  have hw_ae : (⇑(cauchyCombSymbolLp α β w hα hβ • 𝓕 (uS.toLp 2) : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[
      volume] g := by
    rw [SchwartzMap.toLp_fourier_eq uS]
    filter_upwards [Lp.coeFn_lpSMul (r := 2) (cauchyCombSymbolLp α β w hα hβ) ((𝓕 uS).toLp 2),
      coeFn_cauchyCombSymbolLp α β w hα hβ, (𝓕 uS).coeFn_toLp 2] with ξ h1 h2 h3
    rw [h1, Pi.smul_apply', smul_eq_mul, h2, h3]
  have hmult_ae :
      (⇑(Lp.fourierMultiplierCLM ℂ (cauchyCombSymbolLp α β w hα hβ)
        (invSinShiftPosCLM α w hα hw fLp)) : ℝ → ℂ) =ᵐ[volume] 𝓕⁻ g := by
    rw [hu_eq, Lp.fourierMultiplierCLM_apply]
    refine Lp.ae_eq_of_toTemperedDistribution_apply_eq _
      hg₁.continuous_fourierInv.locallyIntegrable fun φ ↦ ?_
    rw [← Lp.fourierInv_toTemperedDistribution_eq]
    exact Lp.fourierInv_toTemperedDistribution_apply _ hg₁ hw_ae φ
  let v := Lp.fourierMultiplierCLM ℂ (cauchyCombSymbolLp α β w hα hβ)
    (invSinShiftPosCLM α w hα hw fLp)
  rw [gaborFrameCLM_cauchyKernelLp_eq_of_mul_le_one hα hβ hαβ hw,
    cauchyFrameOperatorFormulaCLM_apply]
  filter_upwards [Lp.coeFn_smul ((Real.pi / α : ℝ) : ℂ) (invSinShiftNegCLM α w hα hw v),
    coeFn_invSinShiftNegCLM hα hw v, hmult_ae] with x h1 h2 h3
  rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3,
    fourierInv_cauchyCombSymbol_mul_fourier_schwartz hα hβ hw hu₀_cs hu₀_cd x]
  ring

/-! ### 5. Corollary 1.3 and critical-hyperbola sharpness -/

private lemma gaborAnalysisEnergy_cauchyKernelLp_eq {α β w : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β ≤ 1) (hw : 0 < w) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    gaborAnalysisEnergy (cauchyKernelLp (w : ℂ) (by simpa using hw.ne')) α β f =
      (Real.pi / α) * ∫ ξ : ℝ, cauchyCombSpectrum α β w ξ *
        ‖(Lp.fourierTransformₗᵢ ℝ ℂ (invSinShiftPosCLM α w hα hw f) : ℝ → ℂ) ξ‖ ^ 2 := by
  have hw' : (w : ℂ).re ≠ 0 := by simpa using hw.ne'
  let hf := isGaborFrameLp_cauchyKernelLp (w := (w : ℂ)) hα hβ hαβ hw'
  have hC :
      ((gaborAnalysisEnergy (cauchyKernelLp (w : ℂ) hw') α β f : ℝ) : ℂ) =
        ((Real.pi / α : ℝ) : ℂ) * ∫ ξ : ℝ,
          ((cauchyCombSpectrum α β w ξ *
            ‖(Lp.fourierTransformₗᵢ ℝ ℂ (invSinShiftPosCLM α w hα hw f) : ℝ → ℂ) ξ‖ ^ 2 : ℝ) :
              ℂ) := by
    have h1 := inner_gaborFrameCLM_self hf f
    rw [gaborFrameCLM_cauchyKernelLp_apply hα hβ hαβ hw f] at h1
    have h2 := congrArg (starRingEnd ℂ) h1
    rw [inner_conj_symm, Complex.conj_ofReal] at h2
    rw [← h2, inner_cauchyFrameOperatorFormulaCLM hα hβ hw f f]
    congr 1
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [cauchyCombSymbol_apply, inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [integral_complex_ofReal, ← Complex.ofReal_mul] at hC
  exact Complex.ofReal_injective hC

private lemma integrable_cauchyCombSpectrum_mul_norm_sq {α β w : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (v : Lp ℂ 2 (volume : Measure ℝ)) :
    Integrable (fun ξ : ℝ ↦ cauchyCombSpectrum α β w ξ * ‖(v : ℝ → ℂ) ξ‖ ^ 2) volume := by
  let C : ℝ := Real.pi * ((⌊(α * β)⁻¹⌋₊ : ℝ) + 2) * Real.exp (2 * Real.pi * |w| / α)
  refine (Lp.memLp v).norm.integrable_sq.bdd_mul (c := C)
    (measurable_cauchyCombSpectrum hβ).aestronglyMeasurable (.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (cauchyCombSpectrum_nonneg α β w ξ)]
  exact cauchyCombSpectrum_le hα hβ ξ

private lemma sinh_exp_sub_pos {α w : ℝ} (hα : 0 < α) (hw : 0 < w) :
    0 < Real.exp (Real.pi * w / α) - Real.exp (-Real.pi * w / α) :=
  sub_pos.mpr (Real.exp_lt_exp.mpr (by
    have : 0 < Real.pi * w / α := by positivity
    linarith [show -Real.pi * w / α = -(Real.pi * w / α) by ring]))

private lemma exists_ball_fourier_testLp_energy {α β w : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β ≤ 1) (hw : 0 < w) {ξ₀ r m M : ℝ} (hr : 0 < r)
    (hm : ∀ ξ ∈ Metric.ball ξ₀ r, m ≤ cauchyCombSpectrum α β w ξ)
    (hM : ∀ ξ ∈ Metric.ball ξ₀ r, cauchyCombSpectrum α β w ξ ≤ M) :
    ∃ (u f : Lp ℂ 2 (volume : Measure ℝ)),
      0 < ‖u‖ ^ 2 ∧ f = sinShiftPosCLM α w u ∧
      (Real.pi / α) * m * ‖u‖ ^ 2 ≤
        gaborAnalysisEnergy (cauchyKernelLp (w : ℂ) (by simpa using hw.ne')) α β f ∧
      gaborAnalysisEnergy (cauchyKernelLp (w : ℂ) (by simpa using hw.ne')) α β f ≤
        (Real.pi / α) * M * ‖u‖ ^ 2 := by
  have hvol_ne : (volume : Measure ℝ) (Metric.ball ξ₀ r) ≠ ⊤ := by
    rw [Real.volume_ball]; exact ENNReal.ofReal_ne_top
  let uHat : Lp ℂ 2 (volume : Measure ℝ) :=
    indicatorConstLp 2 (s := Metric.ball ξ₀ r) measurableSet_ball hvol_ne (1 : ℂ)
  let u : Lp ℂ 2 (volume : Measure ℝ) := (Lp.fourierTransformₗᵢ ℝ ℂ).symm uHat
  let f : Lp ℂ 2 (volume : Measure ℝ) := sinShiftPosCLM α w u
  have hinv : invSinShiftPosCLM α w hα hw f = u :=
    DFunLike.congr_fun (invSinShiftPosCLM_comp_sinShiftPosCLM hα hw) u
  have hFu : Lp.fourierTransformₗᵢ ℝ ℂ (invSinShiftPosCLM α w hα hw f) = uHat := by
    rw [hinv]; exact (Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply uHat
  have hu_sq : ‖u‖ ^ 2 = 2 * r := by
    rw [LinearIsometryEquiv.norm_map, norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top,
      norm_one, one_mul, Measure.real_def, Real.volume_ball, ENNReal.toReal_ofReal (by linarith),
      ENNReal.toReal_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have hFu_ae : (⇑(Lp.fourierTransformₗᵢ ℝ ℂ (invSinShiftPosCLM α w hα hw f)) : ℝ → ℂ) =ᵐ[volume]
      Set.indicator (Metric.ball ξ₀ r) (fun _ ↦ (1 : ℂ)) :=
    hFu ▸ indicatorConstLp_coeFn (s := Metric.ball ξ₀ r) (hs := measurableSet_ball)
      (hμs := hvol_ne) (c := (1 : ℂ))
  have hFu_norm :
      ∫ ξ : ℝ, ‖(Lp.fourierTransformₗᵢ ℝ ℂ (invSinShiftPosCLM α w hα hw f) : ℝ → ℂ) ξ‖ ^ 2 =
        ‖u‖ ^ 2 := by
    rw [Lp.integral_norm_sq_eq_norm_sq, hinv, (Lp.fourierTransformₗᵢ ℝ ℂ).norm_map]
  have hint_prod := integrable_cauchyCombSpectrum_mul_norm_sq (w := w) hα hβ
    (Lp.fourierTransformₗᵢ ℝ ℂ (invSinShiftPosCLM α w hα hw f))
  have hint_c : ∀ c : ℝ, Integrable (fun ξ : ℝ ↦
      c * ‖(Lp.fourierTransformₗᵢ ℝ ℂ (invSinShiftPosCLM α w hα hw f) : ℝ → ℂ) ξ‖ ^ 2)
      volume := fun c ↦ (Lp.memLp _).norm.integrable_sq.const_mul c
  refine ⟨u, f, by rw [hu_sq]; positivity, rfl, ?_, ?_⟩
  · rw [gaborAnalysisEnergy_cauchyKernelLp_eq hα hβ hαβ hw f]
    calc (Real.pi / α) * m * ‖u‖ ^ 2
        = (Real.pi / α) * ∫ ξ : ℝ, m *
            ‖(Lp.fourierTransformₗᵢ ℝ ℂ (invSinShiftPosCLM α w hα hw f) : ℝ → ℂ) ξ‖ ^ 2 := by
          rw [integral_const_mul, hFu_norm, mul_assoc]
      _ ≤ (Real.pi / α) * ∫ ξ : ℝ, cauchyCombSpectrum α β w ξ *
            ‖(Lp.fourierTransformₗᵢ ℝ ℂ (invSinShiftPosCLM α w hα hw f) : ℝ → ℂ) ξ‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left (integral_mono_ae (hint_c m) hint_prod ?_)
            (by positivity)
          filter_upwards [hFu_ae] with ξ hξ
          by_cases hmem : ξ ∈ Metric.ball ξ₀ r
          · exact mul_le_mul_of_nonneg_right (hm ξ hmem) (sq_nonneg _)
          · simp [hξ, Set.indicator_of_notMem hmem]
  · rw [gaborAnalysisEnergy_cauchyKernelLp_eq hα hβ hαβ hw f]
    calc (Real.pi / α) * ∫ ξ : ℝ, cauchyCombSpectrum α β w ξ *
          ‖(Lp.fourierTransformₗᵢ ℝ ℂ (invSinShiftPosCLM α w hα hw f) : ℝ → ℂ) ξ‖ ^ 2
        ≤ (Real.pi / α) * ∫ ξ : ℝ, M *
            ‖(Lp.fourierTransformₗᵢ ℝ ℂ (invSinShiftPosCLM α w hα hw f) : ℝ → ℂ) ξ‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left (integral_mono_ae hint_prod (hint_c M) ?_)
            (by positivity)
          filter_upwards [hFu_ae] with ξ hξ
          by_cases hmem : ξ ∈ Metric.ball ξ₀ r
          · exact mul_le_mul_of_nonneg_right (hM ξ hmem) (sq_nonneg _)
          · simp [hξ, Set.indicator_of_notMem hmem]
      _ = (Real.pi / α) * M * ‖u‖ ^ 2 := by rw [integral_const_mul, hFu_norm, mul_assoc]

/-- **Corollary 1.3 (`\label{cor}`, lower estimate for $A$)** for real $w > 0$. -/
theorem lowerFrameBound_cauchyKernel_real_ge_comb {α β w : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β ≤ 1) (hw : 0 < w) :
    4 * Real.pi / α *
        (cauchyCombEssInf α β w /
          (Real.exp (Real.pi * w / α) + Real.exp (-Real.pi * w / α)) ^ 2) ≤
      lowerFrameBound (cauchyKernel (w : ℂ)) α β := by
  have hw' : (w : ℂ).re ≠ 0 := by simpa using hw.ne'
  rw [lowerFrameBound_eq_lowerFrameBoundLp (memLp_two_cauchyKernel hw'),
    ← cauchyKernelLp_def _ hw']
  refine le_lowerFrameBoundLp_of_forall
    (isGaborFrameLp_cauchyKernelLp (w := (w : ℂ)) hα hβ hαβ hw') fun f ↦ ?_
  let u := invSinShiftPosCLM α w hα hw f
  let Fu := Lp.fourierTransformₗᵢ ℝ ℂ u
  let cPlus : ℝ := (Real.exp (Real.pi * w / α) + Real.exp (-Real.pi * w / α)) ^ 2 / 4
  have hcPlus : 0 < cPlus := by positivity
  have hfu : sinShiftPosCLM α w u = f :=
    DFunLike.congr_fun (sinShiftPosCLM_comp_invSinShiftPosCLM hα hw) f
  have hnorm_f := (norm_sinShiftPosCLM_sq_bounds α w u).2
  rw [hfu] at hnorm_f
  have hnorm_u : ‖f‖ ^ 2 / cPlus ≤ ‖u‖ ^ 2 :=
    (div_le_iff₀ hcPlus).mpr (by dsimp only [cPlus]; linarith)
  have hint_Fu : Integrable (fun ξ : ℝ ↦ cauchyCombEssInf α β w * ‖(Fu : ℝ → ℂ) ξ‖ ^ 2) volume :=
    (Lp.memLp Fu).norm.integrable_sq.const_mul _
  have hint_prod := integrable_cauchyCombSpectrum_mul_norm_sq (w := w) hα hβ Fu
  have hae : (fun ξ : ℝ ↦ cauchyCombEssInf α β w * ‖(Fu : ℝ → ℂ) ξ‖ ^ 2) ≤ᵐ[volume]
      fun ξ : ℝ ↦ cauchyCombSpectrum α β w ξ * ‖(Fu : ℝ → ℂ) ξ‖ ^ 2 :=
    (cauchyCombEssInf_le_ae α β w).mono fun ξ hξ ↦ mul_le_mul_of_nonneg_right hξ (sq_nonneg _)
  have hint_ge : cauchyCombEssInf α β w * ‖u‖ ^ 2 ≤
      ∫ ξ : ℝ, cauchyCombSpectrum α β w ξ * ‖(Fu : ℝ → ℂ) ξ‖ ^ 2 := by
    calc cauchyCombEssInf α β w * ‖u‖ ^ 2
        = cauchyCombEssInf α β w * ‖Fu‖ ^ 2 := by rw [(Lp.fourierTransformₗᵢ ℝ ℂ).norm_map]
      _ = ∫ ξ : ℝ, cauchyCombEssInf α β w * ‖(Fu : ℝ → ℂ) ξ‖ ^ 2 := by
          rw [integral_const_mul, Lp.integral_norm_sq_eq_norm_sq]
      _ ≤ ∫ ξ : ℝ, cauchyCombSpectrum α β w ξ * ‖(Fu : ℝ → ℂ) ξ‖ ^ 2 :=
          integral_mono_ae hint_Fu hint_prod hae
  rw [gaborAnalysisEnergy_cauchyKernelLp_eq hα hβ hαβ hw f]
  have hinf_nn : 0 ≤ cauchyCombEssInf α β w := (cauchyCombEssInf_pos hα hβ hαβ).le
  calc 4 * Real.pi / α *
          (cauchyCombEssInf α β w /
            (Real.exp (Real.pi * w / α) + Real.exp (-Real.pi * w / α)) ^ 2) * ‖f‖ ^ 2
      = (Real.pi / α) * cauchyCombEssInf α β w * (‖f‖ ^ 2 / cPlus) := by
          dsimp only [cPlus]; field_simp [hα.ne', hcPlus.ne']
    _ ≤ (Real.pi / α) * cauchyCombEssInf α β w * ‖u‖ ^ 2 := by gcongr
    _ ≤ (Real.pi / α) * ∫ ξ : ℝ, cauchyCombSpectrum α β w ξ * ‖(Fu : ℝ → ℂ) ξ‖ ^ 2 := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hint_ge (by positivity)

/-- **Corollary 1.3 (`\label{cor}`, upper estimate for $B$)** for real $w > 0$. -/
theorem upperFrameBound_cauchyKernel_real_le_comb {α β w : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β ≤ 1) (hw : 0 < w) :
    upperFrameBound (cauchyKernel (w : ℂ)) α β ≤
      4 * Real.pi / α *
        (cauchyCombEssSup α β w /
          (Real.exp (Real.pi * w / α) - Real.exp (-Real.pi * w / α)) ^ 2) := by
  have hw' : (w : ℂ).re ≠ 0 := by simpa using hw.ne'
  rw [upperFrameBound_eq_upperFrameBoundLp (memLp_two_cauchyKernel hw'),
    ← cauchyKernelLp_def _ hw']
  refine upperFrameBoundLp_le_of_forall fun f ↦ ?_
  let u := invSinShiftPosCLM α w hα hw f
  let Fu := Lp.fourierTransformₗᵢ ℝ ℂ u
  let cMinus : ℝ := (Real.exp (Real.pi * w / α) - Real.exp (-Real.pi * w / α)) ^ 2 / 4
  have hcMinus : 0 < cMinus := div_pos (sq_pos_of_pos (sinh_exp_sub_pos hα hw)) (by norm_num)
  have hfu : sinShiftPosCLM α w u = f :=
    DFunLike.congr_fun (sinShiftPosCLM_comp_invSinShiftPosCLM hα hw) f
  have hnorm_f := (norm_sinShiftPosCLM_sq_bounds α w u).1
  rw [hfu] at hnorm_f
  have hnorm_u : ‖u‖ ^ 2 ≤ ‖f‖ ^ 2 / cMinus :=
    (le_div_iff₀ hcMinus).mpr (by dsimp only [cMinus]; linarith)
  have hint_Fu : Integrable (fun ξ : ℝ ↦ cauchyCombEssSup α β w * ‖(Fu : ℝ → ℂ) ξ‖ ^ 2) volume :=
    (Lp.memLp Fu).norm.integrable_sq.const_mul _
  have hint_prod := integrable_cauchyCombSpectrum_mul_norm_sq (w := w) hα hβ Fu
  have hae : (fun ξ : ℝ ↦ cauchyCombSpectrum α β w ξ * ‖(Fu : ℝ → ℂ) ξ‖ ^ 2) ≤ᵐ[volume]
      fun ξ : ℝ ↦ cauchyCombEssSup α β w * ‖(Fu : ℝ → ℂ) ξ‖ ^ 2 :=
    (cauchyCombSpectrum_le_cauchyCombEssSup_ae hα hβ).mono fun ξ hξ ↦
      mul_le_mul_of_nonneg_right hξ (sq_nonneg _)
  have hint_le : ∫ ξ : ℝ, cauchyCombSpectrum α β w ξ * ‖(Fu : ℝ → ℂ) ξ‖ ^ 2 ≤
      cauchyCombEssSup α β w * ‖u‖ ^ 2 := by
    calc ∫ ξ : ℝ, cauchyCombSpectrum α β w ξ * ‖(Fu : ℝ → ℂ) ξ‖ ^ 2
        ≤ ∫ ξ : ℝ, cauchyCombEssSup α β w * ‖(Fu : ℝ → ℂ) ξ‖ ^ 2 :=
          integral_mono_ae hint_prod hint_Fu hae
      _ = cauchyCombEssSup α β w * ‖Fu‖ ^ 2 := by
          rw [integral_const_mul, Lp.integral_norm_sq_eq_norm_sq]
      _ = cauchyCombEssSup α β w * ‖u‖ ^ 2 := by rw [(Lp.fourierTransformₗᵢ ℝ ℂ).norm_map]
  rw [gaborAnalysisEnergy_cauchyKernelLp_eq hα hβ hαβ hw f]
  have hsup_nn : 0 ≤ cauchyCombEssSup α β w :=
    (cauchyCombEssInf_pos hα hβ hαβ).le.trans (cauchyCombEssInf_le_cauchyCombEssSup hα hβ)
  calc (Real.pi / α) * ∫ ξ : ℝ, cauchyCombSpectrum α β w ξ * ‖(Fu : ℝ → ℂ) ξ‖ ^ 2
      ≤ (Real.pi / α) * (cauchyCombEssSup α β w * ‖u‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = (Real.pi / α) * cauchyCombEssSup α β w * ‖u‖ ^ 2 := by ring
    _ ≤ (Real.pi / α) * cauchyCombEssSup α β w * (‖f‖ ^ 2 / cMinus) := by gcongr
    _ = 4 * Real.pi / α *
          (cauchyCombEssSup α β w /
            (Real.exp (Real.pi * w / α) - Real.exp (-Real.pi * w / α)) ^ 2) * ‖f‖ ^ 2 := by
        dsimp only [cMinus]; field_simp [hα.ne', hcMinus.ne']

/-- **Corollary 1.3 (`\label{cor}`, upper estimate for $A$)** for real $w > 0$. -/
theorem lowerFrameBound_cauchyKernel_real_le_comb {α β w : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β ≤ 1) (hw : 0 < w) :
    lowerFrameBound (cauchyKernel (w : ℂ)) α β ≤
      4 * Real.pi / α *
        (cauchyCombEssInf α β w /
          (Real.exp (Real.pi * w / α) - Real.exp (-Real.pi * w / α)) ^ 2) := by
  have hw' : (w : ℂ).re ≠ 0 := by simpa using hw.ne'
  rw [lowerFrameBound_eq_lowerFrameBoundLp (memLp_two_cauchyKernel hw'),
    ← cauchyKernelLp_def _ hw']
  let hf := isGaborFrameLp_cauchyKernelLp (w := (w : ℂ)) hα hβ hαβ hw'
  let cMinus : ℝ := (Real.exp (Real.pi * w / α) - Real.exp (-Real.pi * w / α)) ^ 2 / 4
  have hcMinus : 0 < cMinus := div_pos (sq_pos_of_pos (sinh_exp_sub_pos hα hw)) (by norm_num)
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let ε : ℝ := δ * α * cMinus / Real.pi
  obtain ⟨ξ₀, r, hr, hball⟩ :=
    exists_ball_cauchyCombSpectrum_lt (w := w) hβ (by positivity : 0 < ε)
  obtain ⟨u, f, hu_pos, hf_eq, _, hE_le⟩ := exists_ball_fourier_testLp_energy hα hβ hαβ hw hr
    (fun ξ _ ↦ cauchyCombSpectrum_nonneg α β w ξ) (fun ξ hξ ↦ (hball ξ hξ).le)
  have hlow := ((InnerProductSpace.isHilbertFrame_iff.mp hf.isHilbertFrame_optimal).2.2 f).2.1
  rw [← gaborAnalysisEnergy_apply] at hlow
  have hlow_f : lowerFrameBoundLp (cauchyKernelLp (w : ℂ) hw') α β * (cMinus * ‖u‖ ^ 2) ≤
      lowerFrameBoundLp (cauchyKernelLp (w : ℂ) hw') α β * ‖f‖ ^ 2 := by
    rw [hf_eq]
    exact mul_le_mul_of_nonneg_left (norm_sinShiftPosCLM_sq_bounds α w u).1
      hf.lowerFrameBoundLp_pos.le
  have hcomb : lowerFrameBoundLp (cauchyKernelLp (w : ℂ) hw') α β * cMinus ≤
      (Real.pi / α) * (cauchyCombEssInf α β w + ε) :=
    le_of_mul_le_mul_right (by linarith [(hlow_f.trans hlow).trans hE_le]) hu_pos
  calc lowerFrameBoundLp (cauchyKernelLp (w : ℂ) hw') α β
      ≤ (Real.pi / α) * (cauchyCombEssInf α β w + ε) / cMinus := (le_div_iff₀ hcMinus).mpr hcomb
    _ = (Real.pi / α) * cauchyCombEssInf α β w / cMinus + (Real.pi / α) * ε / cMinus := by ring
    _ = 4 * Real.pi / α *
          (cauchyCombEssInf α β w /
            (Real.exp (Real.pi * w / α) - Real.exp (-Real.pi * w / α)) ^ 2) + δ := by
        rw [show (Real.pi / α) * ε / cMinus = δ by
          dsimp only [ε]; field_simp [hα.ne', hcMinus.ne', Real.pi_ne_zero]]
        dsimp only [cMinus]; rw [div_div_eq_mul_div]; ring

/-- **Corollary 1.3 (`\label{cor}`, lower estimate for $B$)** for real $w > 0$. -/
theorem upperFrameBound_cauchyKernel_real_ge_comb {α β w : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β ≤ 1) (hw : 0 < w) :
    4 * Real.pi / α *
        (cauchyCombEssSup α β w /
          (Real.exp (Real.pi * w / α) + Real.exp (-Real.pi * w / α)) ^ 2) ≤
      upperFrameBound (cauchyKernel (w : ℂ)) α β := by
  have hw' : (w : ℂ).re ≠ 0 := by simpa using hw.ne'
  rw [upperFrameBound_eq_upperFrameBoundLp (memLp_two_cauchyKernel hw'),
    ← cauchyKernelLp_def _ hw']
  let hf := isGaborFrameLp_cauchyKernelLp (w := (w : ℂ)) hα hβ hαβ hw'
  have hadd_ne : Real.exp (Real.pi * w / α) + Real.exp (-Real.pi * w / α) ≠ 0 := by positivity
  let cPlus : ℝ := (Real.exp (Real.pi * w / α) + Real.exp (-Real.pi * w / α)) ^ 2 / 4
  have hcPlus : 0 < cPlus := by positivity
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let ε : ℝ := δ * α * cPlus / Real.pi
  obtain ⟨ξ₀, r, hr, hball⟩ :=
    exists_ball_cauchyCombSpectrum_gt (w := w) hβ (by positivity : 0 < ε)
  obtain ⟨u, f, hu_pos, hf_eq, hE_ge, _⟩ := exists_ball_fourier_testLp_energy hα hβ hαβ hw hr
    (fun ξ hξ ↦ (hball ξ hξ).le) (fun ξ _ ↦ cauchyCombSpectrum_le hα hβ ξ)
  have hhigh := ((InnerProductSpace.isHilbertFrame_iff.mp hf.isHilbertFrame_optimal).2.2 f).2.2
  rw [← gaborAnalysisEnergy_apply] at hhigh
  have hB_nn : 0 ≤ upperFrameBoundLp (cauchyKernelLp (w : ℂ) hw') α β :=
    hf.lowerFrameBoundLp_pos.le.trans hf.lowerFrameBoundLp_le_upperFrameBoundLp
  have hhigh_f : upperFrameBoundLp (cauchyKernelLp (w : ℂ) hw') α β * ‖f‖ ^ 2 ≤
      upperFrameBoundLp (cauchyKernelLp (w : ℂ) hw') α β * (cPlus * ‖u‖ ^ 2) := by
    rw [hf_eq]
    exact mul_le_mul_of_nonneg_left (norm_sinShiftPosCLM_sq_bounds α w u).2 hB_nn
  have hcomb : (Real.pi / α) * (cauchyCombEssSup α β w - ε) ≤
      upperFrameBoundLp (cauchyKernelLp (w : ℂ) hw') α β * cPlus :=
    le_of_mul_le_mul_right (by linarith [(hE_ge.trans hhigh).trans hhigh_f]) hu_pos
  calc 4 * Real.pi / α *
          (cauchyCombEssSup α β w /
            (Real.exp (Real.pi * w / α) + Real.exp (-Real.pi * w / α)) ^ 2)
      = (Real.pi / α) * (cauchyCombEssSup α β w - ε) / cPlus + δ := by
        dsimp only [ε, cPlus]; field_simp [hα.ne', hadd_ne, Real.pi_ne_zero]; ring
    _ ≤ upperFrameBoundLp (cauchyKernelLp (w : ℂ) hw') α β + δ := by
        gcongr; exact (div_le_iff₀ hcPlus).mpr hcomb

/-- **Corollary 1.3** for real $w > 0$: two-sided bounds on the optimal frame
constants $A(\alpha, \beta; w)$ and $B(\alpha, \beta; w)$ in terms of the essential infimum and
supremum of $\hat{h}_{\alpha,\beta,w}$. -/
theorem corollary_cauchyKernel_real {α β w : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β ≤ 1)
    (hw : 0 < w) :
    (4 * Real.pi / α *
        (cauchyCombEssInf α β w /
          (Real.exp (Real.pi * w / α) + Real.exp (-Real.pi * w / α)) ^ 2) ≤
      lowerFrameBound (cauchyKernel (w : ℂ)) α β ∧
    lowerFrameBound (cauchyKernel (w : ℂ)) α β ≤
      4 * Real.pi / α *
        (cauchyCombEssInf α β w /
          (Real.exp (Real.pi * w / α) - Real.exp (-Real.pi * w / α)) ^ 2)) ∧
    (4 * Real.pi / α *
        (cauchyCombEssSup α β w /
          (Real.exp (Real.pi * w / α) + Real.exp (-Real.pi * w / α)) ^ 2) ≤
      upperFrameBound (cauchyKernel (w : ℂ)) α β ∧
    upperFrameBound (cauchyKernel (w : ℂ)) α β ≤
      4 * Real.pi / α *
        (cauchyCombEssSup α β w /
          (Real.exp (Real.pi * w / α) - Real.exp (-Real.pi * w / α)) ^ 2)) :=
  ⟨⟨lowerFrameBound_cauchyKernel_real_ge_comb hα hβ hαβ hw,
    lowerFrameBound_cauchyKernel_real_le_comb hα hβ hαβ hw⟩,
   ⟨upperFrameBound_cauchyKernel_real_ge_comb hα hβ hαβ hw,
    upperFrameBound_cauchyKernel_real_le_comb hα hβ hαβ hw⟩⟩

/-- **Corollary 1.3** for general $w \in \mathbb{C} \setminus i\mathbb{R}$
(`w.re ≠ 0`), replacing $w$ by $|\mathrm{Re}\,w|$. -/
theorem corollary_cauchyKernel {α β : ℝ} {w : ℂ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β ≤ 1)
    (hw : w.re ≠ 0) :
    (4 * Real.pi / α *
        (cauchyCombEssInf α β |w.re| /
          (Real.exp (Real.pi * |w.re| / α) + Real.exp (-Real.pi * |w.re| / α)) ^ 2) ≤
      lowerFrameBound (cauchyKernel w) α β ∧
    lowerFrameBound (cauchyKernel w) α β ≤
      4 * Real.pi / α *
        (cauchyCombEssInf α β |w.re| /
          (Real.exp (Real.pi * |w.re| / α) - Real.exp (-Real.pi * |w.re| / α)) ^ 2)) ∧
    (4 * Real.pi / α *
        (cauchyCombEssSup α β |w.re| /
          (Real.exp (Real.pi * |w.re| / α) + Real.exp (-Real.pi * |w.re| / α)) ^ 2) ≤
      upperFrameBound (cauchyKernel w) α β ∧
    upperFrameBound (cauchyKernel w) α β ≤
      4 * Real.pi / α *
        (cauchyCombEssSup α β |w.re| /
          (Real.exp (Real.pi * |w.re| / α) - Real.exp (-Real.pi * |w.re| / α)) ^ 2)) := by
  rw [lowerFrameBound_cauchyKernel_eq_abs_re hw, upperFrameBound_cauchyKernel_eq_abs_re hw]
  exact corollary_cauchyKernel_real hα hβ hαβ (abs_pos.mpr hw)

/-- Sharpness of Corollary 1.3 on the critical hyperbola $\alpha\beta = 1$: the lower estimate for
$A(\alpha, \alpha^{-1}; w)$ and upper estimate for $B(\alpha, \alpha^{-1}; w)$ hold with exact
equality for every $\alpha > 0$ and $w \in \mathbb{C} \setminus i\mathbb{R}$. -/
theorem corollary_cauchyKernel_sharp_critical {α : ℝ} {w : ℂ} (hα : 0 < α) (hw : w.re ≠ 0) :
    lowerFrameBound (cauchyKernel w) α α⁻¹ =
        4 * Real.pi / α *
          (cauchyCombEssInf α α⁻¹ |w.re| /
            (Real.exp (Real.pi * |w.re| / α) + Real.exp (-Real.pi * |w.re| / α)) ^ 2) ∧
      upperFrameBound (cauchyKernel w) α α⁻¹ =
        4 * Real.pi / α *
          (cauchyCombEssSup α α⁻¹ |w.re| /
            (Real.exp (Real.pi * |w.re| / α) - Real.exp (-Real.pi * |w.re| / α)) ^ 2) := by
  have hu : 0 < |w.re| := abs_pos.mpr hw
  rw [lowerFrameBound_cauchyKernel_critical hα hw, upperFrameBound_cauchyKernel_critical hα hw,
    cauchyCombEssInf_critical hα hu, cauchyCombEssSup_critical hα hu]
  let E : ℝ := Real.exp (Real.pi * |w.re| / α)
  have hE_eq : Real.exp (Real.pi * |w.re| / α) = E := rfl
  have hE_gt : 1 < E := Real.one_lt_exp_iff.mpr (by positivity)
  have hE_ne : E ≠ 0 := (Real.exp_pos _).ne'
  have hE_sq : Real.exp (2 * Real.pi * |w.re| / α) = E ^ 2 := by
    dsimp only [E]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hE_nsq : Real.exp (-2 * Real.pi * |w.re| / α) = (E ^ 2)⁻¹ := by
    rw [← hE_sq, ← Real.exp_neg]; congr 1; ring
  have hE_neg : Real.exp (-Real.pi * |w.re| / α) = E⁻¹ := by
    dsimp only [E]; rw [← Real.exp_neg]; congr 1; ring
  rw [hE_eq, hE_sq, hE_nsq, hE_neg]
  have hsub1 : E ^ 2 - 1 ≠ 0 := by nlinarith
  have hsubE : E - E⁻¹ ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt ((inv_lt_one_of_one_lt₀ hE_gt).trans hE_gt))
  have hadd1 : E ^ 2 + 1 ≠ 0 := by positivity
  have haddE : E + E⁻¹ ≠ 0 := by positivity
  constructor <;> field_simp [hα.ne', hE_ne, hsub1, hsubE, hadd1, haddE]

end Papers.arxiv_2212_08915

