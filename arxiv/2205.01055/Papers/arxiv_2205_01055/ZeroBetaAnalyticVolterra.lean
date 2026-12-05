module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Pierre Eckmann, Farbod Hassani, Hatem
   Zaag, "Instabilities Appearing in Cosmological Effective Field theories: When and How?",
   arXiv:2205.01055, https://arxiv.org/abs/2205.01055 (DOI:
   https://doi.org/10.1088/1361-6544/ace769). Original paper copyright (c) 2022-2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2205_01055.ZeroBetaAnalyticSpace

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Volterra Contraction for the Analytic $\beta = 0$ Cosmological Wave Equation

Constructs the time-shrinking exponential weight `expWeightH`, the bilinear Volterra convolution
kernel `volterraKernelH`, and the contraction fixed point `exists_volterra_fixedPoint` on
$C([0, T], L^1_{\mathrm{herm}}(\mathbb{R}))$ for the Section 1 local Cauchy problem
(`main.tex`, lines 266–275).

## Main declarations

- `Papers.arxiv_2205_01055.expWeightLp`,
  `Papers.arxiv_2205_01055.expWeightLp_coeFn`,
  `Papers.arxiv_2205_01055.expWeightH`,
  `Papers.arxiv_2205_01055.volterraKernelLp`,
  `Papers.arxiv_2205_01055.volterraKernelLp_coeFn`,
  `Papers.arxiv_2205_01055.volterraKernelH`,
  `Papers.arxiv_2205_01055.continuous_volterraKernelH_comp`,
  `Papers.arxiv_2205_01055.exists_volterra_fixedPoint`.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_01055

open Filter Function MeasureTheory Set
open scoped Topology NNReal

/-! ### 1. Time-Shrinking Exponential Weight and Volterra Convolution Kernel -/

section VolterraKernel

private lemma hNorm_eq (w : ↥hermitianL1Submodule) :
    ‖w‖ = ‖(w : Lp ℂ 1 (volume : Measure ℝ))‖ := Submodule.norm_coe w

private lemma ae_neg_iff {P : ℝ → Prop} :
    (∀ᵐ ξ ∂(volume : Measure ℝ), P (-ξ)) ↔ ∀ᵐ ξ ∂(volume : Measure ℝ), P ξ :=
  ⟨fun h ↦ by simpa using (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae h,
    fun h ↦ (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae h⟩

private lemma integral_norm_coeFn_L1 (w : Lp ℂ 1 (volume : Measure ℝ)) :
    ∫ ξ : ℝ, ‖(w : ℝ → ℂ) ξ‖ = ‖w‖ := by
  rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable w),
    ← ofReal_integral_norm_eq_lintegral_eNorm (L1.integrable_coeFn w)]
  exact (ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)).symm

private lemma y_mul_exp_neg_y_le_one (y : ℝ) : y * Real.exp (-y) ≤ 1 := by
  rcases le_or_gt y 0 with hy0 | hy0
  · exact (mul_nonpos_of_nonpos_of_nonneg hy0 (Real.exp_nonneg _)).trans zero_le_one
  · have hm := mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp y] : y ≤ Real.exp y)
      (Real.exp_nonneg (-y))
    rw [Real.exp_neg, mul_inv_cancel₀ (Real.exp_pos y).ne'] at hm; rwa [Real.exp_neg]

private lemma memLp_expWeightLp (r : ℝ) (w : Lp ℂ 1 (volume : Measure ℝ)) :
    MemLp (fun ξ : ℝ ↦ (Real.exp (-(max r 0 * |ξ|)) : ℂ) * (w : ℝ → ℂ) ξ) 1 volume :=
  memLp_one_iff_integrable.mpr (by
    simpa only [neg_mul] using integrable_exp_neg_mul_L1 (le_max_right r 0) w)

/-- Exponentially damped `Lp ℂ 1` weight `ξ ↦ exp(-max r 0 * |ξ|) * w ξ`. -/
def expWeightLp (r : ℝ) (w : Lp ℂ 1 (volume : Measure ℝ)) :
    Lp ℂ 1 (volume : Measure ℝ) := (memLp_expWeightLp r w).toLp _

/-- Almost-everywhere representative of `expWeightLp`. -/
lemma expWeightLp_coeFn (r : ℝ) (w : Lp ℂ 1 (volume : Measure ℝ)) :
    (expWeightLp r w : ℝ → ℂ) =ᵐ[volume]
      fun ξ : ℝ ↦ (Real.exp (-(max r 0 * |ξ|)) : ℂ) * (w : ℝ → ℂ) ξ :=
  MemLp.coeFn_toLp (memLp_expWeightLp r w)

private lemma expWeightLp_mem_hermitian {r : ℝ} {w : Lp ℂ 1 (volume : Measure ℝ)}
    (hw : w ∈ hermitianL1Submodule) : expWeightLp r w ∈ hermitianL1Submodule := by
  rw [mem_hermitianL1Submodule_iff]; have h1 := expWeightLp_coeFn r w
  filter_upwards [h1, ae_neg_iff.mpr h1, mem_hermitianL1Submodule_iff.mp hw] with ξ hξ hξn hwξ
  rw [hξn, hξ]; simp only [abs_neg, map_mul, Complex.conj_ofReal, hwξ]

private lemma exp_neg_mul_abs_le_one {r : ℝ} (hr : 0 ≤ r) (ξ : ℝ) : Real.exp (-r * |ξ|) ≤ 1 :=
  Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg ξ])

private lemma norm_expWeightLp_le (r : ℝ) (w : Lp ℂ 1 (volume : Measure ℝ)) :
    ‖expWeightLp r w‖ ≤ ‖w‖ := by
  rw [← integral_norm_coeFn_L1 (expWeightLp r w), ← integral_norm_coeFn_L1 w]
  refine integral_mono_ae (L1.integrable_coeFn _).norm (L1.integrable_coeFn _).norm ?_
  filter_upwards [expWeightLp_coeFn r w] with ξ hξ
  rw [hξ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), ← neg_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (exp_neg_mul_abs_le_one (le_max_right r 0) ξ)

/-- Joint continuity of the exponentially damped `Lp ℂ 1` operator `(r, w) ↦ expWeightLp r w`. -/
lemma continuous_expWeightLp :
    Continuous (fun p : ℝ × Lp ℂ 1 (volume : Measure ℝ) ↦ expWeightLp p.1 p.2) := by
  rw [continuous_iff_continuousAt]; rintro ⟨r₀, w₀⟩
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  let d : ℝ → ℝ → ℝ := fun r ξ ↦ |Real.exp (-(max r 0 * |ξ|)) - Real.exp (-(max r₀ 0 * |ξ|))|
  have hd_le : ∀ r ξ : ℝ, d r ξ ≤ 2 := fun r ξ ↦ (abs_sub _ _).trans (by
    rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), ← neg_mul, ← neg_mul]
    linarith [exp_neg_mul_abs_le_one (le_max_right r 0) ξ,
      exp_neg_mul_abs_le_one (le_max_right r₀ 0) ξ])
  have hm : ∀ r : ℝ, AEStronglyMeasurable (fun ξ : ℝ ↦ d r ξ * ‖(w₀ : ℝ → ℂ) ξ‖) volume :=
    fun r ↦ ((Real.continuous_exp.comp (continuous_const.mul continuous_abs).neg).sub
      (Real.continuous_exp.comp (continuous_const.mul
        continuous_abs).neg)).abs.aestronglyMeasurable.mul
      (L1.integrable_coeFn w₀).norm.aestronglyMeasurable
  have h1c : Continuous (fun p : ℝ × Lp ℂ 1 (volume : Measure ℝ) ↦ ‖p.2 - w₀‖) :=
    (continuous_snd.sub continuous_const).norm
  have h1 : Tendsto (fun p : ℝ × Lp ℂ 1 (volume : Measure ℝ) ↦ ‖p.2 - w₀‖) (𝓝 (r₀, w₀)) (𝓝 0) := by
    simpa [sub_self] using (h1c.continuousAt (x := (r₀, w₀))).tendsto
  have h2 : Tendsto (fun p : ℝ × Lp ℂ 1 (volume : Measure ℝ) ↦
      ∫ ξ : ℝ, d p.1 ξ * ‖(w₀ : ℝ → ℂ) ξ‖) (𝓝 (r₀, w₀)) (𝓝 0) := by
    conv_rhs => rw [← integral_zero (μ := (volume : Measure ℝ)) (G := ℝ)]
    refine tendsto_integral_filter_of_dominated_convergence (fun ξ : ℝ ↦ 2 * ‖(w₀ : ℝ → ℂ) ξ‖)
      (.of_forall fun p ↦ hm p.1) (.of_forall fun p ↦ .of_forall fun ξ ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_right (hd_le p.1 ξ) (norm_nonneg _))
      ((L1.integrable_coeFn w₀).norm.const_mul 2) (.of_forall fun ξ ↦ by
        have hc : Continuous (fun p : ℝ × Lp ℂ 1 (volume : Measure ℝ) ↦
            d p.1 ξ * ‖(w₀ : ℝ → ℂ) ξ‖) :=
          ((Real.continuous_exp.comp ((continuous_fst.max continuous_const).mul
            continuous_const).neg).sub continuous_const).abs.mul continuous_const
        simpa [d] using (hc.continuousAt (x := (r₀, w₀))).tendsto)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using h1.add h2) (fun _ ↦ norm_nonneg _) fun p ↦ ?_
  have hs : expWeightLp p.1 p.2 - expWeightLp p.1 w₀ = expWeightLp p.1 (p.2 - w₀) := by
    simp only [expWeightLp]
    rw [← MemLp.toLp_sub (memLp_expWeightLp p.1 p.2) (memLp_expWeightLp p.1 w₀)]
    refine MemLp.toLp_congr _ _ ?_; filter_upwards [Lp.coeFn_sub p.2 w₀] with ξ hξ
    simp only [Pi.sub_apply] at hξ ⊢; rw [hξ]; ring
  refine (norm_sub_le_norm_sub_add_norm_sub _ (expWeightLp p.1 w₀) _).trans ?_
  rw [hs]; refine add_le_add (norm_expWeightLp_le p.1 (p.2 - w₀)) ?_
  rw [← integral_norm_coeFn_L1 (expWeightLp p.1 w₀ - expWeightLp r₀ w₀)]
  refine integral_mono_ae (L1.integrable_coeFn _).norm (((L1.integrable_coeFn w₀).norm.const_mul
    2).mono' (hm p.1) (.of_forall fun ξ ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_right (hd_le p.1 ξ) (norm_nonneg _))) ?_
  filter_upwards [Lp.coeFn_sub (expWeightLp p.1 w₀) (expWeightLp r₀ w₀),
    expWeightLp_coeFn p.1 w₀, expWeightLp_coeFn r₀ w₀] with ξ h hs1 hs2
  rw [h, Pi.sub_apply, hs1, hs2, ← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]

/-- Hermitian-subspace restriction of `expWeightLp`. -/
def expWeightH (r : ℝ) (w : ↥hermitianL1Submodule) : ↥hermitianL1Submodule :=
  ⟨expWeightLp r w.1, expWeightLp_mem_hermitian w.2⟩

/-- Underlying `Lp ℂ 1` element of `expWeightH`. -/
@[simp]
lemma expWeightH_coe (r : ℝ) (w : ↥hermitianL1Submodule) :
    (expWeightH r w : Lp ℂ 1 (volume : Measure ℝ)) = expWeightLp r w.1 := by rfl

/-- Pointwise integrand of the analytic Fourier-space Volterra kernel. -/
def volterraKernelFun (ρ₀ t s : ℝ) (w₁ w₂ : Lp ℂ 1 (volume : Measure ℝ)) (ξ : ℝ) : ℂ :=
  let t' := min t ρ₀; let s' := min s t'
  ((t' - s' : ℝ) : ℂ) * (Complex.I * (ξ : ℂ)) * (Real.exp ((ρ₀ - t') * |ξ|) : ℂ) *
    MeasureTheory.convolution
      (fun η : ℝ ↦ (Real.exp (-(ρ₀ - s') * |η|) : ℂ) * (w₁ : ℝ → ℂ) η)
      (fun η : ℝ ↦ (Real.exp (-(ρ₀ - s') * |η|) : ℂ) * (w₂ : ℝ → ℂ) η)
      (ContinuousLinearMap.mul ℝ ℂ) volume ξ

/-- Pointwise evaluation formula for `volterraKernelFun`. -/
lemma volterraKernelFun_apply (ρ₀ t s : ℝ) (w₁ w₂ : Lp ℂ 1 (volume : Measure ℝ)) (ξ : ℝ) :
    volterraKernelFun ρ₀ t s w₁ w₂ ξ =
      let t' := min t ρ₀; let s' := min s t'
      ((t' - s' : ℝ) : ℂ) * (Complex.I * (ξ : ℂ)) * (Real.exp ((ρ₀ - t') * |ξ|) : ℂ) *
        MeasureTheory.convolution
          (fun η : ℝ ↦ (Real.exp (-(ρ₀ - s') * |η|) : ℂ) * (w₁ : ℝ → ℂ) η)
          (fun η : ℝ ↦ (Real.exp (-(ρ₀ - s') * |η|) : ℂ) * (w₂ : ℝ → ℂ) η)
          (ContinuousLinearMap.mul ℝ ℂ) volume ξ := by rfl

private lemma aestronglyMeasurable_volterraKernelFun (ρ₀ t s : ℝ)
    (w₁ w₂ : Lp ℂ 1 (volume : Measure ℝ)) :
    AEStronglyMeasurable (volterraKernelFun ρ₀ t s w₁ w₂) volume :=
  have hs' : 0 ≤ ρ₀ - min s (min t ρ₀) :=
    sub_nonneg.mpr ((min_le_right _ _).trans (min_le_right _ _))
  ((continuous_const.mul (continuous_const.mul Complex.continuous_ofReal)).mul
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul continuous_abs)))).aestronglyMeasurable.mul
    ((integrable_exp_neg_mul_L1 hs' w₁).aestronglyMeasurable.convolution
      (ContinuousLinearMap.mul ℝ ℂ) (integrable_exp_neg_mul_L1 hs' w₂).aestronglyMeasurable)

private lemma norm_volterraKernelFun_ae_le (ρ₀ t s : ℝ) (w₁ w₂ : Lp ℂ 1 (volume : Measure ℝ)) :
    ∀ᵐ ξ ∂(volume : Measure ℝ), ‖volterraKernelFun ρ₀ t s w₁ w₂ ξ‖ ≤
      MeasureTheory.convolution (fun η ↦ ‖(w₁ : ℝ → ℂ) η‖) (fun η ↦ ‖(w₂ : ℝ → ℂ) η‖)
        (ContinuousLinearMap.mul ℝ ℝ) volume ξ := by
  let t' := min t ρ₀; let s' := min s t'
  have hs' : 0 ≤ ρ₀ - s' := sub_nonneg.mpr ((min_le_right s t').trans (min_le_right t ρ₀))
  have hts : 0 ≤ t' - s' := sub_nonneg.mpr (min_le_right s t')
  filter_upwards [norm_convolution_exp_neg_le hs' (L1.integrable_coeFn w₁)
    (L1.integrable_coeFn w₂)] with ξ hξ
  let cw := MeasureTheory.convolution (fun η ↦ ‖(w₁ : ℝ → ℂ) η‖) (fun η ↦ ‖(w₂ : ℝ → ℂ) η‖)
    (ContinuousLinearMap.mul ℝ ℝ) volume ξ
  have hnn : 0 ≤ cw := by
    dsimp [cw]; rw [convolution_def]
    exact integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hnorm : ‖volterraKernelFun ρ₀ t s w₁ w₂ ξ‖ =
      ((t' - s') * |ξ| * Real.exp ((ρ₀ - t') * |ξ|)) * ‖MeasureTheory.convolution
        (fun η : ℝ ↦ (Real.exp (-(ρ₀ - s') * |η|) : ℂ) * (w₁ : ℝ → ℂ) η)
        (fun η : ℝ ↦ (Real.exp (-(ρ₀ - s') * |η|) : ℂ) * (w₂ : ℝ → ℂ) η)
        (ContinuousLinearMap.mul ℝ ℂ) volume ξ‖ := by
    dsimp only [volterraKernelFun]; simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_I, one_mul, abs_of_pos (Real.exp_pos _), mul_assoc]
    rw [show |min t ρ₀ - min s (min t ρ₀)| = t' - s' from abs_of_nonneg hts]
  have hexp : Real.exp ((ρ₀ - t') * |ξ|) * Real.exp (-(ρ₀ - s') * |ξ|) =
      Real.exp (-((t' - s') * |ξ|)) := by rw [← Real.exp_add]; congr 1; ring
  calc ‖volterraKernelFun ρ₀ t s w₁ w₂ ξ‖
      ≤ ((t' - s') * |ξ| * Real.exp ((ρ₀ - t') * |ξ|)) * (Real.exp (-(ρ₀ - s') * |ξ|) * cw) :=
        hnorm ▸ mul_le_mul_of_nonneg_left hξ (by positivity)
    _ = ((t' - s') * |ξ| * Real.exp (-((t' - s') * |ξ|))) * cw := by
        rw [← mul_assoc, mul_assoc ((t' - s') * |ξ|), hexp, mul_assoc]
    _ ≤ 1 * cw := mul_le_mul_of_nonneg_right (y_mul_exp_neg_y_le_one _) hnn
    _ = cw := one_mul _

private lemma memLp_volterraKernelFun (ρ₀ t s : ℝ) (w₁ w₂ : Lp ℂ 1 (volume : Measure ℝ)) :
    MemLp (volterraKernelFun ρ₀ t s w₁ w₂) 1 volume :=
  memLp_one_iff_integrable.mpr (((L1.integrable_coeFn w₁).norm.integrable_convolution
    (ContinuousLinearMap.mul ℝ ℝ) (L1.integrable_coeFn w₂).norm).mono'
    (aestronglyMeasurable_volterraKernelFun ρ₀ t s w₁ w₂)
      (norm_volterraKernelFun_ae_le ρ₀ t s w₁ w₂))

/-- Bilinear Volterra integral kernel in `Lp ℂ 1 (volume : Measure ℝ)`. -/
def volterraKernelLp (ρ₀ t s : ℝ) (w₁ w₂ : Lp ℂ 1 (volume : Measure ℝ)) :
    Lp ℂ 1 (volume : Measure ℝ) :=
  (memLp_volterraKernelFun ρ₀ t s w₁ w₂).toLp (volterraKernelFun ρ₀ t s w₁ w₂)

/-- Almost-everywhere representative of `volterraKernelLp`. -/
lemma volterraKernelLp_coeFn (ρ₀ t s : ℝ) (w₁ w₂ : Lp ℂ 1 (volume : Measure ℝ)) :
    (volterraKernelLp ρ₀ t s w₁ w₂ : ℝ → ℂ) =ᵐ[volume] volterraKernelFun ρ₀ t s w₁ w₂ :=
  MemLp.coeFn_toLp (memLp_volterraKernelFun ρ₀ t s w₁ w₂)

private lemma norm_volterraKernelLp_le (ρ₀ t s : ℝ) (w₁ w₂ : Lp ℂ 1 (volume : Measure ℝ)) :
    ‖volterraKernelLp ρ₀ t s w₁ w₂‖ ≤ ‖w₁‖ * ‖w₂‖ := by
  have hconv := integral_convolution (L := ContinuousLinearMap.mul ℝ ℝ)
    (L1.integrable_coeFn w₁).norm (L1.integrable_coeFn w₂).norm
  simp only [ContinuousLinearMap.mul_apply', integral_norm_coeFn_L1] at hconv
  rw [← integral_norm_coeFn_L1 (volterraKernelLp ρ₀ t s w₁ w₂), ← hconv]
  refine integral_mono_ae (L1.integrable_coeFn _).norm ((L1.integrable_coeFn
    w₁).norm.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) (L1.integrable_coeFn w₂).norm) ?_
  filter_upwards [volterraKernelLp_coeFn ρ₀ t s w₁ w₂,
    norm_volterraKernelFun_ae_le ρ₀ t s w₁ w₂] with ξ hξ hle; rwa [hξ]

private lemma volterraKernelLp_mem_hermitian {ρ₀ t s : ℝ} {w₁ w₂ : Lp ℂ 1 (volume : Measure ℝ)}
    (hw₁ : w₁ ∈ hermitianL1Submodule) (hw₂ : w₂ ∈ hermitianL1Submodule) :
    volterraKernelLp ρ₀ t s w₁ w₂ ∈ hermitianL1Submodule := by
  rw [mem_hermitianL1Submodule_iff]; have hto := volterraKernelLp_coeFn ρ₀ t s w₁ w₂
  filter_upwards [hto, ae_neg_iff.mpr hto] with ξ hξ hξn; rw [hξn, hξ]
  let t' := min t ρ₀; let s' := min s t'; let M := ContinuousLinearMap.mul ℝ ℂ
  let φ₁ : ℝ → ℂ := fun η ↦ (Real.exp (-(ρ₀ - s') * |η|) : ℂ) * (w₁ : ℝ → ℂ) η
  let φ₂ : ℝ → ℂ := fun η ↦ (Real.exp (-(ρ₀ - s') * |η|) : ℂ) * (w₂ : ℝ → ℂ) η
  have hconv : MeasureTheory.convolution φ₁ φ₂ M volume (-ξ) =
      starRingEnd ℂ (MeasureTheory.convolution φ₁ φ₂ M volume ξ) := by
    rw [convolution_def, convolution_def, ← integral_conj]
    have hneg := integral_neg_eq_self (fun η : ℝ ↦ φ₁ η * φ₂ (-ξ - η)) volume
    simp only [M, ContinuousLinearMap.mul_apply'] at hneg ⊢; rw [← hneg]
    refine integral_congr_ae ?_
    have h1 : ∀ᵐ η ∂(volume : Measure ℝ), φ₁ (-η) = starRingEnd ℂ (φ₁ η) := by
      filter_upwards [mem_hermitianL1Submodule_iff.mp hw₁] with η hη
      simp only [φ₁, abs_neg, map_mul, Complex.conj_ofReal, hη]
    have h2 : ∀ᵐ η ∂(volume : Measure ℝ), φ₂ (-(ξ - η)) = starRingEnd ℂ (φ₂ (ξ - η)) := by
      filter_upwards [(Measure.measurePreserving_sub_left (volume : Measure ℝ)
        ξ).quasiMeasurePreserving.ae (mem_hermitianL1Submodule_iff.mp hw₂)] with η hη
      simp only [φ₂, abs_neg, map_mul, Complex.conj_ofReal]; rw [hη]
    filter_upwards [h1, h2] with η h1η h2η; rw [show -ξ - -η =
      -(ξ - η) by ring, h1η, h2η, ← map_mul]
  simp only [volterraKernelFun, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg,
    abs_neg]
  change ((t' - s' : ℝ) : ℂ) * (Complex.I * (-ξ : ℂ)) * (Real.exp ((ρ₀ - t') * |ξ|) : ℂ) *
      MeasureTheory.convolution φ₁ φ₂ M volume (-ξ) = _
  rw [hconv]; ring

private lemma norm_volterraKernelLp_sub_le (ρ₀ t s : ℝ) (w₁ w₂ : Lp ℂ 1 (volume : Measure ℝ)) :
    ‖volterraKernelLp ρ₀ t s w₁ w₁ - volterraKernelLp ρ₀ t s w₂ w₂‖ ≤
      (‖w₁‖ + ‖w₂‖) * ‖w₁ - w₂‖ := by
  have hsub_eq : volterraKernelLp ρ₀ t s w₁ w₁ - volterraKernelLp ρ₀ t s w₂ w₂ =
      volterraKernelLp ρ₀ t s (w₁ - w₂) w₁ + volterraKernelLp ρ₀ t s w₂ (w₁ - w₂) := by
    let t' := min t ρ₀; let s' := min s t'; let r := ρ₀ - s'; let M := ContinuousLinearMap.mul ℝ ℂ
    have hr : 0 ≤ r := sub_nonneg.mpr ((min_le_right s t').trans (min_le_right t ρ₀))
    let φ₁ : ℝ → ℂ := fun η ↦ (Real.exp (-r * |η|) : ℂ) * (w₁ : ℝ → ℂ) η
    let φ₂ : ℝ → ℂ := fun η ↦ (Real.exp (-r * |η|) : ℂ) * (w₂ : ℝ → ℂ) η
    let φd : ℝ → ℂ := fun η ↦ (Real.exp (-r * |η|) : ℂ) * ((w₁ - w₂ : Lp ℂ 1 volume) : ℝ → ℂ) η
    have h1 := integrable_exp_neg_mul_L1 hr w₁; have h2 := integrable_exp_neg_mul_L1 hr w₂
    have hcg : φ₁ - φ₂ =ᵐ[volume] φd := by
      filter_upwards [Lp.coeFn_sub w₁ w₂] with η hη
      simp only [Pi.sub_apply, φ₁, φ₂, φd, hη]; ring
    rw [volterraKernelLp, volterraKernelLp, volterraKernelLp, volterraKernelLp,
      ← MemLp.toLp_sub (memLp_volterraKernelFun ρ₀ t s w₁ w₁)
        (memLp_volterraKernelFun ρ₀ t s w₂ w₂),
      ← MemLp.toLp_add (memLp_volterraKernelFun ρ₀ t s (w₁ - w₂) w₁)
        (memLp_volterraKernelFun ρ₀ t s w₂ (w₁ - w₂))]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [h2.ae_convolution_exists (L := M) h2, h2.ae_convolution_exists (L := M) h1,
      (h1.sub h2).ae_convolution_exists (L := M) h1,
      h2.ae_convolution_exists (L := M) (h1.sub h2)] with ξ h22 h21 hd1 h2d
    have ha1 := hd1.add_distrib h21; rw [sub_add_cancel φ₁ φ₂] at ha1
    have ha2 := h2d.distrib_add h22; rw [sub_add_cancel φ₁ φ₂] at ha2
    have hcg1 := congrFun (convolution_congr (L := M) hcg (EventuallyEq.rfl (f := φ₁))) ξ
    have hcg2 := congrFun (convolution_congr (L := M) (EventuallyEq.rfl (f := φ₂)) hcg) ξ
    simp only [Pi.sub_apply, Pi.add_apply, volterraKernelFun]
    change _ * MeasureTheory.convolution φ₁ φ₁ M volume ξ -
        _ * MeasureTheory.convolution φ₂ φ₂ M volume ξ =
      _ * MeasureTheory.convolution φd φ₁ M volume ξ +
        _ * MeasureTheory.convolution φ₂ φd M volume ξ
    rw [← hcg1, ← hcg2, ha1, ha2]; ring
  rw [hsub_eq]
  calc ‖volterraKernelLp ρ₀ t s (w₁ - w₂) w₁ + volterraKernelLp ρ₀ t s w₂ (w₁ - w₂)‖
      ≤ ‖volterraKernelLp ρ₀ t s (w₁ - w₂) w₁‖ + ‖volterraKernelLp ρ₀ t s w₂ (w₁ - w₂)‖ :=
        norm_add_le _ _
    _ ≤ ‖w₁ - w₂‖ * ‖w₁‖ + ‖w₂‖ * ‖w₁ - w₂‖ := by gcongr <;> exact norm_volterraKernelLp_le ..
    _ = (‖w₁‖ + ‖w₂‖) * ‖w₁ - w₂‖ := by ring

private lemma continuous_volterraKernelLp_self (ρ₀ : ℝ) (g : Lp ℂ 1 (volume : Measure ℝ)) :
    Continuous (fun p : ℝ × ℝ ↦ volterraKernelLp ρ₀ p.1 p.2 g g) := by
  rw [continuous_iff_continuousAt]; rintro ⟨t₀, s₀⟩
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_eq : (fun p : ℝ × ℝ ↦ ‖volterraKernelLp ρ₀ p.1 p.2 g g -
      volterraKernelLp ρ₀ t₀ s₀ g g‖) = fun p : ℝ × ℝ ↦
      ∫ ξ : ℝ, ‖volterraKernelFun ρ₀ p.1 p.2 g g ξ - volterraKernelFun ρ₀ t₀ s₀ g g ξ‖ := by
    ext p; rw [← integral_norm_coeFn_L1]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (volterraKernelLp ρ₀ p.1 p.2 g g) (volterraKernelLp ρ₀ t₀ s₀ g g),
      volterraKernelLp_coeFn ρ₀ p.1 p.2 g g, volterraKernelLp_coeFn ρ₀ t₀ s₀ g g] with ξ hs hp h0
    rw [hs, Pi.sub_apply, hp, h0]
  rw [hnorm_eq]; conv_rhs => rw [← integral_zero (μ := (volume : Measure ℝ)) (G := ℝ)]
  refine tendsto_integral_filter_of_dominated_convergence (fun ξ : ℝ ↦ 2 * MeasureTheory.convolution
      (fun η ↦ ‖(g : ℝ → ℂ) η‖) (fun η ↦ ‖(g : ℝ → ℂ) η‖) (ContinuousLinearMap.mul ℝ ℝ) volume ξ)
    (.of_forall fun p ↦ ((aestronglyMeasurable_volterraKernelFun ρ₀ p.1 p.2 g g).sub
      (aestronglyMeasurable_volterraKernelFun ρ₀ t₀ s₀ g g)).norm)
    (.of_forall fun p ↦ by
      filter_upwards [norm_volterraKernelFun_ae_le ρ₀ p.1 p.2 g g,
        norm_volterraKernelFun_ae_le ρ₀ t₀ s₀ g g] with ξ h1 h2
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact (norm_sub_le _ _).trans (by linarith))
    (((L1.integrable_coeFn g).norm.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ)
      (L1.integrable_coeFn g).norm).const_mul 2) ?_
  filter_upwards [(L1.integrable_coeFn g).norm.ae_convolution_exists
    (L := ContinuousLinearMap.mul ℝ ℝ) (L1.integrable_coeFn g).norm] with ξ hξ
  have ht' : Continuous (fun p : ℝ × ℝ ↦ min p.1 ρ₀) := continuous_fst.min continuous_const
  have hs' : Continuous (fun p : ℝ × ℝ ↦ min p.2 (min p.1 ρ₀)) := continuous_snd.min ht'
  let φ : ℝ × ℝ → ℝ → ℂ := fun p η ↦
    (Real.exp (-(ρ₀ - min p.2 (min p.1 ρ₀)) * |η|) : ℂ) * (g : ℝ → ℂ) η
  have hconv : Tendsto (fun p : ℝ × ℝ ↦ MeasureTheory.convolution (φ p) (φ p)
      (ContinuousLinearMap.mul ℝ ℂ) volume ξ) (𝓝 (t₀, s₀))
      (𝓝 (MeasureTheory.convolution (φ (t₀, s₀)) (φ (t₀, s₀))
        (ContinuousLinearMap.mul ℝ ℂ) volume ξ)) := by
    simp only [convolution_def, ContinuousLinearMap.mul_apply']
    refine tendsto_integral_filter_of_dominated_convergence
      (fun η : ℝ ↦ ‖(g : ℝ → ℂ) η‖ * ‖(g : ℝ → ℂ) (ξ - η)‖) (.of_forall fun p ↦ ?_)
      (.of_forall fun p ↦ .of_forall fun η ↦ ?_) hξ.integrable (.of_forall fun η ↦ ?_)
    · have hp : 0 ≤ ρ₀ - min p.2 (min p.1 ρ₀) :=
        sub_nonneg.mpr ((min_le_right _ _).trans (min_le_right _ _))
      exact (integrable_exp_neg_mul_L1 hp g).aestronglyMeasurable.mul
        ((integrable_exp_neg_mul_L1 hp g).aestronglyMeasurable.comp_measurePreserving
          (Measure.measurePreserving_sub_left volume ξ))
    · have hp : 0 ≤ ρ₀ - min p.2 (min p.1 ρ₀) :=
        sub_nonneg.mpr ((min_le_right _ _).trans (min_le_right _ _))
      simp only [φ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
      have h1 := exp_neg_mul_abs_le_one hp η; have h2 := exp_neg_mul_abs_le_one hp (ξ - η)
      calc _ ≤ (1 * ‖(g : ℝ → ℂ) η‖) * (1 * ‖(g : ℝ → ℂ) (ξ - η)‖) := by gcongr
        _ = _ := by ring
    · refine (((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          (((continuous_const.sub hs').neg).mul continuous_const))).mul continuous_const).mul
        ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          (((continuous_const.sub hs').neg).mul continuous_const))).mul
          continuous_const)).continuousAt
  have hpre : Continuous (fun p : ℝ × ℝ ↦ ((min p.1 ρ₀ - min p.2 (min p.1 ρ₀) : ℝ) : ℂ) *
      (Complex.I * (ξ : ℂ)) * (Real.exp ((ρ₀ - min p.1 ρ₀) * |ξ|) : ℂ)) :=
    ((Complex.continuous_ofReal.comp (ht'.sub hs')).mul continuous_const).mul
      (Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp ((continuous_const.sub ht').mul continuous_const)))
  have hprod : Tendsto (fun p : ℝ × ℝ ↦ volterraKernelFun ρ₀ p.1 p.2 g g ξ -
      volterraKernelFun ρ₀ t₀ s₀ g g ξ) (𝓝 (t₀, s₀)) (𝓝 0) := by
    simpa only [volterraKernelFun, φ, sub_self] using
      (hpre.continuousAt.tendsto.mul hconv).sub_const (volterraKernelFun ρ₀ t₀ s₀ g g ξ)
  simpa only [norm_zero] using hprod.norm

/-- Diagonal Volterra kernel valued in `hermitianL1Submodule`. -/
def volterraKernelH (ρ₀ t s : ℝ) (w : ↥hermitianL1Submodule) : ↥hermitianL1Submodule :=
  ⟨volterraKernelLp ρ₀ t s w.1 w.1, volterraKernelLp_mem_hermitian w.2 w.2⟩

/-- Underlying `Lp ℂ 1` element of `volterraKernelH`. -/
@[simp]
lemma volterraKernelH_coe (ρ₀ t s : ℝ) (w : ↥hermitianL1Submodule) :
    (volterraKernelH ρ₀ t s w : Lp ℂ 1 (volume : Measure ℝ)) =
      volterraKernelLp ρ₀ t s w.1 w.1 := by rfl

/-- Projection of `s : ℝ` onto `[0, t.1]` inside `[0, T]`. -/
def volterraClampIcc {T : ℝ} (hT : 0 < T) (t : ↥(Icc 0 T)) (s : ℝ) : ↥(Icc 0 T) :=
  ⟨max 0 (min s t.1), le_max_left _ _, max_le hT.le ((min_le_right _ _).trans t.2.2)⟩

/-- Pointwise value of `volterraClampIcc`. -/
@[simp]
lemma volterraClampIcc_apply {T : ℝ} (hT : 0 < T) (t : ↥(Icc 0 T)) (s : ℝ) :
    (volterraClampIcc hT t s).1 = max 0 (min s t.1) := by rfl

/-- Continuity of the clamped Volterra kernel evaluation in `(t, s)`. -/
lemma continuous_volterraKernelH_comp {ρ₀ T : ℝ} (hT : 0 < T)
    (w : C(↥(Icc 0 T), ↥hermitianL1Submodule)) :
    Continuous (fun p : ↥(Icc 0 T) × ℝ ↦
      volterraKernelH ρ₀ p.1.1 (volterraClampIcc hT p.1 p.2).1 (w (volterraClampIcc hT p.1 p.2)))
        := by
  have hc : Continuous (fun p : ↥(Icc 0 T) × ℝ ↦ volterraClampIcc hT p.1 p.2) :=
    Continuous.subtype_mk
      (continuous_const.max (continuous_snd.min (continuous_subtype_val.comp continuous_fst))) _
  refine continuous_induced_rng.mpr ?_
  rw [continuous_iff_continuousAt]; intro a₀; rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  let g : ↥(Icc 0 T) × ℝ → Lp ℂ 1 (volume : Measure ℝ) :=
    fun a ↦ (w (volterraClampIcc hT a.1 a.2)).1
  have hg : Continuous g := (continuous_subtype_val.comp w.continuous).comp hc
  have h1c : Continuous (fun a ↦ (‖g a‖ + ‖g a₀‖) * ‖g a - g a₀‖) :=
    (hg.norm.add continuous_const).mul (hg.sub continuous_const).norm
  have h1 : Tendsto (fun a ↦ (‖g a‖ + ‖g a₀‖) * ‖g a - g a₀‖) (𝓝 a₀) (𝓝 0) := by
    simpa [sub_self] using (h1c.continuousAt (x := a₀)).tendsto
  have h2 : Tendsto (fun a ↦
      ‖volterraKernelLp ρ₀ a.1.1 (volterraClampIcc hT a.1 a.2).1 (g a₀) (g a₀) -
        volterraKernelLp ρ₀ a₀.1.1 (volterraClampIcc hT a₀.1 a₀.2).1 (g a₀) (g a₀)‖)
      (𝓝 a₀) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (((continuous_volterraKernelLp_self ρ₀ (g a₀)).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp
        hc))).continuousAt (x := a₀))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using h1.add h2) (fun _ ↦ norm_nonneg _) fun a ↦ ?_
  exact (norm_sub_le_norm_sub_add_norm_sub _
    (volterraKernelLp ρ₀ a.1.1 (volterraClampIcc hT a.1 a.2).1 (g a₀) (g a₀)) _).trans
    (add_le_add_left (norm_volterraKernelLp_sub_le ..) _)

private lemma continuous_volterraKernelH_int {α ρ₀ T : ℝ} (hT : 0 < T)
    (w : C(↥(Icc 0 T), ↥hermitianL1Submodule)) :
    Continuous (fun t : ↥(Icc 0 T) ↦ α • ∫ s in (0 : ℝ)..t.1,
      volterraKernelH ρ₀ t.1 (volterraClampIcc hT t s).1 (w (volterraClampIcc hT t s))) := by
  have hcK := continuous_volterraKernelH_comp (ρ₀ := ρ₀) hT w
  let K : ↥(Icc 0 T) → ℝ → ↥hermitianL1Submodule :=
    fun t s ↦ volterraKernelH ρ₀ t.1 (volterraClampIcc hT t s).1 (w (volterraClampIcc hT t s))
  have hK_bd : ∀ t s, ‖K t s‖ ≤ ‖w‖ ^ 2 := fun t s ↦ by
    have : CompactSpace ↥(Icc 0 T) := isCompact_iff_compactSpace.mp isCompact_Icc
    rw [hNorm_eq]; refine (norm_volterraKernelLp_le ..).trans ?_
    have hw1 : ‖(w (volterraClampIcc hT t s)).1‖ ≤ ‖w‖ := by
      rw [← hNorm_eq]; exact ContinuousMap.norm_coe_le_norm w _
    rw [sq]; exact mul_le_mul hw1 hw1 (norm_nonneg _) (norm_nonneg w)
  have hi : ∀ t u : ↥(Icc 0 T), IntervalIntegrable (K t) volume 0 u.1 := fun t u ↦
    (hcK.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 u.1
  have hi2 : ∀ (a b : ℝ) (t : ↥(Icc 0 T)), IntervalIntegrable (K t) volume a b :=
    fun a b t ↦ (hcK.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b
  have hc_int : Continuous (fun t : ↥(Icc 0 T) ↦ ∫ s in (0 : ℝ)..t.1, K t s) := by
    rw [continuous_iff_continuousAt]; intro t₀; rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have hsplit : ∀ t : ↥(Icc 0 T),
        ‖(∫ s in (0 : ℝ)..t.1, K t s) - ∫ s in (0 : ℝ)..t₀.1, K t₀ s‖ ≤
          (∫ s in (0 : ℝ)..t₀.1, ‖K t s - K t₀ s‖) + ‖w‖ ^ 2 * |t.1 - t₀.1| := fun t ↦ by
      have heq : (∫ s in (0 : ℝ)..t.1, K t s) - ∫ s in (0 : ℝ)..t₀.1, K t₀ s =
          (∫ s in (0 : ℝ)..t₀.1, (K t s - K t₀ s)) + ∫ s in t₀.1..t.1, K t s := by
        rw [intervalIntegral.integral_sub (hi t t₀) (hi t₀ t₀),
          ← intervalIntegral.integral_add_adjacent_intervals (hi2 0 t₀.1 t) (hi2 t₀.1 t.1 t)]
        abel
      rw [heq]; refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact intervalIntegral.norm_integral_le_integral_norm t₀.2.1
      · exact (intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦ hK_bd t s).trans_eq
          (by rw [mul_comm])
    have h1 : Tendsto (fun t : ↥(Icc 0 T) ↦ ∫ s in (0 : ℝ)..t₀.1, ‖K t s - K t₀ s‖)
        (𝓝 t₀) (𝓝 0) := by
      conv_rhs => rw [show (0 : ℝ) = ∫ _ in (0 : ℝ)..t₀.1, (0 : ℝ) by simp]
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ 2 * ‖w‖ ^ 2) (.of_forall fun t ↦ ((hcK.comp (continuous_const.prodMk
          continuous_id)).sub (hcK.comp (continuous_const.prodMk
          continuous_id))).norm.aestronglyMeasurable)
        (.of_forall fun t ↦ .of_forall fun s _ ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact (norm_sub_le _ _).trans (by linarith [hK_bd t s, hK_bd t₀ s]))
        intervalIntegrable_const (.of_forall fun s _ ↦ ?_)
      have hc_s : Continuous (fun t : ↥(Icc 0 T) ↦ ‖K t s - K t₀ s‖) :=
        ((hcK.comp (continuous_id.prodMk continuous_const)).sub continuous_const).norm
      simpa [sub_self] using (hc_s.continuousAt (x := t₀)).tendsto
    have h2 : Tendsto (fun t : ↥(Icc 0 T) ↦ ‖w‖ ^ 2 * |t.1 - t₀.1|) (𝓝 t₀) (𝓝 0) := by
      have hc2 : Continuous (fun t : ↥(Icc 0 T) ↦ ‖w‖ ^ 2 * |t.1 - t₀.1|) :=
        continuous_const.mul (continuous_subtype_val.sub continuous_const).abs
      simpa [sub_self] using (hc2.continuousAt (x := t₀)).tendsto
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using h1.add h2) (fun _ ↦ norm_nonneg _) hsplit
  exact hc_int.const_smul α

private def volterraPhi (α ρ₀ T : ℝ) (hT : 0 < T) (wf wg : ↥hermitianL1Submodule)
    (w : C(↥(Icc 0 T), ↥hermitianL1Submodule)) : C(↥(Icc 0 T), ↥hermitianL1Submodule) :=
  have hc_lin : Continuous (fun t : ↥(Icc 0 T) ↦ expWeightH t.1 (wf + t.1 • wg)) :=
    continuous_induced_rng.mpr (continuous_expWeightLp.comp (continuous_subtype_val.prodMk
      (continuous_const.add (continuous_subtype_val.smul continuous_const))))
  ⟨fun t ↦ expWeightH t.1 (wf + t.1 • wg) + α • ∫ s in (0 : ℝ)..t.1,
    volterraKernelH ρ₀ t.1 (volterraClampIcc hT t s).1 (w (volterraClampIcc hT t s)),
    hc_lin.add (continuous_volterraKernelH_int hT w)⟩

private lemma volterraPhi_mapsTo (α ρ₀ T R : ℝ) (hT : 0 < T) (hR : 0 < R) (hT1 : T ≤ 1)
    (hTα : T ≤ 1 / (4 * (|α| + 1) * R)) (wf wg : ↥hermitianL1Submodule)
    (hR0 : ‖wf‖ + ‖wg‖ ≤ R / 2) [CompactSpace ↥(Icc 0 T)] :
    MapsTo (volterraPhi α ρ₀ T hT wf wg) (Metric.closedBall 0 R) (Metric.closedBall 0 R) := by
  intro w hw; rw [Metric.mem_closedBall] at hw ⊢
  refine (ContinuousMap.dist_le hR.le).mpr fun t ↦ ?_
  rw [ContinuousMap.coe_zero, Pi.zero_apply, dist_zero_right]
  have ht0 : 0 ≤ t.1 := t.2.1
  have hlin : ‖expWeightH t.1 (wf + t.1 • wg)‖ ≤ R / 2 := by
    rw [hNorm_eq]; refine (norm_expWeightLp_le t.1 (wf.1 + t.1 • wg.1)).trans ?_
    calc ‖wf.1 + t.1 • wg.1‖ ≤ ‖wf‖ + |t.1| * ‖wg‖ := by
          simpa [norm_smul, Real.norm_eq_abs, hNorm_eq wf, hNorm_eq wg] using
            norm_add_le wf.1 (t.1 • wg.1)
      _ ≤ ‖wf‖ + 1 * ‖wg‖ := by gcongr; rw [abs_of_nonneg ht0]; exact t.2.2.trans hT1
      _ ≤ R / 2 := by linarith
  have hsub : ‖∫ s in (0 : ℝ)..t.1, volterraKernelH ρ₀ t.1 (volterraClampIcc hT t s).1
      (w (volterraClampIcc hT t s))‖ ≤ R ^ 2 * t.1 := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := R ^ 2) (a := (0 : ℝ))
      (b := t.1) fun s _ ↦ ?_).trans_eq (by rw [sub_zero, abs_of_nonneg ht0])
    rw [hNorm_eq]; refine (norm_volterraKernelLp_le ..).trans ?_
    have hwc : ‖(w (volterraClampIcc hT t s)).1‖ ≤ R := by
      have := (ContinuousMap.dist_apply_le_dist (f := w) (g :=
        0) (volterraClampIcc hT t s)).trans hw
      simpa [dist_zero_right, hNorm_eq] using this
    rw [sq]; exact mul_le_mul hwc hwc (norm_nonneg _) hR.le
  have hint : ‖α • ∫ s in (0 : ℝ)..t.1, volterraKernelH ρ₀ t.1 (volterraClampIcc hT t s).1
      (w (volterraClampIcc hT t s))‖ ≤ R / 4 := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |α| * ‖∫ s in (0 : ℝ)..t.1, _‖ ≤ |α| * (R ^ 2 * t.1) :=
          mul_le_mul_of_nonneg_left hsub (abs_nonneg _)
      _ ≤ (|α| + 1) * (R ^ 2 * (1 / (4 * (|α| + 1) * R))) := by
          gcongr
          · linarith
          · exact t.2.2.trans hTα
      _ = R / 4 := by field_simp [hR.ne', (by positivity : |α| + 1 ≠ 0)]
  exact (norm_add_le _ _).trans (by linarith)

private lemma volterraPhi_contracting (α ρ₀ T R : ℝ) (hT : 0 < T) (hR : 0 < R)
    (hTα : T ≤ 1 / (4 * (|α| + 1) * R)) (wf wg : ↥hermitianL1Submodule)
    [CompactSpace ↥(Icc 0 T)]
    (hMaps : MapsTo (volterraPhi α ρ₀ T hT wf wg)
      (Metric.closedBall 0 R) (Metric.closedBall 0 R)) :
    ContractingWith (1 / 2 : ℝ≥0)
      (hMaps.restrict (volterraPhi α ρ₀ T hT wf wg) (Metric.closedBall 0 R)
        (Metric.closedBall 0 R)) := by
  refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr fun ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ ↦ ?_⟩
  rw [Metric.mem_closedBall] at hw₁ hw₂
  simp only [Subtype.dist_eq, Set.MapsTo.restrict, NNReal.coe_div, NNReal.coe_one,
    NNReal.coe_ofNat]
  refine (ContinuousMap.dist_le (by positivity)).mpr fun t ↦ ?_
  dsimp only [Subtype.map]; rw [dist_eq_norm]
  have ht0 : 0 ≤ t.1 := t.2.1
  have hi : ∀ w : C(↥(Icc 0 T), ↥hermitianL1Submodule), IntervalIntegrable (fun s ↦
      volterraKernelH ρ₀ t.1 (volterraClampIcc hT t s).1 (w (volterraClampIcc hT t s)))
      volume 0 t.1 := fun w ↦
    ((continuous_volterraKernelH_comp hT w).comp
      (continuous_const.prodMk continuous_id)).intervalIntegrable 0 t.1
  have hdiff : volterraPhi α ρ₀ T hT wf wg w₁ t - volterraPhi α ρ₀ T hT wf wg w₂ t =
      α • ∫ s in (0 : ℝ)..t.1,
        (volterraKernelH ρ₀ t.1 (volterraClampIcc hT t s).1 (w₁ (volterraClampIcc hT t s)) -
          volterraKernelH ρ₀ t.1 (volterraClampIcc hT t s).1 (w₂ (volterraClampIcc hT t s))) := by
    dsimp [volterraPhi]; rw [intervalIntegral.integral_sub (hi w₁) (hi w₂), smul_sub]; abel
  have hsub : ‖∫ s in (0 : ℝ)..t.1,
      (volterraKernelH ρ₀ t.1 (volterraClampIcc hT t s).1 (w₁ (volterraClampIcc hT t s)) -
        volterraKernelH ρ₀ t.1 (volterraClampIcc hT t s).1 (w₂ (volterraClampIcc hT t s)))‖ ≤
      (2 * R * dist w₁ w₂) * t.1 := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * R * dist w₁ w₂)
      (a := (0 : ℝ)) (b := t.1) fun s _ ↦ ?_).trans_eq (by rw [sub_zero, abs_of_nonneg ht0])
    rw [hNorm_eq]; refine (norm_volterraKernelLp_sub_le ..).trans ?_
    have h1 : ‖(w₁ (volterraClampIcc hT t s)).1‖ ≤ R := by
      have := (ContinuousMap.dist_apply_le_dist (f := w₁) (g :=
        0) (volterraClampIcc hT t s)).trans hw₁
      simpa [dist_zero_right, hNorm_eq] using this
    have h2 : ‖(w₂ (volterraClampIcc hT t s)).1‖ ≤ R := by
      have := (ContinuousMap.dist_apply_le_dist (f := w₂) (g :=
        0) (volterraClampIcc hT t s)).trans hw₂
      simpa [dist_zero_right, hNorm_eq] using this
    have hd : ‖(w₁ (volterraClampIcc hT t s)).1 - (w₂ (volterraClampIcc hT t s)).1‖ ≤
      dist w₁ w₂ := by
      rw [← Submodule.coe_sub, ← hNorm_eq, ← dist_eq_norm]
      exact ContinuousMap.dist_apply_le_dist (f := w₁) (g := w₂) (volterraClampIcc hT t s)
    exact mul_le_mul (by linarith) hd (norm_nonneg _) (by positivity)
  rw [hdiff, norm_smul, Real.norm_eq_abs]
  calc |α| * ‖∫ s in (0 : ℝ)..t.1, _‖ ≤ |α| * ((2 * R * dist w₁ w₂) * t.1) :=
        mul_le_mul_of_nonneg_left hsub (abs_nonneg _)
    _ ≤ (|α| + 1) * ((2 * R * dist w₁ w₂) * (1 / (4 * (|α| + 1) * R))) := by
        gcongr
        · linarith
        · exact t.2.2.trans hTα
    _ = (1 / 2 : ℝ) * dist w₁ w₂ := by
        field_simp [hR.ne', (by positivity : |α| + 1 ≠ 0)]; ring

/-- Contraction fixed point of the analytic Volterra integral equation on `[0, T]`. -/
lemma exists_volterra_fixedPoint (α ρ₀ : ℝ) (hρ₀ : 0 < ρ₀)
    (wf wg : ↥hermitianL1Submodule) :
    ∃ T : ℝ, ∃ hT : 0 < T, T ≤ ρ₀ / 2 ∧
      ∃ w : C(↥(Icc 0 T), ↥hermitianL1Submodule), ∀ t : ↥(Icc 0 T),
        w t = expWeightH t.1 (wf + t.1 • wg) + α • ∫ s in (0 : ℝ)..t.1,
          volterraKernelH ρ₀ t.1 (volterraClampIcc hT t s).1 (w (volterraClampIcc hT t s)) := by
  let R := 2 * (‖wf‖ + ‖wg‖) + 1
  let T := min (ρ₀ / 2) (min 1 (1 / (4 * (|α| + 1) * R)))
  have hR : 0 < R := by positivity
  have hT : 0 < T := lt_min (by positivity) (lt_min one_pos (by positivity))
  have : CompactSpace ↥(Icc 0 T) := isCompact_iff_compactSpace.mp isCompact_Icc
  have : Nonempty ↥(Icc 0 T) := ⟨⟨0, left_mem_Icc.mpr hT.le⟩⟩
  have : CompleteSpace ↥hermitianL1Submodule := isClosed_hermitianL1Submodule.completeSpace_coe
  have : CompleteSpace C(↥(Icc 0 T), ↥hermitianL1Submodule) :=
    (ContinuousMap.isometryEquivBoundedOfCompact (α := ↥(Icc 0 T))
      (β := ↥hermitianL1Submodule)).completeSpace
  have hMaps := volterraPhi_mapsTo α ρ₀ T R hT hR ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_right _ _)) wf wg (by dsimp [R]; linarith)
  have hContract := volterraPhi_contracting α ρ₀ T R hT hR
    ((min_le_right _ _).trans (min_le_right _ _)) wf wg hMaps
  refine ⟨T, hT, min_le_left _ _, ContractingWith.efixedPoint' (volterraPhi α ρ₀ T hT wf wg)
    Metric.isClosed_closedBall.isComplete hMaps hContract 0 (Metric.mem_closedBall_self hR.le)
    (edist_ne_top _ _), fun t ↦ ?_⟩
  exact (DFunLike.congr_fun (ContractingWith.efixedPoint_isFixedPt'
    Metric.isClosed_closedBall.isComplete hMaps hContract (Metric.mem_closedBall_self hR.le)
    (edist_ne_top _ _)) t).symm

end VolterraKernel

end Papers.arxiv_2205_01055
