module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomás Godoy, Pablo Rocha, "A decay estimate
   for the Fourier transform of certain singular measures in $\mathbb{R}^{4}$ and applications",
   arXiv:2204.11347, https://arxiv.org/abs/2204.11347. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_2204_11347.Defs
public import Papers.arxiv_2204_11347.FourierDecay

import PaperLib.Analysis.FourierRestriction.SteinTomasConv
import PaperLib.Analysis.Interpolation.SteinInterpolation
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Papers.arxiv_2204_11347.GelfandShilovGaussian
import Papers.arxiv_2204_11347.RestrictionKernel
import Papers.arxiv_2204_11347.RestrictionNecessary
import TauCeti.Analysis.Convolution.Young
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Integral.RieszThorin

/-!
# Fourier Restriction Theorem and Closed Quadrilateral Corollary (Section 4)

This module formalizes Theorem 2 and Corollary 1 of Section 4 of Godoy and Rocha
(`arXiv:2204.11347`):
- Theorem 2 (`\ref{Restrict thm}`, equation `\ref{Restrict R}`, `restriction_theorem`): for
  $1 \le p \le \infty$, the restriction operator $\mathcal{R}f = \widehat{f}|_\Sigma$ is bounded
  from $L^p(\mathbb{R}^4)$ to $L^2(\Sigma, d\mu)$ if and only if
  $\frac{\alpha_1 + \alpha_2 + 4m}{2(\alpha_1 + \alpha_2 + 2m)} \le \frac{1}{p} \le 1$;
- Corollary 1 (`restriction_quadrilateral`): $\mathcal{R}$ is bounded from $L^p(\mathbb{R}^4)$ to
  $L^q(\Sigma, d\mu)$ for every $(1/p, 1/q)$ in the closed quadrilateral with vertices $(1, 0)$,
  $(1, 1)$, $\left(\frac{\alpha_1 + \alpha_2 + 4m}{2(\alpha_1 + \alpha_2 + 2m)}, 1\right)$, and
  $\left(\frac{\alpha_1 + \alpha_2 + 4m}{2(\alpha_1 + \alpha_2 + 2m)}, \frac{1}{2}\right)$.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2204_11347

open MeasureTheory Set Filter Complex
open Complex.HadamardThreeLines (verticalStrip verticalClosedStrip)
open scoped Convolution ENNReal NNReal Topology InnerProductSpace SchwartzMap Real FourierTransform

/-! ### Critical-endpoint Stein interpolation, $L^1 \to L^q$, Hölder, and Riesz–Thorin -/

private lemma hasRestrictionBound_critical {φ : R2 → R2} {α₁ α₂ m a b c d σ : ℝ} {n₁ n₂ : ℕ}
    (hH1 : HasHypH1 φ α₁ α₂ a b) (hH2 : HasHypH2 φ α₁ α₂ m a b)
    (hH3 : HasHypH3 φ α₁ α₂ a b c d σ)
    (hdeg : HasEigenvalueDegeneracy φ α₁ α₂ m c d σ n₁ n₂) (hH4 : HasHypH4 α₁ α₂ m n₁ n₂) :
    HasRestrictionBound φ (sectorV1 α₁ α₂ c d)
      (ENNReal.ofReal ((α₁ + α₂ + 4 * m) / (2 * (α₁ + α₂ + 2 * m))))⁻¹ 2 := by
  obtain ⟨hα₁, hα₂, _, hm_le, _⟩ := (hasHypH2_iff φ α₁ α₂ m a b).mp hH2
  have hs_pos : 0 < α₁ + α₂ := add_pos hα₁ hα₂
  have hm_pos : 0 < m := by linarith
  set a_exp : ℝ := (α₁ + α₂) / m
  have ha0 : 0 < a_exp := div_pos hs_pos hm_pos
  have ha13 : a_exp ≤ 1 / 3 := by
    dsimp [a_exp]; rw [div_le_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 3)]; linarith
  let θ : ℝ := a_exp / (2 + a_exp)
  have hθ : θ ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos ha0 (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  let invP : ℝ := (α₁ + α₂ + 4 * m) / (2 * (α₁ + α₂ + 2 * m))
  have hinvP_pos : 0 < invP := by dsimp [invP]; positivity
  have hinvP_lt1 : invP < 1 := by
    dsimp [invP]; rw [div_lt_one (by positivity)]; linarith
  have hinvP_gt_half : 1 / 2 < invP := by
    dsimp [invP]; rw [div_lt_div_iff₀ two_pos (by positivity)]; linarith
  let p_c : ℝ≥0∞ := (ENNReal.ofReal invP)⁻¹
  have hp_c_ge1 : 1 ≤ p_c := by
    rw [ENNReal.one_le_inv]
    exact ENNReal.ofReal_le_one.mpr hinvP_lt1.le
  have hp_c_lt2 : p_c < 2 := by
    have h2inv : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos two_pos, one_div]
    rw [← inv_inv (2 : ℝ≥0∞), ENNReal.inv_lt_inv, h2inv]
    exact (ENNReal.ofReal_lt_ofReal_iff hinvP_pos).mpr hinvP_gt_half
  have hp_c_ne_top : p_c ≠ ∞ := hp_c_lt2.ne_top
  have hp_inv :
      p_c⁻¹ = ENNReal.ofReal (1 - θ) * (1 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * (2 : ℝ≥0∞)⁻¹ := by
    rw [inv_inv, inv_one, mul_one,
      show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos two_pos, one_div],
      ← ENNReal.ofReal_mul hθ.1.le,
      ← ENNReal.ofReal_add (by linarith [hθ.2]) (by positivity)]
    congr 1
    dsimp only [invP, θ, a_exp]
    field_simp [hm_pos.ne']
    ring
  have hq_inv : p_c.conjExponent⁻¹ =
      ENNReal.ofReal (1 - θ) * (∞ : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * (2 : ℝ≥0∞)⁻¹ := by
    simpa [(ENNReal.HolderConjugate.one_top).conjExponent_eq,
      ENNReal.HolderConjugate.conjExponent_eq (p := 2) (q := 2)] using
      TauCeti.inv_conjExponent_eq_of_inv_eq le_rfl one_le_two (Set.Ioo_subset_Icc_self hθ) hp_inv
  have hq_ne_top : p_c.conjExponent ≠ ∞ := by
    rw [← ENNReal.inv_ne_zero, hq_inv, ENNReal.inv_top, mul_zero, zero_add]
    exact (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hθ.1).ne' (by simp)).ne'
  obtain ⟨M₀, c₀, hM₀, hc₀, hleft_bd⟩ := norm_restrictKernel_left_le hH1 hH2 hH3 hdeg hH4
  obtain ⟨M₁, c₁, hM₁, hc₁, hright_bd⟩ := norm_fourier_restrictKernel_right_le hH1 hH2 hH3
  let M_end : ℝ :=
    (M₀ * TauCeti.steinDampFactor θ c₀) ^ (1 - θ) *
      (M₁ * TauCeti.steinDampFactor (1 - θ) c₁) ^ θ
  let M_pos : ℝ := max 1 M_end
  have hM_pos : 0 < M_pos := lt_of_lt_of_le zero_lt_one (le_max_left 1 M_end)
  have hθ_strip : (θ : ℂ) ∈ verticalClosedStrip 0 1 := ⟨by simp [hθ.1.le], by simp [hθ.2.le]⟩
  have hdamped : ∀ {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (f : Lp ℂ 2 (volume : Measure R4)),
      eLpNorm (Microlocal.convCLM (restrictKernel φ α₁ α₂ c d a_exp ε hε θ)
        (integrable_restrictKernel hε hα₁ hα₂ ha0.le ha13 hθ_strip) f)
        p_c.conjExponent volume ≤ ENNReal.ofReal M_pos * eLpNorm f p_c volume := by
    intro ε hε hε1 f
    classical
    let T : ℂ → Lp ℂ 2 (volume : Measure R4) →L[ℂ] Lp ℂ 2 (volume : Measure R4) := fun w ↦
      if hw : w ∈ verticalClosedStrip 0 1 then
        Microlocal.convCLM (restrictKernel φ α₁ α₂ c d a_exp ε hε w)
          (integrable_restrictKernel hε hα₁ hα₂ ha0.le ha13 hw)
      else 0
    have hT_eq : ∀ w (hw : w ∈ verticalClosedStrip 0 1), T w =
        Microlocal.convCLM (restrictKernel φ α₁ α₂ c d a_exp ε hε w)
          (integrable_restrictKernel hε hα₁ hα₂ ha0.le ha13 hw) := fun w hw ↦ by
      simp only [T, hw, ↓reduceDIte]
    obtain ⟨C_st, a_st, hC_st, ha_st, hst_bd⟩ :=
      exists_strip_bound_restrictKernel (φ := φ) (c := c) (d := d) hε hα₁ hα₂ ha0.le ha13
    have hnorm_st : ∀ w ∈ verticalClosedStrip 0 1,
        ‖T w‖ ≤ (C_st * ∫ x : R4, (1 + ‖x‖) * Real.exp (-(ε * ‖x‖ ^ 2))) *
          Real.exp (a_st * |w.im|) := by
      intro w hw
      rw [hT_eq w hw]
      refine (Microlocal.norm_convCLM_le_integral_norm _ _).trans ?_
      have hint_mono : ∫ x : R4, ‖restrictKernel φ α₁ α₂ c d a_exp ε hε w x‖ ≤
          ∫ x : R4, (C_st * Real.exp (a_st * |w.im|)) *
            ((1 + ‖x‖) * Real.exp (-(ε * ‖x‖ ^ 2))) := by
        refine MeasureTheory.integral_mono
          (integrable_restrictKernel hε hα₁ hα₂ ha0.le ha13 hw).norm
          ((integrable_one_add_norm_cexp_neg_sq_R4 hε).const_mul _) fun x ↦ ?_
        exact (hst_bd w hw x).trans_eq (by ring)
      rw [MeasureTheory.integral_const_mul] at hint_mono
      exact hint_mono.trans_eq (by ring)
    have hstein := TauCeti.steinInterpolation_clm_eLpNorm_le_of_expBoundary T
      le_rfl one_le_two le_top one_le_two hθ hp_inv hq_inv hp_c_ne_top hq_ne_top
      (c₀ := c₀) (c₁ := c₁) hM₀ hM₁
      (fun u v ↦ (continuousOn_and_differentiableOn_restrictCLM hε hα₁ hα₂ ha0.le ha13 T
        hT_eq u v).1)
      (fun u v ↦ (continuousOn_and_differentiableOn_restrictCLM hε hα₁ hα₂ ha0.le ha13 T
        hT_eq u v).2)
      ⟨C_st * ∫ x : R4, (1 + ‖x‖) * Real.exp (-(ε * ‖x‖ ^ 2)), a_st,
        mul_nonneg hC_st (integral_nonneg fun _ ↦
          mul_nonneg (by positivity) (Real.exp_pos _).le),
        ha_st, hnorm_st⟩
      (fun t u ↦ by
        have hw : Complex.I * (t : ℂ) ∈ verticalClosedStrip 0 1 := by simp [verticalClosedStrip]
        rw [hT_eq _ hw]
        exact Microlocal.eLpNorm_convCLM_top_le _ (fun x ↦ hleft_bd hε hε1 t x) u)
      (fun t u ↦ by
        have hw : 1 + Complex.I * (t : ℂ) ∈ verticalClosedStrip 0 1 := by
          simp [verticalClosedStrip]
        rw [hT_eq _ hw]
        have hop := Microlocal.norm_convCLM_le_of_fourier_le
          (integrable_restrictKernel hε hα₁ hα₂ ha0.le ha13 hw) (by positivity)
          (hright_bd hε t)
        have hnorm :=
          ((Microlocal.convCLM _ _).le_opNorm u).trans
            (mul_le_mul_of_nonneg_right hop (norm_nonneg u))
        rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
          ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top u), ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by simpa [Lp.norm_def] using hnorm))
      f
    rw [hT_eq _ hθ_strip] at hstein
    exact hstein.trans (mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal (le_max_right 1 M_end)) zero_le)
  let μ : Measure R4 := singularMeasure φ α₁ α₂ c d
  have : IsFiniteMeasure μ := isFiniteMeasure_singularMeasure hα₁ hα₂
  have hconv : ∀ f : 𝓢(R4, ℂ),
      eLpNorm (funcConvolution (fourierMeasureUnnorm μ) (fun x ↦ f x))
        p_c.conjExponent volume ≤
        ENNReal.ofReal ((Real.sqrt M_pos) ^ 2) * eLpNorm (fun x ↦ f x) p_c volume := by
    intro f
    rw [Real.sq_sqrt hM_pos.le]
    let εn : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
    have hεn_pos : ∀ n, 0 < εn n := fun n ↦ by dsimp [εn]; positivity
    have hεn_le : ∀ n, εn n ≤ 1 := fun n ↦
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    let Kn : ℕ → R4 → ℂ := fun n ↦ restrictKernel φ α₁ α₂ c d a_exp (εn n) (hεn_pos n) θ
    have hKn_int : ∀ n, Integrable (Kn n) volume := fun n ↦
      integrable_restrictKernel (hεn_pos n) hα₁ hα₂ ha0.le ha13 hθ_strip
    have hconv_eq : ∀ n x, (Kn n ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (f : R4 → ℂ)) x =
        funcConvolution (Kn n) (fun x ↦ f x) x := fun n x ↦ by
      simp only [convolution_def, ContinuousLinearMap.mul_apply', funcConvolution_apply]
      rw [← MeasureTheory.integral_sub_left_eq_self (fun t ↦ Kn n t * f (x - t)) volume x]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      simp [sub_sub_cancel]
    have hconv_tend : ∀ x : R4,
        Tendsto (fun n ↦ (Kn n ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (f : R4 → ℂ)) x) atTop
          (𝓝 (funcConvolution (fourierMeasureUnnorm μ) (fun x ↦ f x) x)) := fun x ↦ by
      simp_rw [hconv_eq, funcConvolution_apply]
      have hcont_K : ∀ n, Continuous (Kn n) := fun n ↦
        continuous_restrictKernel (hεn_pos n) hα₁ hα₂ ha0.le ha13 hθ_strip
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun y : R4 ↦ μ.real univ * ‖f y‖)
        (fun n ↦ (((hcont_K n).comp (by fun_prop : Continuous fun y : R4 ↦ x - y)).mul
          f.continuous).aestronglyMeasurable)
        ((f.integrable (μ := volume)).norm.const_mul _)
        (fun n ↦ Filter.Eventually.of_forall fun y ↦ ?_)
        (Filter.Eventually.of_forall fun y ↦ ?_)
      · dsimp only [Kn]
        rw [restrictKernel_at_theta (hεn_pos n) ha0 (x - y), norm_mul, norm_mul, Complex.norm_exp,
          Complex.neg_re, Complex.ofReal_re]
        have hexp1 : Real.exp (-(εn n * ‖x - y‖ ^ 2)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (hεn_pos n).le (sq_nonneg _)))
        exact mul_le_mul_of_nonneg_right
          ((mul_le_mul hexp1 (norm_fourierMeasureUnnorm_le (x - y)) (norm_nonneg _)
            zero_le_one).trans_eq (one_mul _)) (norm_nonneg _)
      · have hKn_eq : ∀ n, Kn n (x - y) = Complex.exp (-((εn n * ‖x - y‖ ^ 2 : ℝ) : ℂ)) *
            fourierMeasureUnnorm μ (x - y) := fun n ↦
          restrictKernel_at_theta (hεn_pos n) ha0 (x - y)
        simp_rw [hKn_eq]
        have h0 : Tendsto (fun n : ℕ ↦ -(εn n * ‖x - y‖ ^ 2)) atTop (𝓝 0) := by
          simpa using (tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).mul_const
            (‖x - y‖ ^ 2) |>.neg
        have hr : Tendsto (fun n : ℕ ↦ Real.exp (-(εn n * ‖x - y‖ ^ 2))) atTop (𝓝 1) := by
          have h1 := (Real.continuous_exp.tendsto 0).comp h0
          rwa [Real.exp_zero] at h1
        have hc : Tendsto
            (fun n : ℕ ↦ Complex.exp (-((εn n * ‖x - y‖ ^ 2 : ℝ) : ℂ))) atTop (𝓝 1) := by
          have h1 := (Complex.continuous_ofReal.tendsto 1).comp hr
          simpa only [Function.comp_def, Complex.ofReal_exp, Complex.ofReal_neg,
            Complex.ofReal_one] using h1
        simpa using (hc.mul_const (fourierMeasureUnnorm μ (x - y))).mul_const (f y)
    have hfunc_meas : AEStronglyMeasurable
        (funcConvolution (fourierMeasureUnnorm μ) (fun x ↦ f x)) volume := by
      have hcont : Continuous (funcConvolution (fourierMeasureUnnorm μ) (fun x ↦ f x)) := by
        rw [continuous_iff_seqContinuous]
        intro u x₀ hu
        change Tendsto (fun n ↦ funcConvolution (fourierMeasureUnnorm μ) (fun x ↦ f x) (u n))
          atTop (𝓝 (funcConvolution (fourierMeasureUnnorm μ) (fun x ↦ f x) x₀))
        simp_rw [funcConvolution_apply]
        have hcont_mu : Continuous (fourierMeasureUnnorm μ) := continuous_fourierMeasureUnnorm
        refine MeasureTheory.tendsto_integral_of_dominated_convergence
          (fun y : R4 ↦ μ.real univ * ‖f y‖)
          (fun n ↦ ((hcont_mu.comp (continuous_const.sub continuous_id)).mul
            f.continuous).aestronglyMeasurable)
          ((f.integrable (μ := volume)).norm.const_mul _)
          (fun n ↦ Filter.Eventually.of_forall fun y ↦ by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right
              (norm_fourierMeasureUnnorm_le (u n - y)) (norm_nonneg _))
          (Filter.Eventually.of_forall fun y ↦
            ((hcont_mu.tendsto (x₀ - y)).comp (hu.sub tendsto_const_nhds)).mul_const (f y))
      exact hcont.aestronglyMeasurable
    have hlim := MeasureTheory.Lp.eLpNorm_lim_le_liminf_eLpNorm (μ := volume)
      (p := p_c.conjExponent)
      (fun n ↦ (hKn_int n).aestronglyMeasurable.convolution (ContinuousLinearMap.mul ℂ ℂ)
        f.continuous.aestronglyMeasurable)
      (funcConvolution (fourierMeasureUnnorm μ) (fun x ↦ f x)) hfunc_meas
      (Filter.Eventually.of_forall hconv_tend)
    refine hlim.trans (liminf_le_of_le ⟨0, Filter.Eventually.of_forall fun _ ↦ bot_le⟩
      fun b hb ↦ ?_)
    obtain ⟨n, hn⟩ := hb.exists
    refine hn.trans ?_
    have hstep := hdamped (hεn_pos n) (hεn_le n) (f.toLp 2 volume)
    have hae : (Microlocal.convCLM (Kn n) (hKn_int n) (f.toLp 2 volume) : R4 → ℂ) =ᵐ[volume]
        (Kn n ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (f : R4 → ℂ)) := by
      filter_upwards [Microlocal.convCLM_apply_ae (Kn n) (hKn_int n) (f.toLp 2 volume)] with
        x hx
      rw [hx, Microlocal.convolution_congr_right_ae (f.coeFn_toLp 2 volume) x]
    have hae_f : ((f.toLp 2 volume : Lp ℂ 2 (volume : Measure R4)) : R4 → ℂ) =ᵐ[volume]
        (fun x ↦ f x) :=
      f.coeFn_toLp 2 volume
    rw [eLpNorm_congr_ae hae, eLpNorm_congr_ae hae_f] at hstep
    exact hstep
  rw [hasRestrictionBound_iff]
  refine ⟨Real.sqrt M_pos, Real.sqrt_pos.mpr hM_pos, fun f ↦ ?_⟩
  simpa [← singularMeasure_def] using
    hasRestrictionBound_two_of_fourierMeasure_conv hα₁ hα₂ hp_c_ge1 hp_c_lt2
      (Real.sqrt_pos.mpr hM_pos) hconv f

private lemma hasRestrictionBound_one_any {φ : R2 → R2} {α₁ α₂ c d : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) {q : ℝ≥0∞} (hq1 : 1 ≤ q) :
    HasRestrictionBound φ (sectorV1 α₁ α₂ c d) 1 q := by
  let μ : Measure R4 := singularMeasure φ α₁ α₂ c d
  have : IsFiniteMeasure μ := isFiniteMeasure_singularMeasure hα₁ hα₂
  let C : ℝ := ((μ univ) ^ (q⁻¹).toReal).toReal + 1
  have hμ_top : (μ univ) ^ (q⁻¹).toReal ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg (measure_ne_top μ univ)
  have hC_pos : 0 < C := by dsimp [C]; positivity
  rw [hasRestrictionBound_iff]
  refine ⟨C, hC_pos, fun f ↦ ?_⟩
  rw [← singularMeasure_def]
  have hft_cont : Continuous (fourierUnnorm (fun x ↦ f x)) :=
    continuous_fourierUnnorm_of_integrable (f.integrable (μ := volume))
  by_cases hf1 : eLpNorm (fun x ↦ f x) 1 volume = ∞
  · rw [hf1, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_pos).ne']
    exact le_top
  · let n1 : ℝ := (eLpNorm (fun x ↦ f x) 1 volume).toReal
    have hn1_nn : 0 ≤ n1 := ENNReal.toReal_nonneg
    have hn1_eq : ENNReal.ofReal n1 = eLpNorm (fun x ↦ f x) 1 volume :=
      ENNReal.ofReal_toReal hf1
    have hpt : ∀ ξ : R4, ‖fourierUnnorm (fun x ↦ f x) ξ‖ₑ ≤ ENNReal.ofReal n1 := fun ξ ↦ by
      rw [hn1_eq, fourierUnnorm_apply, ← ofReal_norm,
        eLpNorm_one_eq_lintegral_eNorm f.continuous.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm (f.integrable (μ := volume))]
      refine ENNReal.ofReal_le_ofReal ((MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_)
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [norm_mul, Complex.norm_exp]; simp
    by_cases hq_top : q = ∞
    · subst hq_top
      rw [eLpNorm_exponent_top hft_cont.aestronglyMeasurable]
      have hsup := eLpNormEssSup_le_of_ae_eNorm_bound (μ := μ) (Filter.Eventually.of_forall hpt)
      refine hsup.trans ?_
      rw [← hn1_eq]
      calc ENNReal.ofReal n1 = 1 * ENNReal.ofReal n1 := (one_mul _).symm
        _ ≤ ENNReal.ofReal C * ENNReal.ofReal n1 := by
            gcongr
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (by
              dsimp [C]
              linarith [ENNReal.toReal_nonneg (a := (μ univ) ^ ((∞ : ℝ≥0∞)⁻¹).toReal)])
    · have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
      have hconst_bd : eLpNorm (fourierUnnorm (fun x ↦ f x)) q μ ≤
          eLpNorm (fun _ : R4 ↦ (n1 : ℂ)) q μ := by
        refine eLpNorm_mono_ae hft_cont.aestronglyMeasurable
          (Filter.Eventually.of_forall fun ξ ↦ ?_)
        have h1 := hpt ξ
        rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hn1_nn] at h1
        simpa [Complex.norm_real, Real.norm_of_nonneg hn1_nn] using h1
      refine hconst_bd.trans ?_
      rw [eLpNorm_const' (n1 : ℂ) hq0 hq_top, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg hn1_nn, hn1_eq, mul_comm, one_div, ← ENNReal.toReal_inv]
      refine mul_le_mul_of_nonneg_right ?_ zero_le
      conv_lhs => rw [← ENNReal.ofReal_toReal hμ_top]
      exact ENNReal.ofReal_le_ofReal (by dsimp [C]; linarith)

private lemma hasRestrictionBound_of_le_two {φ : R2 → R2} {α₁ α₂ c d : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) {p q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq2 : q ≤ 2)
    (hR : HasRestrictionBound φ (sectorV1 α₁ α₂ c d) p 2) :
    HasRestrictionBound φ (sectorV1 α₁ α₂ c d) p q := by
  let μ : Measure R4 := singularMeasure φ α₁ α₂ c d
  have : IsFiniteMeasure μ := isFiniteMeasure_singularMeasure hα₁ hα₂
  rw [hasRestrictionBound_iff] at hR ⊢
  obtain ⟨C, hC, hR_bd⟩ := hR
  have hμ_fin : μ univ ^ (1 / q.toReal - 1 / (2 : ℝ≥0∞).toReal) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by
      have hq_ne_top : q ≠ ∞ := (hq2.trans_lt (by simp)).ne
      have hq_pos : 0 < q.toReal :=
        ENNReal.toReal_pos (zero_lt_one.trans_le hq1).ne' hq_ne_top
      have hle : q.toReal ≤ (2 : ℝ≥0∞).toReal := ENNReal.toReal_mono ENNReal.ofNat_ne_top hq2
      rw [sub_nonneg]
      exact one_div_le_one_div_of_le hq_pos hle) (measure_ne_top μ univ)
  let M : ℝ := C * ((μ univ ^ (1 / q.toReal - 1 / (2 : ℝ≥0∞).toReal)).toReal + 1)
  refine ⟨M, by positivity, fun f ↦ ?_⟩
  rw [← singularMeasure_def] at hR_bd ⊢
  have hcont : Continuous (fourierUnnorm (fun x ↦ f x)) :=
    continuous_fourierUnnorm_of_integrable (f.integrable (μ := volume))
  have hhol := MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq2
    hcont.aestronglyMeasurable (μ := μ)
  refine hhol.trans ?_
  have hfac : μ univ ^ (1 / q.toReal - 1 / (2 : ℝ≥0∞).toReal) ≤
      ENNReal.ofReal ((μ univ ^ (1 / q.toReal - 1 / (2 : ℝ≥0∞).toReal)).toReal + 1) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hμ_fin]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  calc eLpNorm (fourierUnnorm (fun x ↦ f x)) 2 μ *
        μ univ ^ (1 / q.toReal - 1 / (2 : ℝ≥0∞).toReal)
      ≤ (ENNReal.ofReal C * eLpNorm (fun x ↦ f x) p volume) *
          ENNReal.ofReal ((μ univ ^ (1 / q.toReal - 1 / (2 : ℝ≥0∞).toReal)).toReal + 1) :=
        mul_le_mul (hR_bd f) hfac zero_le zero_le
    _ = ENNReal.ofReal M * eLpNorm (fun x ↦ f x) p volume := by
        rw [mul_right_comm, ← ENNReal.ofReal_mul hC.le]

private lemma fourierUnnorm_mul_convolution {g f : R4 → ℂ} (hg : Integrable g volume)
    (hf : Integrable f volume) (ξ : R4) :
    fourierUnnorm (g ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) ξ =
      fourierUnnorm g ξ * fourierUnnorm f ξ := by
  have heq : ∀ h : R4 → ℂ, fourierUnnorm h ξ = 𝓕 h (((2 * π : ℝ)⁻¹) • ξ) := fun h ↦ by
    rw [fourierUnnorm_apply, Real.fourier_eq]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have h2pi : (2 * π : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    rw [Circle.smul_def, Real.fourierChar_apply, inner_smul_right, smul_eq_mul,
      show 2 * π * -((2 * π)⁻¹ * ⟪x, ξ⟫_ℝ) = -⟪x, ξ⟫_ℝ by field_simp [h2pi],
      Complex.ofReal_neg, neg_mul]
  rw [heq, heq, heq]
  exact Real.fourier_mul_convolution_eq hg hf (((2 * π : ℝ)⁻¹) • ξ)

private noncomputable def mollifyKernel (n : ℕ) : ContDiffBump (0 : R4) :=
  ⟨1 / (2 * ((n : ℝ) + 1)), 1 / ((n : ℝ) + 1), by positivity, by
    rw [div_lt_div_iff_of_pos_left zero_lt_one (by positivity) (by positivity)]
    linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]⟩

private noncomputable def mollifiedSchwartz {f : R4 → ℂ} (hf_int : Integrable f volume)
    (hf_cs : HasCompactSupport f) (n : ℕ) : 𝓢(R4, ℂ) :=
  let ρ : R4 → ℂ := fun y ↦ ((mollifyKernel n).normed volume y : ℂ)
  have hρ_cs : HasCompactSupport ρ :=
    (mollifyKernel n).hasCompactSupport_normed.comp_left Complex.ofReal_zero
  have hρ_cd : ContDiff ℝ (⊤ : ℕ∞) ρ :=
    Complex.ofRealCLM.contDiff.comp (mollifyKernel n).contDiff_normed
  have hconv_cs : HasCompactSupport (ρ ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) :=
    hρ_cs.convolution (ContinuousLinearMap.mul ℂ ℂ) hf_cs
  have hconv_cd : ContDiff ℝ (⊤ : ℕ∞) (ρ ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) := by
    have heq : (ρ ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) =
        (ρ ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] f) := rfl
    rw [heq]
    exact hρ_cs.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℂ) hρ_cd
      hf_int.locallyIntegrable
  hconv_cs.toSchwartzMap hconv_cd

private lemma mollifiedSchwartz_apply {f : R4 → ℂ} (hf_int : Integrable f volume)
    (hf_cs : HasCompactSupport f) (n : ℕ) (x : R4) :
    mollifiedSchwartz hf_int hf_cs n x =
      ((fun y : R4 ↦ ((mollifyKernel n).normed volume y : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ,
        volume] f) x := rfl

private lemma eLpNorm_mollifiedSchwartz_le {f : R4 → ℂ} (hf_int : Integrable f volume)
    (hf_cs : HasCompactSupport f) {p : ℝ≥0∞} (hp : 1 ≤ p) (n : ℕ) :
    eLpNorm (fun x ↦ mollifiedSchwartz hf_int hf_cs n x) p volume ≤ eLpNorm f p volume := by
  simp_rw [mollifiedSchwartz_apply]
  let ρ : R4 → ℂ := fun y ↦ ((mollifyKernel n).normed volume y : ℂ)
  have hρ_int : Integrable ρ volume :=
    Complex.ofRealCLM.integrable_comp
      ((mollifyKernel n).integrable_normed (μ := (volume : Measure R4)))
  have hconv := MeasureTheory.eLpNorm_convolution_le (ContinuousLinearMap.mul ℂ ℂ)
    hρ_int.aestronglyMeasurable hf_int.aestronglyMeasurable hp
  have hmul_norm : ‖ContinuousLinearMap.mul ℂ ℂ‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.mpr (ContinuousLinearMap.opNorm_mul_le (𝕜 := ℂ) (R := ℂ))
  have hρ_one : eLpNorm ρ 1 volume = 1 := by
    rw [eLpNorm_one_eq_lintegral_eNorm hρ_int.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hρ_int]
    have heq : ∫ y : R4, ‖ρ y‖ = ∫ y : R4, (mollifyKernel n).normed volume y := by
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      simp only [ρ, Complex.norm_real, Real.norm_of_nonneg (ContDiffBump.nonneg_normed _ _)]
    rw [heq, (mollifyKernel n).integral_normed (μ := (volume : Measure R4)), ENNReal.ofReal_one]
  refine hconv.trans ?_
  have h1 : ‖ContinuousLinearMap.mul ℂ ℂ‖ₑ * eLpNorm ρ 1 volume ≤ 1 := by
    simp [hρ_one]
  calc ‖ContinuousLinearMap.mul ℂ ℂ‖ₑ * eLpNorm ρ 1 volume * eLpNorm f p volume
      ≤ 1 * eLpNorm f p volume := by gcongr
    _ = eLpNorm f p volume := one_mul _

private lemma tendsto_fourierUnnorm_mollifiedSchwartz {f : R4 → ℂ} (hf_int : Integrable f volume)
    (hf_cs : HasCompactSupport f) (ξ : R4) :
    Tendsto (fun n ↦ fourierUnnorm (fun x ↦ mollifiedSchwartz hf_int hf_cs n x) ξ)
      atTop (𝓝 (fourierUnnorm f ξ)) := by
  have hker : Tendsto (fun n ↦
      fourierUnnorm (fun y : R4 ↦ ((mollifyKernel n).normed volume y : ℂ)) ξ) atTop (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hcont : ContinuousAt (fun y : R4 ↦ Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I))) 0 :=
      Continuous.continuousAt (by fun_prop)
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hrOut : (mollifyKernel n).rOut < δ := by
      dsimp only [mollifyKernel]
      rw [div_lt_iff₀ hn_pos]
      have h1 : 1 < δ * (N : ℝ) := (div_lt_iff₀' hδ).mp hN
      have h2 : (N : ℝ) < (n : ℝ) + 1 := by
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      nlinarith
    have hint_kern_real : Integrable ((mollifyKernel n).normed volume) (volume : Measure R4) :=
      (mollifyKernel n).integrable_normed
    have hint_one : ∫ y : R4, ((mollifyKernel n).normed volume y : ℂ) = 1 := by
      have h := Complex.ofRealCLM.integral_comp_comm hint_kern_real
      simpa [(mollifyKernel n).integral_normed (μ := (volume : Measure R4))] using h
    have hint_kern : Integrable (fun y : R4 ↦ ((mollifyKernel n).normed volume y : ℂ)) volume :=
      Complex.ofRealCLM.integrable_comp hint_kern_real
    have hphase_meas : AEStronglyMeasurable
        (fun y : R4 ↦ Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I))) volume :=
      (Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.comp
          (continuous_id.inner continuous_const)).mul continuous_const).neg)).aestronglyMeasurable
    have hint_prod : Integrable (fun y : R4 ↦
        Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) *
          ((mollifyKernel n).normed volume y : ℂ)) volume :=
      hint_kern.norm.mono' (hphase_meas.mul hint_kern.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun y ↦ by simp [Complex.norm_exp])
    rw [dist_eq_norm, fourierUnnorm_apply, ← hint_one, ← MeasureTheory.integral_sub hint_prod
      hint_kern]
    have hsub_eq : (fun y : R4 ↦ Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) *
        ((mollifyKernel n).normed volume y : ℂ) - ((mollifyKernel n).normed volume y : ℂ)) =
        fun y : R4 ↦ (Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) - 1) *
          ((mollifyKernel n).normed volume y : ℂ) := by
      ext y; ring
    rw [hsub_eq]
    have hnorm_le : ‖∫ y : R4, (Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) - 1) *
        ((mollifyKernel n).normed volume y : ℂ)‖ ≤
        ∫ y : R4, (ε / 2) * (mollifyKernel n).normed volume y := by
      refine MeasureTheory.norm_integral_le_of_norm_le
        (hint_kern_real.const_mul _) (Filter.Eventually.of_forall fun y ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ContDiffBump.nonneg_normed _ _)]
      by_cases hy : y ∈ Function.support ((mollifyKernel n).normed volume)
      · rw [(mollifyKernel n).support_normed_eq, Metric.mem_ball, dist_zero_right] at hy
        have hdist : dist y 0 < δ := by simpa [dist_zero_right] using lt_trans hy hrOut
        have hclose := hball hdist
        simp only [dist_eq_norm, inner_zero_left, Complex.ofReal_zero, zero_mul, neg_zero,
          Complex.exp_zero] at hclose
        exact mul_le_mul_of_nonneg_right hclose.le (ContDiffBump.nonneg_normed _ _)
      · rw [Function.notMem_support] at hy
        simp [hy]
    rw [MeasureTheory.integral_const_mul,
      (mollifyKernel n).integral_normed (μ := (volume : Measure R4)), mul_one] at hnorm_le
    linarith
  have heq : (fun n ↦ fourierUnnorm (fun x ↦ mollifiedSchwartz hf_int hf_cs n x) ξ) =
      fun n ↦ fourierUnnorm (fun y : R4 ↦ ((mollifyKernel n).normed volume y : ℂ)) ξ *
        fourierUnnorm f ξ := by
    ext n
    simp_rw [mollifiedSchwartz_apply]
    exact fourierUnnorm_mul_convolution
      (Complex.ofRealCLM.integrable_comp
        ((mollifyKernel n).integrable_normed (μ := (volume : Measure R4)))) hf_int ξ
  rw [heq]
  simpa using hker.mul_const (fourierUnnorm f ξ)

private lemma eLpNorm_fourierUnnorm_le_of_hasRestrictionBound
    {φ : R2 → R2} {U : Set R2} {p q : ℝ≥0∞} {C : ℝ}
    (hR : ∀ f : 𝓢(R4, ℂ),
      eLpNorm (fourierUnnorm (fun x ↦ f x)) q (singularMeasureU φ U) ≤
        ENNReal.ofReal C * eLpNorm (fun x ↦ f x) p volume)
    (hp : 1 ≤ p) {f : R4 → ℂ} (hf_int : Integrable f volume) (hf_cs : HasCompactSupport f) :
    eLpNorm (fourierUnnorm f) q (singularMeasureU φ U) ≤
      ENNReal.ofReal C * eLpNorm f p volume := by
  let ψ : ℕ → 𝓢(R4, ℂ) := mollifiedSchwartz hf_int hf_cs
  have hft_tend : ∀ ξ : R4,
      Tendsto (fun n ↦ fourierUnnorm (fun x ↦ ψ n x) ξ) atTop (𝓝 (fourierUnnorm f ξ)) :=
    tendsto_fourierUnnorm_mollifiedSchwartz hf_int hf_cs
  have hmeas_n : ∀ n, AEStronglyMeasurable (fourierUnnorm (fun x ↦ ψ n x)) (singularMeasureU φ U) :=
    fun n ↦ (continuous_fourierUnnorm_of_integrable (ψ n).integrable).aestronglyMeasurable
  have hmeas_f : AEStronglyMeasurable (fourierUnnorm f) (singularMeasureU φ U) :=
    (continuous_fourierUnnorm_of_integrable hf_int).aestronglyMeasurable
  have hfatou := MeasureTheory.Lp.eLpNorm_lim_le_liminf_eLpNorm (μ := singularMeasureU φ U)
    (p := q) hmeas_n (fourierUnnorm f) hmeas_f (Filter.Eventually.of_forall hft_tend)
  refine hfatou.trans (liminf_le_of_le ⟨0, Filter.Eventually.of_forall fun _ ↦ bot_le⟩
    fun b hb ↦ ?_)
  obtain ⟨n, hn⟩ := hb.exists
  refine hn.trans ((hR (ψ n)).trans ?_)
  exact mul_le_mul_of_nonneg_left (eLpNorm_mollifiedSchwartz_le hf_int hf_cs hp n) zero_le

private lemma eLpNorm_fourierUnnorm_simpleFunc_le {φ : R2 → R2} {α₁ α₂ c d : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) {p q : ℝ≥0∞} (hp1 : 1 ≤ p) {C : ℝ} (_hC : 0 < C)
    (hR : ∀ f : 𝓢(R4, ℂ),
      eLpNorm (fourierUnnorm (fun x ↦ f x)) q (singularMeasure φ α₁ α₂ c d) ≤
        ENNReal.ofReal C * eLpNorm (fun x ↦ f x) p volume)
    (s : SimpleFunc R4 ℂ) (hs : MemLp s 1 volume) :
    eLpNorm (fourierUnnorm (fun x ↦ s x)) q (singularMeasure φ α₁ α₂ c d) ≤
      ENNReal.ofReal C * eLpNorm (fun x ↦ s x) p volume := by
  let μ : Measure R4 := singularMeasure φ α₁ α₂ c d
  have : IsFiniteMeasure μ := isFiniteMeasure_singularMeasure hα₁ hα₂
  let gn : ℕ → R4 → ℂ := fun n x ↦ (Metric.closedBall (0 : R4) (n : ℝ)).indicator s x
  have hgn_int : ∀ n, Integrable (gn n) volume := fun n ↦
    (memLp_one_iff_integrable.mp hs).indicator measurableSet_closedBall
  have hgn_cs : ∀ n, HasCompactSupport (gn n) := fun n ↦
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R4) n)
      fun x hx ↦ by
        by_contra hnot
        exact hx (Set.indicator_of_notMem hnot _)
  have hgn_tend : ∀ ξ : R4,
      Tendsto (fun n ↦ fourierUnnorm (gn n) ξ) atTop (𝓝 (fourierUnnorm (fun x ↦ s x) ξ)) := by
    intro ξ
    simp_rw [fourierUnnorm_apply]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (bound := fun x : R4 ↦ ‖s x‖)
      (fun n ↦ by
        have hphase : Measurable fun x : R4 ↦ Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) :=
          by fun_prop
        exact (hphase.mul (s.measurable.indicator measurableSet_closedBall)).aestronglyMeasurable)
      (memLp_one_iff_integrable.mp hs).norm
      (fun n ↦ Filter.Eventually.of_forall fun x ↦ by
        rw [norm_mul, show ‖Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I))‖ = 1 by
          rw [Complex.norm_exp]; simp, one_mul]
        by_cases hx : x ∈ Metric.closedBall (0 : R4) n
        · simp [gn, hx]
        · simp [gn, hx])
      (Filter.Eventually.of_forall fun x ↦ by
        refine tendsto_const_nhds.congr' ?_
        obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
        filter_upwards [Filter.eventually_ge_atTop N] with n hn
        have hx : x ∈ Metric.closedBall (0 : R4) n := by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact hN.trans (Nat.cast_le.mpr hn)
        simp [gn, hx])
  have hmeas_gn : ∀ n, AEStronglyMeasurable (fourierUnnorm (gn n)) μ := fun n ↦
    (continuous_fourierUnnorm_of_integrable (hgn_int n)).aestronglyMeasurable
  have hmeas_s : AEStronglyMeasurable (fourierUnnorm (fun x ↦ s x)) μ :=
    (continuous_fourierUnnorm_of_integrable (memLp_one_iff_integrable.mp hs)).aestronglyMeasurable
  have hfatou := MeasureTheory.Lp.eLpNorm_lim_le_liminf_eLpNorm (μ := μ) (p := q) hmeas_gn
    (fourierUnnorm (fun x ↦ s x)) hmeas_s (Filter.Eventually.of_forall hgn_tend)
  refine hfatou.trans (liminf_le_of_le ⟨0, Filter.Eventually.of_forall fun _ ↦ bot_le⟩
    fun b hb ↦ ?_)
  obtain ⟨n, hn⟩ := hb.exists
  refine hn.trans ?_
  have h1 := eLpNorm_fourierUnnorm_le_of_hasRestrictionBound
    (by simpa [singularMeasure_def] using hR) hp1 (hgn_int n) (hgn_cs n)
  rw [← singularMeasure_def] at h1
  refine h1.trans ?_
  gcongr
  exact eLpNorm_mono (hgn_int n).aestronglyMeasurable fun x ↦ by
    by_cases hx : x ∈ Metric.closedBall (0 : R4) n
    · simp [gn, hx]
    · simp [gn, hx]

private lemma hasRestrictionBound_interp {φ : R2 → R2} {α₁ α₂ c d : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {p₀ p₁ p q₀ q₁ q : ℝ≥0∞}
    (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hq₀ : 1 ≤ q₀) (hq₁ : 1 ≤ q₁)
    (hp₀_top : p₀ ≠ ∞) (hp₁_top : p₁ ≠ ∞)
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (hR₀ : HasRestrictionBound φ (sectorV1 α₁ α₂ c d) p₀ q₀)
    (hR₁ : HasRestrictionBound φ (sectorV1 α₁ α₂ c d) p₁ q₁) :
    HasRestrictionBound φ (sectorV1 α₁ α₂ c d) p q := by
  classical
  let μ : Measure R4 := singularMeasure φ α₁ α₂ c d
  have : IsFiniteMeasure μ := isFiniteMeasure_singularMeasure hα₁ hα₂
  rw [hasRestrictionBound_iff] at hR₀ hR₁ ⊢
  obtain ⟨C₀, hC₀, hR₀_bd⟩ := hR₀
  obtain ⟨C₁, hC₁, hR₁_bd⟩ := hR₁
  rw [← singularMeasure_def] at hR₀_bd hR₁_bd
  let S : Submodule ℂ (SimpleFunc R4 ℂ) :=
    { carrier := {s | MemLp s 1 volume}
      add_mem' := fun ha hb ↦ ha.add hb
      zero_mem' := MemLp.zero
      smul_mem' := fun c _ hs ↦ hs.const_smul c }
  let T₀ : S →ₗ[ℂ] (R4 →ₘ[μ] ℂ) :=
    { toFun := fun s ↦
        AEEqFun.mk (fourierUnnorm (fun x ↦ s.1 x))
          (continuous_fourierUnnorm_of_integrable
            (memLp_one_iff_integrable.mp s.2)).aestronglyMeasurable
      map_add' := fun a b ↦ by
        apply AEEqFun.ext
        have ha_int : Integrable (fun x : R4 ↦ a.1 x) volume := memLp_one_iff_integrable.mp a.2
        have hb_int : Integrable (fun x : R4 ↦ b.1 x) volume := memLp_one_iff_integrable.mp b.2
        have hab_int : Integrable (fun x : R4 ↦ (a + b).1 x) volume :=
          memLp_one_iff_integrable.mp (a + b).2
        have ha_m : AEStronglyMeasurable (fourierUnnorm (fun x ↦ a.1 x)) μ :=
          (continuous_fourierUnnorm_of_integrable ha_int).aestronglyMeasurable
        have hb_m : AEStronglyMeasurable (fourierUnnorm (fun x ↦ b.1 x)) μ :=
          (continuous_fourierUnnorm_of_integrable hb_int).aestronglyMeasurable
        have hab_m : AEStronglyMeasurable (fourierUnnorm (fun x ↦ (a + b).1 x)) μ :=
          (continuous_fourierUnnorm_of_integrable hab_int).aestronglyMeasurable
        filter_upwards
          [AEEqFun.coeFn_mk (fourierUnnorm (fun x ↦ (a + b).1 x)) hab_m,
           AEEqFun.coeFn_mk (fourierUnnorm (fun x ↦ a.1 x)) ha_m,
           AEEqFun.coeFn_mk (fourierUnnorm (fun x ↦ b.1 x)) hb_m,
           AEEqFun.coeFn_add
             (AEEqFun.mk (fourierUnnorm (fun x ↦ a.1 x)) ha_m)
             (AEEqFun.mk (fourierUnnorm (fun x ↦ b.1 x)) hb_m)] with ξ h1 h2 h3 h4
        rw [h1, h4, Pi.add_apply, h2, h3]
        simp only [fourierUnnorm_apply]
        have hsum :
            (fun x : R4 ↦ Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) * (a + b).1 x) =
            fun x : R4 ↦
              Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) * a.1 x +
                Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) * b.1 x := by
          ext x; simp [mul_add]
        rw [hsum]
        have hia :
            Integrable (fun x : R4 ↦ Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) * a.1 x)
              volume :=
          ha_int.norm.mono' ((by fun_prop : Continuous fun x : R4 ↦
            Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I))).aestronglyMeasurable.mul
            ha_int.aestronglyMeasurable) (Filter.Eventually.of_forall fun x ↦ by
            rw [norm_mul, show ‖Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I))‖ = 1 by
              rw [Complex.norm_exp]; simp, one_mul])
        have hib :
            Integrable (fun x : R4 ↦ Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) * b.1 x)
              volume :=
          hb_int.norm.mono' ((by fun_prop : Continuous fun x : R4 ↦
            Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I))).aestronglyMeasurable.mul
            hb_int.aestronglyMeasurable) (Filter.Eventually.of_forall fun x ↦ by
            rw [norm_mul, show ‖Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I))‖ = 1 by
              rw [Complex.norm_exp]; simp, one_mul])
        exact MeasureTheory.integral_add hia hib
      map_smul' := fun c a ↦ by
        apply AEEqFun.ext
        have ha_int : Integrable (fun x : R4 ↦ a.1 x) volume := memLp_one_iff_integrable.mp a.2
        have hca_int : Integrable (fun x : R4 ↦ (c • a).1 x) volume :=
          memLp_one_iff_integrable.mp (c • a).2
        have ha_m : AEStronglyMeasurable (fourierUnnorm (fun x ↦ a.1 x)) μ :=
          (continuous_fourierUnnorm_of_integrable ha_int).aestronglyMeasurable
        have hca_m : AEStronglyMeasurable (fourierUnnorm (fun x ↦ (c • a).1 x)) μ :=
          (continuous_fourierUnnorm_of_integrable hca_int).aestronglyMeasurable
        filter_upwards
          [AEEqFun.coeFn_mk (fourierUnnorm (fun x ↦ (c • a).1 x)) hca_m,
           AEEqFun.coeFn_mk (fourierUnnorm (fun x ↦ a.1 x)) ha_m,
           AEEqFun.coeFn_smul c
             (AEEqFun.mk (fourierUnnorm (fun x ↦ a.1 x)) ha_m)] with ξ h1 h2 h3
        rw [RingHom.id_apply, h1, h3, Pi.smul_apply, smul_eq_mul, h2]
        simp only [fourierUnnorm_apply, ← MeasureTheory.integral_const_mul]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        simp; ring }
  obtain ⟨U, hU⟩ := LinearMap.exists_extend T₀
  have hU_eq : ∀ (s : SimpleFunc R4 ℂ) (hs : MemLp s 1 volume),
      (U s : R4 → ℂ) =ᵐ[μ] fourierUnnorm (fun x ↦ s x) := fun s hs ↦ by
    have h1 := LinearMap.congr_fun hU ⟨s, hs⟩
    change (U s : R4 →ₘ[μ] ℂ) = T₀ ⟨s, hs⟩ at h1
    rw [h1]
    exact AEEqFun.coeFn_mk _ _
  let M₀ : ℝ≥0 := ⟨C₀, hC₀.le⟩
  let M₁ : ℝ≥0 := ⟨C₁, hC₁.le⟩
  have hbd_simple : ∀ {r t : ℝ≥0∞} {C_r : ℝ} (hCr : 0 < C_r) (hr1 : 1 ≤ r) (hr_top : r ≠ ∞)
      (hR_r : ∀ f : 𝓢(R4, ℂ),
        eLpNorm (fourierUnnorm (fun x ↦ f x)) t μ ≤
          ENNReal.ofReal C_r * eLpNorm (fun x ↦ f x) r volume)
      (s : SimpleFunc R4 ℂ),
      eLpNorm (U s) t μ ≤ ENNReal.ofReal C_r * eLpNorm s r volume := by
    intro r t C_r hCr hr1 hr_top hR_r s
    by_cases hs1 : MemLp s 1 volume
    · rw [eLpNorm_congr_ae (hU_eq s hs1)]
      exact eLpNorm_fourierUnnorm_simpleFunc_le hα₁ hα₂ hr1 hCr (by simpa [μ] using hR_r) s hs1
    · have hsr_top : eLpNorm s r volume = ∞ := by
        by_contra hlt
        have hmem : MemLp s r volume := memLp_iff.2 (Ne.lt_top hlt)
        have hfib := SimpleFunc.measure_preimage_lt_top_of_memLp (zero_lt_one.trans_le hr1).ne'
          hr_top s hmem
        exact hs1 (SimpleFunc.memLp_of_finite_measure_preimage 1 hfib)
      rw [hsr_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hCr).ne']
      exact le_top
  have hinterp := fun s : SimpleFunc R4 ℂ ↦
    TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm (μ := (volume : Measure R4)) (T := U)
      hq₀ hq₁ hθ hp hq (M₀ := M₀) (M₁ := M₁)
      (fun f ↦ (hbd_simple hC₀ hp₀ hp₀_top hR₀_bd f).trans_eq
        (by rw [ENNReal.ofReal_eq_coe_nnreal hC₀.le]; rfl))
      (fun f ↦ (hbd_simple hC₁ hp₁ hp₁_top hR₁_bd f).trans_eq
        (by rw [ENNReal.ofReal_eq_coe_nnreal hC₁.le]; rfl))
      s
  let M : ℝ := ((M₀ ^ (1 - θ) * M₁ ^ θ : ℝ≥0) : ℝ)
  have hM_pos : 0 < M := by
    dsimp only [M, M₀, M₁]
    exact mul_pos (NNReal.rpow_pos hC₀) (NNReal.rpow_pos hC₁)
  refine ⟨M, hM_pos, fun f ↦ ?_⟩
  rw [← singularMeasure_def]
  have hp1 : 1 ≤ p := TauCeti.one_le_of_inv_eq hp₀ hp₁ (Set.Ioo_subset_Icc_self hθ) hp
  have hp_top : p ≠ ∞ := by
    intro htop
    have h := (TauCeti.eq_top_iff_of_inv_eq hθ hp).mp htop
    exact hp₀_top h.1
  let s : ℕ → SimpleFunc R4 ℂ := fun n ↦
    SimpleFunc.approxOn (f : R4 → ℂ) f.continuous.measurable
      (Set.range (f : R4 → ℂ) ∪ {0}) 0 (by simp) n
  have hs_int : ∀ n, Integrable (s n) volume := fun n ↦
    SimpleFunc.integrable_approxOn_range f.continuous.measurable (f.integrable (μ := volume)) n
  have hs_norm : ∀ n x, ‖s n x‖ ≤ 2 * ‖f x‖ := fun n x ↦
    (SimpleFunc.norm_approxOn_zero_le f.continuous.measurable (by simp) x n).trans_eq (by ring)
  have hft_tend : ∀ ξ : R4,
      Tendsto (fun n ↦ fourierUnnorm (fun x ↦ s n x) ξ) atTop
        (𝓝 (fourierUnnorm (fun x ↦ f x) ξ)) := by
    intro ξ
    simp_rw [fourierUnnorm_apply]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (bound := fun x : R4 ↦ 2 * ‖f x‖)
      (fun n ↦ ((by fun_prop : Continuous fun x : R4 ↦
        Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I))).aestronglyMeasurable.mul
        (s n).aestronglyMeasurable))
      ((f.integrable (μ := volume)).norm.const_mul 2)
      (fun n ↦ Filter.Eventually.of_forall fun x ↦ by
        rw [norm_mul, show ‖Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I))‖ = 1 by
          rw [Complex.norm_exp]; simp, one_mul]
        exact hs_norm n x)
      (Filter.Eventually.of_forall fun x ↦ by
        have ht := SimpleFunc.tendsto_approxOn f.continuous.measurable
          (y₀ := (0 : ℂ)) (by simp)
          (subset_closure (by simp : f x ∈ Set.range (f : R4 → ℂ) ∪ {0}))
        exact tendsto_const_nhds.mul ht)
  have hmeas_s : ∀ n, AEStronglyMeasurable (fourierUnnorm (fun x ↦ s n x)) μ := fun n ↦
    (continuous_fourierUnnorm_of_integrable (hs_int n)).aestronglyMeasurable
  have hmeas_f : AEStronglyMeasurable (fourierUnnorm (fun x ↦ f x)) μ :=
    (continuous_fourierUnnorm_of_integrable (f.integrable (μ := volume))).aestronglyMeasurable
  have hfatou := MeasureTheory.Lp.eLpNorm_lim_le_liminf_eLpNorm (μ := μ) (p := q) hmeas_s
    (fourierUnnorm (fun x ↦ f x)) hmeas_f (Filter.Eventually.of_forall hft_tend)
  have hp_eLp : Tendsto (fun n ↦ eLpNorm (⇑(s n) - (f : R4 → ℂ)) p volume) atTop (𝓝 0) :=
    SimpleFunc.tendsto_approxOn_range_Lp_eLpNorm hp_top f.continuous.measurable
      (f.memLp p volume).eLpNorm_lt_top
  have hrhs_tend : Tendsto (fun n ↦ ↑(M₀ ^ (1 - θ) * M₁ ^ θ) *
      (eLpNorm (fun x ↦ f x) p volume + eLpNorm (⇑(s n) - (f : R4 → ℂ)) p volume))
      atTop (𝓝 (↑(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm (fun x ↦ f x) p volume)) := by
    have hsum : Tendsto (fun n ↦ eLpNorm (fun x ↦ f x) p volume +
        eLpNorm (⇑(s n) - (f : R4 → ℂ)) p volume)
        atTop (𝓝 (eLpNorm (fun x ↦ f x) p volume)) := by
      simpa using (tendsto_const_nhds (x := eLpNorm (fun x ↦ f x) p volume)).add hp_eLp
    exact ENNReal.Tendsto.const_mul hsum (Or.inr ENNReal.coe_ne_top)
  have hle_seq : ∀ n, eLpNorm (fourierUnnorm (fun x ↦ s n x)) q μ ≤
      ↑(M₀ ^ (1 - θ) * M₁ ^ θ) *
        (eLpNorm (fun x ↦ f x) p volume + eLpNorm (⇑(s n) - (f : R4 → ℂ)) p volume) := fun n ↦ by
    have hstep := hinterp (s n)
    rw [eLpNorm_congr_ae (hU_eq (s n) (memLp_one_iff_integrable.mpr (hs_int n)))] at hstep
    refine hstep.trans (mul_le_mul_of_nonneg_left ?_ zero_le)
    have heq : (⇑(s n) : R4 → ℂ) = (fun x ↦ f x) + (⇑(s n) - (f : R4 → ℂ)) := by
      ext x; simp
    conv_lhs => rw [heq]
    exact eLpNorm_add_le hp1
  exact hfatou.trans ((liminf_le_liminf (Filter.Eventually.of_forall hle_seq)).trans_eq
    (hrhs_tend.liminf_eq.trans (by dsimp only [M]; rw [ENNReal.ofReal_coe_nnreal])))

/-! ### Main theorems: Theorem 2 (`\ref{Restrict thm}`) and Corollary 1 -/

/-- **Theorem 2 (`\ref{Restrict thm}`, equation `\ref{Restrict R}`)**: under hypotheses H1--H4 on
$\varphi : V^{a,b} \to \mathbb{R}^2$ with $\sigma \in [c, d] \subset (a, b)$ and $c < d$, for
every $1 \le p \le \infty$ the restriction operator $\mathcal{R}f = \widehat{f}|_\Sigma$ is
bounded from $L^p(\mathbb{R}^4)$ to $L^2(\Sigma, d\mu)$ if and only if
$$\frac{\alpha_1 + \alpha_2 + 4m}{2(\alpha_1 + \alpha_2 + 2m)} \le \frac{1}{p} \le 1.$$ -/
theorem restriction_theorem {φ : R2 → R2} {α₁ α₂ m a b c d σ : ℝ} {n₁ n₂ : ℕ}
    (hcd : c < d)
    (hH1 : HasHypH1 φ α₁ α₂ a b) (hH2 : HasHypH2 φ α₁ α₂ m a b)
    (hH3 : HasHypH3 φ α₁ α₂ a b c d σ)
    (hdeg : HasEigenvalueDegeneracy φ α₁ α₂ m c d σ n₁ n₂) (hH4 : HasHypH4 α₁ α₂ m n₁ n₂)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) :
    HasRestrictionBound φ (sectorV1 α₁ α₂ c d) p 2 ↔
      (α₁ + α₂ + 4 * m) / (2 * (α₁ + α₂ + 2 * m)) ≤ (p⁻¹).toReal ∧ (p⁻¹).toReal ≤ 1 := by
  obtain ⟨hα₁, hα₂, _, hm_le, _⟩ := (hasHypH2_iff φ α₁ α₂ m a b).mp hH2
  obtain ⟨hac, _, _, hdb, _⟩ := (hasHypH3_iff φ α₁ α₂ a b c d σ).mp hH3
  have hs_pos : 0 < α₁ + α₂ := add_pos hα₁ hα₂
  have hm_pos : 0 < m := by linarith
  constructor
  · intro hR
    have hkn := knapp_necessary_condition hac hcd hdb hH1 hH2 hp1 one_le_two hR
    have htwo : ((2 : ℝ≥0∞)⁻¹).toReal = 1 / 2 := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos two_pos,
        ENNReal.toReal_ofReal (by positivity), one_div]
    rw [htwo] at hkn
    have hlow : (α₁ + α₂ + 4 * m) / (2 * (α₁ + α₂ + 2 * m)) ≤ (p⁻¹).toReal := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hs_pos] at hkn
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hup : (p⁻¹).toReal ≤ 1 :=
      ENNReal.toReal_mono ENNReal.one_ne_top (ENNReal.inv_le_one.mpr hp1)
    exact ⟨hlow, hup⟩
  · rintro ⟨hlow, hup⟩
    let invPc : ℝ := (α₁ + α₂ + 4 * m) / (2 * (α₁ + α₂ + 2 * m))
    let p_c : ℝ≥0∞ := (ENNReal.ofReal invPc)⁻¹
    have hcrit := hasRestrictionBound_critical hH1 hH2 hH3 hdeg hH4
    change HasRestrictionBound φ (sectorV1 α₁ α₂ c d) p_c 2 at hcrit
    have hone := hasRestrictionBound_one_any (φ := φ) (c := c) (d := d) hα₁ hα₂ one_le_two
    have hinvPc_pos : 0 < invPc := by dsimp [invPc]; positivity
    have hinvPc_lt1 : invPc < 1 := by
      dsimp [invPc]; rw [div_lt_one (by positivity)]; linarith
    rcases eq_or_lt_of_le hlow with hlow_eq | hlow_lt
    · have hp_eq : p = p_c := by
        have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
        rw [← inv_inv p, ← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hp0), ← hlow_eq]
      rwa [hp_eq]
    · rcases eq_or_lt_of_le hup with hup_eq | hup_lt
      · have hp_eq : p = 1 := by
          have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
          rw [← inv_inv p, ← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hp0), hup_eq,
            ENNReal.ofReal_one, inv_one]
        rwa [hp_eq]
      · have hp_pos : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
        let θ : ℝ := (1 - (p⁻¹).toReal) / (1 - invPc)
        have hθ : θ ∈ Ioo (0 : ℝ) 1 :=
          ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
        have hpc_ge1 : 1 ≤ p_c := by
          rw [ENNReal.one_le_inv]; exact ENNReal.ofReal_le_one.mpr hinvPc_lt1.le
        have hpc_top : p_c ≠ ∞ :=
          ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hinvPc_pos).ne'
        have hp_inv : p⁻¹ =
            ENNReal.ofReal (1 - θ) * (1 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * p_c⁻¹ := by
          rw [← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hp_pos), inv_inv, inv_one, mul_one,
            ← ENNReal.ofReal_mul hθ.1.le,
            ← ENNReal.ofReal_add (by linarith [hθ.2]) (by positivity)]
          congr 1
          dsimp only [θ]
          have hne : 1 - invPc ≠ 0 := by linarith
          field_simp [hne]; ring
        have hq_inv : (2 : ℝ≥0∞)⁻¹ =
            ENNReal.ofReal (1 - θ) * (2 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * (2 : ℝ≥0∞)⁻¹ := by
          rw [← add_mul, ← ENNReal.ofReal_add (by linarith [hθ.2]) hθ.1.le, sub_add_cancel,
            ENNReal.ofReal_one, one_mul]
        exact hasRestrictionBound_interp hα₁ hα₂ le_rfl hpc_ge1 one_le_two one_le_two
          ENNReal.one_ne_top hpc_top hθ hp_inv hq_inv hone hcrit

/-- **Corollary 1**: under hypotheses H1--H4 on $\varphi : V^{a,b} \to \mathbb{R}^2$ with
$\sigma \in [c, d] \subset (a, b)$ and $c < d$, for every $(1/p, 1/q)$ belonging to the closed
quadrilateral with vertices $(1, 0)$, $(1, 1)$,
$\left(\frac{\alpha_1 + \alpha_2 + 4m}{2(\alpha_1 + \alpha_2 + 2m)}, 1\right)$, and
$\left(\frac{\alpha_1 + \alpha_2 + 4m}{2(\alpha_1 + \alpha_2 + 2m)}, \frac{1}{2}\right)$,
the restriction operator $\mathcal{R}$ is bounded from $L^p(\mathbb{R}^4)$ to
$L^q(\Sigma, d\mu)$. -/
theorem restriction_quadrilateral {φ : R2 → R2} {α₁ α₂ m a b c d σ : ℝ} {n₁ n₂ : ℕ}
    (hcd : c < d)
    (hH1 : HasHypH1 φ α₁ α₂ a b) (hH2 : HasHypH2 φ α₁ α₂ m a b)
    (hH3 : HasHypH3 φ α₁ α₂ a b c d σ)
    (hdeg : HasEigenvalueDegeneracy φ α₁ α₂ m c d σ n₁ n₂) (hH4 : HasHypH4 α₁ α₂ m n₁ n₂)
    {invP invQ : ℝ}
    (hmem : (invP, invQ) ∈ convexHull ℝ ({(1, 0), (1, 1),
      ((α₁ + α₂ + 4 * m) / (2 * (α₁ + α₂ + 2 * m)), 1),
      ((α₁ + α₂ + 4 * m) / (2 * (α₁ + α₂ + 2 * m)), 1 / 2)} : Set (ℝ × ℝ))) :
    HasRestrictionBound φ (sectorV1 α₁ α₂ c d)
      (ENNReal.ofReal invP)⁻¹ (ENNReal.ofReal invQ)⁻¹ := by
  obtain ⟨hα₁, hα₂, _, hm_le, _⟩ := (hasHypH2_iff φ α₁ α₂ m a b).mp hH2
  have hs_pos : 0 < α₁ + α₂ := add_pos hα₁ hα₂
  have hm_pos : 0 < m := by linarith
  let invPc : ℝ := (α₁ + α₂ + 4 * m) / (2 * (α₁ + α₂ + 2 * m))
  have hinvPc_pos : 0 < invPc := by dsimp [invPc]; positivity
  have hinvPc_le1 : invPc ≤ 1 := by
    dsimp [invPc]; rw [div_le_one (by positivity)]; linarith
  have hcrit : HasRestrictionBound φ (sectorV1 α₁ α₂ c d) (ENNReal.ofReal invPc)⁻¹ 2 := by
    have hpc1 : 1 ≤ (ENNReal.ofReal invPc)⁻¹ :=
      ENNReal.one_le_inv.mpr (ENNReal.ofReal_le_one.mpr hinvPc_le1)
    refine (restriction_theorem hcd hH1 hH2 hH3 hdeg hH4 hpc1).mpr ?_
    rw [inv_inv, ENNReal.toReal_ofReal hinvPc_pos.le]
    exact ⟨le_rfl, hinvPc_le1⟩
  let RSet : Set (ℝ × ℝ) :=
    {pt : ℝ × ℝ | pt.1 ∈ Ioc (0 : ℝ) 1 ∧ pt.2 ∈ Icc (0 : ℝ) 1 ∧
      HasRestrictionBound φ (sectorV1 α₁ α₂ c d)
        (ENNReal.ofReal pt.1)⁻¹ (ENNReal.ofReal pt.2)⁻¹}
  have hRSet_conv : Convex ℝ RSet := by
    intro pt₀ hpt₀ pt₁ hpt₁ a b ha hb hab
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hpt₁
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1; simpa using hpt₀
    have ha_eq : a = 1 - b := by linarith
    have hb_ioo : b ∈ Ioo (0 : ℝ) 1 := ⟨hb_pos, by linarith⟩
    have hu1 : (a • pt₀ + b • pt₁).1 ∈ Ioc (0 : ℝ) 1 :=
      ⟨by dsimp; nlinarith [hpt₀.1.1, hpt₁.1.1],
       by dsimp; nlinarith [hpt₀.1.2, hpt₁.1.2]⟩
    have hu2 : (a • pt₀ + b • pt₁).2 ∈ Icc (0 : ℝ) 1 :=
      ⟨by dsimp; nlinarith [hpt₀.2.1.1, hpt₁.2.1.1],
       by dsimp; nlinarith [hpt₀.2.1.2, hpt₁.2.1.2]⟩
    refine ⟨hu1, hu2, ?_⟩
    let p₀ := (ENNReal.ofReal pt₀.1)⁻¹
    let p₁ := (ENNReal.ofReal pt₁.1)⁻¹
    let q₀ := (ENNReal.ofReal pt₀.2)⁻¹
    let q₁ := (ENNReal.ofReal pt₁.2)⁻¹
    let p := (ENNReal.ofReal (a • pt₀ + b • pt₁).1)⁻¹
    let q := (ENNReal.ofReal (a • pt₀ + b • pt₁).2)⁻¹
    have hp₀_ge1 : 1 ≤ p₀ := ENNReal.one_le_inv.mpr (ENNReal.ofReal_le_one.mpr hpt₀.1.2)
    have hp₁_ge1 : 1 ≤ p₁ := ENNReal.one_le_inv.mpr (ENNReal.ofReal_le_one.mpr hpt₁.1.2)
    have hq₀_ge1 : 1 ≤ q₀ := ENNReal.one_le_inv.mpr (ENNReal.ofReal_le_one.mpr hpt₀.2.1.2)
    have hq₁_ge1 : 1 ≤ q₁ := ENNReal.one_le_inv.mpr (ENNReal.ofReal_le_one.mpr hpt₁.2.1.2)
    have hp₀_top : p₀ ≠ ∞ :=
      ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hpt₀.1.1).ne'
    have hp₁_top : p₁ ≠ ∞ :=
      ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hpt₁.1.1).ne'
    have hp_inv : p⁻¹ = ENNReal.ofReal (1 - b) * p₀⁻¹ + ENNReal.ofReal b * p₁⁻¹ := by
      simp only [p, p₀, p₁, inv_inv, Prod.smul_fst, smul_eq_mul, Prod.fst_add, ha_eq]
      rw [← ENNReal.ofReal_mul (by linarith [hb_ioo.2]), ← ENNReal.ofReal_mul hb,
        ← ENNReal.ofReal_add (mul_nonneg (by linarith [hb_ioo.2]) hpt₀.1.1.le)
          (mul_nonneg hb hpt₁.1.1.le)]
    have hq_inv : q⁻¹ = ENNReal.ofReal (1 - b) * q₀⁻¹ + ENNReal.ofReal b * q₁⁻¹ := by
      simp only [q, q₀, q₁, inv_inv, Prod.smul_snd, smul_eq_mul, Prod.snd_add, ha_eq]
      rw [← ENNReal.ofReal_mul (by linarith [hb_ioo.2]),
        ← ENNReal.ofReal_mul hb,
        ← ENNReal.ofReal_add (mul_nonneg (by linarith) hpt₀.2.1.1) (mul_nonneg hb hpt₁.2.1.1)]
    exact hasRestrictionBound_interp hα₁ hα₂ hp₀_ge1 hp₁_ge1 hq₀_ge1 hq₁_ge1 hp₀_top hp₁_top
      hb_ioo hp_inv hq_inv hpt₀.2.2 hpt₁.2.2
  have hsub : ({(1, 0), (1, 1), (invPc, 1), (invPc, 1 / 2)} : Set (ℝ × ℝ)) ⊆ RSet := by
    intro pt hpt
    rcases hpt with rfl | rfl | rfl | rfl
    · refine ⟨⟨zero_lt_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩, ?_⟩
      simpa using hasRestrictionBound_one_any (φ := φ) (c := c) (d := d) hα₁ hα₂ le_top
    · refine ⟨⟨zero_lt_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩, ?_⟩
      simpa using hasRestrictionBound_one_any (φ := φ) (c := c) (d := d) hα₁ hα₂ le_rfl
    · refine ⟨⟨hinvPc_pos, hinvPc_le1⟩, ⟨zero_le_one, le_rfl⟩, ?_⟩
      simpa using hasRestrictionBound_of_le_two hα₁ hα₂ le_rfl one_le_two hcrit
    · refine ⟨⟨hinvPc_pos, hinvPc_le1⟩, ⟨by norm_num, by norm_num⟩, ?_⟩
      have h2 : (ENNReal.ofReal (1 / 2 : ℝ))⁻¹ = 2 := by
        rw [← inv_inv (2 : ℝ≥0∞), inv_inj, ← ENNReal.ofReal_ofNat 2,
          ← ENNReal.ofReal_inv_of_pos two_pos, one_div]
      rw [h2]
      exact hcrit
  exact (hRSet_conv.convexHull_subset_iff.mpr hsub hmem).2.2

end Papers.arxiv_2204_11347

end
