module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyang Song, Zheng Shi, Qingping Dou,
   Guanghua Yang, Yunfei Li, Shaodan Ma, "Outage Probability Analysis of HARQ-Aided Terahertz
   Communications", arXiv:2209.13638 (v1), https://arxiv.org/abs/2209.13638. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.BromwichRieszKernel
public import PaperLib.Analysis.MellinTransform.Plancherel
public import Papers.arxiv_2209_13638.ChannelModel
public import Papers.arxiv_2209_13638.EnvelopeDistribution

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Single-Round SNR Laplace Transform and Mellin–Barnes Representation for HARQ-CC

Formalizes the single-round SNR Laplace transform, closed-form Mellin transforms, Parseval
Mellin–Barnes representation, and right-half-plane holomorphy from Section III-B.1
("HARQ-CC-Aided THz Communications — Exact analysis") of `arXiv:2209.13638v1`
(`thz-harq_202107042109.tex`, lines 167–232).

## Main declarations

* `Papers.«arxiv-2209.13638».singleRoundSnrLaplace`,
  `Papers.«arxiv-2209.13638».singleRoundSnrLaplace_def`,
  `Papers.«arxiv-2209.13638».singleRoundSnrLaplace_eq_integral_measure`
* `Papers.«arxiv-2209.13638».mellin_exp_neg_quad_eq`
* `Papers.«arxiv-2209.13638».mellin_upperIncompleteGamma_rpow_eq`
* `Papers.«arxiv-2209.13638».singleRoundSnrLaplace_eq_mellinBarnes`
* `Papers.«arxiv-2209.13638».differentiableOn_singleRoundSnrLaplace`

## Source correspondence

* `thz-harq_202107042109.tex` (`\label{sec:opa}`, lines 167–232):
  - `\eqref{eqn:mgff}`: `singleRoundSnrLaplace`, `singleRoundSnrLaplace_eq_integral_measure`.
  - `\eqref{eqn:for}`: `mellin_exp_neg_quad_eq`.
  - `\eqref{eqn:for_2}`: `mellin_upperIncompleteGamma_rpow_eq`.
  - `\eqref{eqn:Parr}`: `singleRoundSnrLaplace_eq_mellinBarnes`.
  - Right-half-plane holomorphy for `\eqref{eqn:lap}`: `differentiableOn_singleRoundSnrLaplace`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Topology Interval ENNReal

namespace Papers.arxiv_2209_13638

/-! ### 1. Single-Round SNR Laplace Transform -/

/-- Single-round SNR Laplace transform `𝔼[exp(-t * ρ * |h_l|^2 * |h_{pf,k}|^2)]` written as an
explicit integral over `(0, ∞)` against the $\alpha$-$\mu$ pointing-error density
(`\eqref{eqn:mgff}`). -/
def singleRoundSnrLaplace (α μ ϕ S_0 h_hat ρ h_l : ℝ) (t : ℂ) : ℂ :=
  ((ϕ * μ ^ (ϕ / α) / (S_0 ^ ϕ * h_hat ^ ϕ * Real.Gamma μ) : ℝ) : ℂ) *
    ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ ((ϕ : ℂ) - 1) *
      Complex.exp (-((ρ * h_l ^ 2 * x ^ 2 : ℝ) : ℂ) * t) *
      (Real.upperIncompleteGamma ((α * μ - ϕ) / α)
        (μ * x ^ α / (S_0 ^ α * h_hat ^ α)) : ℂ)

/-- Unfolding lemma for `singleRoundSnrLaplace`. -/
theorem singleRoundSnrLaplace_def (α μ ϕ S_0 h_hat ρ h_l : ℝ) (t : ℂ) :
    singleRoundSnrLaplace α μ ϕ S_0 h_hat ρ h_l t =
      ((ϕ * μ ^ (ϕ / α) / (S_0 ^ ϕ * h_hat ^ ϕ * Real.Gamma μ) : ℝ) : ℂ) *
        ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ ((ϕ : ℂ) - 1) *
          Complex.exp (-((ρ * h_l ^ 2 * x ^ 2 : ℝ) : ℂ) * t) *
          (Real.upperIncompleteGamma ((α * μ - ϕ) / α)
            (μ * x ^ α / (S_0 ^ α * h_hat ^ α)) : ℂ) := by
  rfl

/-- Bridge expressing `singleRoundSnrLaplace` as the expectation of
`x ↦ Complex.exp (-t * (instantaneousSnr ρ h_l x : ℂ))` under `alphaMuPointingMeasure`. -/
theorem singleRoundSnrLaplace_eq_integral_measure {α μ ϕ S_0 h_hat : ℝ}
    (hμ : 0 < μ) (hϕ : 0 < ϕ) (hS : 0 < S_0) (hh : 0 < h_hat) (ρ h_l : ℝ) (t : ℂ) :
    singleRoundSnrLaplace α μ ϕ S_0 h_hat ρ h_l t =
      ∫ x, Complex.exp (-t * (instantaneousSnr ρ h_l x : ℂ))
        ∂(alphaMuPointingMeasure α μ ϕ S_0 h_hat) := by
  rw [integral_alphaMuPointingMeasure hμ hϕ hS hh, singleRoundSnrLaplace_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  rw [alphaMuPointingPdf_of_pos _ _ _ _ _ hx, Complex.real_smul, instantaneousSnr_def,
    show (x : ℂ) ^ ((ϕ : ℂ) - 1) = ((x ^ (ϕ - 1) : ℝ) : ℂ) by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_cpow hx.le],
    show -((ρ * h_l ^ 2 * x ^ 2 : ℝ) : ℂ) * t = -t * ((ρ * h_l ^ 2 * x ^ 2 : ℝ) : ℂ) by ring]
  push_cast; ring

/-! ### 2. Mellin Transforms of Exponential and Upper Incomplete Gamma -/

private lemma aestronglyMeasurable_Ioi_of_ca {α : Type*} [TopologicalSpace α]
    [TopologicalSpace.PseudoMetrizableSpace α] {f : ℝ → α}
    (hf : ∀ x : ℝ, 0 < x → ContinuousAt f x) :
    AEStronglyMeasurable f (volume.restrict (Ioi 0)) :=
  ContinuousOn.aestronglyMeasurable (fun x hx ↦ (hf x hx).continuousWithinAt) measurableSet_Ioi

private lemma cexp_neg_mul_cpow_two_eq (c : ℝ) (z : ℂ) (x : ℝ) :
    Complex.exp (-((c : ℝ) : ℂ) * z * (x : ℂ) ^ (2 : ℂ)) =
      Complex.exp (-((c : ℝ) : ℂ) * z * ((x ^ 2 : ℝ) : ℂ)) := by
  rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast, Complex.ofReal_pow]

private lemma continuous_cexp_neg_mul_cpow_two (c : ℝ) (z : ℂ) :
    Continuous (fun x : ℝ ↦ Complex.exp (-((c : ℝ) : ℂ) * z * (x : ℂ) ^ (2 : ℂ))) := by
  rw [funext (cexp_neg_mul_cpow_two_eq c z)]; fun_prop

private lemma re_neg_mul_cpow_two (c : ℝ) (z : ℂ) (x : ℝ) :
    (-((c : ℝ) : ℂ) * z * (x : ℂ) ^ (2 : ℂ)).re = -(c * z.re) * x ^ 2 := by
  rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast, ← Complex.ofReal_pow,
    show -((c : ℝ) : ℂ) * z * ((x ^ 2 : ℝ) : ℂ) =
      ((-(c * x ^ 2) : ℝ) : ℂ) * z by push_cast; ring, Complex.re_ofReal_mul]; ring

private lemma continuousAt_ofReal_cpow_sub_one (w : ℂ) {x : ℝ} (hx : 0 < x) :
    ContinuousAt (fun y : ℝ ↦ (y : ℂ) ^ (w - 1)) x :=
  (((Complex.continuous_ofReal.continuousOn).cpow_const
    (fun y hy ↦ Complex.mem_slitPlane_iff.2 (Or.inl (by simpa using hy)))) x hx).continuousAt
    (Ioi_mem_nhds hx)

private abbrev uigShape (α μ ϕ : ℝ) : ℝ := (α * μ - ϕ) / α

private abbrev uigScale (α μ S_0 h_hat : ℝ) : ℝ := μ / (h_hat ^ α * S_0 ^ α)

private def uigArg (α μ ϕ S_0 h_hat x : ℝ) : ℝ :=
  Real.upperIncompleteGamma (uigShape α μ ϕ) (μ * x ^ α / (S_0 ^ α * h_hat ^ α))

private lemma uigArg_eq (α μ ϕ S_0 h_hat x : ℝ) :
    uigArg α μ ϕ S_0 h_hat x =
      Real.upperIncompleteGamma (uigShape α μ ϕ) (uigScale α μ S_0 h_hat * x ^ α) := by
  dsimp [uigArg, uigScale]; congr 1; ring

private lemma uigArg_nonneg (α μ ϕ S_0 h_hat x : ℝ) : 0 ≤ uigArg α μ ϕ S_0 h_hat x :=
  Real.upperIncompleteGamma_nonneg _ _

private lemma continuousAt_uigArg {α μ ϕ S_0 h_hat x : ℝ}
    (hμ : 0 < μ) (hS : 0 < S_0) (hh : 0 < h_hat) (hx : 0 < x) :
    ContinuousAt (uigArg α μ ϕ S_0 h_hat) x :=
  ContinuousAt.comp (f := fun y : ℝ ↦ μ * y ^ α / (S_0 ^ α * h_hat ^ α))
    (g := Real.upperIncompleteGamma (uigShape α μ ϕ))
    ((Real.continuousOn_upperIncompleteGamma_Ioi _).continuousAt (Ioi_mem_nhds (by positivity)))
    ((continuousAt_const.mul (Real.continuousAt_rpow_const x α (Or.inl hx.ne'))).div_const _)

private lemma rpow_le_rpow_add_endpoints {x r₁ r r₂ : ℝ}
    (hx : 0 < x) (hr₁ : r₁ ≤ r) (hr₂ : r ≤ r₂) : x ^ r ≤ x ^ r₁ + x ^ r₂ := by
  rcases le_or_gt x 1 with hx1 | hx1
  · linarith [Real.rpow_le_rpow_of_exponent_ge hx hx1 hr₁, Real.rpow_nonneg hx.le r₂]
  · linarith [Real.rpow_le_rpow_of_exponent_le hx1.le hr₂, Real.rpow_nonneg hx.le r₁]

private lemma rpow_mul_image_Ioi {c α : ℝ} (hc : 0 < c) (hα : 0 < α) :
    (fun x : ℝ ↦ c * x ^ α) '' Ioi 0 = Ioi 0 := by
  ext u; simp only [mem_image, mem_Ioi]
  exact ⟨fun ⟨x, hx, h⟩ ↦ h ▸ mul_pos hc (Real.rpow_pos_of_pos hx _), fun hu ↦
    ⟨(u / c) ^ (1 / α), Real.rpow_pos_of_pos (div_pos hu hc) _,
      by rw [← Real.rpow_mul (div_nonneg hu.le hc.le), one_div_mul_cancel hα.ne', Real.rpow_one,
        mul_div_cancel₀ _ hc.ne']⟩⟩

private lemma setIntegral_Ioi_comp_rpow_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c α : ℝ} (hc : 0 < c) (hα : 0 < α) (F : ℝ → E) :
    (∫ x in Ioi (0 : ℝ), (c * α * x ^ (α - 1)) • F (c * x ^ α)) = ∫ u in Ioi (0 : ℝ), F u := by
  have h := integral_image_eq_integral_abs_deriv_smul (s := Ioi (0 : ℝ)) measurableSet_Ioi
    (fun x hx ↦ ((Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))).const_mul c).hasDerivWithinAt)
    (fun x₁ hx₁ x₂ hx₂ heq ↦
      (Real.rpow_left_inj (le_of_lt hx₁) (le_of_lt hx₂) hα.ne').1 (mul_left_cancel₀ hc.ne' heq)) F
  rw [rpow_mul_image_Ioi hc hα] at h
  exact (setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
    have hx0 : 0 < x := hx
    rw [abs_of_pos (by positivity : 0 < c * (α * x ^ (α - 1))), mul_assoc]).trans h.symm

private lemma mellin_exp_neg_quad_ofReal {s : ℂ} {ρ h_l t : ℝ}
    (hs : 0 < s.re) (hρ : 0 < ρ) (hh : h_l ≠ 0) (ht : 0 < t) :
    (∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) *
      Complex.exp (-((ρ * h_l ^ 2 : ℝ) : ℂ) * (t : ℂ) * (x : ℂ) ^ (2 : ℂ))) =
      (1 / 2 : ℂ) * (((ρ * h_l ^ 2 : ℝ) : ℂ) * (t : ℂ)) ^ (-s / 2) * Complex.Gamma (s / 2) := by
  let a : ℝ := ρ * h_l ^ 2 * t; have ha : 0 < a := mul_pos (mul_pos hρ (sq_pos_of_ne_zero hh)) ht
  let F : ℝ → ℂ := fun u ↦
    (1 / 2 : ℂ) * (a : ℂ) ^ (-s / 2) * ((u : ℂ) ^ (s / 2 - 1) * Complex.exp (-(u : ℂ)))
  rw [setIntegral_congr_fun measurableSet_Ioi
      (g := fun x : ℝ ↦ (a * (2 : ℝ) * x ^ ((2 : ℝ) - 1)) • F (a * x ^ (2 : ℝ))) fun x hx ↦ by
      have hx0 : 0 < x := hx; dsimp only [F]
      rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two, Complex.real_smul,
        show -((ρ * h_l ^ 2 : ℝ) : ℂ) * (t : ℂ) * (x : ℂ) ^ (2 : ℂ) = -((a * x ^ 2 : ℝ) : ℂ) by
          rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]; dsimp [a]; push_cast
          ring,
        show ((a * x ^ 2 : ℝ) : ℂ) ^ (s / 2 - 1) = (a : ℂ) ^ (s / 2 - 1) * (x : ℂ) ^ (s - 2) by
          rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg ha.le (sq_nonneg x),
            show (x ^ 2 : ℝ) = x ^ (2 : ℝ) by norm_cast, ← Complex.cpow_mul_ofReal_nonneg hx0.le]
          congr 2; push_cast; ring]
      have ha_pow : (a : ℂ) * ((a : ℂ) ^ (-s / 2) * (a : ℂ) ^ (s / 2 - 1)) = 1 := by
        rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 ha.ne'),
          show -s / 2 + (s / 2 - 1) = -1 by ring, Complex.cpow_neg_one,
          mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 ha.ne')]
      have hx_pow : (x : ℂ) * (x : ℂ) ^ (s - 2) = (x : ℂ) ^ (s - 1) := by
        nth_rw 1 [← Complex.cpow_one (x : ℂ)]
        rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 hx0.ne')]; congr 1; ring
      calc
        (x : ℂ) ^ (s - 1) * Complex.exp (-((a * x ^ 2 : ℝ) : ℂ))
          = ((a : ℂ) * ((a : ℂ) ^ (-s / 2) * (a : ℂ) ^ (s / 2 - 1))) *
              ((x : ℂ) * (x : ℂ) ^ (s - 2)) * Complex.exp (-((a * x ^ 2 : ℝ) : ℂ)) := by
              rw [ha_pow, hx_pow, one_mul]
        _ = ((a * 2 * x : ℝ) : ℂ) * (1 / 2 * (a : ℂ) ^ (-s / 2) *
              ((a : ℂ) ^ (s / 2 - 1) * (x : ℂ) ^ (s - 2) *
                Complex.exp (-((a * x ^ 2 : ℝ) : ℂ)))) := by push_cast; ring,
    setIntegral_Ioi_comp_rpow_mul ha zero_lt_two F]
  dsimp only [F]; rw [integral_const_mul, Complex.Gamma_eq_integral (by simpa using half_pos hs),
    Complex.GammaIntegral, setIntegral_congr_fun measurableSet_Ioi
      (g := fun u : ℝ ↦ ((Real.exp (-u) : ℝ) : ℂ) * (u : ℂ) ^ (s / 2 - 1))
      (fun u _ ↦ by dsimp only; rw [Complex.ofReal_exp, Complex.ofReal_neg, mul_comm]),
    show (a : ℂ) = ((ρ * h_l ^ 2 : ℝ) : ℂ) * (t : ℂ) by dsimp [a]; push_cast; ring]

private lemma integrableOn_rpow_mul_exp_neg_rpow_Ioi {r b α : ℝ}
    (hr : 0 < r) (hb : 0 < b) (hα : 0 < α) :
    IntegrableOn (fun x : ℝ ↦ x ^ (r - 1) * Real.exp (-b * x ^ α)) (Ioi 0) := by
  have h1 := Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos
    (s := r / α) (c := b) (a := 0) (div_pos hr hα) hb le_rfl
  rw [← (by simpa using rpow_mul_image_Ioi zero_lt_one hα : (fun x : ℝ ↦ x ^ α) '' Ioi 0 = Ioi 0),
    integrableOn_image_iff_integrableOn_abs_deriv_smul (s := Ioi (0 : ℝ)) measurableSet_Ioi
      (fun x hx ↦ (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))).hasDerivWithinAt)
      (fun x₁ hx₁ x₂ hx₂ h ↦
        (Real.rpow_left_inj (le_of_lt hx₁) (le_of_lt hx₂) hα.ne').1 h)] at h1
  refine IntegrableOn.congr_fun (h1.const_mul (1 / α)) (fun x hx ↦ ?_) measurableSet_Ioi
  have hx0 : 0 < x := hx; simp only [smul_eq_mul]
  rw [abs_of_pos (by positivity), ← Real.rpow_mul hx0.le, ← mul_assoc, ← mul_assoc]
  congr 1
  · rw [show (1 / α) * (α * x ^ (α - 1)) * x ^ (α * (r / α - 1)) =
        ((1 / α) * α) * (x ^ (α - 1) * x ^ (α * (r / α - 1))) by ring,
      one_div_mul_cancel hα.ne', one_mul, ← Real.rpow_add hx0]
    congr 1; field_simp [hα.ne']; ring
  · congr 2; ring

private lemma integrableOn_rpow_mul_exp_neg_sq_Ioi {r k : ℝ} (hr : 0 < r) (hk : 0 < k) :
    IntegrableOn (fun x : ℝ ↦ x ^ (r - 1) * Real.exp (-k * x ^ 2)) (Ioi 0) := by
  simpa [Real.rpow_two] using integrableOn_rpow_mul_exp_neg_rpow_Ioi hr hk zero_lt_two

private lemma eqOn_of_eq_on_ray {f g : ℂ → ℂ} {U : Set ℂ}
    (hU_open : IsOpen U) (hU_conn : IsPreconnected U)
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    {r₀ : ℝ} (hr₀ : (r₀ : ℂ) ∈ U) (hray : ∀ r : ℝ, r₀ < r → f (r : ℂ) = g (r : ℂ)) :
    EqOn f g U := by
  refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    (hf.analyticOnNhd hU_open) (hg.analyticOnNhd hU_open) hU_conn (z₀ := (r₀ : ℂ)) hr₀ ?_
  rw [frequently_nhdsWithin_iff, frequently_iff]; intro U' hU'
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU'; obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  let r : ℝ := r₀ + 1 / ((n + 1 : ℕ) : ℝ)
  have hr_gt : r₀ < r := by dsimp [r]; linarith [show (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) by positivity]
  refine ⟨(r : ℂ), hball ?_, hray r hr_gt, fun h ↦ hr_gt.ne' (Complex.ofReal_injective h)⟩
  rw [Metric.mem_ball, Complex.dist_eq,
    show (r : ℂ) - (r₀ : ℂ) = (((1 / ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) by dsimp [r]; push_cast; ring,
    Complex.norm_real, Real.norm_of_nonneg (by positivity), div_lt_iff₀ (by positivity)]
  have hn1 : (1 / ε) < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
  rw [div_lt_iff₀ hε] at hn1; linarith

private lemma differentiableOn_integral_exp_neg_quad_mul {w : ℝ → ℝ} {s : ℂ}
    (hw_nonneg : ∀ x : ℝ, 0 ≤ w x) (hw_cont : ContinuousOn w (Ioi 0))
    (hw_int : ∀ {r ε : ℝ}, s.re ≤ r → 0 < ε →
      IntegrableOn (fun x : ℝ ↦ x ^ (r - 1) * Real.exp (-ε * x ^ 2) * w x) (Ioi 0))
    {c : ℝ} (hc : 0 < c) :
    DifferentiableOn ℂ (fun z : ℂ ↦ ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) *
      Complex.exp (-((c : ℝ) : ℂ) * z * (x : ℂ) ^ (2 : ℂ)) * (w x : ℂ))
      {z : ℂ | 0 < z.re} := by
  intro z₀ hz₀; let ε : ℝ := z₀.re / 2; have hε : 0 < ε := half_pos hz₀
  have hε_le : ε ≤ z₀.re := half_le_self hz₀.le
  let E : ℂ → ℝ → ℂ := fun z x ↦ Complex.exp (-((c : ℝ) : ℂ) * z * (x : ℂ) ^ (2 : ℂ))
  have hw_ca : ∀ x : ℝ, 0 < x → ContinuousAt (fun y : ℝ ↦ (w y : ℂ)) x := fun x hx ↦
    Complex.continuous_ofReal.continuousAt.comp ((hw_cont x hx).continuousAt (Ioi_mem_nhds hx))
  have h_meas : ∀ z : ℂ, AEStronglyMeasurable
      (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * E z x * (w x : ℂ)) (volume.restrict (Ioi 0)) := fun z ↦
    aestronglyMeasurable_Ioi_of_ca fun x hx ↦
      ((continuousAt_ofReal_cpow_sub_one s hx).mul
        (continuous_cexp_neg_mul_cpow_two c z).continuousAt).mul (hw_ca x hx)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (Metric.ball_mem_nhds z₀ hε)
    (F := fun z x ↦ (x : ℂ) ^ (s - 1) * E z x * (w x : ℂ))
    (F' := fun z x ↦ -((c : ℝ) : ℂ) * (x : ℂ) ^ (s + 1) * E z x * (w x : ℂ))
    (Eventually.of_forall h_meas)
    ((hw_int (r := s.re) (ε := c * ε) le_rfl (by positivity)).mono' (h_meas z₀) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx; dsimp [E]
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.norm_exp,
        Complex.norm_real, Real.norm_of_nonneg (hw_nonneg x), re_neg_mul_cpow_two, sub_re, one_re]
      have hce : c * ε ≤ c * z₀.re := mul_le_mul_of_nonneg_left hε_le hc.le
      have hexp : Real.exp (-(c * z₀.re) * x ^ 2) ≤ Real.exp (-(c * ε) * x ^ 2) :=
        Real.exp_le_exp.2 (by nlinarith [sq_nonneg x])
      have := Real.rpow_nonneg hx.le (s.re - 1); have := hw_nonneg x; gcongr))
    (aestronglyMeasurable_Ioi_of_ca fun x hx ↦
      ((continuousAt_const.mul
        (by convert continuousAt_ofReal_cpow_sub_one (s + 2) hx using 3; ring)).mul
        (continuous_cexp_neg_mul_cpow_two c z₀).continuousAt).mul (hw_ca x hx))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx z hz; dsimp [E]
      have hre := (abs_le.1 ((Complex.abs_re_le_norm (z - z₀)).trans
        (by simpa [Complex.dist_eq] using Metric.mem_ball.mp hz : ‖z - z₀‖ < ε).le)).1
      simp only [Complex.sub_re] at hre
      rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hc.le,
        Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.norm_exp, Complex.norm_real,
        Real.norm_of_nonneg (hw_nonneg x), re_neg_mul_cpow_two, add_re, one_re,
        show s.re + 1 = (s.re + 2) - 1 by ring, ← mul_assoc, ← mul_assoc]
      have hz_re : ε ≤ z.re := by dsimp [ε] at *; linarith
      have hce : c * ε ≤ c * z.re := mul_le_mul_of_nonneg_left hz_re hc.le
      have hexp : Real.exp (-(c * z.re) * x ^ 2) ≤ Real.exp (-(c * ε) * x ^ 2) :=
        Real.exp_le_exp.2 (by nlinarith [sq_nonneg x])
      have := Real.rpow_nonneg hx.le ((s.re + 2) - 1); have := hw_nonneg x; gcongr)
    ((hw_int (by linarith) (by positivity)).const_mul c)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx z _; dsimp [E]
      refine (((by simpa using (((hasDerivAt_id z).const_mul (-((c : ℝ) : ℂ))).mul_const _).cexp :
          HasDerivAt (fun u : ℂ ↦ Complex.exp (-((c : ℝ) : ℂ) * u * (x : ℂ) ^ (2 : ℂ)))
            (Complex.exp (-((c : ℝ) : ℂ) * z * (x : ℂ) ^ (2 : ℂ)) *
              (-((c : ℝ) : ℂ) * (x : ℂ) ^ (2 : ℂ))) z).const_mul ((x : ℂ) ^ (s - 1))).mul_const
        (w x : ℂ)).congr_deriv ?_
      have hx_pow : (x : ℂ) ^ (s - 1) * (x : ℂ) ^ (2 : ℂ) = (x : ℂ) ^ (s + 1) := by
        rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 hx.ne')]; congr 1; ring
      calc
        (x : ℂ) ^ (s - 1) *
            (Complex.exp (-((c : ℝ) : ℂ) * z * (x : ℂ) ^ (2 : ℂ)) *
              (-((c : ℝ) : ℂ) * (x : ℂ) ^ (2 : ℂ))) * (w x : ℂ)
          = -((c : ℝ) : ℂ) * ((x : ℂ) ^ (s - 1) * (x : ℂ) ^ (2 : ℂ)) *
              Complex.exp (-((c : ℝ) : ℂ) * z * (x : ℂ) ^ (2 : ℂ)) * (w x : ℂ) := by ring
        _ = -((c : ℝ) : ℂ) * (x : ℂ) ^ (s + 1) *
              Complex.exp (-((c : ℝ) : ℂ) * z * (x : ℂ) ^ (2 : ℂ)) * (w x : ℂ) := by
            rw [hx_pow])).2.differentiableAt.differentiableWithinAt

/-- **Mellin transform of the Gaussian exponential (`\eqref{eqn:for}`)**: for `0 < s.re`,
`0 < ρ`, `h_l ≠ 0`, and `0 < t.re`, `∫ x in (0, ∞), x ^ (s - 1) * exp(-ρ * h_l ^ 2 * t * x ^ 2)`
equals `(1 / 2) * (ρ * h_l ^ 2 * t) ^ (-s / 2) * Γ(s / 2)`. -/
theorem mellin_exp_neg_quad_eq {s t : ℂ} {ρ h_l : ℝ}
    (hs : 0 < s.re) (hρ : 0 < ρ) (hh : h_l ≠ 0) (ht : 0 < t.re) :
    (∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) *
      Complex.exp (-((ρ * h_l ^ 2 : ℝ) : ℂ) * t * (x : ℂ) ^ (2 : ℂ))) =
      (1 / 2 : ℂ) * (((ρ * h_l ^ 2 : ℝ) : ℂ) * t) ^ (-s / 2) * Complex.Gamma (s / 2) := by
  let c : ℝ := ρ * h_l ^ 2; have hc : 0 < c := mul_pos hρ (sq_pos_of_ne_zero hh)
  have hd := differentiableOn_integral_exp_neg_quad_mul (w := fun _ ↦ 1) (s := s)
    (fun _ ↦ zero_le_one) continuousOn_const
    (fun {r ε} hr hε ↦ (integrableOn_rpow_mul_exp_neg_sq_Ioi (hs.trans_le hr) hε).congr_fun
      (fun _ _ ↦ by ring) measurableSet_Ioi) hc
  simp only [Complex.ofReal_one, mul_one] at hd
  exact eqOn_of_eq_on_ray (isOpen_lt continuous_const Complex.continuous_re)
    (convex_halfSpace_re_gt 0).isPreconnected hd
    (fun z hz ↦ (((differentiableAt_id.const_mul _).cpow_const
      (Complex.mem_slitPlane_iff.2
        (Or.inl (by rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
                    exact mul_pos hc hz)))).const_mul
      (1 / 2 : ℂ)).mul_const (Complex.Gamma (s / 2)) |>.differentiableWithinAt)
    (r₀ := 1) (by simp) (fun r hr ↦ mellin_exp_neg_quad_ofReal hs hρ hh (by linarith)) ht

private lemma integral_rpow_mul_upperIncompleteGamma {a r : ℝ} (hr : 0 < r) (har : 0 < a + r) :
    ∫ z in Ioi (0 : ℝ), z ^ (r - 1) * Real.upperIncompleteGamma a z =
      (1 / r) * Real.Gamma (a + r) := by
  let μ₀ : Measure ℝ := volume.restrict (Ioi 0)
  let Φ : ℝ × ℝ → ℝ≥0∞ := {p : ℝ × ℝ | p.1 < p.2}.indicator
    (fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.1 ^ (r - 1) * (p.2 ^ (a - 1) * Real.exp (-p.2))))
  have hΦ_meas : Measurable Φ :=
    (((measurable_fst.pow_const (r - 1)).mul ((measurable_snd.pow_const (a - 1)).mul
      (Real.measurable_exp.comp measurable_snd.neg))).ennreal_ofReal).indicator
      (isOpen_lt continuous_fst continuous_snd).measurableSet
  have h_nn : ∀ z ∈ Ioi (0 : ℝ), 0 ≤ z ^ (r - 1) * Real.upperIncompleteGamma a z := fun z hz ↦
    mul_nonneg (Real.rpow_nonneg hz.le _) (Real.upperIncompleteGamma_nonneg _ _)
  have h_row : ∀ z ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (z ^ (r - 1) * Real.upperIncompleteGamma a z) = ∫⁻ w, Φ (z, w) ∂μ₀ := by
    intro z hz; have hz0 : 0 < z := hz
    rw [Real.upperIncompleteGamma_eq_integral hz0.le,
      ENNReal.ofReal_mul (Real.rpow_nonneg hz0.le _),
      ofReal_integral_eq_lintegral_ofReal (Real.integrableOn_rpow_mul_exp_neg_Ioi hz0)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun w hw ↦
          mul_nonneg (Real.rpow_nonneg (hz0.trans hw).le _) (Real.exp_nonneg _)),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun w ↦ ?_
    by_cases hzw : z < w
    · have hw0 : 0 < w := hz0.trans hzw
      simp [Φ, hw0, hzw, ENNReal.ofReal_mul (Real.rpow_nonneg hz0.le _)]
    · by_cases hw0 : 0 < w <;> simp [Φ, hw0, hzw]
  have h_col : ∀ w ∈ Ioi (0 : ℝ),
      (∫⁻ z, Φ (z, w) ∂μ₀) = ENNReal.ofReal ((1 / r) * (w ^ (a + r - 1) * Real.exp (-w))) := by
    intro w hw; have hw0 : 0 < w := hw
    have h_ind : (fun z : ℝ ↦ Φ (z, w)) =ᵐ[μ₀]
        (Ioo 0 w).indicator (fun z : ℝ ↦
          ENNReal.ofReal (z ^ (r - 1)) * ENNReal.ofReal (w ^ (a - 1) * Real.exp (-w))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      have hz0 : 0 < z := hz
      by_cases hzw : z < w <;> simp [Φ, hz0, hzw, ENNReal.ofReal_mul (Real.rpow_nonneg hz0.le _)]
    rw [lintegral_congr_ae h_ind, lintegral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo, inter_eq_self_of_subset_left Ioo_subset_Ioi_self,
      lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, setLIntegral_congr Ioo_ae_eq_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hw0.le).1
          (intervalIntegral.intervalIntegrable_rpow' (by linarith)))
        (ae_restrict_of_forall_mem measurableSet_Ioc fun z hz ↦ Real.rpow_nonneg hz.1.le _),
      ← intervalIntegral.integral_of_le hw0.le,
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < r - 1)), sub_add_cancel,
      Real.zero_rpow hr.ne', sub_zero,
      ← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg hw0.le _) hr.le)]
    congr 1
    have h_pow : w ^ r * w ^ (a - 1) = w ^ (a + r - 1) := by rw [← Real.rpow_add hw0]; congr 1; ring
    calc
      w ^ r / r * (w ^ (a - 1) * Real.exp (-w))
        = (1 / r) * ((w ^ r * w ^ (a - 1)) * Real.exp (-w)) := by ring
      _ = (1 / r) * (w ^ (a + r - 1) * Real.exp (-w)) := by rw [h_pow]
  have h_double : (∫⁻ z, ∫⁻ w, Φ (z, w) ∂μ₀ ∂μ₀) =
      ENNReal.ofReal ((1 / r) * Real.Gamma (a + r)) := by
    rw [lintegral_lintegral_swap (f := fun z w ↦ Φ (z, w)) hΦ_meas.aemeasurable,
      setLIntegral_congr_fun measurableSet_Ioi h_col,
      ← ofReal_integral_eq_lintegral_ofReal (IntegrableOn.congr_fun
        ((Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos
          (s := a + r) (c := 1) (a := 0) har zero_lt_one le_rfl).const_mul (1 / r))
        (fun w _ ↦ by ring_nf) measurableSet_Ioi)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun w hw ↦
          mul_nonneg (one_div_nonneg.2 hr.le)
            (mul_nonneg (Real.rpow_nonneg (le_of_lt hw) _) (Real.exp_nonneg _))),
      integral_const_mul, Real.Gamma_eq_integral har]
    congr 2; exact setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ mul_comm _ _
  have hint : IntegrableOn (fun z : ℝ ↦ z ^ (r - 1) * Real.upperIncompleteGamma a z) (Ioi 0) :=
    ⟨aestronglyMeasurable_Ioi_of_ca fun z hz ↦
      (Real.continuousAt_rpow_const z (r - 1) (Or.inl hz.ne')).mul
        ((Real.continuousOn_upperIncompleteGamma_Ioi a).continuousAt (Ioi_mem_nhds hz)), by
      rw [hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioi h_nn),
        setLIntegral_congr_fun measurableSet_Ioi h_row, h_double]; exact ENNReal.ofReal_lt_top⟩
  rw [← ENNReal.ofReal_eq_ofReal_iff (setIntegral_nonneg measurableSet_Ioi h_nn)
      (mul_pos (one_div_pos.2 hr) (Real.Gamma_pos_of_pos har)).le,
    ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Ioi h_nn),
    setLIntegral_congr_fun measurableSet_Ioi h_row, h_double]

private lemma integral_rpow_mul_upperIncompleteGamma_rpow {α μ ϕ S_0 h_hat r : ℝ}
    (hα : 0 < α) (hμ : 0 < μ) (hS : 0 < S_0) (hh : 0 < h_hat)
    (hr : 0 < r) (hhar : 0 < (α * μ + r - ϕ) / α) :
    ∫ x in Ioi (0 : ℝ), x ^ (r - 1) * uigArg α μ ϕ S_0 h_hat x =
      (1 / r) * uigScale α μ S_0 h_hat ^ (-r / α) * Real.Gamma ((α * μ + r - ϕ) / α) := by
  let a := uigShape α μ ϕ; let c := uigScale α μ S_0 h_hat; have hc : 0 < c := by positivity
  have har_eq : a + r / α = (α * μ + r - ϕ) / α := by dsimp [a, uigShape]; field_simp [hα.ne']; ring
  let F : ℝ → ℝ := fun z ↦
    (1 / α) * c ^ (-r / α) * (z ^ (r / α - 1) * Real.upperIncompleteGamma a z)
  rw [setIntegral_congr_fun measurableSet_Ioi
      (g := fun x : ℝ ↦ (c * α * x ^ (α - 1)) • F (c * x ^ α)) fun x hx ↦ by
      have hx0 : 0 < x := hx; dsimp only [F, a, c]
      rw [uigArg_eq, smul_eq_mul, Real.mul_rpow hc.le (Real.rpow_nonneg hx0.le _)]
      have h_c_pow : c ^ (-r / α) * (c ^ (r / α - 1) * c) = 1 := by
        rw [← mul_assoc, ← Real.rpow_add hc, ← Real.rpow_add_one hc.ne',
          show -r / α + (r / α - 1) + 1 = 0 by ring, Real.rpow_zero]
      have h_x_pow : x ^ (α - 1) * (x ^ α) ^ (r / α - 1) = x ^ (r - 1) := by
        rw [← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]; congr 1; field_simp [hα.ne']; ring
      calc
        x ^ (r - 1) * Real.upperIncompleteGamma a (c * x ^ α)
          = ((1 / α) * α) * (c ^ (-r / α) * (c ^ (r / α - 1) * c)) *
              (x ^ (α - 1) * (x ^ α) ^ (r / α - 1)) *
              Real.upperIncompleteGamma a (c * x ^ α) := by
              rw [one_div_mul_cancel hα.ne', h_c_pow, h_x_pow, one_mul, one_mul]
        _ = (c * α * x ^ (α - 1)) * (1 / α * c ^ (-r / α) *
              (c ^ (r / α - 1) * (x ^ α) ^ (r / α - 1) *
                Real.upperIncompleteGamma a (c * x ^ α))) := by ring,
    setIntegral_Ioi_comp_rpow_mul hc hα F]
  dsimp only [F, a, c]; rw [integral_const_mul,
    integral_rpow_mul_upperIncompleteGamma (div_pos hr hα) (har_eq ▸ hhar), har_eq]
  have h1 : (1 / α) * uigScale α μ S_0 h_hat ^ (-r / α) * (1 / (r / α)) =
      (1 / r) * uigScale α μ S_0 h_hat ^ (-r / α) := by field_simp [hr.ne', hα.ne']
  rw [← mul_assoc, h1]

private lemma integrableOn_rpow_mul_upperIncompleteGamma_rpow {α μ ϕ S_0 h_hat r : ℝ}
    (hα : 0 < α) (hμ : 0 < μ) (hS : 0 < S_0) (hh : 0 < h_hat)
    (hr : 0 < r) (hhar : 0 < (α * μ + r - ϕ) / α) :
    IntegrableOn (fun x : ℝ ↦ x ^ (r - 1) * uigArg α μ ϕ S_0 h_hat x) (Ioi 0) := by
  have hc : 0 < uigScale α μ S_0 h_hat := by positivity
  exact Integrable.of_integral_ne_zero (by
    rw [integral_rpow_mul_upperIncompleteGamma_rpow hα hμ hS hh hr hhar]
    exact mul_ne_zero (mul_ne_zero (one_div_ne_zero hr.ne') (Real.rpow_pos_of_pos hc _).ne')
      (Real.Gamma_pos_of_pos hhar).ne')

private lemma integrableOn_Ioi_of_le_rpow_uig {α μ ϕ S_0 h_hat r : ℝ}
    (hα : 0 < α) (hμ : 0 < μ) (hS : 0 < S_0) (hh : 0 < h_hat)
    (hr : 0 < r) (hhar : 0 < (α * μ + r - ϕ) / α) {g : ℝ → ℂ}
    (hg_cont : ∀ x : ℝ, 0 < x → ContinuousAt g x)
    (hg_le : ∀ x : ℝ, 0 < x → ‖g x‖ ≤ x ^ (r - 1) * uigArg α μ ϕ S_0 h_hat x) :
    IntegrableOn g (Ioi 0) :=
  (integrableOn_rpow_mul_upperIncompleteGamma_rpow hα hμ hS hh hr hhar).mono'
    (aestronglyMeasurable_Ioi_of_ca hg_cont)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx; exact hg_le x hx)

/-- **Mellin transform of the upper incomplete Gamma power (`\eqref{eqn:for_2}`)**: for `0 < α`,
`0 < μ`, `0 < S_0`, `0 < h_hat`, `0 < s.re`, and `0 < (α * μ + s.re - ϕ) / α`,
`∫ x in (0, ∞), x ^ (s - 1) * Γ((α * μ - ϕ) / α, μ * x ^ α / (S_0 ^ α * h_hat ^ α)) =
  (1 / s) * (μ / (h_hat ^ α * S_0 ^ α)) ^ (-s / α) * Γ((α * μ + s - ϕ) / α)`. -/
theorem mellin_upperIncompleteGamma_rpow_eq {s : ℂ} {α μ ϕ S_0 h_hat : ℝ}
    (hα : 0 < α) (hμ : 0 < μ) (hS : 0 < S_0) (hh : 0 < h_hat)
    (hs : 0 < s.re) (hhar : 0 < (α * μ + s.re - ϕ) / α) :
    (∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) *
      (Real.upperIncompleteGamma ((α * μ - ϕ) / α)
        (μ * x ^ α / (S_0 ^ α * h_hat ^ α)) : ℂ)) =
      (1 / s) * (((μ / (h_hat ^ α * S_0 ^ α) : ℝ) : ℂ) ^ (-s / (α : ℂ))) *
        Complex.Gamma (((α * μ : ℂ) + s - ϕ) / (α : ℂ)) := by
  let c := uigScale α μ S_0 h_hat; have hc : 0 < c := by positivity
  let U : Set ℂ := {z : ℂ | 0 < z.re ∧ 0 < (α * μ + z.re - ϕ) / α}
  have hU_open : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_const
      (((continuous_const.add Complex.continuous_re).sub continuous_const).div_const α))
  have hU_conn : IsPreconnected U := by
    rw [show U = {z : ℂ | 0 < z.re} ∩ {z : ℂ | ϕ - α * μ < z.re} by
      ext z; simp only [U, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by have := (div_pos_iff_of_pos_right hα).1 h2; linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, (div_pos_iff_of_pos_right hα).2 (by linarith)⟩⟩]
    exact ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_gt (ϕ - α * μ))).isPreconnected
  let g := uigArg α μ ϕ S_0 h_hat
  have h_log_bound : ∀ {δ x : ℝ}, 0 < δ → 0 < x →
      |Real.log x| ≤ (2 / δ) * (x ^ (-δ / 2) + x ^ (δ / 2)) := fun {δ x} hδ hx ↦ by
    have h_pos : ∀ {y : ℝ}, 0 < y → Real.log y ≤ (2 / δ) * y ^ (δ / 2) := fun {y} hy ↦ by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy (δ / 2))
      rw [Real.log_rpow hy] at h1
      have hinv : (δ / 2)⁻¹ = 2 / δ := by field_simp [hδ.ne']
      rw [← hinv, inv_mul_eq_div, le_div_iff₀ (half_pos hδ)]; linarith
    rcases le_or_gt 1 x with hx1 | hx1
    · rw [abs_of_nonneg (Real.log_nonneg hx1)]
      exact (h_pos hx).trans (by gcongr; linarith [Real.rpow_nonneg hx.le (-δ / 2)])
    · rw [abs_of_nonpos (Real.log_nonpos hx.le hx1.le), ← Real.log_inv]
      exact (h_pos (inv_pos.2 hx)).trans (by
        rw [Real.inv_rpow hx.le, ← Real.rpow_neg hx.le, show -(δ / 2) = -δ / 2 by ring]; gcongr
        linarith [Real.rpow_nonneg hx.le (δ / 2)])
  have h_lhs_diff : DifferentiableOn ℂ
      (fun z ↦ ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (z - 1) * (g x : ℂ)) U := by
    intro z₀ ⟨hz₀_re, hz₀_har⟩
    let δ : ℝ := min z₀.re (α * μ + z₀.re - ϕ) / 4
    have h4δ : 4 * δ = min z₀.re (α * μ + z₀.re - ϕ) := by dsimp [δ]; ring
    have hδ : 0 < δ := by
      have := lt_min hz₀_re ((div_pos_iff_of_pos_right hα).1 hz₀_har); dsimp [δ]; positivity
    have hδ1 : 2 * δ < z₀.re := by linarith [min_le_left z₀.re (α * μ + z₀.re - ϕ)]
    have hδ2 : 2 * δ < α * μ + z₀.re - ϕ := by linarith [min_le_right z₀.re (α * μ + z₀.re - ϕ)]
    let r₁ : ℝ := z₀.re - δ; let r₂ : ℝ := z₀.re + δ
    have hr₁_eq : r₁ = z₀.re - δ := rfl; have hr₂_eq : r₂ = z₀.re + δ := rfl
    have hq_ok : ∀ q : ℝ, r₁ - δ / 2 ≤ q →
        IntegrableOn (fun x : ℝ ↦ x ^ (q - 1) * g x) (Ioi 0) := fun q hq ↦
      integrableOn_rpow_mul_upperIncompleteGamma_rpow hα hμ hS hh (by linarith)
        ((div_pos_iff_of_pos_right hα).2 (by linarith))
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Ioi (0 : ℝ))) (Metric.ball_mem_nhds z₀ hδ)
      (F := fun z x ↦ (x : ℂ) ^ (z - 1) * (g x : ℂ))
      (F' := fun z x ↦ (x : ℂ) ^ (z - 1) * Complex.log (x : ℂ) * (g x : ℂ))
      (Eventually.of_forall fun z ↦ aestronglyMeasurable_Ioi_of_ca fun x hx ↦
        (continuousAt_ofReal_cpow_sub_one z hx).mul
          (Complex.continuous_ofReal.continuousAt.comp (continuousAt_uigArg hμ hS hh hx)))
      (integrableOn_Ioi_of_le_rpow_uig hα hμ hS hh hz₀_re hz₀_har
        (fun x hx ↦ (continuousAt_ofReal_cpow_sub_one z₀ hx).mul
          (Complex.continuous_ofReal.continuousAt.comp (continuousAt_uigArg hμ hS hh hx)))
        fun x hx ↦ by
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.norm_real,
            Real.norm_of_nonneg (uigArg_nonneg _ _ _ _ _ x), sub_re, one_re])
      (aestronglyMeasurable_Ioi_of_ca fun x hx ↦
        ((continuousAt_ofReal_cpow_sub_one z₀ hx).mul
          ((Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log hx.ne')).congr
            (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) fun y hy ↦ Complex.ofReal_log hy.le))).mul
          (Complex.continuous_ofReal.continuousAt.comp (continuousAt_uigArg hμ hS hh hx)))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx z hz
        have hball : ‖z - z₀‖ < δ := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hz
        rcases abs_le.1 ((Complex.abs_re_le_norm (z - z₀)).trans hball.le) with ⟨habs1, habs2⟩
        simp only [Complex.sub_re] at habs1 habs2
        rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, ← Complex.ofReal_log hx.le,
          Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
          Real.norm_of_nonneg (uigArg_nonneg _ _ _ _ _ x), sub_re, one_re]
        have h_rp : ∀ a b : ℝ, x ^ (a - 1) * x ^ b = x ^ ((a + b) - 1) := fun a b ↦ by
          rw [← Real.rpow_add hx]; congr 1; ring
        have := uigArg_nonneg α μ ϕ S_0 h_hat x
        have hr₁_le : r₁ ≤ z.re := by dsimp [r₁]; linarith
        have hz_le_r₂ : z.re ≤ r₂ := by dsimp [r₂]; linarith
        refine (mul_le_mul_of_nonneg_right (mul_le_mul
          (rpow_le_rpow_add_endpoints hx (sub_le_sub_right hr₁_le 1) (sub_le_sub_right hz_le_r₂ 1))
          (h_log_bound hδ hx) (abs_nonneg _)
          (add_nonneg (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg hx.le _)))
          (uigArg_nonneg _ _ _ _ _ x)).trans_eq ?_
        rw [show (x ^ (r₁ - 1) + x ^ (r₂ - 1)) * (2 / δ * (x ^ (-δ / 2) + x ^ (δ / 2))) *
              uigArg α μ ϕ S_0 h_hat x =
            (2 / δ) * ((x ^ (r₁ - 1) * x ^ (-δ / 2) + x ^ (r₁ - 1) * x ^ (δ / 2) +
              x ^ (r₂ - 1) * x ^ (-δ / 2) + x ^ (r₂ - 1) * x ^ (δ / 2)) * g x) by
            dsimp [g]; ring, h_rp, h_rp, h_rp, h_rp]
        simp only [Pi.add_apply]; ring)
      (((((hq_ok (r₁ - δ / 2) le_rfl).add (hq_ok (r₁ + δ / 2) (by linarith))).add
        (hq_ok (r₂ - δ / 2) (by linarith))).add
        (hq_ok (r₂ + δ / 2) (by linarith))).const_mul (2 / δ))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx z _
          simpa using (((hasDerivAt_id z).sub_const 1).const_cpow
            (Or.inl (Complex.ofReal_ne_zero.2 hx.ne'))).mul_const
            (g x : ℂ))).2.differentiableAt.differentiableWithinAt
  have h_rhs_diff : DifferentiableOn ℂ (fun z ↦
      (1 / z) * ((c : ℂ) ^ (-z / (α : ℂ))) * Complex.Gamma (((α * μ : ℂ) + z - ϕ) / (α : ℂ)))
      U := fun z ⟨hz_re, hz_har⟩ ↦
    ((((differentiableAt_const (1 : ℂ)).div differentiableAt_id
        (by intro h; change z = 0 at h; rw [h] at hz_re; simp at hz_re)).mul
      ((differentiableAt_id.neg.div_const (α : ℂ)).const_cpow
        (Or.inl (Complex.ofReal_ne_zero.2 hc.ne')))).mul
      ((Complex.differentiableAt_Gamma _ fun m hm ↦ by
        have hre := congrArg Complex.re hm
        rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.re_mul_ofReal] at hre
        simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero, Complex.neg_re, Complex.natCast_re] at hre
        have hpos : 0 < (α * μ + z.re - ϕ) * α⁻¹ :=
          mul_pos ((div_pos_iff_of_pos_right hα).1 hz_har) (inv_pos.2 hα)
        have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; linarith).comp z
        ((((differentiableAt_const _).add differentiableAt_id).sub_const _).div_const _)))
      |>.differentiableWithinAt
  let r₀ : ℝ := max 1 (ϕ - α * μ + 1)
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hr₀_ge : ϕ - α * μ + 1 ≤ r₀ := le_max_right _ _
  refine eqOn_of_eq_on_ray hU_open hU_conn h_lhs_diff h_rhs_diff
    (by simp only [U, mem_ofPred_eq, Complex.ofReal_re]
        exact ⟨hr₀_pos, (div_pos_iff_of_pos_right hα).2 (by linarith)⟩)
    (fun r hr ↦ ?_) ⟨hs, hhar⟩
  have hr_pos : 0 < r := hr₀_pos.trans hr
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun x : ℝ ↦ ((x ^ (r - 1) * g x : ℝ) : ℂ))
      (fun x hx ↦ by dsimp only; rw [← Complex.ofReal_one, ← Complex.ofReal_sub,
        ← Complex.ofReal_cpow hx.le, ← Complex.ofReal_mul]),
    integral_complex_ofReal, integral_rpow_mul_upperIncompleteGamma_rpow hα hμ hS hh hr_pos
      ((div_pos_iff_of_pos_right hα).2 (by linarith)),
    show (c : ℂ) ^ (-(r : ℂ) / (α : ℂ)) = ((c ^ (-r / α) : ℝ) : ℂ) by
      rw [show -(r : ℂ) / (α : ℂ) = ((-r / α : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_cpow hc.le],
    show Complex.Gamma (((α * μ : ℂ) + (r : ℂ) - ϕ) / (α : ℂ)) =
      ((Real.Gamma ((α * μ + r - ϕ) / α) : ℝ) : ℂ) by
      rw [show ((α * μ : ℂ) + (r : ℂ) - ϕ) / (α : ℂ) =
        (((α * μ + r - ϕ) / α : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal],
    ← Complex.ofReal_one, ← Complex.ofReal_div, ← Complex.ofReal_mul, ← Complex.ofReal_mul]

/-! ### 3. Parseval Mellin–Barnes Representation and Half-Plane Holomorphy -/

private lemma upperIncompleteGamma_le_rpow_mul_gamma {a δ u : ℝ}
    (hδ : 0 < δ) (haδ : a - δ ≤ 0) (hu : 0 < u) :
    Real.upperIncompleteGamma a u ≤ u ^ (a - δ) * Real.Gamma δ := by
  rw [Real.upperIncompleteGamma_eq_integral hu.le]
  refine (setIntegral_mono_on (Real.integrableOn_rpow_mul_exp_neg_Ioi hu)
    ((Real.integrableOn_rpow_mul_exp_neg_Ioi hu).const_mul _) measurableSet_Ioi fun t ht ↦ ?_).trans
    ((by rw [integral_const_mul, ← Real.upperIncompleteGamma_eq_integral hu.le] :
      (∫ t in Ioi u, u ^ (a - δ) * (t ^ (δ - 1) * Real.exp (-t))) =
        u ^ (a - δ) * Real.upperIncompleteGamma δ u) ▸
    mul_le_mul_of_nonneg_left (Real.upperIncompleteGamma_le_gamma hδ u) (Real.rpow_nonneg hu.le _))
  have ht0 : 0 < t := hu.trans ht
  have h2 : t ^ (a - δ) ≤ u ^ (a - δ) := Real.rpow_le_rpow_of_nonpos hu ht.le haδ
  rw [show t ^ (a - 1) = t ^ (a - δ) * t ^ (δ - 1) by rw [← Real.rpow_add ht0]; congr 1; ring,
    ← mul_assoc]
  have := Real.rpow_nonneg ht0.le (δ - 1); have := Real.exp_nonneg (-t); gcongr

private lemma cpow_mul_ofReal_pos (Z : ℂ) {r : ℝ} (hr : 0 < r) (w : ℂ) :
    (Z * (r : ℂ)) ^ w = Z ^ w * (r : ℂ) ^ w := by
  rcases eq_or_ne Z 0 with rfl | hZ
  · by_cases hw : w = 0 <;> simp [hw]
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  rw [mul_comm Z (r : ℂ), Complex.cpow_def_of_ne_zero (mul_ne_zero hr_ne hZ),
    Complex.log_ofReal_mul hr hZ, Complex.ofReal_log hr.le, add_mul, Complex.exp_add,
    ← Complex.cpow_def_of_ne_zero hr_ne, ← Complex.cpow_def_of_ne_zero hZ, mul_comm]

/-- **Parseval Mellin–Barnes representation (`\eqref{eqn:Parr}`)**: for positive channel parameters
`α, μ, ϕ, S_0, h_hat, ρ`, nonzero path gain `h_l ≠ 0`, `0 < t.re`, and contour abscissa
`0 < c < min ϕ (α * μ)`, the single-round SNR Laplace transform admits the Mellin–Barnes vertical
line integral representation along `Re(s) = c`. -/
theorem singleRoundSnrLaplace_eq_mellinBarnes {α μ ϕ S_0 h_hat ρ h_l c : ℝ} {t : ℂ}
    (hα : 0 < α) (hμ : 0 < μ) (hϕ : 0 < ϕ) (hS : 0 < S_0) (hh : 0 < h_hat)
    (hρ : 0 < ρ) (hhl : h_l ≠ 0) (ht : 0 < t.re)
    (hc0 : 0 < c) (hc1 : c < min ϕ (α * μ)) :
    singleRoundSnrLaplace α μ ϕ S_0 h_hat ρ h_l t =
      ((ϕ / (2 * Real.Gamma μ) : ℝ) : ℂ) *
        verticalLineIntegral c (fun s : ℂ ↦
          (Complex.Gamma (s / 2) * Complex.Gamma ((ϕ : ℂ) - s) *
            Complex.Gamma ((μ : ℂ) - s / (α : ℂ)) /
            Complex.Gamma (1 + (ϕ : ℂ) - s)) *
          ((((ρ * h_l ^ 2 : ℝ) : ℂ) * t) ^ (1 / 2 : ℂ) *
            (((μ / (h_hat ^ α * S_0 ^ α) : ℝ) : ℂ) ^ (-(1 / (α : ℂ))))) ^ (-s)) := by
  have hcϕ : c < ϕ := lt_of_lt_of_le hc1 (min_le_left _ _)
  have hcαμ : c < α * μ := lt_of_lt_of_le hc1 (min_le_right _ _)
  let a := uigShape α μ ϕ; let b := uigScale α μ S_0 h_hat; let q : ℝ := ρ * h_l ^ 2
  have hb : 0 < b := by positivity
  have hq : 0 < q := mul_pos hρ (sq_pos_of_ne_zero hhl)
  let f : ℝ → ℂ := fun x ↦ Complex.exp (-((q : ℝ) : ℂ) * t * (x : ℂ) ^ (2 : ℂ))
  let g : ℝ → ℂ := Complex.ofReal ∘ uigArg α μ ϕ S_0 h_hat
  have hf_cont : Continuous f := continuous_cexp_neg_mul_cpow_two q t
  have hf₂ : MemLp f 2 (mellinMeasure c) := by
    rw [MeasureTheory.memLp_two_mellinMeasure_iff_rpow_smul, memLp_two_iff_integrable_sq_norm]
    · have hq_re : 0 < 2 * (q * t.re) := by positivity
      refine (integrableOn_rpow_mul_exp_neg_sq_Ioi (by linarith : 0 < 2 * c) hq_re).congr_fun
        (fun x hx ↦ ?_) measurableSet_Ioi
      have hx0 : 0 < x := hx
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), Complex.norm_exp, mul_pow,
        ← Real.rpow_natCast (x ^ (c - 1 / 2)) 2, ← Real.rpow_mul hx0.le, ← Real.exp_nat_mul,
        re_neg_mul_cpow_two]; push_cast; ring
    · exact aestronglyMeasurable_Ioi_of_ca fun x hx ↦
        (Real.continuousAt_rpow_const x (c - 1 / 2) (Or.inl hx.ne')).smul hf_cont.continuousAt
  have hg₂ : MemLp g 2 (mellinMeasure (ϕ - c)) := by
    rw [MeasureTheory.memLp_two_mellinMeasure_iff_rpow_smul, memLp_two_iff_integrable_sq_norm]
    · let δ : ℝ := max a 0 + (min ϕ (α * μ) - c) / (2 * α)
      have hδ : 0 < δ := by have := le_max_right a 0; have := sub_pos.2 hc1; dsimp [δ]; positivity
      have haδ : a - δ ≤ 0 := by
        have := le_max_left a 0
        have := div_pos (sub_pos.2 hc1) (show 0 < 2 * α by positivity); dsimp [δ]; linarith
      let r' : ℝ := 2 * (ϕ - c) + α * (a - δ)
      have hr'_main : 0 < r' ∧ 0 < α * μ + r' - ϕ := by
        dsimp [r', δ, a, uigShape]
        have := min_le_left ϕ (α * μ); have := min_le_right ϕ (α * μ)
        rcases le_or_gt ((α * μ - ϕ) / α) 0 with ha0 | ha0
        · rw [max_eq_right ha0]
          have : α * ((α * μ - ϕ) / α - (0 + (min ϕ (α * μ) - c) / (2 * α))) =
              (α * μ - ϕ) - (min ϕ (α * μ) - c) / 2 := by field_simp [hα.ne']; ring
          exact ⟨by linarith, by linarith⟩
        · rw [max_eq_left ha0.le]
          have : α * ((α * μ - ϕ) / α - ((α * μ - ϕ) / α + (min ϕ (α * μ) - c) / (2 * α))) =
              -(min ϕ (α * μ) - c) / 2 := by field_simp [hα.ne']; ring
          exact ⟨by linarith, by linarith⟩
      refine ((integrableOn_rpow_mul_upperIncompleteGamma_rpow hα hμ hS hh
        hr'_main.1 ((div_pos_iff_of_pos_right hα).2 hr'_main.2)).const_mul
        (Real.Gamma δ * b ^ (a - δ))).mono'
        (aestronglyMeasurable_Ioi_of_ca fun x hx ↦
          ((Real.continuousAt_rpow_const x (ϕ - c - 1 / 2) (Or.inl hx.ne')).smul
            (Complex.continuous_ofReal.continuousAt.comp
              (continuousAt_uigArg hμ hS hh hx))).norm.pow 2) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := hx; have hb_pos : 0 < b * x ^ α := by positivity
      have h_ug_le := upperIncompleteGamma_le_rpow_mul_gamma hδ haδ hb_pos
      rw [Real.mul_rpow hb.le (Real.rpow_nonneg hx0.le _), ← Real.rpow_mul hx0.le] at h_ug_le
      dsimp only [g, Function.comp_apply]
      rw [uigArg_eq, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_smul,
        Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), Complex.norm_real,
        Real.norm_of_nonneg (Real.upperIncompleteGamma_nonneg _ _), mul_pow,
        ← Real.rpow_natCast (x ^ (ϕ - c - 1 / 2)) 2, ← Real.rpow_mul hx0.le,
        show (ϕ - c - 1 / 2) * ((2 : ℕ) : ℝ) = 2 * (ϕ - c) - 1 by push_cast; ring, sq]
      refine (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right h_ug_le (Real.upperIncompleteGamma_nonneg _ _))
        (Real.rpow_nonneg hx0.le _)).trans_eq ?_
      calc x ^ (2 * (ϕ - c) - 1) *
              (b ^ (a - δ) * x ^ (α * (a - δ)) * Real.Gamma δ *
                (uigShape α μ ϕ).upperIncompleteGamma (uigScale α μ S_0 h_hat * x ^ α))
          = Real.Gamma δ * b ^ (a - δ) *
              ((x ^ (2 * (ϕ - c) - 1) * x ^ (α * (a - δ))) *
                (uigShape α μ ϕ).upperIncompleteGamma (uigScale α μ S_0 h_hat * x ^ α)) := by ring
        _ = Real.Gamma δ * b ^ (a - δ) *
              (x ^ (r' - 1) *
                (uigShape α μ ϕ).upperIncompleteGamma (uigScale α μ S_0 h_hat * x ^ α)) := by
              rw [← Real.rpow_add hx0]; congr 3; dsimp [r']; ring
    · exact aestronglyMeasurable_Ioi_of_ca fun x hx ↦
        (Real.continuousAt_rpow_const x (ϕ - c - 1 / 2) (Or.inl hx.ne')).smul
          (Complex.continuous_ofReal.continuousAt.comp (continuousAt_uigArg hμ hS hh hx))
  have hparseval := MeasureTheory.integral_cpow_mul_eq_mellin_parseval (w := (ϕ : ℂ)) (σ := c)
    ((integrableOn_rpow_mul_exp_neg_sq_Ioi hc0 (mul_pos hq ht)).mono'
      (aestronglyMeasurable_Ioi_of_ca fun x hx ↦
        (continuousAt_ofReal_cpow_sub_one c hx).mul hf_cont.continuousAt)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          rw [smul_eq_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.norm_exp,
            re_neg_mul_cpow_two, sub_re, one_re, Complex.ofReal_re])) hf₂
    (integrableOn_Ioi_of_le_rpow_uig (ϕ := ϕ) hα hμ hS hh
      (by linarith : 0 < ϕ - c) ((div_pos_iff_of_pos_right hα).2 (by linarith))
      (fun x hx ↦ (continuousAt_ofReal_cpow_sub_one (ϕ - c) hx).smul
        (Complex.continuous_ofReal.continuousAt.comp (continuousAt_uigArg hμ hS hh hx)))
      (fun x hx ↦ by
        simp only [Function.comp_apply, smul_eq_mul, norm_mul,
          Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.norm_real,
          Real.norm_of_nonneg (uigArg_nonneg _ _ _ _ _ x), sub_re, one_re,
          Complex.sub_re, Complex.ofReal_re, le_rfl])) hg₂
  rw [singleRoundSnrLaplace_def,
    setIntegral_congr_fun measurableSet_Ioi (g := fun x : ℝ ↦ (x : ℂ) ^ ((ϕ : ℂ) - 1) * f x * g x)
      (fun x _ ↦ by dsimp only [f, g, uigArg, q]; congr 2
                    rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast,
                      ← Complex.ofReal_pow]; push_cast; ring),
    hparseval, verticalLineIntegral_def c,
    show (2 * Real.pi : ℂ)⁻¹ = 1 / (2 * (Real.pi : ℂ)) by rw [one_div],
    mul_left_comm, mul_left_comm _ (1 / (2 * (Real.pi : ℂ)))]
  congr 1; rw [← integral_const_mul, ← integral_const_mul]
  let A : ℂ := ((q : ℝ) : ℂ) * t
  have hA_re : 0 < A.re := by dsimp [A]; rw [Complex.re_ofReal_mul]; exact mul_pos hq ht
  have h_pref : ((ϕ * μ ^ (ϕ / α) / (S_0 ^ ϕ * h_hat ^ ϕ * Real.Gamma μ) : ℝ) : ℂ) *
      (1 / 2 : ℂ) * ((b : ℂ) ^ (-((ϕ : ℂ)) / (α : ℂ))) = ((ϕ / (2 * Real.Gamma μ) : ℝ) : ℂ) := by
    rw [show (b : ℂ) ^ (-((ϕ : ℂ)) / (α : ℂ)) = ((S_0 ^ ϕ * h_hat ^ ϕ / μ ^ (ϕ / α) : ℝ) : ℂ) by
        rw [show -((ϕ : ℂ)) / (α : ℂ) = ((-(ϕ / α) : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_cpow hb.le]; congr 1; dsimp [b, uigScale]
        rw [Real.rpow_neg hb.le, Real.div_rpow hμ.le (by positivity), inv_div,
          Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hh.le,
          ← Real.rpow_mul hS.le, mul_div_cancel₀ _ hα.ne']; ring,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1
    have hG_ne : Real.Gamma μ ≠ 0 := (Real.Gamma_pos_of_pos hμ).ne'
    have hS_ne : S_0 ^ ϕ ≠ 0 := (Real.rpow_pos_of_pos hS _).ne'
    have hh_ne : h_hat ^ ϕ ≠ 0 := (Real.rpow_pos_of_pos hh _).ne'
    have hμ_ne : μ ^ (ϕ / α) ≠ 0 := (Real.rpow_pos_of_pos hμ _).ne'
    field_simp [hS_ne, hh_ne, hμ_ne, hG_ne]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  let s : ℂ := (c : ℂ) + (y : ℂ) * Complex.I
  have hs_re : 0 < s.re := by dsimp [s]; simpa using hc0
  have hϕs_re : 0 < ((ϕ : ℂ) - s).re := by dsimp [s]; simp; linarith
  have hϕs_har : 0 < (α * μ + ((ϕ : ℂ) - s).re - ϕ) / α :=
    (div_pos_iff_of_pos_right hα).2 (by dsimp [s]; simp; linarith)
  have hϕs_ne : (ϕ : ℂ) - s ≠ 0 := by intro h; simp [h] at hϕs_re
  have him : (Complex.log A * (1 / 2 : ℂ)).im = A.arg / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.im_mul_ofReal,
      Complex.log_im]; ring
  have := neg_pi_div_two_lt_arg_iff.2 (Or.inl hA_re)
  have := arg_le_pi_div_two_iff.2 (Or.inl hA_re.le)
  have h_prod_pow : (A ^ (1 / 2 : ℂ) * (b : ℂ) ^ (-(1 / (α : ℂ)))) ^ (-s) =
      A ^ (-s / 2) * (b : ℂ) ^ (s / (α : ℂ)) := by
    rw [show (b : ℂ) ^ (-(1 / (α : ℂ))) = ((b ^ (-(1 / α)) : ℝ) : ℂ) by
        rw [show -(1 / (α : ℂ)) = ((-(1 / α) : ℝ) : ℂ) by push_cast; ring,
          Complex.ofReal_cpow hb.le],
      cpow_mul_ofReal_pos (A ^ (1 / 2 : ℂ)) (Real.rpow_pos_of_pos hb _) (-s),
      ← Complex.cpow_mul (-s) (by rw [him]; linarith [Real.pi_pos])
        (by rw [him]; linarith [Real.pi_pos]),
      ← Complex.cpow_mul_ofReal_nonneg hb.le]; congr 2 <;> [ring; (push_cast; ring)]
  change ((ϕ * μ ^ (ϕ / α) / (S_0 ^ ϕ * h_hat ^ ϕ * Real.Gamma μ) : ℝ) : ℂ) *
      (mellin f s * mellin g ((ϕ : ℂ) - s)) = _
  rw [show mellin f s = (1 / 2 : ℂ) * A ^ (-s / 2) * Complex.Gamma (s / 2) by
        simpa [mellin, smul_eq_mul, f, A, q] using mellin_exp_neg_quad_eq hs_re hρ hhl ht,
      show mellin g ((ϕ : ℂ) - s) = (1 / ((ϕ : ℂ) - s)) * ((b : ℂ) ^ (-((ϕ : ℂ) - s) / (α : ℂ))) *
          Complex.Gamma (((α * μ : ℂ) + ((ϕ : ℂ) - s) - (ϕ : ℂ)) / (α : ℂ)) by
        simpa [mellin, smul_eq_mul, g, uigArg, b] using
          mellin_upperIncompleteGamma_rpow_eq hα hμ hS hh hϕs_re hϕs_har,
      show (1 / ((ϕ : ℂ) - s)) = Complex.Gamma ((ϕ : ℂ) - s) / Complex.Gamma (1 + (ϕ : ℂ) - s) by
        rw [show 1 + (ϕ : ℂ) - s = ((ϕ : ℂ) - s) + 1 by ring, Complex.Gamma_add_one _ hϕs_ne]
        field_simp [hϕs_ne, (Complex.Gamma_ne_zero_of_re_pos hϕs_re)],
      show (((α * μ : ℂ) + ((ϕ : ℂ) - s) - (ϕ : ℂ)) / (α : ℂ)) = (μ : ℂ) - s / (α : ℂ) by
        have : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hα.ne'; field_simp [this]; ring,
      show (b : ℂ) ^ (-((ϕ : ℂ) - s) / (α : ℂ)) =
          (b : ℂ) ^ (-((ϕ : ℂ)) / (α : ℂ)) * (b : ℂ) ^ (s / (α : ℂ)) by
        rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 hb.ne')]; congr 1; ring]
  change _ = ((ϕ / (2 * Real.Gamma μ) : ℝ) : ℂ) *
    (Complex.Gamma (s / 2) * Complex.Gamma ((ϕ : ℂ) - s) *
      Complex.Gamma ((μ : ℂ) - s / (α : ℂ)) / Complex.Gamma (1 + (ϕ : ℂ) - s) *
      (A ^ (1 / 2 : ℂ) * (b : ℂ) ^ (-(1 / (α : ℂ)))) ^ (-s))
  rw [← h_pref, h_prod_pow]; ring

/-- Holomorphy of the single-round SNR Laplace transform `singleRoundSnrLaplace` on the open
right half-plane `{t : ℂ | 0 < t.re}`. -/
theorem differentiableOn_singleRoundSnrLaplace {α μ ϕ S_0 h_hat ρ h_l : ℝ}
    (hα : 0 < α) (hμ : 0 < μ) (hϕ : 0 < ϕ) (hS : 0 < S_0) (hh : 0 < h_hat)
    (hρ : 0 < ρ) (hhl : h_l ≠ 0) :
    DifferentiableOn ℂ (singleRoundSnrLaplace α μ ϕ S_0 h_hat ρ h_l) {t : ℂ | 0 < t.re} := by
  let w : ℝ → ℝ := uigArg α μ ϕ S_0 h_hat
  have hd := differentiableOn_integral_exp_neg_quad_mul (w := w)
    (fun x ↦ uigArg_nonneg _ _ _ _ _ x)
    (fun x hx ↦ (continuousAt_uigArg hμ hS hh hx).continuousWithinAt)
    (fun {r ε} hr hε ↦ by
      simp only [Complex.ofReal_re] at hr
      refine (integrableOn_rpow_mul_upperIncompleteGamma_rpow (ϕ := ϕ) hα hμ hS hh
        (hϕ.trans_le hr) ((div_pos_iff_of_pos_right hα).2 (by nlinarith [mul_pos hα hμ]))).mono'
        (aestronglyMeasurable_Ioi_of_ca fun x hx ↦
          ((Real.continuousAt_rpow_const x (r - 1) (Or.inl hx.ne')).mul
            (by fun_prop : Continuous (fun y : ℝ ↦ Real.exp (-ε * y ^ 2))).continuousAt).mul
            (continuousAt_uigArg hμ hS hh hx)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hx.le _)
        (Real.exp_nonneg _)) (uigArg_nonneg _ _ _ _ _ x))]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (Real.rpow_nonneg hx.le _)
        (Real.exp_le_one_iff.2
          (by have : 0 ≤ ε * x ^ 2 := mul_nonneg hε.le (sq_nonneg x); linarith)))
        (uigArg_nonneg _ _ _ _ _ x))
    (s := (ϕ : ℂ)) (mul_pos hρ (sq_pos_of_ne_zero hhl))
  rw [show singleRoundSnrLaplace α μ ϕ S_0 h_hat ρ h_l = fun y : ℂ ↦
      ((ϕ * μ ^ (ϕ / α) / (S_0 ^ ϕ * h_hat ^ ϕ * Real.Gamma μ) : ℝ) : ℂ) *
        ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ ((ϕ : ℂ) - 1) *
          Complex.exp (-((ρ * h_l ^ 2 : ℝ) : ℂ) * y * (x : ℂ) ^ (2 : ℂ)) * (w x : ℂ) from
    funext fun y ↦ (by
      rw [singleRoundSnrLaplace_def]; congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_; dsimp [w, uigArg]
      rw [show -((ρ * h_l ^ 2 * x ^ 2 : ℝ) : ℂ) * y =
          -((ρ * h_l ^ 2 : ℝ) : ℂ) * y * (x : ℂ) ^ (2 : ℂ) by
        rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]; push_cast; ring])]
  exact fun t ht ↦ (hd t ht).const_mul _

end Papers.arxiv_2209_13638
