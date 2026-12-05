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

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2209_13638.ChannelModel
public import TauCeti.Probability.Density

import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Gamma
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Envelope PDF-to-CDF Integration, Normalization, and Probability Law

This module establishes the measure-theoretic properties of the combined $\alpha$-$\mu$ fading and
pointing-error envelope distribution from Section II of `arXiv:2209.13638v1`
(`thz-harq_202107042109.tex`):

1. **Exact PDF-to-CDF integration (`integral_Ioc_alphaMuPointingPdf_eq_cdf`)**: integrating
   `alphaMuPointingPdf` over `(0, x]` yields the finite-sum incomplete-Gamma formula
   `alphaMuPointingCdf` (`\eqref{eqn:CDF}`) for every integer $\mu \ge 1$.
2. **Unit normalization (`integral_Ioi_alphaMuPointingPdf_eq_one`,
   `integral_alphaMuPointingPdf_eq_one`)**: `alphaMuPointingPdf` integrates to `1` over `(0, ∞)`
   and over `ℝ` for arbitrary real $\alpha, \mu, \phi, S_0, \hat{h}_f > 0$.
3. **Canonical envelope probability measure (`alphaMuPointingMeasure`) and fast-fading HARQ family
   (`IsFastFadingHarqFamily`)**: `alphaMuPointingMeasure` is a genuine `IsProbabilityMeasure` on
   `ℝ` whose intervals `(-∞, x)` and `(0, x)` have measure equal to `alphaMuPointingRealCdf` (and
   `alphaMuPointingCdf` for integer $\mu \ge 1$).

## Main declarations

* `Papers.«arxiv-2209.13638».integral_Ioc_alphaMuPointingPdf_eq_cdf`
* `Papers.«arxiv-2209.13638».alphaMuPointingRealCdf_nat_eq_cdf`
* `Papers.«arxiv-2209.13638».integral_Ioi_alphaMuPointingPdf_eq_one`
* `Papers.«arxiv-2209.13638».alphaMuPointingMeasure`
* `Papers.«arxiv-2209.13638».isProbabilityMeasure_alphaMuPointingMeasure`
* `Papers.«arxiv-2209.13638».measureReal_Iio_alphaMuPointingMeasure`
* `Papers.«arxiv-2209.13638».IsFastFadingHarqFamily`

## Source correspondence

* `thz-harq_202107042109.tex` (`\label{sec:sys_mod}`,
  `\label{sec:opa}`):
  - `\eqref{eqn:PDF}`: `integral_Ioi_alphaMuPointingPdf_eq_one`, `alphaMuPointingMeasure`,
    `isProbabilityMeasure_alphaMuPointingMeasure`.
  - `\eqref{eqn:CDF}`: `integral_Ioc_alphaMuPointingPdf_eq_cdf`,
    `alphaMuPointingRealCdf_nat_eq_cdf`, `measureReal_Iio_alphaMuPointingMeasure`.
  - Section III-A fast-fading assumption (L119): `IsFastFadingHarqFamily`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Interval ENNReal

namespace Papers.arxiv_2209_13638

/-! ### 1. Exact Integration of the PDF to the CDF and Unit Normalization -/

private def normalizedPdfAux (r μ u : ℝ) : ℝ :=
  if 0 < u then (r / Real.Gamma μ) * (u ^ (r - 1) * Real.upperIncompleteGamma (μ - r) u) else 0

private lemma normalizedPdfAux_of_pos {r μ u : ℝ} (hu : 0 < u) :
    normalizedPdfAux r μ u =
      (r / Real.Gamma μ) * (u ^ (r - 1) * Real.upperIncompleteGamma (μ - r) u) :=
  ite_eq_left hu

private lemma normalizedPdfAux_nonneg {r μ : ℝ} (hr : 0 < r) (hμ : 0 < μ) (u : ℝ) :
    0 ≤ normalizedPdfAux r μ u := by
  by_cases hu : 0 < u
  · rw [normalizedPdfAux_of_pos hu]
    have hG : 0 < Real.Gamma μ := Real.Gamma_pos_of_pos hμ
    have hU : 0 ≤ Real.upperIncompleteGamma (μ - r) u := Real.upperIncompleteGamma_nonneg _ _
    positivity
  · simp [normalizedPdfAux, hu]

private def antiderivAux (r μ u : ℝ) : ℝ :=
  (TauCeti.lowerIncompleteGamma μ u + u ^ r * Real.upperIncompleteGamma (μ - r) u) / Real.Gamma μ

private lemma antiderivAux_at_zero {r μ : ℝ} (hr : 0 < r) :
    antiderivAux r μ 0 = 0 := by
  have hr0 : (0 : ℝ) ^ r = 0 := Real.zero_rpow hr.ne'
  simp [antiderivAux, TauCeti.lowerIncompleteGamma_eq_zero_of_nonpos_right, hr0]

private lemma hasDerivAt_antiderivAux {r μ u : ℝ} (hμ : 0 < μ) (hu : 0 < u) :
    HasDerivAt (antiderivAux r μ) (normalizedPdfAux r μ u) u := by
  have hd1 : HasDerivAt (TauCeti.lowerIncompleteGamma μ) (u ^ (μ - 1) * Real.exp (-u)) u :=
    TauCeti.hasDerivAt_lowerIncompleteGamma hμ hu
  have hd2 : HasDerivAt (fun t : ℝ ↦ t ^ r) (r * u ^ (r - 1)) u :=
    Real.hasDerivAt_rpow_const (Or.inl hu.ne')
  have hd3 : HasDerivAt (Real.upperIncompleteGamma (μ - r))
      (-(u ^ (μ - r - 1) * Real.exp (-u))) u :=
    Real.hasDerivAt_upperIncompleteGamma (μ - r) hu
  have hprod : HasDerivAt (fun t : ℝ ↦ t ^ r * Real.upperIncompleteGamma (μ - r) t)
      (r * u ^ (r - 1) * Real.upperIncompleteGamma (μ - r) u +
        u ^ r * (-(u ^ (μ - r - 1) * Real.exp (-u)))) u :=
    hd2.mul hd3
  have hsum : HasDerivAt
      (fun t : ℝ ↦ TauCeti.lowerIncompleteGamma μ t + t ^ r * Real.upperIncompleteGamma (μ - r) t)
      (u ^ (μ - 1) * Real.exp (-u) +
        (r * u ^ (r - 1) * Real.upperIncompleteGamma (μ - r) u +
          u ^ r * (-(u ^ (μ - r - 1) * Real.exp (-u))))) u :=
    hd1.add hprod
  have hpow : u ^ r * u ^ (μ - r - 1) = u ^ (μ - 1) := by
    rw [← Real.rpow_add hu]
    congr 1
    ring
  have hsimpl : u ^ (μ - 1) * Real.exp (-u) +
      (r * u ^ (r - 1) * Real.upperIncompleteGamma (μ - r) u +
        u ^ r * (-(u ^ (μ - r - 1) * Real.exp (-u)))) =
      r * (u ^ (r - 1) * Real.upperIncompleteGamma (μ - r) u) := by
    calc
      u ^ (μ - 1) * Real.exp (-u) +
          (r * u ^ (r - 1) * Real.upperIncompleteGamma (μ - r) u +
            u ^ r * (-(u ^ (μ - r - 1) * Real.exp (-u))))
        = r * (u ^ (r - 1) * Real.upperIncompleteGamma (μ - r) u) +
            (u ^ (μ - 1) - u ^ r * u ^ (μ - r - 1)) * Real.exp (-u) := by ring
      _ = r * (u ^ (r - 1) * Real.upperIncompleteGamma (μ - r) u) := by
            rw [hpow, sub_self, zero_mul, add_zero]
  rw [hsimpl] at hsum
  refine (hsum.div_const (Real.Gamma μ)).congr_deriv ?_
  rw [normalizedPdfAux_of_pos hu]
  ring

private lemma tendsto_rpow_mul_upperIncompleteGamma_zero {r μ : ℝ} (hr : 0 < r) (hμ : 0 < μ) :
    Tendsto (fun u : ℝ ↦ u ^ r * Real.upperIncompleteGamma (μ - r) u) (𝓝[>] 0) (𝓝 0) := by
  by_cases hmr : 0 < μ - r
  · have hcont : Tendsto (Real.upperIncompleteGamma (μ - r)) (𝓝[>] 0)
        (𝓝 (Real.upperIncompleteGamma (μ - r) 0)) :=
      (Real.continuous_upperIncompleteGamma hmr).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hr0 : Tendsto (fun u : ℝ ↦ u ^ r) (𝓝[>] 0) (𝓝 0) := by
      have hc := (Real.continuousAt_rpow_const 0 r (Or.inr hr.le)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa [Real.zero_rpow hr.ne'] using hc
    simpa using hr0.mul hcont
  · push Not at hmr
    let s₀ : ℝ := μ / 2
    have hs₀ : 0 < s₀ := half_pos hμ
    have h_upper : ∀ u ∈ Ioi (0 : ℝ),
        u ^ r * Real.upperIncompleteGamma (μ - r) u ≤ u ^ s₀ * Real.Gamma s₀ := by
      intro u hu
      have hu_pos : 0 < u := hu
      have h_int_le : Real.upperIncompleteGamma (μ - r) u ≤
          u ^ (μ - r - s₀) * Real.Gamma s₀ := by
        rw [Real.upperIncompleteGamma_eq_integral hu_pos.le]
        have h_mono : ∫ t in Ioi u, t ^ (μ - r - 1) * Real.exp (-t) ≤
            ∫ t in Ioi u, u ^ (μ - r - s₀) * (t ^ (s₀ - 1) * Real.exp (-t)) := by
          refine setIntegral_mono_on (Real.integrableOn_rpow_mul_exp_neg_Ioi hu_pos)
            ((Real.integrableOn_rpow_mul_exp_neg_Ioi hu_pos).const_mul _)
            measurableSet_Ioi fun t ht ↦ ?_
          have ht_pos : 0 < t := hu_pos.trans ht
          have hexp_le : μ - r - 1 ≤ s₀ - 1 := by linarith
          have hpow_le : t ^ (μ - r - 1) ≤ u ^ (μ - r - s₀) * t ^ (s₀ - 1) := by
            have h1 : t ^ (μ - r - 1) = t ^ (μ - r - s₀) * t ^ (s₀ - 1) := by
              rw [← Real.rpow_add ht_pos]; congr 1; ring
            have h2 : t ^ (μ - r - s₀) ≤ u ^ (μ - r - s₀) :=
              Real.rpow_le_rpow_of_nonpos hu_pos (le_of_lt ht) (by linarith)
            rw [h1]
            exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg ht_pos.le _)
          calc
            t ^ (μ - r - 1) * Real.exp (-t)
              ≤ (u ^ (μ - r - s₀) * t ^ (s₀ - 1)) * Real.exp (-t) :=
                mul_le_mul_of_nonneg_right hpow_le (Real.exp_nonneg _)
            _ = u ^ (μ - r - s₀) * (t ^ (s₀ - 1) * Real.exp (-t)) := by ring
        calc
          ∫ t in Ioi u, t ^ (μ - r - 1) * Real.exp (-t)
            ≤ ∫ t in Ioi u, u ^ (μ - r - s₀) * (t ^ (s₀ - 1) * Real.exp (-t)) := h_mono
          _ = u ^ (μ - r - s₀) * Real.upperIncompleteGamma s₀ u := by
              rw [integral_const_mul, ← Real.upperIncompleteGamma_eq_integral hu_pos.le]
          _ ≤ u ^ (μ - r - s₀) * Real.Gamma s₀ :=
              mul_le_mul_of_nonneg_left (Real.upperIncompleteGamma_le_gamma hs₀ u)
                (Real.rpow_nonneg hu_pos.le _)
      calc
        u ^ r * Real.upperIncompleteGamma (μ - r) u
          ≤ u ^ r * (u ^ (μ - r - s₀) * Real.Gamma s₀) :=
            mul_le_mul_of_nonneg_left h_int_le (Real.rpow_nonneg hu_pos.le _)
        _ = (u ^ r * u ^ (μ - r - s₀)) * Real.Gamma s₀ := by ring
        _ = u ^ s₀ * Real.Gamma s₀ := by
            rw [← Real.rpow_add hu_pos]
            congr 2
            dsimp [s₀]
            ring
    have h_nonneg : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ u ^ r * Real.upperIncompleteGamma (μ - r) u :=
      fun u hu ↦
        mul_nonneg (Real.rpow_nonneg (le_of_lt hu) _) (Real.upperIncompleteGamma_nonneg _ _)
    have hs₀0 : Tendsto (fun u : ℝ ↦ u ^ s₀ * Real.Gamma s₀) (𝓝[>] 0) (𝓝 0) := by
      have hc := (Real.continuousAt_rpow_const 0 s₀ (Or.inr hs₀.le)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa [Real.zero_rpow hs₀.ne'] using hc.mul_const (Real.Gamma s₀)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs₀0
      (eventually_of_mem self_mem_nhdsWithin h_nonneg)
      (eventually_of_mem self_mem_nhdsWithin h_upper)

private lemma continuousWithinAt_antiderivAux_zero {r μ : ℝ} (hr : 0 < r) (hμ : 0 < μ) :
    ContinuousWithinAt (antiderivAux r μ) (Ici 0) 0 := by
  rw [ContinuousWithinAt, antiderivAux_at_zero hr]
  have h1 : Tendsto (TauCeti.lowerIncompleteGamma μ) (𝓝[≥] 0) (𝓝 0) := by
    have hc : ContinuousWithinAt (TauCeti.lowerIncompleteGamma μ) (Ici 0) 0 :=
      (TauCeti.continuous_lowerIncompleteGamma μ).continuousWithinAt
    simpa [ContinuousWithinAt, TauCeti.lowerIncompleteGamma_eq_zero_of_nonpos_right] using hc
  have h2 : Tendsto (fun u : ℝ ↦ u ^ r * Real.upperIncompleteGamma (μ - r) u) (𝓝[≥] 0) (𝓝 0) := by
    have h_ins : Ici (0 : ℝ) = insert 0 (Ioi 0) := by
      ext x; simp [le_iff_eq_or_lt, eq_comm]
    rw [h_ins, nhdsWithin_insert]
    refine Tendsto.sup ?_ (tendsto_rpow_mul_upperIncompleteGamma_zero hr hμ)
    let f : ℝ → ℝ := fun u ↦ u ^ r * Real.upperIncompleteGamma (μ - r) u
    have hf0 : f 0 = 0 := by
      dsimp [f]
      rw [Real.zero_rpow hr.ne', zero_mul]
    have hp : Tendsto f (pure 0) (𝓝 (f 0)) := tendsto_pure_nhds f 0
    rwa [hf0] at hp
  have h3 : Tendsto (fun u : ℝ ↦
      (TauCeti.lowerIncompleteGamma μ u + u ^ r * Real.upperIncompleteGamma (μ - r) u) /
        Real.Gamma μ) (𝓝[≥] 0) (𝓝 ((0 + 0) / Real.Gamma μ)) :=
    (h1.add h2).div_const (Real.Gamma μ)
  have h0 : ((0 + 0) / Real.Gamma μ) = 0 := by ring
  rw [h0] at h3
  exact h3

private lemma integral_Ioc_normalizedPdfAux {r μ u₀ : ℝ} (hr : 0 < r) (hμ : 0 < μ) (hu₀ : 0 < u₀) :
    ∫ u in Ioc 0 u₀, normalizedPdfAux r μ u = antiderivAux r μ u₀ := by
  have hcont : ContinuousOn (antiderivAux r μ) (Icc 0 u₀) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hx0
    · exact (continuousWithinAt_antiderivAux_zero hr hμ).mono Icc_subset_Ici_self
    · exact (hasDerivAt_antiderivAux hμ hx0).continuousAt.continuousWithinAt
  have hftc := TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg
    hu₀.le hcont (fun _ hx ↦ hasDerivAt_antiderivAux hμ hx.1)
    (fun x _ ↦ normalizedPdfAux_nonneg hr hμ x)
  rw [intervalIntegral.integral_of_le hu₀.le, antiderivAux_at_zero hr, sub_zero] at hftc
  exact hftc

private lemma integral_Ioc_alphaMuPointingPdf_eq_antiderivAux {α μ ϕ S_0 h_hat x : ℝ}
    (hα : 0 < α) (hμ : 0 < μ) (hϕ : 0 < ϕ) (hS : 0 < S_0) (hh : 0 < h_hat) (hx : 0 < x) :
    ∫ t in Ioc 0 x, alphaMuPointingPdf α μ ϕ S_0 h_hat t =
      antiderivAux (ϕ / α) μ (μ * x ^ α / (S_0 ^ α * h_hat ^ α)) := by
  let c : ℝ := μ / (S_0 ^ α * h_hat ^ α)
  have hc : 0 < c := by positivity
  let g : ℝ → ℝ := fun t ↦ c * t ^ α
  let g' : ℝ → ℝ := fun t ↦ c * α * t ^ (α - 1)
  have hg_deriv : ∀ t ∈ Ioo 0 x, HasDerivWithinAt g (g' t) (Ioo 0 x) t := by
    intro t ht
    have hd : HasDerivAt (fun s : ℝ ↦ c * s ^ α) (c * (α * t ^ (α - 1))) t :=
      (Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')).const_mul c
    convert hd.hasDerivWithinAt using 1
    ring
  have hg_inj : InjOn g (Ioo 0 x) := by
    intro t₁ ht₁ t₂ ht₂ h_eq
    have hpow : t₁ ^ α = t₂ ^ α := mul_left_cancel₀ hc.ne' h_eq
    exact (Real.rpow_left_inj ht₁.1.le ht₂.1.le hα.ne').1 hpow
  have hg_image : g '' Ioo 0 x = Ioo 0 (c * x ^ α) := by
    ext u
    simp only [mem_image, mem_Ioo, g]
    constructor
    · rintro ⟨t, ⟨ht0, htx⟩, rfl⟩
      exact ⟨mul_pos hc (Real.rpow_pos_of_pos ht0 _),
        mul_lt_mul_of_pos_left (Real.rpow_lt_rpow ht0.le htx hα) hc⟩
    · rintro ⟨hu0, hux⟩
      refine ⟨(u / c) ^ (1 / α), ⟨?_, ?_⟩, ?_⟩
      · exact Real.rpow_pos_of_pos (div_pos hu0 hc) _
      · have huc : u / c < x ^ α := (div_lt_iff₀ hc).2 (by linarith)
        calc
          (u / c) ^ (1 / α) < (x ^ α) ^ (1 / α) :=
            Real.rpow_lt_rpow (div_nonneg hu0.le hc.le) huc (one_div_pos.2 hα)
          _ = x := by rw [← Real.rpow_mul hx.le, mul_one_div_cancel hα.ne', Real.rpow_one]
      · rw [← Real.rpow_mul (div_nonneg hu0.le hc.le), one_div_mul_cancel hα.ne', Real.rpow_one,
          mul_div_cancel₀ _ hc.ne']
  have h_change := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hg_deriv hg_inj
    (normalizedPdfAux (ϕ / α) μ)
  rw [hg_image, ← integral_Ioc_eq_integral_Ioo,
    integral_Ioc_normalizedPdfAux (div_pos hϕ hα) hμ (mul_pos hc (Real.rpow_pos_of_pos hx _))]
    at h_change
  rw [← integral_Ioc_eq_integral_Ioo] at h_change
  have h_integrand : EqOn (alphaMuPointingPdf α μ ϕ S_0 h_hat)
      (fun t : ℝ ↦ |g' t| • normalizedPdfAux (ϕ / α) μ (g t)) (Ioc 0 x) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have hgt : 0 < g t := mul_pos hc (Real.rpow_pos_of_pos ht0 _)
    have hg'_pos : 0 < g' t := by dsimp [g']; positivity
    dsimp only
    rw [alphaMuPointingPdf_of_pos _ _ _ _ _ ht0, smul_eq_mul, abs_of_pos hg'_pos,
      normalizedPdfAux_of_pos hgt]
    dsimp [g, g']
    have h_u_eq : c * t ^ α = μ * t ^ α / (S_0 ^ α * h_hat ^ α) := by dsimp [c]; ring
    have h_gamma_arg : μ - ϕ / α = (α * μ - ϕ) / α := by field_simp [hα.ne']
    have h_rpow_c : c ^ (ϕ / α - 1) =
        μ ^ (ϕ / α) / (S_0 ^ ϕ * h_hat ^ ϕ) * (S_0 ^ α * h_hat ^ α / μ) := by
      have h_split : c ^ (ϕ / α - 1) = c ^ (ϕ / α) * c⁻¹ := by
        rw [Real.rpow_sub hc, Real.rpow_one, div_eq_mul_inv]
      have h_c_rpow : c ^ (ϕ / α) = μ ^ (ϕ / α) / (S_0 ^ ϕ * h_hat ^ ϕ) := by
        dsimp [c]
        rw [Real.div_rpow hμ.le (by positivity), Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hS.le, ← Real.rpow_mul hh.le, mul_div_cancel₀ _ hα.ne']
      rw [h_split, h_c_rpow]
      dsimp [c]
      rw [inv_div]
    have h_rpow_t : t ^ (α - 1) * (t ^ α) ^ (ϕ / α - 1) = t ^ (ϕ - 1) := by
      rw [← Real.rpow_mul ht0.le, ← Real.rpow_add ht0]
      congr 1
      field_simp [hα.ne']
      ring
    have h_base : (c * t ^ α) ^ (ϕ / α - 1) = c ^ (ϕ / α - 1) * (t ^ α) ^ (ϕ / α - 1) :=
      Real.mul_rpow hc.le (Real.rpow_nonneg ht0.le _)
    rw [h_base, h_rpow_c, h_u_eq, h_gamma_arg]
    have hα_ne : α ≠ 0 := hα.ne'
    have hμ_ne : μ ≠ 0 := hμ.ne'
    have hS_ne : (S_0 ^ α * h_hat ^ α) ≠ 0 := by positivity
    calc
      ϕ * μ ^ (ϕ / α) * t ^ (ϕ - 1) / (S_0 ^ ϕ * h_hat ^ ϕ * Real.Gamma μ) *
          Real.upperIncompleteGamma ((α * μ - ϕ) / α) (μ * t ^ α / (S_0 ^ α * h_hat ^ α))
        = ϕ * (μ ^ (ϕ / α) / (S_0 ^ ϕ * h_hat ^ ϕ)) *
            (t ^ (α - 1) * (t ^ α) ^ (ϕ / α - 1)) / Real.Gamma μ *
            Real.upperIncompleteGamma ((α * μ - ϕ) / α) (μ * t ^ α / (S_0 ^ α * h_hat ^ α)) := by
            rw [h_rpow_t]; ring
      _ = c * α * t ^ (α - 1) * ((ϕ / α / Real.Gamma μ) *
            (μ ^ (ϕ / α) / (S_0 ^ ϕ * h_hat ^ ϕ) * (S_0 ^ α * h_hat ^ α / μ) *
              (t ^ α) ^ (ϕ / α - 1) * Real.upperIncompleteGamma ((α * μ - ϕ) / α)
                (μ * t ^ α / (S_0 ^ α * h_hat ^ α)))) := by
            dsimp [c]
            field_simp [hα_ne, hμ_ne, hS_ne]
  rw [setIntegral_congr_fun measurableSet_Ioc h_integrand, ← h_change]
  dsimp [c]
  ring_nf

private lemma antiderivAux_nat_eq_cdf_sum (r u₀ : ℝ) (hu₀ : 0 < u₀) :
    ∀ m : ℕ,
      antiderivAux r ((m + 1 : ℕ) : ℝ) u₀ =
        1 - r * u₀ ^ r * ∑ n ∈ Finset.range (m + 1),
          (1 / (n.factorial : ℝ)) * Real.upperIncompleteGamma ((n : ℝ) - r) u₀ := by
  intro m
  induction m with
  | zero =>
    have hrec := Real.upperIncompleteGamma_add_one_of_pos_right (-r) hu₀
    have h1r : -r + 1 = 1 - r := by ring
    rw [h1r] at hrec
    simp only [Nat.cast_zero, zero_add, Nat.cast_one, Finset.range_one, Finset.sum_singleton,
      Nat.factorial_zero, div_one, one_mul, zero_sub]
    rw [antiderivAux, Real.Gamma_one, div_one, TauCeti.lowerIncompleteGamma_one hu₀.le, hrec]
    have hpow : u₀ ^ r * u₀ ^ (-r) = 1 := by
      rw [← Real.rpow_add hu₀, add_neg_cancel, Real.rpow_zero]
    calc
      1 - Real.exp (-u₀) +
          u₀ ^ r * (-r * Real.upperIncompleteGamma (-r) u₀ + u₀ ^ (-r) * Real.exp (-u₀))
        = 1 - Real.exp (-u₀) - r * u₀ ^ r * Real.upperIncompleteGamma (-r) u₀ +
            (u₀ ^ r * u₀ ^ (-r)) * Real.exp (-u₀) := by ring
      _ = 1 - r * u₀ ^ r * Real.upperIncompleteGamma (-r) u₀ := by rw [hpow]; ring
  | succ m ih =>
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos m)
    have hG_succ :
        Real.Gamma ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) * Real.Gamma ((m + 1 : ℕ) : ℝ) := by
      have : ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [this, Real.Gamma_add_one hm1_pos.ne']
    have hlow_succ : TauCeti.lowerIncompleteGamma ((m + 2 : ℕ) : ℝ) u₀ =
        ((m + 1 : ℕ) : ℝ) * TauCeti.lowerIncompleteGamma ((m + 1 : ℕ) : ℝ) u₀ -
          u₀ ^ ((m + 1 : ℕ) : ℝ) * Real.exp (-u₀) := by
      have : ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [this, TauCeti.lowerIncompleteGamma_add_one hm1_pos hu₀.le]
    have hupp_succ : Real.upperIncompleteGamma (((m + 2 : ℕ) : ℝ) - r) u₀ =
        (((m + 1 : ℕ) : ℝ) - r) * Real.upperIncompleteGamma (((m + 1 : ℕ) : ℝ) - r) u₀ +
          u₀ ^ (((m + 1 : ℕ) : ℝ) - r) * Real.exp (-u₀) := by
      have : ((m + 2 : ℕ) : ℝ) - r = (((m + 1 : ℕ) : ℝ) - r) + 1 := by push_cast; ring
      rw [this, Real.upperIncompleteGamma_add_one_of_pos_right _ hu₀]
    have hG_fac : Real.Gamma ((m + 1 : ℕ) : ℝ) = (m.factorial : ℝ) := by
      rw [Nat.cast_succ, Real.Gamma_nat_eq_factorial]
    have hG_ne : Real.Gamma ((m + 1 : ℕ) : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hm1_pos).ne'
    have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := hm1_pos.ne'
    have hstep : antiderivAux r ((m + 2 : ℕ) : ℝ) u₀ =
        antiderivAux r ((m + 1 : ℕ) : ℝ) u₀ -
          r * u₀ ^ r * ((1 / ((m + 1).factorial : ℝ)) *
            Real.upperIncompleteGamma (((m + 1 : ℕ) : ℝ) - r) u₀) := by
      rw [antiderivAux, antiderivAux, hG_succ, hlow_succ, hupp_succ]
      have hpow : u₀ ^ r * u₀ ^ (((m + 1 : ℕ) : ℝ) - r) = u₀ ^ ((m + 1 : ℕ) : ℝ) := by
        rw [← Real.rpow_add hu₀]; congr 1; ring
      have hfac1 : (((m + 1).factorial : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      rw [hfac1, ← hG_fac]
      calc
        (((m + 1 : ℕ) : ℝ) * TauCeti.lowerIncompleteGamma ((m + 1 : ℕ) : ℝ) u₀ -
              u₀ ^ ((m + 1 : ℕ) : ℝ) * Real.exp (-u₀) +
            u₀ ^ r * ((((m + 1 : ℕ) : ℝ) - r) *
              Real.upperIncompleteGamma (((m + 1 : ℕ) : ℝ) - r) u₀ +
              u₀ ^ (((m + 1 : ℕ) : ℝ) - r) * Real.exp (-u₀))) /
          (((m + 1 : ℕ) : ℝ) * Real.Gamma ((m + 1 : ℕ) : ℝ))
          = (((m + 1 : ℕ) : ℝ) * (TauCeti.lowerIncompleteGamma ((m + 1 : ℕ) : ℝ) u₀ +
                u₀ ^ r * Real.upperIncompleteGamma (((m + 1 : ℕ) : ℝ) - r) u₀) -
              r * u₀ ^ r * Real.upperIncompleteGamma (((m + 1 : ℕ) : ℝ) - r) u₀ +
              (u₀ ^ r * u₀ ^ (((m + 1 : ℕ) : ℝ) - r) - u₀ ^ ((m + 1 : ℕ) : ℝ)) * Real.exp (-u₀)) /
            (((m + 1 : ℕ) : ℝ) * Real.Gamma ((m + 1 : ℕ) : ℝ)) := by ring
        _ = (TauCeti.lowerIncompleteGamma ((m + 1 : ℕ) : ℝ) u₀ +
              u₀ ^ r * Real.upperIncompleteGamma (((m + 1 : ℕ) : ℝ) - r) u₀) /
              Real.Gamma ((m + 1 : ℕ) : ℝ) -
            r * u₀ ^ r * (1 / (((m + 1 : ℕ) : ℝ) * Real.Gamma ((m + 1 : ℕ) : ℝ)) *
              Real.upperIncompleteGamma (((m + 1 : ℕ) : ℝ) - r) u₀) := by
            rw [hpow, sub_self, zero_mul, add_zero]
            field_simp [hm1_ne, hG_ne]
    rw [hstep, ih, Finset.sum_range_succ (n := m + 1)]
    ring

/-- **Exact PDF-to-CDF theorem (`\eqref{eqn:PDF}` and `\eqref{eqn:CDF}`)**: for any integer
`μ ≥ 1` and positive parameters `α, ϕ, S_0, h_hat, x`, integrating `alphaMuPointingPdf` over
`(0, x]` yields `alphaMuPointingCdf`. -/
theorem integral_Ioc_alphaMuPointingPdf_eq_cdf {α ϕ S_0 h_hat x : ℝ} {μ : ℕ}
    (hα : 0 < α) (hμ : 1 ≤ μ) (hϕ : 0 < ϕ) (hS : 0 < S_0) (hh : 0 < h_hat) (hx : 0 < x) :
    ∫ t in Ioc 0 x, alphaMuPointingPdf α μ ϕ S_0 h_hat t =
      alphaMuPointingCdf α ϕ S_0 h_hat μ x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hμ)
  have hμ_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos m)
  have hu₀ : 0 < ((m + 1 : ℕ) : ℝ) * x ^ α / (S_0 ^ α * h_hat ^ α) := by positivity
  rw [integral_Ioc_alphaMuPointingPdf_eq_antiderivAux hα hμ_pos hϕ hS hh hx,
    antiderivAux_nat_eq_cdf_sum (ϕ / α) _ hu₀ m, alphaMuPointingCdf_of_pos _ _ _ _ _ hx]
  congr 1
  have hu_rpow : (((m + 1 : ℕ) : ℝ) * x ^ α / (S_0 ^ α * h_hat ^ α)) ^ (ϕ / α) =
      ((m + 1 : ℕ) : ℝ) ^ (ϕ / α) * x ^ ϕ / (S_0 ^ ϕ * h_hat ^ ϕ) := by
    rw [Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hx.le,
      ← Real.rpow_mul hS.le, ← Real.rpow_mul hh.le,
      mul_div_cancel₀ _ hα.ne']
  rw [hu_rpow]
  have hsum_eq :
      ∑ n ∈ Finset.range (m + 1), (1 / (n.factorial : ℝ)) *
        Real.upperIncompleteGamma ((n : ℝ) - ϕ / α)
          (((m + 1 : ℕ) : ℝ) * x ^ α / (S_0 ^ α * h_hat ^ α)) =
      ∑ n ∈ Finset.range (m + 1), (1 / (n.factorial : ℝ)) *
        Real.upperIncompleteGamma ((α * (n : ℝ) - ϕ) / α)
          (((m + 1 : ℕ) : ℝ) * x ^ α / (S_0 ^ α * h_hat ^ α)) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have harg : (n : ℝ) - ϕ / α = (α * (n : ℝ) - ϕ) / α := by field_simp [hα.ne']
    rw [harg]
  rw [hsum_eq]
  ring

/-- Consistency of the general real-`μ` CDF `alphaMuPointingRealCdf` with the closed-form integer
CDF `alphaMuPointingCdf` (`\eqref{eqn:CDF}`) for every integer `μ ≥ 1` and all `x : ℝ`. -/
theorem alphaMuPointingRealCdf_nat_eq_cdf {α ϕ S_0 h_hat : ℝ} {μ : ℕ}
    (hα : 0 < α) (hμ : 1 ≤ μ) (hϕ : 0 < ϕ) (hS : 0 < S_0) (hh : 0 < h_hat) (x : ℝ) :
    alphaMuPointingRealCdf α μ ϕ S_0 h_hat x = alphaMuPointingCdf α ϕ S_0 h_hat μ x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [alphaMuPointingRealCdf_of_nonpos _ _ _ _ _ hx, alphaMuPointingCdf_of_nonpos _ _ _ _ _ hx]
  · rw [alphaMuPointingRealCdf_of_pos _ _ _ _ _ hx,
      integral_Ioc_alphaMuPointingPdf_eq_cdf hα hμ hϕ hS hh hx]

private lemma tendsto_rpow_mul_upperIncompleteGamma_atTop (r μ : ℝ) :
    Tendsto (fun u : ℝ ↦ u ^ r * Real.upperIncompleteGamma (μ - r) u) atTop (𝓝 0) := by
  have h_le : ∀ᶠ u : ℝ in atTop,
      0 ≤ u ^ r * Real.upperIncompleteGamma (μ - r) u ∧
        u ^ r * Real.upperIncompleteGamma (μ - r) u ≤
          Real.exp (-u / 2) *
            ∫ t in Ioi (1 : ℝ), t ^ (|r| + |μ - r| - 1) * Real.exp (-t / 2) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    have hu_pos : 0 < u := zero_lt_one.trans_le hu
    refine ⟨mul_nonneg (Real.rpow_nonneg hu_pos.le _) (Real.upperIncompleteGamma_nonneg _ _), ?_⟩
    rw [Real.upperIncompleteGamma_eq_integral hu_pos.le]
    have h_dom :
        IntegrableOn (fun t : ℝ ↦ t ^ (|r| + |μ - r| - 1) * Real.exp (-t / 2)) (Ioi 1) := by
      have h1 := Real.integrableOn_rpow_mul_exp_neg_mul_Ioi
        (s := |r| + |μ - r|) (c := 1 / 2) (a := 1) (by norm_num) zero_lt_one
      refine h1.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
      ring_nf
    calc
      u ^ r * ∫ t in Ioi u, t ^ (μ - r - 1) * Real.exp (-t)
        = ∫ t in Ioi u, u ^ r * (t ^ (μ - r - 1) * Real.exp (-t)) :=
          (integral_const_mul _ _).symm
      _ ≤ ∫ t in Ioi u, Real.exp (-u / 2) * (t ^ (|r| + |μ - r| - 1) * Real.exp (-t / 2)) := by
          refine setIntegral_mono_on
            ((Real.integrableOn_rpow_mul_exp_neg_Ioi hu_pos).const_mul _)
            (h_dom.mono_set (Ioi_subset_Ioi hu) |>.const_mul _)
            measurableSet_Ioi fun t ht ↦ ?_
          have hut : u < t := ht
          have ht1 : 1 < t := hu.trans_lt hut
          have ht_pos : 0 < t := zero_lt_one.trans ht1
          have hr_le : u ^ r ≤ t ^ |r| := by
            calc
              u ^ r ≤ u ^ |r| := Real.rpow_le_rpow_of_exponent_le hu (le_abs_self r)
              _ ≤ t ^ |r| := Real.rpow_le_rpow hu_pos.le (le_of_lt hut) (abs_nonneg r)
          have hmr_le : t ^ (μ - r - 1) ≤ t ^ (|μ - r| - 1) :=
            Real.rpow_le_rpow_of_exponent_le ht1.le (sub_le_sub_right (le_abs_self _) 1)
          have hexp_eq : Real.exp (-t) = Real.exp (-t / 2) * Real.exp (-t / 2) := by
            rw [← Real.exp_add]; congr 1; ring
          have hexp_le : Real.exp (-t / 2) ≤ Real.exp (-u / 2) :=
            Real.exp_le_exp.2 (by linarith)
          have hpow_merge : t ^ |r| * t ^ (|μ - r| - 1) = t ^ (|r| + |μ - r| - 1) := by
            rw [← Real.rpow_add ht_pos]; congr 1; ring
          calc
            u ^ r * (t ^ (μ - r - 1) * Real.exp (-t))
              ≤ t ^ |r| * (t ^ (|μ - r| - 1) * (Real.exp (-u / 2) * Real.exp (-t / 2))) := by
                  rw [hexp_eq]
                  gcongr
            _ = Real.exp (-u / 2) * (t ^ (|r| + |μ - r| - 1) * Real.exp (-t / 2)) := by
                  rw [← hpow_merge]; ring
      _ = Real.exp (-u / 2) * ∫ t in Ioi u, t ^ (|r| + |μ - r| - 1) * Real.exp (-t / 2) :=
          integral_const_mul _ _
      _ ≤ Real.exp (-u / 2) * ∫ t in Ioi (1 : ℝ), t ^ (|r| + |μ - r| - 1) * Real.exp (-t / 2) := by
          refine mul_le_mul_of_nonneg_left
            (setIntegral_mono_set h_dom
              (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
                mul_nonneg (Real.rpow_nonneg (zero_lt_one.trans ht).le _) (Real.exp_nonneg _))
              (Ioi_subset_Ioi hu).eventuallySubset)
            (Real.exp_nonneg _)
  have hexp0 : Tendsto (fun u : ℝ ↦
      Real.exp (-u / 2) * ∫ t in Ioi (1 : ℝ), t ^ (|r| + |μ - r| - 1) * Real.exp (-t / 2))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun u : ℝ ↦ u ^ (0 : ℝ) * Real.exp (-(1 / 2 : ℝ) * u)) atTop (𝓝 0) :=
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (1 / 2) (by norm_num)
    have h1 : Tendsto (fun u : ℝ ↦ Real.exp (-u / 2)) atTop (𝓝 0) := by
      refine h0.congr fun u ↦ ?_
      simp only [Real.rpow_zero, one_mul]
      congr 1; ring
    simpa using h1.mul_const _
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp0
    (h_le.mono fun _ h ↦ h.1) (h_le.mono fun _ h ↦ h.2)

private lemma hasDerivAt_antiderivComp {α μ ϕ S_0 h_hat x : ℝ}
    (hα : 0 < α) (hμ : 0 < μ) (hS : 0 < S_0) (hh : 0 < h_hat) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ antiderivAux (ϕ / α) μ (μ * y ^ α / (S_0 ^ α * h_hat ^ α)))
      (alphaMuPointingPdf α μ ϕ S_0 h_hat x) x := by
  let c : ℝ := μ / (S_0 ^ α * h_hat ^ α)
  have hc : 0 < c := by positivity
  have hu0 : 0 < c * x ^ α := mul_pos hc (Real.rpow_pos_of_pos hx _)
  have hd_inner : HasDerivAt (fun t : ℝ ↦ c * t ^ α) (c * α * x ^ (α - 1)) x := by
    convert (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul c using 1
    ring
  have hd_comp := (hasDerivAt_antiderivAux (r := ϕ / α) hμ hu0).comp x hd_inner
  have hfun_eq : (fun y : ℝ ↦ antiderivAux (ϕ / α) μ (μ * y ^ α / (S_0 ^ α * h_hat ^ α))) =
      ((antiderivAux (ϕ / α) μ) ∘ fun t : ℝ ↦ c * t ^ α) := by
    ext y; dsimp [c]; congr 1; ring
  rw [hfun_eq]
  refine hd_comp.congr_deriv ?_
  rw [normalizedPdfAux_of_pos hu0, alphaMuPointingPdf_of_pos _ _ _ _ _ hx]
  have h_u_eq : c * x ^ α = μ * x ^ α / (S_0 ^ α * h_hat ^ α) := by dsimp [c]; ring
  have h_gamma_arg : μ - ϕ / α = (α * μ - ϕ) / α := by field_simp [hα.ne']
  have h_rpow_c : c ^ (ϕ / α - 1) =
      μ ^ (ϕ / α) / (S_0 ^ ϕ * h_hat ^ ϕ) * (S_0 ^ α * h_hat ^ α / μ) := by
    have h_split : c ^ (ϕ / α - 1) = c ^ (ϕ / α) * c⁻¹ := by
      rw [Real.rpow_sub hc, Real.rpow_one, div_eq_mul_inv]
    have h_c_rpow : c ^ (ϕ / α) = μ ^ (ϕ / α) / (S_0 ^ ϕ * h_hat ^ ϕ) := by
      dsimp [c]
      rw [Real.div_rpow hμ.le (by positivity), Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hS.le, ← Real.rpow_mul hh.le, mul_div_cancel₀ _ hα.ne']
    rw [h_split, h_c_rpow]
    dsimp [c]
    rw [inv_div]
  have h_rpow_x : x ^ (α - 1) * (x ^ α) ^ (ϕ / α - 1) = x ^ (ϕ - 1) := by
    rw [← Real.rpow_mul hx.le, ← Real.rpow_add hx]
    congr 1
    field_simp [hα.ne']
    ring
  have h_base : (c * x ^ α) ^ (ϕ / α - 1) = c ^ (ϕ / α - 1) * (x ^ α) ^ (ϕ / α - 1) :=
    Real.mul_rpow hc.le (Real.rpow_nonneg hx.le _)
  rw [h_base, h_rpow_c, h_u_eq, h_gamma_arg]
  have hα_ne : α ≠ 0 := hα.ne'
  have hμ_ne : μ ≠ 0 := hμ.ne'
  have hS_ne : (S_0 ^ α * h_hat ^ α) ≠ 0 := by positivity
  calc
    (ϕ / α / Real.Gamma μ) *
        (μ ^ (ϕ / α) / (S_0 ^ ϕ * h_hat ^ ϕ) * (S_0 ^ α * h_hat ^ α / μ) *
          (x ^ α) ^ (ϕ / α - 1) *
          Real.upperIncompleteGamma ((α * μ - ϕ) / α) (μ * x ^ α / (S_0 ^ α * h_hat ^ α))) *
        (c * α * x ^ (α - 1))
      = ϕ * (μ ^ (ϕ / α) / (S_0 ^ ϕ * h_hat ^ ϕ)) *
          (x ^ (α - 1) * (x ^ α) ^ (ϕ / α - 1)) / Real.Gamma μ *
          Real.upperIncompleteGamma ((α * μ - ϕ) / α) (μ * x ^ α / (S_0 ^ α * h_hat ^ α)) := by
          dsimp [c]
          field_simp [hα_ne, hμ_ne, hS_ne]
    _ = ϕ * μ ^ (ϕ / α) * x ^ (ϕ - 1) / (S_0 ^ ϕ * h_hat ^ ϕ * Real.Gamma μ) *
          Real.upperIncompleteGamma ((α * μ - ϕ) / α) (μ * x ^ α / (S_0 ^ α * h_hat ^ α)) := by
          rw [h_rpow_x]; ring

/-- **Unit normalization of the PDF (`\eqref{eqn:PDF}`)**: for every positive real `α, μ, ϕ, S_0,
h_hat`, the density `alphaMuPointingPdf` integrates to `1` over `(0, ∞)`. -/
theorem integral_Ioi_alphaMuPointingPdf_eq_one {α μ ϕ S_0 h_hat : ℝ}
    (hα : 0 < α) (hμ : 0 < μ) (hϕ : 0 < ϕ) (hS : 0 < S_0) (hh : 0 < h_hat) :
    ∫ t in Ioi (0 : ℝ), alphaMuPointingPdf α μ ϕ S_0 h_hat t = 1 := by
  let G : ℝ → ℝ := fun x ↦ antiderivAux (ϕ / α) μ (μ * x ^ α / (S_0 ^ α * h_hat ^ α))
  have hG0 : G 0 = 0 := by
    dsimp [G]
    rw [Real.zero_rpow hα.ne', mul_zero, zero_div, antiderivAux_at_zero (div_pos hϕ hα)]
  have hcont : ContinuousWithinAt G (Ici 0) 0 := by
    have hpow : Tendsto (fun x : ℝ ↦ μ * x ^ α / (S_0 ^ α * h_hat ^ α)) (𝓝[≥] 0) (𝓝 0) := by
      have hc0 := (Real.continuousAt_rpow_const 0 α (Or.inr hα.le)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ici (0 : ℝ)))
      simpa [Real.zero_rpow hα.ne'] using (hc0.const_mul μ).div_const (S_0 ^ α * h_hat ^ α)
    have hmap : Tendsto (fun x : ℝ ↦ μ * x ^ α / (S_0 ^ α * h_hat ^ α)) (𝓝[≥] 0) (𝓝[≥] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpow
        (eventually_of_mem self_mem_nhdsWithin fun x (hx : 0 ≤ x) ↦
          div_nonneg (mul_nonneg hμ.le (Real.rpow_nonneg hx _)) (by positivity))
    rw [ContinuousWithinAt, hG0]
    have hanti := (continuousWithinAt_antiderivAux_zero (div_pos hϕ hα) hμ).tendsto
    rw [antiderivAux_at_zero (div_pos hϕ hα)] at hanti
    exact hanti.comp hmap
  have hderiv : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt G (alphaMuPointingPdf α μ ϕ S_0 h_hat x) x :=
    fun _ hx ↦ hasDerivAt_antiderivComp hα hμ hS hh hx
  have hlim : Tendsto G atTop (𝓝 1) := by
    have hc : 0 < μ / (S_0 ^ α * h_hat ^ α) := by positivity
    have h_u_top : Tendsto (fun x : ℝ ↦ μ * x ^ α / (S_0 ^ α * h_hat ^ α)) atTop atTop := by
      refine (Tendsto.const_mul_atTop hc (tendsto_rpow_atTop hα)).congr fun x ↦ ?_
      ring
    have h_anti : Tendsto (fun u : ℝ ↦ antiderivAux (ϕ / α) μ u) atTop (𝓝 1) := by
      have h1 := TauCeti.tendsto_lowerIncompleteGamma_atTop hμ
      have h2 := tendsto_rpow_mul_upperIncompleteGamma_atTop (ϕ / α) μ
      have h3 := (h1.add h2).div_const (Real.Gamma μ)
      rw [add_zero, div_self (Real.Gamma_pos_of_pos hμ).ne'] at h3
      exact h3
    exact h_anti.comp h_u_top
  have hres := integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv
    (fun x _ ↦ alphaMuPointingPdf_nonneg hμ hϕ hS hh x) hlim
  rw [hres, hG0, sub_zero]

/-! ### 2. Measurability, Integrability, and Canonical Envelope Probability Measure -/

/-- Continuity of `alphaMuPointingPdf` on `(0, ∞)` for positive parameters. -/
theorem continuousOn_alphaMuPointingPdf_Ioi {α μ ϕ S_0 h_hat : ℝ}
    (hμ : 0 < μ) (hS : 0 < S_0) (hh : 0 < h_hat) :
    ContinuousOn (alphaMuPointingPdf α μ ϕ S_0 h_hat) (Ioi 0) := by
  have h_eq : EqOn (alphaMuPointingPdf α μ ϕ S_0 h_hat)
      (fun x : ℝ ↦ ϕ * μ ^ (ϕ / α) * x ^ (ϕ - 1) / (S_0 ^ ϕ * h_hat ^ ϕ * Real.Gamma μ) *
        Real.upperIncompleteGamma ((α * μ - ϕ) / α) (μ * x ^ α / (S_0 ^ α * h_hat ^ α)))
      (Ioi 0) := fun _ hx ↦ alphaMuPointingPdf_of_pos α μ ϕ S_0 h_hat hx
  refine ContinuousOn.congr ?_ h_eq
  intro x hx
  have hx0 : 0 < x := hx
  have hc1 : ContinuousWithinAt (fun t : ℝ ↦
      ϕ * μ ^ (ϕ / α) * t ^ (ϕ - 1) / (S_0 ^ ϕ * h_hat ^ ϕ * Real.Gamma μ)) (Ioi 0) x :=
    (((continuousAt_const.mul (Real.continuousAt_rpow_const x (ϕ - 1)
      (Or.inl hx0.ne'))).div_const _)).continuousWithinAt
  have hc_arg : ContinuousWithinAt (fun t : ℝ ↦ μ * t ^ α / (S_0 ^ α * h_hat ^ α)) (Ioi 0) x :=
    (((continuousAt_const.mul (Real.continuousAt_rpow_const x α
      (Or.inl hx0.ne'))).div_const _)).continuousWithinAt
  have harg_pos : 0 < μ * x ^ α / (S_0 ^ α * h_hat ^ α) := by positivity
  have hc_ug : ContinuousAt (Real.upperIncompleteGamma ((α * μ - ϕ) / α))
      ((fun t : ℝ ↦ μ * t ^ α / (S_0 ^ α * h_hat ^ α)) x) :=
    (Real.continuousOn_upperIncompleteGamma_Ioi _).continuousAt (Ioi_mem_nhds harg_pos)
  exact hc1.mul (ContinuousAt.comp_continuousWithinAt hc_ug hc_arg)

/-- Borel measurability of `alphaMuPointingPdf` for positive parameters. -/
theorem measurable_alphaMuPointingPdf {α μ ϕ S_0 h_hat : ℝ}
    (hμ : 0 < μ) (hS : 0 < S_0) (hh : 0 < h_hat) :
    Measurable (alphaMuPointingPdf α μ ϕ S_0 h_hat) := by
  refine measurable_of_continuousOn_compl_singleton 0 fun x hx ↦ ?_
  have hx_ne : x ≠ 0 := hx
  rcases lt_or_gt_of_ne hx_ne with hneg | hpos
  · have h_zero : EqOn (alphaMuPointingPdf α μ ϕ S_0 h_hat) 0 (Iio 0) :=
      fun _ hy ↦ alphaMuPointingPdf_of_nonpos _ _ _ _ _ (le_of_lt hy)
    have hc : ContinuousAt (alphaMuPointingPdf α μ ϕ S_0 h_hat) x :=
      (continuousOn_const.congr h_zero).continuousAt (Iio_mem_nhds hneg)
    exact hc.continuousWithinAt
  · have hc : ContinuousAt (alphaMuPointingPdf α μ ϕ S_0 h_hat) x :=
      (continuousOn_alphaMuPointingPdf_Ioi hμ hS hh).continuousAt (Ioi_mem_nhds hpos)
    exact hc.continuousWithinAt

/-- Global Lebesgue integrability of `alphaMuPointingPdf` on `ℝ` for positive parameters. -/
theorem integrable_alphaMuPointingPdf {α μ ϕ S_0 h_hat : ℝ}
    (hα : 0 < α) (hμ : 0 < μ) (hϕ : 0 < ϕ) (hS : 0 < S_0) (hh : 0 < h_hat) :
    Integrable (alphaMuPointingPdf α μ ϕ S_0 h_hat) volume := by
  have hint_Ioi : IntegrableOn (alphaMuPointingPdf α μ ϕ S_0 h_hat) (Ioi 0) volume :=
    Integrable.of_integral_ne_zero
      (by rw [integral_Ioi_alphaMuPointingPdf_eq_one hα hμ hϕ hS hh]; exact one_ne_zero)
  have h_ind : alphaMuPointingPdf α μ ϕ S_0 h_hat =
      Set.indicator (Ioi 0) (alphaMuPointingPdf α μ ϕ S_0 h_hat) := by
    ext x
    by_cases hx : 0 < x
    · simp [hx]
    · simp [hx, alphaMuPointingPdf_of_nonpos _ _ _ _ _ (not_lt.1 hx)]
  rw [h_ind, integrable_indicator_iff measurableSet_Ioi]
  exact hint_Ioi

/-- Full-line integral `∫ x : ℝ, alphaMuPointingPdf α μ ϕ S_0 h_hat x = 1`. -/
theorem integral_alphaMuPointingPdf_eq_one {α μ ϕ S_0 h_hat : ℝ}
    (hα : 0 < α) (hμ : 0 < μ) (hϕ : 0 < ϕ) (hS : 0 < S_0) (hh : 0 < h_hat) :
    ∫ x : ℝ, alphaMuPointingPdf α μ ϕ S_0 h_hat x = 1 := by
  have h_ind : (fun x : ℝ ↦ alphaMuPointingPdf α μ ϕ S_0 h_hat x) =
      Set.indicator (Ioi 0) (alphaMuPointingPdf α μ ϕ S_0 h_hat) := by
    ext x
    by_cases hx : 0 < x
    · simp [hx]
    · simp [hx, alphaMuPointingPdf_of_nonpos _ _ _ _ _ (not_lt.1 hx)]
  rw [h_ind, integral_indicator measurableSet_Ioi,
    integral_Ioi_alphaMuPointingPdf_eq_one hα hμ hϕ hS hh]

/-- Canonical Borel probability measure on `ℝ` with density `alphaMuPointingPdf α μ ϕ S_0 h_hat`
representing the law of a single combined fading and pointing-error envelope `|h_{pf,k}|`
(`\eqref{eqn:PDF}`). -/
def alphaMuPointingMeasure (α μ ϕ S_0 h_hat : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (alphaMuPointingPdf α μ ϕ S_0 h_hat x)

/-- Unfolding lemma for `alphaMuPointingMeasure`. -/
theorem alphaMuPointingMeasure_def (α μ ϕ S_0 h_hat : ℝ) :
    alphaMuPointingMeasure α μ ϕ S_0 h_hat =
      volume.withDensity fun x ↦ ENNReal.ofReal (alphaMuPointingPdf α μ ϕ S_0 h_hat x) := by
  rfl

/-- `alphaMuPointingMeasure` is a genuine probability measure for positive parameters. -/
theorem isProbabilityMeasure_alphaMuPointingMeasure {α μ ϕ S_0 h_hat : ℝ}
    (hα : 0 < α) (hμ : 0 < μ) (hϕ : 0 < ϕ) (hS : 0 < S_0) (hh : 0 < h_hat) :
    IsProbabilityMeasure (alphaMuPointingMeasure α μ ϕ S_0 h_hat) := by
  constructor
  rw [alphaMuPointingMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_alphaMuPointingPdf hα hμ hϕ hS hh)
      (Filter.Eventually.of_forall (alphaMuPointingPdf_nonneg hμ hϕ hS hh)),
    integral_alphaMuPointingPdf_eq_one hα hμ hϕ hS hh, ENNReal.ofReal_one]

/-- Support of `alphaMuPointingMeasure` on `(0, ∞)`: `(-∞, 0]` has measure `0`. -/
theorem alphaMuPointingMeasure_Iic_zero (α μ ϕ S_0 h_hat : ℝ) :
    alphaMuPointingMeasure α μ ϕ S_0 h_hat (Iic 0) = 0 := by
  rw [alphaMuPointingMeasure_def, withDensity_apply _ measurableSet_Iic]
  have hzero : ∀ x ∈ Iic (0 : ℝ),
      ENNReal.ofReal (alphaMuPointingPdf α μ ϕ S_0 h_hat x) = 0 := by
    intro x hx
    rw [alphaMuPointingPdf_of_nonpos _ _ _ _ _ hx, ENNReal.ofReal_zero]
  rw [setLIntegral_congr_fun measurableSet_Iic hzero, lintegral_zero]

/-- Real measure of any Borel set `s` under `alphaMuPointingMeasure` equals the Lebesgue integral
of `alphaMuPointingPdf` over `s`. -/
theorem measureReal_alphaMuPointingMeasure {α μ ϕ S_0 h_hat : ℝ}
    (hα : 0 < α) (hμ : 0 < μ) (hϕ : 0 < ϕ) (hS : 0 < S_0) (hh : 0 < h_hat)
    {s : Set ℝ} (hs : MeasurableSet s) :
    (alphaMuPointingMeasure α μ ϕ S_0 h_hat).real s =
      ∫ x in s, alphaMuPointingPdf α μ ϕ S_0 h_hat x := by
  have _ := hα
  rw [alphaMuPointingMeasure_def]
  exact TauCeti.Probability.measureReal_withDensity_ofReal
    (Filter.Eventually.of_forall (alphaMuPointingPdf_nonneg hμ hϕ hS hh)) hs
    (measurable_alphaMuPointingPdf hμ hS hh).aemeasurable

/-- Under `alphaMuPointingMeasure`, the open half-line `(-∞, x)` has real measure equal to
`alphaMuPointingRealCdf`. -/
theorem measureReal_Iio_alphaMuPointingMeasure {α μ ϕ S_0 h_hat : ℝ}
    (hα : 0 < α) (hμ : 0 < μ) (hϕ : 0 < ϕ) (hS : 0 < S_0) (hh : 0 < h_hat) (x : ℝ) :
    (alphaMuPointingMeasure α μ ϕ S_0 h_hat).real (Iio x) =
      alphaMuPointingRealCdf α μ ϕ S_0 h_hat x := by
  rw [measureReal_alphaMuPointingMeasure hα hμ hϕ hS hh measurableSet_Iio]
  rcases le_or_gt x 0 with hx | hx
  · rw [alphaMuPointingRealCdf_of_nonpos _ _ _ _ _ hx]
    have hzero : ∀ t ∈ Iio x, alphaMuPointingPdf α μ ϕ S_0 h_hat t = 0 :=
      fun t ht ↦ alphaMuPointingPdf_of_nonpos _ _ _ _ _ ((le_of_lt ht).trans hx)
    rw [setIntegral_congr_fun measurableSet_Iio hzero, integral_zero]
  · rw [alphaMuPointingRealCdf_of_pos _ _ _ _ _ hx]
    have h_split : Iio x = Iic 0 ∪ Ioo 0 x := by
      ext t
      simp only [mem_Iio, mem_union, mem_Iic, mem_Ioo]
      constructor
      · intro htx
        rcases le_or_gt t 0 with ht0 | ht0
        · exact Or.inl ht0
        · exact Or.inr ⟨ht0, htx⟩
      · rintro (ht0 | ⟨_, htx⟩)
        · exact ht0.trans_lt hx
        · exact htx
    have hdisj : Disjoint (Iic (0 : ℝ)) (Ioo 0 x) :=
      Set.disjoint_left.2 fun t ht1 ht2 ↦ not_lt_of_ge ht1 ht2.1
    have hint := integrable_alphaMuPointingPdf hα hμ hϕ hS hh
    rw [h_split, setIntegral_union hdisj measurableSet_Ioo hint.integrableOn hint.integrableOn]
    have hzero : ∫ t in Iic 0, alphaMuPointingPdf α μ ϕ S_0 h_hat t = 0 := by
      have hz : ∀ t ∈ Iic (0 : ℝ), alphaMuPointingPdf α μ ϕ S_0 h_hat t = 0 :=
        fun _ ht ↦ alphaMuPointingPdf_of_nonpos _ _ _ _ _ ht
      rw [setIntegral_congr_fun measurableSet_Iic hz, integral_zero]
    rw [hzero, zero_add, integral_Ioc_eq_integral_Ioo]

/-- Integration against `alphaMuPointingMeasure` reduces to Lebesgue integration over `(0, ∞)`
against `alphaMuPointingPdf`. -/
theorem integral_alphaMuPointingMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α μ ϕ S_0 h_hat : ℝ} (hμ : 0 < μ) (hϕ : 0 < ϕ) (hS : 0 < S_0) (hh : 0 < h_hat)
    (g : ℝ → E) :
    ∫ x, g x ∂(alphaMuPointingMeasure α μ ϕ S_0 h_hat) =
      ∫ x in Ioi (0 : ℝ), alphaMuPointingPdf α μ ϕ S_0 h_hat x • g x := by
  rw [alphaMuPointingMeasure_def, TauCeti.Probability.integral_withDensity_ofReal
    (measurable_alphaMuPointingPdf hμ hS hh).aemeasurable
    (Filter.Eventually.of_forall (alphaMuPointingPdf_nonneg hμ hϕ hS hh)) g]
  have h_ind : (fun x : ℝ ↦ alphaMuPointingPdf α μ ϕ S_0 h_hat x • g x) =
      Set.indicator (Ioi 0) (fun x : ℝ ↦ alphaMuPointingPdf α μ ϕ S_0 h_hat x • g x) := by
    ext x
    by_cases hx : 0 < x
    · simp [hx]
    · simp [hx, alphaMuPointingPdf_of_nonpos _ _ _ _ _ (not_lt.1 hx)]
  conv_lhs => rw [h_ind]
  rw [integral_indicator measurableSet_Ioi]

/-- Fast-fading independent HARQ channel family hypothesis (Section III-A, L119): across the `M`
HARQ rounds, the channel coefficients `h_pf : Fin M → Ω → ℝ` are mutually independent under `P`
and their envelopes `|h_pf k ω|` each follow `alphaMuPointingMeasure α μ ϕ S_0 h_hat`. -/
structure IsFastFadingHarqFamily {Ω : Type*} [MeasurableSpace Ω] {M : ℕ}
    (P : Measure Ω) (h_pf : Fin M → Ω → ℝ) (α μ ϕ S_0 h_hat : ℝ) : Prop where
  indep : iIndepFun h_pf P
  hasLaw_abs : ∀ k : Fin M,
    HasLaw (fun ω ↦ |h_pf k ω|) (alphaMuPointingMeasure α μ ϕ S_0 h_hat) P

/-- Under `IsFastFadingHarqFamily`, the envelopes `ω ↦ |h_pf k ω|` are mutually independent. -/
theorem IsFastFadingHarqFamily.iIndepFun_abs {Ω : Type*} [MeasurableSpace Ω] {M : ℕ}
    {P : Measure Ω} {h_pf : Fin M → Ω → ℝ} {α μ ϕ S_0 h_hat : ℝ}
    (hfam : IsFastFadingHarqFamily P h_pf α μ ϕ S_0 h_hat) :
    iIndepFun (fun k ω ↦ |h_pf k ω|) P :=
  hfam.indep.comp (fun _ ↦ abs) (fun _ ↦ continuous_abs.measurable)

/-- Under `IsFastFadingHarqFamily`, the per-round instantaneous SNRs are mutually independent. -/
theorem IsFastFadingHarqFamily.iIndepFun_instantaneousSnr {Ω : Type*} [MeasurableSpace Ω] {M : ℕ}
    {P : Measure Ω} {h_pf : Fin M → Ω → ℝ} {α μ ϕ S_0 h_hat : ℝ}
    (hfam : IsFastFadingHarqFamily P h_pf α μ ϕ S_0 h_hat) (ρ h_l : ℝ) :
    iIndepFun (fun k ω ↦ instantaneousSnr ρ h_l (h_pf k ω)) P := by
  have hm : Measurable (fun x : ℝ ↦ instantaneousSnr ρ h_l x) := by
    simp only [instantaneousSnr_def]
    fun_prop
  exact hfam.indep.comp (fun _ x ↦ instantaneousSnr ρ h_l x) (fun _ ↦ hm)

end Papers.arxiv_2209_13638
