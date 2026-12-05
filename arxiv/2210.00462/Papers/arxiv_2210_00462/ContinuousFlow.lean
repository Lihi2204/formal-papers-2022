module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukang Sun, Peter Richtárik, "Improved
   Stein Variational Gradient Descent with Importance Weights", arXiv:2210.00462 (v1),
   https://arxiv.org/abs/2210.00462. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00462.Defs
public import Papers.arxiv_2210_00462.ContinuityPDE
public import Papers.arxiv_2210_00462.AppendixCalculus

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Continuous-Time Convergence Rates of the $\beta$-SVGD Flow

Continuous-time convergence theory of the $\beta$-SVGD flow from *Improved Stein Variational
Gradient Descent with Importance Weights* (`arXiv:2210.00462v1`, Lukang Sun and Peter
Richtárik), proved under standard Lean axioms.

## Main declarations

* `hasDerivAt_exp_mul_renyiDiv_betaSVGDFlow`, `hasDerivAt_klDiv_betaSVGDFlow`: time-derivative
  identities along the $\beta$-SVGD continuity equation for $\beta > -1, \beta \ne 0$ and
  $\beta = 0$.
* `betaSVGDFlow_steinFisher_rate`, `betaSVGDFlow_neg_half_rate`: Theorem 1
  (`\label{thm:betaflow}`, `\label{eq:mainresults}`), Footnote 1, and the $\beta = -1/2$
  convergence rate $4/T$.
* `subcrit_moment_ge_one`, `hasDerivAt_subcrit_betaSVGDFlow`, `betaSVGDFlow_subcrit_rate`,
  `betaSVGDFlow_neg_one_rate`, `tendsto_subcrit_rate_neg_one`: Remark 1 (`\label{rmk:111}`)
  subcritical convergence rates for $\beta < -1$ and $\beta = -1$ and the limit $\beta \to -1^-$.

## Source correspondence

* `iclr2023_conference.tex:228-273` (`\label{def:betaflow}`, `\label{thm:betaflow}`,
  `\label{eq:mainresults}`, Footnote 1, `\label{rmk:111}`): $\beta$-SVGD flow, Theorem 1, and
  Remark 1.
* `iclr2023_conference.tex:529-579` (`\label{apdx:lemmas}`, `\label{eq:ooo}`): proofs of
  Theorem 1 and Remark 1.
-/

public section

namespace Papers.arxiv_2210_00462

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace

/-! ### Theorem 1 ($\beta$-SVGD Convergence Rate) and Remark 1 ($\beta \le -1$) -/

section BetaSVGDRates

private lemma inner_logRatioGrad_betaSVGDFlow {d : ℕ}
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (β : ℝ) (ρ π : EuclideanSpace ℝ (Fin d) → ℝ)
    (hρ : IsSmoothProbDensity ρ) (hπ : IsSmoothProbDensity π)
    (hint : ∀ x, Integrable (fun y ↦ k x y • logRatioGrad ρ π y) (densityMeasure ρ))
    (_hint_prod : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      k p.1 p.2 * ⟪logRatioGrad ρ π p.1, logRatioGrad ρ π p.2⟫_ℝ)
      ((densityMeasure ρ).prod (densityMeasure ρ))) :
    ∫ x, (ρ x / π x) ^ β * ⟪logRatioGrad ρ π x, betaSVGDFlow k β ρ π x⟫_ℝ
      ∂(densityMeasure ρ) = -steinFisherInfo k ρ π := by
  have hpt : ∀ x,
      (ρ x / π x) ^ β * ⟪logRatioGrad ρ π x, betaSVGDFlow k β ρ π x⟫_ℝ =
      -∫ y, k x y * ⟪logRatioGrad ρ π x, logRatioGrad ρ π y⟫_ℝ ∂(densityMeasure ρ) := by
    intro x
    rw [betaSVGDFlow_def, inner_neg_right, real_inner_smul_right, mul_neg, ← mul_assoc]
    have hcancel : (ρ x / π x) ^ β * (π x / ρ x) ^ β = 1 := by
      have hpos1 : 0 < ρ x / π x := div_pos (hρ.pos x) (hπ.pos x)
      have hpos2 : 0 < π x / ρ x := div_pos (hπ.pos x) (hρ.pos x)
      rw [← Real.mul_rpow hpos1.le hpos2.le, div_mul_div_cancel₀ (hπ.pos x).ne',
        div_self (hρ.pos x).ne', Real.one_rpow]
    rw [hcancel, one_mul, kernelizedWassersteinGrad_def, ← integral_inner (hint x)]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [real_inner_smul_right]
  simp_rw [hpt, integral_neg, steinFisherInfo_def]

private lemma min_le_avg_of_continuousOn
    {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hf : ContinuousOn f (Icc 0 T)) :
    ∃ t₀ ∈ Icc 0 T, IsMinOn f (Icc 0 T) t₀ ∧
      f t₀ ≤ (1 / T) * ∫ t in (0 : ℝ)..T, f t := by
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.2 hT.le⟩ hf
  have hf_int : IntervalIntegrable f volume 0 T := hf.intervalIntegrable_of_Icc hT.le
  have hconst : ∫ _ in (0 : ℝ)..T, f t₀ = T * f t₀ := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hle : ∫ _ in (0 : ℝ)..T, f t₀ ≤ ∫ t in (0 : ℝ)..T, f t :=
    intervalIntegral.integral_mono_on hT.le intervalIntegrable_const hf_int
      fun t ht ↦ ht₀_min ht
  rw [hconst] at hle
  refine ⟨t₀, ht₀_mem, ht₀_min, ?_⟩
  rw [one_div, inv_mul_eq_div, le_div_iff₀' hT]
  exact hle

/-- Theorem 1 core differential identity (`\label{eq:ooo}`, `iclr2023_conference.tex:538-540`):
along the $\beta$-SVGD flow with $\beta > -1, \beta \ne 0$,
$\frac{d}{dt} e^{\beta D_{\beta+1}(\rho_t \mid \pi)} =
-\beta(\beta+1) I_{\mathrm{Stein}}(\rho_t \mid \pi)$. -/
theorem hasDerivAt_exp_mul_renyiDiv_betaSVGDFlow {d : ℕ}
    {k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {π : EuclideanSpace ℝ (Fin d) → ℝ}
    {a b t₀ : ℝ} {β : ℝ}
    (ht₀ : t₀ ∈ Ioo a b) (hβ_gt : -1 < β) (hβ_ne : β ≠ 0)
    (hρ_prob : ∀ t ∈ Ioo a b, IsSmoothProbDensity (ρ t))
    (hπ : IsSmoothProbDensity π)
    (hce : TauCeti.IsContinuityEquation (fun t ↦ densityMeasure (ρ t))
      (fun t ↦ betaSVGDFlow k β (ρ t) π) a b)
    (hρ_diff : ContDiffOn ℝ 1 (Function.uncurry ρ) (Ioo a b ×ˢ univ))
    (hv_diff : ContDiffOn ℝ 1 (Function.uncurry fun t ↦ betaSVGDFlow k β (ρ t) π)
      (Ioo a b ×ˢ univ))
    (hF_int : Integrable (fun x ↦ (ρ t₀ x / π x) ^ β * ρ t₀ x))
    (hdom : ∃ (s : Set ℝ) (B : EuclideanSpace ℝ (Fin d) → ℝ),
      s ∈ 𝓝 t₀ ∧ s ⊆ Ioo a b ∧ Integrable B ∧
      ∀ x, ∀ t ∈ s,
        |(β + 1) * (ρ t x / π x) ^ β * deriv (fun s ↦ ρ s x) t| ≤ B x)
    (hvec_int : Integrable (fun x ↦
      ((ρ t₀ x / π x) ^ β * ρ t₀ x) • betaSVGDFlow k β (ρ t₀) π x))
    (hdiv_int : Integrable (eucDiv (fun x ↦
      ((ρ t₀ x / π x) ^ β * ρ t₀ x) • betaSVGDFlow k β (ρ t₀) π x)))
    (hk_int : ∀ x, Integrable (fun y ↦ k x y • logRatioGrad (ρ t₀) π y)
      (densityMeasure (ρ t₀)))
    (hk_prod : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      k p.1 p.2 * ⟪logRatioGrad (ρ t₀) π p.1, logRatioGrad (ρ t₀) π p.2⟫_ℝ)
      ((densityMeasure (ρ t₀)).prod (densityMeasure (ρ t₀)))) :
    HasDerivAt
      (fun t ↦ Real.exp (β * (InformationTheory.renyiDiv (ENNReal.ofReal (β + 1))
        (densityMeasure (ρ t)) (densityMeasure π)).toReal))
      (-β * (β + 1) * steinFisherInfo k (ρ t₀) π) t₀ := by
  have hpde := isContinuityEquation_implies_pde hce
    (fun t ht x ↦ ((hρ_prob t ht).pos x).le) hρ_diff hv_diff
  have hF_int' : Integrable (fun x ↦ (ρ t₀ x / π x) ^ ((β + 1) - 1) * ρ t₀ x) := by
    simpa [add_sub_cancel_right] using hF_int
  have hdom' : ∃ (s : Set ℝ) (B : EuclideanSpace ℝ (Fin d) → ℝ),
      s ∈ 𝓝 t₀ ∧ s ⊆ Ioo a b ∧ Integrable B ∧
      ∀ x, ∀ t ∈ s,
        |(β + 1) * (ρ t x / π x) ^ ((β + 1) - 1) * deriv (fun s ↦ ρ s x) t| ≤ B x := by
    simpa [add_sub_cancel_right] using hdom
  have hI_deriv := hasDerivAt_densityMeasure_integral_rpow ht₀ hρ_prob hπ
    hρ_diff hv_diff hpde hF_int' hdom'
    (by simpa [add_sub_cancel_right] using hvec_int)
    (by simpa [add_sub_cancel_right] using hdiv_int)
  simp_rw [add_sub_cancel_right] at hI_deriv
  rw [inner_logRatioGrad_betaSVGDFlow k β (ρ t₀) π (hρ_prob t₀ ht₀) hπ hk_int hk_prod]
    at hI_deriv
  have hI_ev : ∀ᶠ t in 𝓝 t₀, Integrable (fun x ↦ (ρ t x / π x) ^ β * ρ t x) := by
    simpa [add_sub_cancel_right] using
      eventually_integrable_rpow_ratio_mul ht₀ hρ_prob hπ hρ_diff hF_int' hdom'
  have hev_eq : (fun t ↦ Real.exp (β * (InformationTheory.renyiDiv (ENNReal.ofReal (β + 1))
      (densityMeasure (ρ t)) (densityMeasure π)).toReal)) =ᶠ[𝓝 t₀]
      fun t ↦ ∫ x, (ρ t x / π x) ^ β * ρ t x := by
    filter_upwards [isOpen_Ioo.mem_nhds ht₀, hI_ev] with t ht hint
    exact exp_mul_renyiDiv_densityMeasure (hρ_prob t ht) hπ hβ_gt hβ_ne hint
  refine (hI_deriv.congr_of_eventuallyEq hev_eq).congr_deriv ?_
  ring

/-- Theorem 1 (`\beta = 0` specialization): along the $0$-SVGD flow,
$\frac{d}{dt} \mathrm{KL}(\rho_t \mid \pi) = -I_{\mathrm{Stein}}(\rho_t \mid \pi)$. -/
theorem hasDerivAt_klDiv_betaSVGDFlow {d : ℕ}
    {k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {π : EuclideanSpace ℝ (Fin d) → ℝ}
    {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo a b)
    (hρ_prob : ∀ t ∈ Ioo a b, IsSmoothProbDensity (ρ t))
    (hπ : IsSmoothProbDensity π)
    (hce : TauCeti.IsContinuityEquation (fun t ↦ densityMeasure (ρ t))
      (fun t ↦ betaSVGDFlow k 0 (ρ t) π) a b)
    (hρ_diff : ContDiffOn ℝ 1 (Function.uncurry ρ) (Ioo a b ×ˢ univ))
    (hv_diff : ContDiffOn ℝ 1 (Function.uncurry fun t ↦ betaSVGDFlow k 0 (ρ t) π)
      (Ioo a b ×ˢ univ))
    (hF_int : Integrable (fun x ↦ Real.log (ρ t₀ x / π x) * ρ t₀ x))
    (hdom : ∃ (s : Set ℝ) (B : EuclideanSpace ℝ (Fin d) → ℝ),
      s ∈ 𝓝 t₀ ∧ s ⊆ Ioo a b ∧ Integrable B ∧
      ∀ x, ∀ t ∈ s,
        |(1 + Real.log (ρ t x / π x)) * deriv (fun s ↦ ρ s x) t| ≤ B x)
    (hvec_int : Integrable (fun x ↦
      ((1 + Real.log (ρ t₀ x / π x)) * ρ t₀ x) • betaSVGDFlow k 0 (ρ t₀) π x))
    (hdiv_int : Integrable (eucDiv (fun x ↦
      ((1 + Real.log (ρ t₀ x / π x)) * ρ t₀ x) • betaSVGDFlow k 0 (ρ t₀) π x)))
    (hk_int : ∀ x, Integrable (fun y ↦ k x y • logRatioGrad (ρ t₀) π y)
      (densityMeasure (ρ t₀)))
    (hk_prod : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      k p.1 p.2 * ⟪logRatioGrad (ρ t₀) π p.1, logRatioGrad (ρ t₀) π p.2⟫_ℝ)
      ((densityMeasure (ρ t₀)).prod (densityMeasure (ρ t₀)))) :
    HasDerivAt
      (fun t ↦ (InformationTheory.klDiv (densityMeasure (ρ t)) (densityMeasure π)).toReal)
      (-steinFisherInfo k (ρ t₀) π) t₀ := by
  have hd := hasDerivAt_klDiv_continuityEq ht₀ hρ_prob hπ hce hρ_diff hv_diff
    hF_int hdom hvec_int hdiv_int
  have heq : ∫ x, ⟪logRatioGrad (ρ t₀) π x, betaSVGDFlow k 0 (ρ t₀) π x⟫_ℝ
      ∂(densityMeasure (ρ t₀)) = -steinFisherInfo k (ρ t₀) π := by
    have h0 := inner_logRatioGrad_betaSVGDFlow k 0 (ρ t₀) π (hρ_prob t₀ ht₀) hπ hk_int hk_prod
    simpa only [Real.rpow_zero, one_mul] using h0
  exact heq ▸ hd

/-- Theorem 1 (`\label{thm:betaflow}`, `\label{eq:mainresults}`, Footnote 1,
`iclr2023_conference.tex:238-260, 529-560`): time-averaged and minimum Stein Fisher information
bounds along the $\beta$-SVGD continuity equation over $[0, T]$ for $\beta > -1$, covering
$\beta > 0$, $\beta = 0$, $\beta \in (-1, 0)$, and the sharp Footnote 1 bound. -/
theorem betaSVGDFlow_steinFisher_rate {d : ℕ}
    {k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {π : EuclideanSpace ℝ (Fin d) → ℝ}
    {a b T β : ℝ} (hT : 0 < T) (hsub : Icc 0 T ⊆ Ioo a b) (hβ : -1 < β)
    (hρ_prob : ∀ t ∈ Ioo a b, IsSmoothProbDensity (ρ t))
    (hπ : IsSmoothProbDensity π)
    (hce : TauCeti.IsContinuityEquation (fun t ↦ densityMeasure (ρ t))
      (fun t ↦ betaSVGDFlow k β (ρ t) π) a b)
    (hρ_diff : ContDiffOn ℝ 1 (Function.uncurry ρ) (Ioo a b ×ˢ univ))
    (hv_diff : ContDiffOn ℝ 1 (Function.uncurry fun t ↦ betaSVGDFlow k β (ρ t) π)
      (Ioo a b ×ˢ univ))
    (hI_cont : ContinuousOn (fun t ↦ steinFisherInfo k (ρ t) π) (Icc 0 T))
    (hI_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ steinFisherInfo k (ρ t) π)
    (hk_int : ∀ t₀ ∈ Icc 0 T, ∀ x, Integrable (fun y ↦ k x y • logRatioGrad (ρ t₀) π y)
      (densityMeasure (ρ t₀)))
    (hk_prod : ∀ t₀ ∈ Icc 0 T,
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        k p.1 p.2 * ⟪logRatioGrad (ρ t₀) π p.1, logRatioGrad (ρ t₀) π p.2⟫_ℝ)
        ((densityMeasure (ρ t₀)).prod (densityMeasure (ρ t₀))))
    (hF_int_ne : 0 < β → ∀ t₀ ∈ Icc 0 T, Integrable (fun x ↦ (ρ t₀ x / π x) ^ β * ρ t₀ x))
    (hdom_ne : β ≠ 0 → ∀ t₀ ∈ Icc 0 T,
      ∃ (s : Set ℝ) (B : EuclideanSpace ℝ (Fin d) → ℝ),
        s ∈ 𝓝 t₀ ∧ s ⊆ Ioo a b ∧ Integrable B ∧
        ∀ x, ∀ t ∈ s,
          |(β + 1) * (ρ t x / π x) ^ β * deriv (fun s ↦ ρ s x) t| ≤ B x)
    (hvec_ne : β ≠ 0 → ∀ t₀ ∈ Icc 0 T, Integrable (fun x ↦
      ((ρ t₀ x / π x) ^ β * ρ t₀ x) • betaSVGDFlow k β (ρ t₀) π x))
    (hdiv_ne : β ≠ 0 → ∀ t₀ ∈ Icc 0 T, Integrable (eucDiv (fun x ↦
      ((ρ t₀ x / π x) ^ β * ρ t₀ x) • betaSVGDFlow k β (ρ t₀) π x)))
    (hF_int_zero : β = 0 → ∀ t₀ ∈ Icc 0 T,
      Integrable (fun x ↦ Real.log (ρ t₀ x / π x) * ρ t₀ x))
    (hdom_zero : β = 0 → ∀ t₀ ∈ Icc 0 T,
      ∃ (s : Set ℝ) (B : EuclideanSpace ℝ (Fin d) → ℝ),
        s ∈ 𝓝 t₀ ∧ s ⊆ Ioo a b ∧ Integrable B ∧
        ∀ x, ∀ t ∈ s,
          |(1 + Real.log (ρ t x / π x)) * deriv (fun s ↦ ρ s x) t| ≤ B x)
    (hvec_zero : β = 0 → ∀ t₀ ∈ Icc 0 T, Integrable (fun x ↦
      ((1 + Real.log (ρ t₀ x / π x)) * ρ t₀ x) • betaSVGDFlow k 0 (ρ t₀) π x))
    (hdiv_zero : β = 0 → ∀ t₀ ∈ Icc 0 T, Integrable (eucDiv (fun x ↦
      ((1 + Real.log (ρ t₀ x / π x)) * ρ t₀ x) • betaSVGDFlow k 0 (ρ t₀) π x))) :
    (∃ t₀ ∈ Icc 0 T, IsMinOn (fun t ↦ steinFisherInfo k (ρ t) π) (Icc 0 T) t₀ ∧
      steinFisherInfo k (ρ t₀) π ≤ (1 / T) * ∫ t in (0 : ℝ)..T, steinFisherInfo k (ρ t) π) ∧
    (β ≠ 0 → (1 / T) * ∫ t in (0 : ℝ)..T, steinFisherInfo k (ρ t) π ≤
      |Real.exp (β * (InformationTheory.renyiDiv (ENNReal.ofReal (β + 1))
          (densityMeasure (ρ 0)) (densityMeasure π)).toReal) -
        Real.exp (β * (InformationTheory.renyiDiv (ENNReal.ofReal (β + 1))
          (densityMeasure (ρ T)) (densityMeasure π)).toReal)| /
        (T * |β * (β + 1)|)) ∧
    (0 < β → (1 / T) * ∫ t in (0 : ℝ)..T, steinFisherInfo k (ρ t) π ≤
      Real.exp (β * (InformationTheory.renyiDiv (ENNReal.ofReal (β + 1))
        (densityMeasure (ρ 0)) (densityMeasure π)).toReal) / (T * β * (β + 1))) ∧
    (β = 0 → (1 / T) * ∫ t in (0 : ℝ)..T, steinFisherInfo k (ρ t) π ≤
      (InformationTheory.klDiv (densityMeasure (ρ 0)) (densityMeasure π)).toReal / T) ∧
    (β < 0 → (1 / T) * ∫ t in (0 : ℝ)..T, steinFisherInfo k (ρ t) π ≤
      -(1 / (T * β * (β + 1)))) := by
  have hmul_eq : β ≠ 0 → β * (β + 1) * ∫ t in (0 : ℝ)..T, steinFisherInfo k (ρ t) π =
      Real.exp (β * (InformationTheory.renyiDiv (ENNReal.ofReal (β + 1))
        (densityMeasure (ρ 0)) (densityMeasure π)).toReal) -
      Real.exp (β * (InformationTheory.renyiDiv (ENNReal.ofReal (β + 1))
        (densityMeasure (ρ T)) (densityMeasure π)).toReal) := by
    intro hβ_ne
    let Φ : ℝ → ℝ := fun t ↦ Real.exp (β * (InformationTheory.renyiDiv
      (ENNReal.ofReal (β + 1)) (densityMeasure (ρ t)) (densityMeasure π)).toReal)
    have hpt : ∀ t₀ ∈ Icc 0 T,
        HasDerivAt Φ (-β * (β + 1) * steinFisherInfo k (ρ t₀) π) t₀ := by
      intro t₀ ht₀
      have hF : Integrable (fun x ↦ (ρ t₀ x / π x) ^ β * ρ t₀ x) := by
        rcases le_or_gt β 0 with hβ_le | hβ_pos
        · exact integrable_rpow_ratio_mul_of_nonpos (hρ_prob t₀ (hsub ht₀)) hπ hβ hβ_le
        · exact hF_int_ne hβ_pos t₀ ht₀
      exact hasDerivAt_exp_mul_renyiDiv_betaSVGDFlow (hsub ht₀) hβ hβ_ne hρ_prob hπ hce
        hρ_diff hv_diff hF (hdom_ne hβ_ne t₀ ht₀) (hvec_ne hβ_ne t₀ ht₀) (hdiv_ne hβ_ne t₀ ht₀)
        (hk_int t₀ ht₀) (hk_prod t₀ ht₀)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le
      (fun t₀ ht₀ ↦ (hpt t₀ ht₀).continuousAt.continuousWithinAt)
      (fun t ht ↦ hpt t (Ioo_subset_Icc_self ht))
      (hI_cont.const_mul (-β * (β + 1)) |>.intervalIntegrable_of_Icc hT.le)
    rw [intervalIntegral.integral_const_mul] at hftc
    linarith
  refine ⟨min_le_avg_of_continuousOn hT hI_cont, ?_, ?_, ?_, ?_⟩
  · intro hβ_ne
    have hβ1_pos : 0 < β + 1 := by linarith
    have hββ1_ne : β * (β + 1) ≠ 0 := mul_ne_zero hβ_ne hβ1_pos.ne'
    have hI_nonneg_int : 0 ≤ ∫ t in (0 : ℝ)..T, steinFisherInfo k (ρ t) π :=
      intervalIntegral.integral_nonneg hT.le fun t ht ↦ hI_nonneg t ht
    have habs_eq : |β * (β + 1)| * ∫ t in (0 : ℝ)..T, steinFisherInfo k (ρ t) π =
        |Real.exp (β * (InformationTheory.renyiDiv (ENNReal.ofReal (β + 1))
            (densityMeasure (ρ 0)) (densityMeasure π)).toReal) -
          Real.exp (β * (InformationTheory.renyiDiv (ENNReal.ofReal (β + 1))
            (densityMeasure (ρ T)) (densityMeasure π)).toReal)| := by
      rw [← abs_of_nonneg hI_nonneg_int, ← abs_mul, hmul_eq hβ_ne]
    rw [one_div, inv_mul_eq_div, div_le_div_iff₀ hT (mul_pos hT (abs_pos.2 hββ1_ne))]
    nlinarith [habs_eq]
  · intro hβ_pos
    set D0 := Real.exp (β * (InformationTheory.renyiDiv (ENNReal.ofReal (β + 1))
      (densityMeasure (ρ 0)) (densityMeasure π)).toReal)
    have hDT_pos : 0 < Real.exp (β * (InformationTheory.renyiDiv (ENNReal.ofReal (β + 1))
      (densityMeasure (ρ T)) (densityMeasure π)).toReal) := Real.exp_pos _
    have hβ1_pos : 0 < β + 1 := by linarith
    have hmul : β * (β + 1) * ∫ t in (0 : ℝ)..T, steinFisherInfo k (ρ t) π ≤ D0 := by
      linarith [hmul_eq hβ_pos.ne']
    rw [one_div, inv_mul_eq_div, div_le_iff₀ hT, show (D0 / (T * β * (β + 1))) * T =
        D0 / (β * (β + 1)) by field_simp [hT.ne', hβ_pos.ne', hβ1_pos.ne'],
      le_div_iff₀' (mul_pos hβ_pos hβ1_pos)]
    exact hmul
  · intro hβ_zero
    subst hβ_zero
    let Ψ : ℝ → ℝ := fun t ↦
      (InformationTheory.klDiv (densityMeasure (ρ t)) (densityMeasure π)).toReal
    have hpt : ∀ t₀ ∈ Icc 0 T, HasDerivAt Ψ (-steinFisherInfo k (ρ t₀) π) t₀ := fun t₀ ht₀ ↦
      hasDerivAt_klDiv_betaSVGDFlow (hsub ht₀) hρ_prob hπ hce hρ_diff hv_diff
        (hF_int_zero rfl t₀ ht₀) (hdom_zero rfl t₀ ht₀) (hvec_zero rfl t₀ ht₀)
        (hdiv_zero rfl t₀ ht₀) (hk_int t₀ ht₀) (hk_prod t₀ ht₀)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le
      (fun t₀ ht₀ ↦ (hpt t₀ ht₀).continuousAt.continuousWithinAt)
      (fun t ht ↦ hpt t (Ioo_subset_Icc_self ht))
      (hI_cont.neg.intervalIntegrable_of_Icc hT.le)
    rw [intervalIntegral.integral_neg] at hftc
    have hKL_T : 0 ≤ (InformationTheory.klDiv (densityMeasure (ρ T))
        (densityMeasure π)).toReal := ENNReal.toReal_nonneg
    have hint_le : ∫ t in (0 : ℝ)..T, steinFisherInfo k (ρ t) π ≤
        (InformationTheory.klDiv (densityMeasure (ρ 0)) (densityMeasure π)).toReal := by
      linarith
    rw [one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hint_le hT.le
  · intro hβ_neg
    have hDT_le1 : Real.exp (β * (InformationTheory.renyiDiv (ENNReal.ofReal (β + 1))
        (densityMeasure (ρ T)) (densityMeasure π)).toReal) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg hβ_neg.le ENNReal.toReal_nonneg
    have hD0_pos : 0 < Real.exp (β * (InformationTheory.renyiDiv (ENNReal.ofReal (β + 1))
      (densityMeasure (ρ 0)) (densityMeasure π)).toReal) := Real.exp_pos _
    have hβ1_pos : 0 < β + 1 := by linarith
    have hpos_coef : 0 < -(β * (β + 1)) := by nlinarith
    have hmul : -(β * (β + 1)) * ∫ t in (0 : ℝ)..T, steinFisherInfo k (ρ t) π ≤ 1 := by
      linarith [hmul_eq hβ_neg.ne]
    rw [one_div, inv_mul_eq_div, div_le_iff₀ hT]
    have hdiv_le := div_le_div_of_nonneg_right hmul hpos_coef.le
    rw [mul_div_cancel_left₀ _ hpos_coef.ne'] at hdiv_le
    refine hdiv_le.trans_eq ?_
    field_simp [hT.ne', hβ_neg.ne, hβ1_pos.ne']

/-- Specialization of Theorem 1 to $\beta = -1/2$ (`iclr2023_conference.tex:257-260`):
$\min_{t \in [0, T]} I_{\mathrm{Stein}}(\rho_t \mid \pi) \le
\frac{1}{T}\int_0^T I_{\mathrm{Stein}}(\rho_t \mid \pi)\, dt \le \frac{4}{T}$. -/
theorem betaSVGDFlow_neg_half_rate {d : ℕ}
    {k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {π : EuclideanSpace ℝ (Fin d) → ℝ}
    {a b T : ℝ} (hT : 0 < T) (hsub : Icc 0 T ⊆ Ioo a b)
    (hρ_prob : ∀ t ∈ Ioo a b, IsSmoothProbDensity (ρ t))
    (hπ : IsSmoothProbDensity π)
    (hce : TauCeti.IsContinuityEquation (fun t ↦ densityMeasure (ρ t))
      (fun t ↦ betaSVGDFlow k (-(1 / 2 : ℝ)) (ρ t) π) a b)
    (hρ_diff : ContDiffOn ℝ 1 (Function.uncurry ρ) (Ioo a b ×ˢ univ))
    (hv_diff : ContDiffOn ℝ 1 (Function.uncurry fun t ↦ betaSVGDFlow k (-(1 / 2 : ℝ)) (ρ t) π)
      (Ioo a b ×ˢ univ))
    (hI_cont : ContinuousOn (fun t ↦ steinFisherInfo k (ρ t) π) (Icc 0 T))
    (hI_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ steinFisherInfo k (ρ t) π)
    (hk_int : ∀ t₀ ∈ Icc 0 T, ∀ x, Integrable (fun y ↦ k x y • logRatioGrad (ρ t₀) π y)
      (densityMeasure (ρ t₀)))
    (hk_prod : ∀ t₀ ∈ Icc 0 T,
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        k p.1 p.2 * ⟪logRatioGrad (ρ t₀) π p.1, logRatioGrad (ρ t₀) π p.2⟫_ℝ)
        ((densityMeasure (ρ t₀)).prod (densityMeasure (ρ t₀))))
    (hdom : ∀ t₀ ∈ Icc 0 T, ∃ (s : Set ℝ) (B : EuclideanSpace ℝ (Fin d) → ℝ),
      s ∈ 𝓝 t₀ ∧ s ⊆ Ioo a b ∧ Integrable B ∧
      ∀ x, ∀ t ∈ s,
        |(1 / 2 : ℝ) * (ρ t x / π x) ^ (-(1 / 2 : ℝ)) * deriv (fun s ↦ ρ s x) t| ≤ B x)
    (hvec_int : ∀ t₀ ∈ Icc 0 T, Integrable (fun x ↦
      ((ρ t₀ x / π x) ^ (-(1 / 2 : ℝ)) * ρ t₀ x) • betaSVGDFlow k (-(1 / 2 : ℝ)) (ρ t₀) π x))
    (hdiv_int : ∀ t₀ ∈ Icc 0 T, Integrable (eucDiv (fun x ↦
      ((ρ t₀ x / π x) ^ (-(1 / 2 : ℝ)) * ρ t₀ x) •
        betaSVGDFlow k (-(1 / 2 : ℝ)) (ρ t₀) π x))) :
    (∃ t₀ ∈ Icc 0 T, IsMinOn (fun t ↦ steinFisherInfo k (ρ t) π) (Icc 0 T) t₀ ∧
      steinFisherInfo k (ρ t₀) π ≤ 4 / T) ∧
    (1 / T) * ∫ t in (0 : ℝ)..T, steinFisherInfo k (ρ t) π ≤ 4 / T := by
  have hrate := betaSVGDFlow_steinFisher_rate (k := k) (ρ := ρ) (π := π) hT hsub
    (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)) hρ_prob hπ hce hρ_diff hv_diff hI_cont hI_nonneg
    hk_int hk_prod (fun h ↦ by norm_num at h)
    (fun _ t₀ ht₀ ↦ by
      obtain ⟨s, B, hs, hsub_s, hB, hle⟩ := hdom t₀ ht₀
      exact ⟨s, B, hs, hsub_s, hB, fun x t ht ↦ by
        rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]; exact hle x t ht⟩)
    (fun _ ↦ hvec_int) (fun _ ↦ hdiv_int)
    (fun h ↦ by norm_num at h) (fun h ↦ by norm_num at h)
    (fun h ↦ by norm_num at h) (fun h ↦ by norm_num at h)
  obtain ⟨⟨t₀, ht₀_mem, ht₀_min, havg⟩, _, _, _, hneg⟩ := hrate
  have h4 : -(1 / (T * -(1 / 2 : ℝ) * (-(1 / 2 : ℝ) + 1))) = 4 / T := by
    field_simp [hT.ne']; norm_num
  have havg4 : (1 / T) * ∫ t in (0 : ℝ)..T, steinFisherInfo k (ρ t) π ≤ 4 / T :=
    (hneg (by norm_num)).trans_eq h4
  exact ⟨⟨t₀, ht₀_mem, ht₀_min, havg.trans havg4⟩, havg4⟩

/-- Jensen lower bound for Remark 1 ($\beta < -1$): for smooth probability densities $\rho, \pi$
with $\int (\pi/\rho)^{-\beta} \rho < \infty$, convexity of $s \mapsto s^{-\beta}$ on
$[0, \infty)$ gives $1 \le \int (\pi/\rho)^{-\beta}\, d\rho$. -/
theorem subcrit_moment_ge_one {d : ℕ}
    {ρ π : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}
    (hβ : β < -1) (hρ : IsSmoothProbDensity ρ) (hπ : IsSmoothProbDensity π)
    (hint : Integrable (fun x ↦ (π x / ρ x) ^ (-β) * ρ x)) :
    1 ≤ ∫ x, (π x / ρ x) ^ (-β) ∂(densityMeasure ρ) := by
  have := hρ.isProbabilityMeasure
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ π x / ρ x
  have hf_mem : ∀ᵐ x ∂(densityMeasure ρ), f x ∈ Set.Ici (0 : ℝ) :=
    ae_of_all _ fun x ↦ (div_pos (hπ.pos x) (hρ.pos x)).le
  have hf_int : Integrable f (densityMeasure ρ) := by
    rw [integrable_densityMeasure_iff hρ.measurable (fun x ↦ (hρ.pos x).le)]
    refine hπ.integrable.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only [f]
    rw [smul_eq_mul, mul_div_cancel₀ _ (hρ.pos x).ne']
  have hf_exp : ∫ x, f x ∂(densityMeasure ρ) = 1 := by
    rw [integral_densityMeasure hρ.measurable (fun x ↦ (hρ.pos x).le)]
    refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans hπ.integral_eq_one
    dsimp only [f]
    rw [smul_eq_mul, mul_div_cancel₀ _ (hρ.pos x).ne']
  have hpow_int : Integrable (fun x ↦ f x ^ (-β)) (densityMeasure ρ) := by
    rw [integrable_densityMeasure_iff hρ.measurable (fun x ↦ (hρ.pos x).le)]
    refine hint.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only [f]
    rw [smul_eq_mul, mul_comm]
  have hconv : ConvexOn ℝ (Set.Ici 0) (fun s : ℝ ↦ s ^ (-β)) := convexOn_rpow (by linarith)
  have hcont : ContinuousOn (fun s : ℝ ↦ s ^ (-β)) (Set.Ici 0) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)
  have hj := hconv.map_integral_le hcont isClosed_Ici hf_mem hf_int hpow_int
  rw [hf_exp, Real.one_rpow] at hj
  exact hj

/-- Remark 1 (`\label{rmk:111}`, `iclr2023_conference.tex:563-566`): subcritical exponential
moment derivative for $\beta < -1$:
$\frac{d}{dt} \int (\pi/\rho_t)^{-\beta}\, d\rho_t =
-\beta(\beta+1) I_{\mathrm{Stein}}(\rho_t \mid \pi)$. -/
theorem hasDerivAt_subcrit_betaSVGDFlow {d : ℕ}
    {k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {π : EuclideanSpace ℝ (Fin d) → ℝ}
    {a b t₀ : ℝ} {β : ℝ}
    (ht₀ : t₀ ∈ Ioo a b) (_hβ : β < -1)
    (hρ_prob : ∀ t ∈ Ioo a b, IsSmoothProbDensity (ρ t))
    (hπ : IsSmoothProbDensity π)
    (hce : TauCeti.IsContinuityEquation (fun t ↦ densityMeasure (ρ t))
      (fun t ↦ betaSVGDFlow k β (ρ t) π) a b)
    (hρ_diff : ContDiffOn ℝ 1 (Function.uncurry ρ) (Ioo a b ×ˢ univ))
    (hv_diff : ContDiffOn ℝ 1 (Function.uncurry fun t ↦ betaSVGDFlow k β (ρ t) π)
      (Ioo a b ×ˢ univ))
    (hF_int : Integrable (fun x ↦ (π x / ρ t₀ x) ^ (-β) * ρ t₀ x))
    (hdom : ∃ (s : Set ℝ) (B : EuclideanSpace ℝ (Fin d) → ℝ),
      s ∈ 𝓝 t₀ ∧ s ⊆ Ioo a b ∧ Integrable B ∧
      ∀ x, ∀ t ∈ s,
        |(β + 1) * (ρ t x / π x) ^ β * deriv (fun s ↦ ρ s x) t| ≤ B x)
    (hvec_int : Integrable (fun x ↦
      ((ρ t₀ x / π x) ^ β * ρ t₀ x) • betaSVGDFlow k β (ρ t₀) π x))
    (hdiv_int : Integrable (eucDiv (fun x ↦
      ((ρ t₀ x / π x) ^ β * ρ t₀ x) • betaSVGDFlow k β (ρ t₀) π x)))
    (hk_int : ∀ x, Integrable (fun y ↦ k x y • logRatioGrad (ρ t₀) π y)
      (densityMeasure (ρ t₀)))
    (hk_prod : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      k p.1 p.2 * ⟪logRatioGrad (ρ t₀) π p.1, logRatioGrad (ρ t₀) π p.2⟫_ℝ)
      ((densityMeasure (ρ t₀)).prod (densityMeasure (ρ t₀)))) :
    HasDerivAt
      (fun t ↦ ∫ x, (π x / ρ t x) ^ (-β) ∂(densityMeasure (ρ t)))
      (-β * (β + 1) * steinFisherInfo k (ρ t₀) π) t₀ := by
  have hpde := isContinuityEquation_implies_pde hce
    (fun t ht x ↦ ((hρ_prob t ht).pos x).le) hρ_diff hv_diff
  have hF_t0 : Integrable (fun x ↦ (ρ t₀ x / π x) ^ ((β + 1) - 1) * ρ t₀ x) := by
    rw [add_sub_cancel_right]
    refine hF_int.congr (ae_of_all _ fun x ↦ ?_)
    have hρt₀ := hρ_prob t₀ ht₀
    dsimp only
    rw [Real.rpow_neg (div_pos (hπ.pos x) (hρt₀.pos x)).le,
      ← Real.inv_rpow (div_pos (hπ.pos x) (hρt₀.pos x)).le, inv_div]
  have hI_deriv := hasDerivAt_densityMeasure_integral_rpow ht₀ hρ_prob hπ
    hρ_diff hv_diff hpde hF_t0
    (by simpa [add_sub_cancel_right] using hdom)
    (by simpa [add_sub_cancel_right] using hvec_int)
    (by simpa [add_sub_cancel_right] using hdiv_int)
  simp_rw [add_sub_cancel_right] at hI_deriv
  rw [inner_logRatioGrad_betaSVGDFlow k β (ρ t₀) π (hρ_prob t₀ ht₀) hπ hk_int hk_prod]
    at hI_deriv
  have hev_eq : (fun t ↦ ∫ x, (π x / ρ t x) ^ (-β) ∂(densityMeasure (ρ t))) =ᶠ[𝓝 t₀]
      fun t ↦ ∫ x, (ρ t x / π x) ^ β * ρ t x := by
    filter_upwards [isOpen_Ioo.mem_nhds ht₀] with t ht
    have hρt := hρ_prob t ht
    rw [integral_densityMeasure hρt.measurable (fun x ↦ (hρt.pos x).le)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [smul_eq_mul, Real.rpow_neg (div_pos (hπ.pos x) (hρt.pos x)).le,
      ← Real.inv_rpow (div_pos (hπ.pos x) (hρt.pos x)).le, inv_div, mul_comm]
  refine (hI_deriv.congr_of_eventuallyEq hev_eq).congr_deriv ?_
  ring

/-- Remark 1 (`\label{rmk:111}`, `iclr2023_conference.tex:267-273, 561-579`): subcritical
convergence rate for $\beta < -1$ along the $\beta$-SVGD continuity equation, proving both the
sharp bound $(e^{(-\beta - 1) D_{-\beta}(\pi \mid \rho_0)} - 1) / |T \beta (\beta + 1)|$ and
the printed bound $e^{(-\beta - 1) D_{-\beta}(\pi \mid \rho_0)} / |T \beta (\beta + 1)|$. -/
theorem betaSVGDFlow_subcrit_rate {d : ℕ}
    {k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {π : EuclideanSpace ℝ (Fin d) → ℝ}
    {a b T β : ℝ} (hT : 0 < T) (hsub : Icc 0 T ⊆ Ioo a b) (hβ : β < -1)
    (hρ_prob : ∀ t ∈ Ioo a b, IsSmoothProbDensity (ρ t))
    (hπ : IsSmoothProbDensity π)
    (hce : TauCeti.IsContinuityEquation (fun t ↦ densityMeasure (ρ t))
      (fun t ↦ betaSVGDFlow k β (ρ t) π) a b)
    (hρ_diff : ContDiffOn ℝ 1 (Function.uncurry ρ) (Ioo a b ×ˢ univ))
    (hv_diff : ContDiffOn ℝ 1 (Function.uncurry fun t ↦ betaSVGDFlow k β (ρ t) π)
      (Ioo a b ×ˢ univ))
    (hI_cont : ContinuousOn (fun t ↦ steinFisherInfo k (ρ t) π) (Icc 0 T))
    (hF_int : ∀ t₀ ∈ Icc 0 T, Integrable (fun x ↦ (π x / ρ t₀ x) ^ (-β) * ρ t₀ x))
    (hdom : ∀ t₀ ∈ Icc 0 T, ∃ (s : Set ℝ) (B : EuclideanSpace ℝ (Fin d) → ℝ),
      s ∈ 𝓝 t₀ ∧ s ⊆ Ioo a b ∧ Integrable B ∧
      ∀ x, ∀ t ∈ s,
        |(β + 1) * (ρ t x / π x) ^ β * deriv (fun s ↦ ρ s x) t| ≤ B x)
    (hvec_int : ∀ t₀ ∈ Icc 0 T, Integrable (fun x ↦
      ((ρ t₀ x / π x) ^ β * ρ t₀ x) • betaSVGDFlow k β (ρ t₀) π x))
    (hdiv_int : ∀ t₀ ∈ Icc 0 T, Integrable (eucDiv (fun x ↦
      ((ρ t₀ x / π x) ^ β * ρ t₀ x) • betaSVGDFlow k β (ρ t₀) π x)))
    (hk_int : ∀ t₀ ∈ Icc 0 T, ∀ x, Integrable (fun y ↦ k x y • logRatioGrad (ρ t₀) π y)
      (densityMeasure (ρ t₀)))
    (hk_prod : ∀ t₀ ∈ Icc 0 T,
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        k p.1 p.2 * ⟪logRatioGrad (ρ t₀) π p.1, logRatioGrad (ρ t₀) π p.2⟫_ℝ)
        ((densityMeasure (ρ t₀)).prod (densityMeasure (ρ t₀)))) :
    (∃ t₀ ∈ Icc 0 T, IsMinOn (fun t ↦ steinFisherInfo k (ρ t) π) (Icc 0 T) t₀ ∧
      steinFisherInfo k (ρ t₀) π ≤
        (Real.exp ((-β - 1) * (InformationTheory.renyiDiv (ENNReal.ofReal (-β))
          (densityMeasure π) (densityMeasure (ρ 0))).toReal) - 1) / |T * β * (β + 1)| ∧
      steinFisherInfo k (ρ t₀) π ≤
        Real.exp ((-β - 1) * (InformationTheory.renyiDiv (ENNReal.ofReal (-β))
          (densityMeasure π) (densityMeasure (ρ 0))).toReal) / |T * β * (β + 1)|) ∧
    (1 / T) * ∫ t in (0 : ℝ)..T, steinFisherInfo k (ρ t) π ≤
      (Real.exp ((-β - 1) * (InformationTheory.renyiDiv (ENNReal.ofReal (-β))
        (densityMeasure π) (densityMeasure (ρ 0))).toReal) - 1) / |T * β * (β + 1)| ∧
    (1 / T) * ∫ t in (0 : ℝ)..T, steinFisherInfo k (ρ t) π ≤
      Real.exp ((-β - 1) * (InformationTheory.renyiDiv (ENNReal.ofReal (-β))
        (densityMeasure π) (densityMeasure (ρ 0))).toReal) / |T * β * (β + 1)| := by
  let Φ : ℝ → ℝ := fun t ↦ ∫ x, (π x / ρ t x) ^ (-β) ∂(densityMeasure (ρ t))
  have hΦ_pt : ∀ t₀ ∈ Icc 0 T,
      HasDerivAt Φ (-β * (β + 1) * steinFisherInfo k (ρ t₀) π) t₀ := fun t₀ ht₀ ↦
    hasDerivAt_subcrit_betaSVGDFlow (hsub ht₀) hβ hρ_prob hπ hce hρ_diff hv_diff
      (hF_int t₀ ht₀) (hdom t₀ ht₀) (hvec_int t₀ ht₀) (hdiv_int t₀ ht₀)
      (hk_int t₀ ht₀) (hk_prod t₀ ht₀)
  obtain ⟨t₀, ht₀_mem, ht₀_min, havg_ge⟩ := min_le_avg_of_continuousOn hT hI_cont
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le
    (fun t₀ ht₀ ↦ (hΦ_pt t₀ ht₀).continuousAt.continuousWithinAt)
    (fun t ht ↦ hΦ_pt t (Ioo_subset_Icc_self ht))
    (hI_cont.const_mul (-β * (β + 1)) |>.intervalIntegrable_of_Icc hT.le)
  rw [intervalIntegral.integral_const_mul] at hftc
  have hρ0 := hρ_prob 0 (hsub (left_mem_Icc.2 hT.le))
  have hρT := hρ_prob T (hsub (right_mem_Icc.2 hT.le))
  have hΦT_ge : 1 ≤ Φ T := subcrit_moment_ge_one hβ hρT hπ (hF_int T (right_mem_Icc.2 hT.le))
  have hpt0 : ∀ x, (π x / ρ 0 x) ^ (-β) * ρ 0 x = (π x / ρ 0 x) ^ (-β - 1) * π x := by
    intro x
    conv_lhs =>
      rw [show -β = (-β - 1) + 1 by ring,
        Real.rpow_add (div_pos (hπ.pos x) (hρ0.pos x)), Real.rpow_one]
    field_simp [(hρ0.pos x).ne', (hπ.pos x).ne']
  have hint0 : Integrable (fun x ↦ (π x / ρ 0 x) ^ (-β - 1) * π x) :=
    (hF_int 0 (left_mem_Icc.2 hT.le)).congr (ae_of_all _ hpt0)
  have hΦ0_eq : Φ 0 =
      Real.exp ((-β - 1) * (InformationTheory.renyiDiv (ENNReal.ofReal (-β))
        (densityMeasure π) (densityMeasure (ρ 0))).toReal) := by
    have heq_m : Φ 0 = ∫ x, (π x / ρ 0 x) ^ (-β - 1) * π x := by
      dsimp only [Φ]
      rw [integral_densityMeasure hρ0.measurable (fun x ↦ (hρ0.pos x).le)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only; rw [smul_eq_mul, mul_comm, hpt0 x]
    rw [heq_m, show ENNReal.ofReal (-β) = ENNReal.ofReal ((-β - 1) + 1) by ring_nf]
    exact (exp_mul_renyiDiv_densityMeasure hπ hρ0 (by linarith) (by linarith) hint0).symm
  have hneg_pos : 0 < β * (β + 1) := by nlinarith
  have hmul_le : β * (β + 1) * ∫ t in (0 : ℝ)..T, steinFisherInfo k (ρ t) π ≤
      Real.exp ((-β - 1) * (InformationTheory.renyiDiv (ENNReal.ofReal (-β))
        (densityMeasure π) (densityMeasure (ρ 0))).toReal) - 1 := by
    linarith [hΦ0_eq, hΦT_ge]
  have habs_eq : |T * β * (β + 1)| = T * (β * (β + 1)) := by
    have hpos : 0 < T * (β * (β + 1)) := mul_pos hT hneg_pos
    rw [mul_assoc, abs_of_pos hpos]
  have hsharp : (1 / T) * ∫ t in (0 : ℝ)..T, steinFisherInfo k (ρ t) π ≤
      (Real.exp ((-β - 1) * (InformationTheory.renyiDiv (ENNReal.ofReal (-β))
        (densityMeasure π) (densityMeasure (ρ 0))).toReal) - 1) / |T * β * (β + 1)| := by
    rw [one_div, inv_mul_eq_div, div_le_div_iff₀ hT (abs_pos.2 (mul_ne_zero (mul_ne_zero hT.ne'
      (by linarith)) (by linarith))), habs_eq]
    nlinarith
  have hprinted : (1 / T) * ∫ t in (0 : ℝ)..T, steinFisherInfo k (ρ t) π ≤
      Real.exp ((-β - 1) * (InformationTheory.renyiDiv (ENNReal.ofReal (-β))
        (densityMeasure π) (densityMeasure (ρ 0))).toReal) / |T * β * (β + 1)| :=
    hsharp.trans (div_le_div_of_nonneg_right (by linarith) (abs_nonneg _))
  exact ⟨⟨t₀, ht₀_mem, ht₀_min, havg_ge.trans hsharp, havg_ge.trans hprinted⟩, hsharp, hprinted⟩

private lemma hasDerivAt_revKlDiv_betaSVGDFlow {d : ℕ}
    {k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {π : EuclideanSpace ℝ (Fin d) → ℝ}
    {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo a b)
    (hρ_prob : ∀ t ∈ Ioo a b, IsSmoothProbDensity (ρ t))
    (hπ : IsSmoothProbDensity π)
    (hce : TauCeti.IsContinuityEquation (fun t ↦ densityMeasure (ρ t))
      (fun t ↦ betaSVGDFlow k (-1) (ρ t) π) a b)
    (hρ_diff : ContDiffOn ℝ 1 (Function.uncurry ρ) (Ioo a b ×ˢ univ))
    (hv_diff : ContDiffOn ℝ 1 (Function.uncurry fun t ↦ betaSVGDFlow k (-1) (ρ t) π)
      (Ioo a b ×ˢ univ))
    (hF_int : Integrable (fun x ↦ Real.log (π x / ρ t₀ x) * π x))
    (hdom : ∃ (s : Set ℝ) (B : EuclideanSpace ℝ (Fin d) → ℝ),
      s ∈ 𝓝 t₀ ∧ s ⊆ Ioo a b ∧ Integrable B ∧
      ∀ x, ∀ t ∈ s, |-(π x / ρ t x) * deriv (fun s ↦ ρ s x) t| ≤ B x)
    (hvec_int : Integrable (fun x ↦ π x • betaSVGDFlow k (-1) (ρ t₀) π x))
    (hdiv_int : Integrable (eucDiv (fun x ↦ π x • betaSVGDFlow k (-1) (ρ t₀) π x)))
    (hk_int : ∀ x, Integrable (fun y ↦ k x y • logRatioGrad (ρ t₀) π y)
      (densityMeasure (ρ t₀)))
    (_hk_prod : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      k p.1 p.2 * ⟪logRatioGrad (ρ t₀) π p.1, logRatioGrad (ρ t₀) π p.2⟫_ℝ)
      ((densityMeasure (ρ t₀)).prod (densityMeasure (ρ t₀)))) :
    HasDerivAt
      (fun t ↦ (InformationTheory.klDiv (densityMeasure π) (densityMeasure (ρ t))).toReal)
      (-steinFisherInfo k (ρ t₀) π) t₀ := by
  have hd := hasDerivAt_revKlDiv_continuityEq ht₀ hρ_prob hπ hce hρ_diff hv_diff
    hF_int hdom hvec_int hdiv_int
  have hρt₀ := hρ_prob t₀ ht₀
  have hgrad_eq : ∀ x,
      -gradient (fun y ↦ π y / ρ t₀ y) x = (π x / ρ t₀ x) • logRatioGrad (ρ t₀) π x := by
    intro x
    have hq_d : DifferentiableAt ℝ (fun y ↦ π y / ρ t₀ y) x :=
      (hπ.contDiff.div hρt₀.contDiff fun y ↦ (hρt₀.pos y).ne').differentiable one_ne_zero x
    have hq_pos : 0 < π x / ρ t₀ x := div_pos (hπ.pos x) (hρt₀.pos x)
    have hlog_q : HasGradientAt (fun y ↦ Real.log (π y / ρ t₀ y))
        ((π x / ρ t₀ x)⁻¹ • gradient (fun y ↦ π y / ρ t₀ y) x) x :=
      HasDerivAt.comp_hasGradientAt (g := fun y ↦ π y / ρ t₀ y)
        (Real.hasDerivAt_log hq_pos.ne') hq_d.hasGradientAt
    have hlog_eq : (fun y ↦ Real.log (π y / ρ t₀ y)) = fun y ↦ -Real.log (ρ t₀ y / π y) := by
      ext y; rw [← inv_div (ρ t₀ y) (π y), Real.log_inv]
    have hlog_g : gradient (fun y ↦ Real.log (π y / ρ t₀ y)) x = -logRatioGrad (ρ t₀) π x := by
      rw [hlog_eq]
      change gradient (-(fun y ↦ Real.log (ρ t₀ y / π y))) x = _
      rw [TauCeti.gradient_neg, logRatioGrad_def]
    have hsm := congrArg (fun v ↦ (π x / ρ t₀ x) • v) ((hlog_q.gradient).symm.trans hlog_g)
    rw [smul_smul, mul_inv_cancel₀ hq_pos.ne', one_smul, smul_neg] at hsm
    rw [hsm, neg_neg]
  have hpt : ∀ x,
      ⟪-gradient (fun y ↦ π y / ρ t₀ y) x, betaSVGDFlow k (-1) (ρ t₀) π x⟫_ℝ =
      -∫ y, k x y * ⟪logRatioGrad (ρ t₀) π x, logRatioGrad (ρ t₀) π y⟫_ℝ
        ∂(densityMeasure (ρ t₀)) := by
    intro x
    rw [hgrad_eq x, betaSVGDFlow_def, inner_neg_right, real_inner_smul_left,
      real_inner_smul_right, Real.rpow_neg_one, inv_div, ← mul_assoc,
      div_mul_div_cancel₀ (hρt₀.pos x).ne', div_self (hπ.pos x).ne',
      one_mul, kernelizedWassersteinGrad_def, ← integral_inner (hk_int x)]
    congr 1; refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only; rw [real_inner_smul_right]
  have heq : ∫ x, ⟪-gradient (fun y ↦ π y / ρ t₀ y) x, betaSVGDFlow k (-1) (ρ t₀) π x⟫_ℝ
      ∂(densityMeasure (ρ t₀)) = -steinFisherInfo k (ρ t₀) π := by
    simp_rw [hpt, integral_neg, steinFisherInfo_def]
  exact heq ▸ hd

/-- Remark 1 boundary rate at $\beta = -1$ (reversed KL divergence along the $(-1)$-SVGD
continuity equation):
$\min_{t \in [0, T]} I_{\mathrm{Stein}}(\rho_t \mid \pi) \le
\frac{1}{T}\int_0^T I_{\mathrm{Stein}}(\rho_t \mid \pi)\, dt \le
\frac{\mathrm{KL}(\pi \mid \rho_0)}{T}$
(`iclr2023_conference.tex:272`). -/
theorem betaSVGDFlow_neg_one_rate {d : ℕ}
    {k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {π : EuclideanSpace ℝ (Fin d) → ℝ}
    {a b T : ℝ} (hT : 0 < T) (hsub : Icc 0 T ⊆ Ioo a b)
    (hρ_prob : ∀ t ∈ Ioo a b, IsSmoothProbDensity (ρ t))
    (hπ : IsSmoothProbDensity π)
    (hce : TauCeti.IsContinuityEquation (fun t ↦ densityMeasure (ρ t))
      (fun t ↦ betaSVGDFlow k (-1) (ρ t) π) a b)
    (hρ_diff : ContDiffOn ℝ 1 (Function.uncurry ρ) (Ioo a b ×ˢ univ))
    (hv_diff : ContDiffOn ℝ 1 (Function.uncurry fun t ↦ betaSVGDFlow k (-1) (ρ t) π)
      (Ioo a b ×ˢ univ))
    (hI_cont : ContinuousOn (fun t ↦ steinFisherInfo k (ρ t) π) (Icc 0 T))
    (hF_int : ∀ t₀ ∈ Icc 0 T, Integrable (fun x ↦ Real.log (π x / ρ t₀ x) * π x))
    (hdom : ∀ t₀ ∈ Icc 0 T, ∃ (s : Set ℝ) (B : EuclideanSpace ℝ (Fin d) → ℝ),
      s ∈ 𝓝 t₀ ∧ s ⊆ Ioo a b ∧ Integrable B ∧
      ∀ x, ∀ t ∈ s, |-(π x / ρ t x) * deriv (fun s ↦ ρ s x) t| ≤ B x)
    (hvec_int : ∀ t₀ ∈ Icc 0 T, Integrable (fun x ↦ π x • betaSVGDFlow k (-1) (ρ t₀) π x))
    (hdiv_int : ∀ t₀ ∈ Icc 0 T,
      Integrable (eucDiv (fun x ↦ π x • betaSVGDFlow k (-1) (ρ t₀) π x)))
    (hk_int : ∀ t₀ ∈ Icc 0 T, ∀ x, Integrable (fun y ↦ k x y • logRatioGrad (ρ t₀) π y)
      (densityMeasure (ρ t₀)))
    (hk_prod : ∀ t₀ ∈ Icc 0 T,
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        k p.1 p.2 * ⟪logRatioGrad (ρ t₀) π p.1, logRatioGrad (ρ t₀) π p.2⟫_ℝ)
        ((densityMeasure (ρ t₀)).prod (densityMeasure (ρ t₀)))) :
    (∃ t₀ ∈ Icc 0 T, IsMinOn (fun t ↦ steinFisherInfo k (ρ t) π) (Icc 0 T) t₀ ∧
      steinFisherInfo k (ρ t₀) π ≤
        (InformationTheory.klDiv (densityMeasure π) (densityMeasure (ρ 0))).toReal / T) ∧
    (1 / T) * ∫ t in (0 : ℝ)..T, steinFisherInfo k (ρ t) π ≤
      (InformationTheory.klDiv (densityMeasure π) (densityMeasure (ρ 0))).toReal / T := by
  let Ψ : ℝ → ℝ := fun t ↦
    (InformationTheory.klDiv (densityMeasure π) (densityMeasure (ρ t))).toReal
  have hΨ_pt : ∀ t₀ ∈ Icc 0 T, HasDerivAt Ψ (-steinFisherInfo k (ρ t₀) π) t₀ := fun t₀ ht₀ ↦
    hasDerivAt_revKlDiv_betaSVGDFlow (hsub ht₀) hρ_prob hπ hce hρ_diff hv_diff
      (hF_int t₀ ht₀) (hdom t₀ ht₀) (hvec_int t₀ ht₀) (hdiv_int t₀ ht₀)
      (hk_int t₀ ht₀) (hk_prod t₀ ht₀)
  obtain ⟨t₀, ht₀_mem, ht₀_min, havg_ge⟩ := min_le_avg_of_continuousOn hT hI_cont
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le
    (fun t₀ ht₀ ↦ (hΨ_pt t₀ ht₀).continuousAt.continuousWithinAt)
    (fun t ht ↦ hΨ_pt t (Ioo_subset_Icc_self ht))
    (hI_cont.neg.intervalIntegrable_of_Icc hT.le)
  rw [intervalIntegral.integral_neg] at hftc
  have hKL_T : 0 ≤ (InformationTheory.klDiv (densityMeasure π) (densityMeasure (ρ T))).toReal :=
    ENNReal.toReal_nonneg
  have hrate : (1 / T) * ∫ t in (0 : ℝ)..T, steinFisherInfo k (ρ t) π ≤
      (InformationTheory.klDiv (densityMeasure π) (densityMeasure (ρ 0))).toReal / T := by
    rw [one_div, inv_mul_eq_div]; exact div_le_div_of_nonneg_right (by linarith) hT.le
  exact ⟨⟨t₀, ht₀_mem, ht₀_min, havg_ge.trans hrate⟩, hrate⟩

/-- Remark 1 limit as $\beta \to -1^-$ (`iclr2023_conference.tex:272`): for $0 < T$ and smooth
probability densities $\pi, \rho_0$ with finite Rényi divergence
$D_{\alpha_0}(\pi \mid \rho_0) < \infty$ ($\alpha_0 > 1$),
$\lim_{\beta \to -1^-}
\frac{e^{(-\beta - 1) D_{-\beta}(\pi \mid \rho_0)} - 1}{|T \beta (\beta + 1)|}
= \frac{\mathrm{KL}(\pi \mid \rho_0)}{T}$. -/
theorem tendsto_subcrit_rate_neg_one {d : ℕ}
    {ρ₀ π : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ₀ : IsSmoothProbDensity ρ₀) (hπ : IsSmoothProbDensity π)
    {T α₀ : ℝ} (hT : 0 < T) (hα₀ : 1 < α₀)
    (hfin : InformationTheory.renyiDiv (ENNReal.ofReal α₀)
      (densityMeasure π) (densityMeasure ρ₀) ≠ ∞) :
    Tendsto (fun β : ℝ ↦
      (Real.exp ((-β - 1) * (InformationTheory.renyiDiv (ENNReal.ofReal (-β))
        (densityMeasure π) (densityMeasure ρ₀)).toReal) - 1) / |T * β * (β + 1)|)
      (𝓝[<] (-1))
      (𝓝 ((InformationTheory.klDiv (densityMeasure π) (densityMeasure ρ₀)).toReal / T)) := by
  have := hπ.isProbabilityMeasure
  have := hρ₀.isProbabilityMeasure
  set KL := (InformationTheory.klDiv (densityMeasure π) (densityMeasure ρ₀)).toReal
  have hkl_ne_top : InformationTheory.klDiv (densityMeasure π) (densityMeasure ρ₀) ≠ ∞ :=
    ne_top_of_le_ne_top hfin
      ((InformationTheory.renyiDiv_le_renyiDiv (ENNReal.one_le_ofReal.2 hα₀.le)).trans_eq'
        (InformationTheory.renyiDiv_one _ _))
  have hneg1 : Tendsto (fun β : ℝ ↦ -β) (𝓝 (-1)) (𝓝 (1 : ℝ)) := by
    simpa using continuous_neg.tendsto (-1 : ℝ)
  have hneg_tend : Tendsto (fun β : ℝ ↦ -β) (𝓝[<] (-1)) (𝓝[>] (1 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hneg1.mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun β hβ ↦ by simpa using neg_lt_neg hβ)
  have hD_tend : Tendsto (fun β : ℝ ↦ (InformationTheory.renyiDiv (ENNReal.ofReal (-β))
      (densityMeasure π) (densityMeasure ρ₀)).toReal) (𝓝[<] (-1)) (𝓝 KL) := by
    have h1 := tendsto_renyiDiv_densityMeasure_nhds_one hπ hρ₀ hα₀ hfin
    exact ((ENNReal.tendsto_toReal hkl_ne_top).comp (h1.mono_left nhdsWithin_le_nhds)).comp
      hneg_tend
  have hprod_tend : Tendsto (fun β : ℝ ↦ (-β - 1) * (InformationTheory.renyiDiv
      (ENNReal.ofReal (-β)) (densityMeasure π) (densityMeasure ρ₀)).toReal)
      (𝓝[<] (-1)) (𝓝 0) := by
    have h0 : Tendsto (fun β : ℝ ↦ -β - 1) (𝓝[<] (-1)) (𝓝 0) := by
      have hc : Continuous (fun β : ℝ ↦ -β - 1) := continuous_neg.sub continuous_const
      simpa using (hc.tendsto (-1)).mono_left nhdsWithin_le_nhds
    simpa using h0.mul hD_tend
  have hexp_d : HasDerivAt Real.exp 1 0 := by simpa using Real.hasDerivAt_exp 0
  have hslope_exp : Tendsto (dslope Real.exp 0) (𝓝 0) (𝓝 1) := by
    simpa [dslope_same, hexp_d.deriv] using
      (continuousAt_dslope_same.2 hexp_d.differentiableAt).tendsto
  have hquot_exp : Tendsto (fun β : ℝ ↦
      dslope Real.exp 0 ((-β - 1) * (InformationTheory.renyiDiv (ENNReal.ofReal (-β))
        (densityMeasure π) (densityMeasure ρ₀)).toReal))
      (𝓝[<] (-1)) (𝓝 1) := hslope_exp.comp hprod_tend
  have hinv_tend : Tendsto (fun β : ℝ ↦ (-β)⁻¹ * T⁻¹) (𝓝[<] (-1)) (𝓝 T⁻¹) := by
    have hc : ContinuousAt (fun β : ℝ ↦ (-β)⁻¹ * T⁻¹) (-1) :=
      ((continuousAt_id.neg.inv₀ (by norm_num)).mul continuousAt_const)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hmain := (hquot_exp.mul hD_tend).mul hinv_tend
  have hlim_eq : (1 : ℝ) * KL * T⁻¹ = KL / T := by ring
  rw [hlim_eq] at hmain
  refine hmain.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-2 : ℝ) < -1)] with β ⟨_, hβ⟩
  have hnegβ1_pos : 0 < -β - 1 := by linarith
  have hβ_neg : β < 0 := by linarith
  have habs : |T * β * (β + 1)| = T * (-β) * (-β - 1) := by
    have hpos : 0 < T * (-β) * (-β - 1) := mul_pos (mul_pos hT (by linarith)) hnegβ1_pos
    rw [show T * β * (β + 1) = T * (-β) * (-β - 1) by ring, abs_of_pos hpos]
  set r := (InformationTheory.renyiDiv (ENNReal.ofReal (-β))
    (densityMeasure π) (densityMeasure ρ₀)).toReal
  rcases eq_or_ne ((-β - 1) * r) 0 with hu | hu
  · have hr0 : r = 0 := (mul_eq_zero.1 hu).resolve_left hnegβ1_pos.ne'
    simp [hr0, dslope_same]
  · have hr_ne : r ≠ 0 := right_ne_zero_of_mul hu
    rw [dslope_of_ne _ hu, slope_def_field, sub_zero, Real.exp_zero, habs]
    field_simp [hT.ne', hβ_neg.ne, hnegβ1_pos.ne', hr_ne]

end BetaSVGDRates

end Papers.arxiv_2210_00462
