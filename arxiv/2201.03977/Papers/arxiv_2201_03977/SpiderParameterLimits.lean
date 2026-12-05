module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Di Crescenzo, Barbara Martinucci,
   Serena Spina, "Continuous-time multi-type Ehrenfest model and related Ornstein-Uhlenbeck
   diffusion on a star graph", arXiv:2201.03977v1, https://arxiv.org/abs/2201.03977, DOI:
   https://doi.org/10.1002/mma.8123. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_03977.SpiderMoments

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Parameter Monotonicity and Asymptotics of Spider Moments (`arXiv:2201.03977v1`, Section 5.1)

This module formalizes the parameter monotonicity and asymptotic limits of the stationary radial
mean and variance of the Ornstein--Uhlenbeck spider diffusion with respect to the threshold
parameter $\beta \in \mathbb{R}$ and the precision ratio $\tau = \alpha / \sigma^2 > 0$. The proofs
develop sharp Komatu and Sampford bounds for the Gaussian hazard ratio together with derivative
positivity/negativity for the dimensionless mean and variance profiles.

## Main declarations

* `Papers.arxiv_2201_03977.strictMono_spiderMeanFormula_beta`,
  `Papers.arxiv_2201_03977.tendsto_spiderMeanFormula_atBot`,
  `Papers.arxiv_2201_03977.tendsto_spiderMeanFormula_div_beta_atTop`:
  strict monotonicity and $\beta \to \pm\infty$ limits of `spiderMeanFormula`.
* `Papers.arxiv_2201_03977.strictAntiOn_spiderMeanPrecision`,
  `Papers.arxiv_2201_03977.spiderMeanFormula_lt_of_div_sq_lt`,
  `Papers.arxiv_2201_03977.tendsto_spiderMeanPrecision_nhdsGT_zero`,
  `Papers.arxiv_2201_03977.tendsto_spiderMeanPrecision_atTop_of_pos`,
  `Papers.arxiv_2201_03977.tendsto_spiderMeanPrecision_atTop_of_nonpos`:
  strict decrease and $\tau \to 0^+$, $\tau \to +\infty$ limits of `spiderMeanPrecision`.
* `Papers.arxiv_2201_03977.strictMono_spiderVarFormula_beta`,
  `Papers.arxiv_2201_03977.tendsto_spiderVarFormula_atBot`,
  `Papers.arxiv_2201_03977.tendsto_spiderVarFormula_atTop`:
  strict monotonicity and $\beta \to \pm\infty$ limits of `spiderVarFormula`.
* `Papers.arxiv_2201_03977.strictAntiOn_spiderVarPrecision`,
  `Papers.arxiv_2201_03977.spiderVarFormula_lt_of_div_sq_lt`,
  `Papers.arxiv_2201_03977.tendsto_spiderVarPrecision_nhdsGT_zero`,
  `Papers.arxiv_2201_03977.tendsto_spiderVarPrecision_atTop`:
  strict decrease and $\tau \to 0^+$, $\tau \to +\infty$ limits of `spiderVarPrecision`.

## Source correspondence

Corresponds to `paper_arxiv.tex` (`arXiv:2201.03977v1`), Section 5.1,
Properties (i)–(ii) following Proposition 5.4 (lines 1750–1764):

* Property (i) (lines 1751–1757): `strictMono_spiderMeanFormula_beta`,
  `tendsto_spiderMeanFormula_atBot`, `tendsto_spiderMeanFormula_div_beta_atTop`,
  `strictAntiOn_spiderMeanPrecision`, `spiderMeanFormula_lt_of_div_sq_lt`,
  `tendsto_spiderMeanPrecision_nhdsGT_zero`, `tendsto_spiderMeanPrecision_atTop_of_pos`,
  `tendsto_spiderMeanPrecision_atTop_of_nonpos`.
* Property (ii) (lines 1759–1764): `strictMono_spiderVarFormula_beta`,
  `tendsto_spiderVarFormula_atBot`, `tendsto_spiderVarFormula_atTop`,
  `strictAntiOn_spiderVarPrecision`, `spiderVarFormula_lt_of_div_sq_lt`,
  `tendsto_spiderVarPrecision_nhdsGT_zero`, `tendsto_spiderVarPrecision_atTop`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_03977

open Filter Set
open scoped Topology

/-! ### 1. Dimensionless hazard-ratio, Komatu, and Sampford profiles -/

section ProfilesAndBounds

private def hazardRatio (u : ℝ) : ℝ :=
  (1 / Real.sqrt Real.pi) * Real.exp (-(u ^ 2)) / (1 + TauCeti.Real.erf u)

private def meanProfile (u : ℝ) : ℝ := u + hazardRatio u

private def varProfile (u : ℝ) : ℝ := 1 - 2 * hazardRatio u ^ 2 - 2 * u * hazardRatio u

private lemma tendsto_mul_exp_neg_sq_atTop :
    Tendsto (fun u : ℝ ↦ u * Real.exp (-(u ^ 2))) atTop (𝓝 0) := by
  have hexp : Tendsto (fun u : ℝ ↦ Real.exp (-u)) atTop (𝓝 0) :=
    Real.tendsto_exp_comp_nhds_zero.mpr tendsto_neg_atTop_atBot
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    exact mul_nonneg hu (Real.exp_nonneg _)
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with u hu
    have h1 : u ≤ Real.exp (u ^ 2 - u) :=
      le_trans (by nlinarith) (Real.add_one_le_exp (u ^ 2 - u))
    calc u * Real.exp (-(u ^ 2))
        ≤ Real.exp (u ^ 2 - u) * Real.exp (-(u ^ 2)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
      _ = Real.exp (-u) := by rw [← Real.exp_add]; congr 1; ring

private lemma one_add_erf_pos (u : ℝ) : 0 < 1 + TauCeti.Real.erf u := by
  linarith [(abs_lt.mp (TauCeti.Real.abs_erf_lt_one u)).1]

private lemma hazardRatio_pos (u : ℝ) : 0 < hazardRatio u :=
  div_pos (mul_pos (one_div_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)) (Real.exp_pos _))
    (one_add_erf_pos u)

private lemma continuous_hazardRatio : Continuous hazardRatio :=
  (continuous_const.mul (Real.continuous_exp.comp ((continuous_id.pow 2).neg))).div
    (continuous_const.add TauCeti.Real.continuous_erf) fun x ↦ (one_add_erf_pos x).ne'

private lemma hasDerivAt_hazardRatio (u : ℝ) :
    HasDerivAt hazardRatio (-2 * hazardRatio u * (u + hazardRatio u)) u := by
  have h1 : 1 + TauCeti.Real.erf u ≠ 0 := (one_add_erf_pos u).ne'
  have hq : HasDerivAt (fun x : ℝ ↦ -(x ^ 2)) (-2 * u) u :=
    (hasDerivAt_pow 2 u).fun_neg.congr_deriv (by ring)
  have hden : HasDerivAt (fun x ↦ 1 + TauCeti.Real.erf x)
      (2 / Real.sqrt Real.pi * Real.exp (-(u ^ 2))) u := by
    simpa using (TauCeti.Real.hasDerivAt_erf u).const_add 1
  refine ((hq.exp.const_mul (1 / Real.sqrt Real.pi)).div hden h1).congr_deriv ?_
  dsimp [hazardRatio]
  have hpi0 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp; ring

private lemma spiderMeanFormula_eq_meanProfile {α : ℝ} (hα : 0 < α) (β : ℝ)
    {σ : ℝ} (hσ : 0 < σ) :
    spiderMeanFormula α β σ = (σ / Real.sqrt α) * meanProfile (Real.sqrt α / σ * β) := by
  rw [spiderMeanFormula_def, Real.sqrt_mul Real.pi_pos.le]
  dsimp [meanProfile, hazardRatio]
  rw [show -((Real.sqrt α / σ * β) ^ 2) = -α * β ^ 2 / σ ^ 2 by
      rw [mul_pow, div_pow, Real.sq_sqrt hα.le]; ring,
    show Real.sqrt α / σ * β = Real.sqrt α * β / σ by ring]
  have hα0 : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
  have hσ0 : σ ≠ 0 := hσ.ne'
  have hpi0 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp

private lemma spiderVarFormula_eq_varProfile {α : ℝ} (hα : 0 < α) (β σ : ℝ) :
    spiderVarFormula α β σ = (σ ^ 2 / (2 * α)) * varProfile (Real.sqrt α / σ * β) := by
  rw [spiderVarFormula_def]; dsimp [varProfile, hazardRatio]
  have hexp1 : -((Real.sqrt α * β / σ) ^ 2) = -α * β ^ 2 / σ ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hα.le]; ring
  have hexp2 : Real.exp (-α * β ^ 2 / σ ^ 2) ^ 2 = Real.exp (-2 * α * β ^ 2 / σ ^ 2) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [show Real.sqrt α / σ * β = Real.sqrt α * β / σ by ring, hexp1]
  congr 1
  rw [div_pow, mul_pow, div_pow, one_pow, Real.sq_sqrt Real.pi_pos.le, hexp2]; ring

private lemma spiderMeanPrecision_eq_meanProfile {τ : ℝ} (hτ : 0 < τ) (β : ℝ) :
    spiderMeanPrecision τ β = meanProfile (Real.sqrt τ * β) / Real.sqrt τ := by
  rw [spiderMeanPrecision_def, Real.sqrt_mul Real.pi_pos.le]; dsimp [meanProfile, hazardRatio]
  rw [show -((Real.sqrt τ * β) ^ 2) = -τ * β ^ 2 by rw [mul_pow, Real.sq_sqrt hτ.le]; ring]
  have hs0 : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
  have hpi0 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp

private lemma spiderVarPrecision_eq_varProfile {τ : ℝ} (hτ : 0 < τ) (β : ℝ) :
    spiderVarPrecision τ β = varProfile (Real.sqrt τ * β) / (2 * τ) := by
  rw [spiderVarPrecision_def]; dsimp [varProfile, hazardRatio]
  have hexp1 : -((Real.sqrt τ * β) ^ 2) = -τ * β ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hτ.le]; ring
  have hexp2 : Real.exp (-τ * β ^ 2) ^ 2 = Real.exp (-2 * τ * β ^ 2) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [hexp1, div_pow, mul_pow, div_pow, one_pow, Real.sq_sqrt Real.pi_pos.le, hexp2]; ring

private lemma meanProfile_pos (u : ℝ) : 0 < meanProfile u := by
  have h := spiderMeanFormula_pos one_pos u one_pos
  rw [spiderMeanFormula_eq_meanProfile one_pos u one_pos] at h
  simpa using h

private lemma varProfile_pos (u : ℝ) : 0 < varProfile u := by
  have h := spiderVarFormula_pos one_pos u one_pos
  rw [spiderVarFormula_eq_varProfile one_pos u 1] at h
  norm_num [Real.sqrt_one] at h; linarith

private lemma hasDerivAt_meanProfile (u : ℝ) : HasDerivAt meanProfile (varProfile u) u :=
  ((hasDerivAt_id u).add (hasDerivAt_hazardRatio u)).congr_deriv (by dsimp [varProfile]; ring)

private lemma hasDerivAt_varProfile (u : ℝ) :
    HasDerivAt varProfile
      (2 * hazardRatio u * (2 * u ^ 2 + 6 * u * hazardRatio u + 4 * hazardRatio u ^ 2 - 1)) u := by
  have hr := hasDerivAt_hazardRatio u
  have hsq := ((hr.pow 2).const_mul 2).congr_deriv
    (show 2 * (2 * hazardRatio u ^ (2 - 1) * (-2 * hazardRatio u * (u + hazardRatio u))) =
      4 * hazardRatio u * (-2 * hazardRatio u * (u + hazardRatio u)) by ring)
  have h2x : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 u :=
    ((hasDerivAt_id u).const_mul 2).congr_deriv (by ring)
  exact (((hasDerivAt_const u (1 : ℝ)).sub hsq).sub (h2x.mul hr)).congr_deriv (by ring)

private lemma strictMono_of_hasDerivAt_pos {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hpos : ∀ x, 0 < f' x) : StrictMono f := by
  intro a b hab
  obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope f f' hab
    (fun z _ ↦ (hf z).continuousAt.continuousWithinAt) (fun z _ ↦ hf z)
  linarith [(div_pos_iff_of_pos_right (sub_pos.mpr hab)).mp (hslope ▸ hpos c)]

private lemma strictAnti_of_hasDerivAt_neg {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hneg : ∀ x, f' x < 0) : StrictAnti f := by
  intro a b hab
  obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope f f' hab
    (fun z _ ↦ (hf z).continuousAt.continuousWithinAt) (fun z _ ↦ hf z)
  have hneg_div : (f b - f a) / (b - a) < 0 := hslope ▸ hneg c
  by_contra h
  exact absurd hneg_div (not_lt.mpr (div_nonneg (by linarith [not_lt.mp h]) (sub_pos.mpr hab).le))

private lemma strictAntiOn_Ioi_of_hasDerivAt_neg {f f' : ℝ → ℝ}
    (hf : ∀ x > 0, HasDerivAt f (f' x) x) (hneg : ∀ x > 0, f' x < 0) :
    StrictAntiOn f (Ioi 0) := by
  intro a ha b _ hab
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hab
    (fun z hz ↦ (hf z (lt_of_lt_of_le ha hz.1)).continuousAt.continuousWithinAt)
    (fun z hz ↦ hf z (lt_trans ha hz.1))
  have hneg_div : (f b - f a) / (b - a) < 0 := hslope ▸ hneg c (lt_trans ha hc.1)
  by_contra h
  exact absurd hneg_div (not_lt.mpr (div_nonneg (by linarith [not_lt.mp h]) (sub_pos.mpr hab).le))

private lemma hazardRatio_neg_lt_komatu (t : ℝ) :
    hazardRatio (-t) < (Real.sqrt (t ^ 2 + 2) + t) / 2 := by
  let K : ℝ → ℝ := fun x ↦ TauCeti.Real.erfc x -
    (1 / Real.sqrt Real.pi) * (Real.sqrt (x ^ 2 + 2) - x) * Real.exp (-(x ^ 2))
  let K' : ℝ → ℝ := fun x ↦
    -(Real.exp (-(x ^ 2)) / (Real.sqrt Real.pi * Real.sqrt (x ^ 2 + 2))) *
      ((2 * x ^ 2 + 1) * Real.sqrt (x ^ 2 + 2) - (2 * x ^ 3 + 3 * x))
  have hK_deriv : ∀ x, HasDerivAt K (K' x) x := fun x ↦ by
    have hw_pos : 0 < x ^ 2 + 2 := by positivity
    have hsq2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 + 2) (2 * x) x :=
      ((hasDerivAt_pow 2 x).add_const 2).congr_deriv (by ring)
    have hsqrt : HasDerivAt (fun y : ℝ ↦ Real.sqrt (y ^ 2 + 2)) (x / Real.sqrt (x ^ 2 + 2)) x :=
      ((Real.hasDerivAt_sqrt hw_pos.ne').comp x hsq2).congr_deriv (by
        have hw0 : Real.sqrt (x ^ 2 + 2) ≠ 0 := (Real.sqrt_pos.mpr hw_pos).ne'; field_simp)
    have hg : HasDerivAt (fun y : ℝ ↦ (1 / Real.sqrt Real.pi) * (Real.sqrt (y ^ 2 + 2) - y))
        ((1 / Real.sqrt Real.pi) * (x / Real.sqrt (x ^ 2 + 2) - 1)) x :=
      (hsqrt.sub (hasDerivAt_id x)).const_mul (1 / Real.sqrt Real.pi)
    have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-(y ^ 2))) (Real.exp (-(x ^ 2)) * (-2 * x)) x :=
      ((hasDerivAt_pow 2 x).fun_neg.congr_deriv (by ring)).exp
    refine ((TauCeti.Real.hasDerivAt_erfc x).sub (hg.mul hexp)).congr_deriv ?_
    dsimp [K']
    have hpi0 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hw0 : Real.sqrt (x ^ 2 + 2) ≠ 0 := (Real.sqrt_pos.mpr hw_pos).ne'
    field_simp
    linear_combination 2 * x * (Real.sq_sqrt hw_pos.le)
  have hK'_neg : ∀ x, K' x < 0 := fun x ↦ by
    dsimp [K']
    have hw : 0 < Real.sqrt (x ^ 2 + 2) := Real.sqrt_pos.mpr (by positivity)
    have hfac : 0 < (2 * x ^ 2 + 1) * Real.sqrt (x ^ 2 + 2) - (2 * x ^ 3 + 3 * x) := by
      have h1 : 0 < (2 * x ^ 2 + 1) * Real.sqrt (x ^ 2 + 2) := mul_pos (by positivity) hw
      rcases le_or_gt (2 * x ^ 3 + 3 * x) 0 with hle | hgt
      · linarith
      · have : (2 * x ^ 3 + 3 * x) ^ 2 < ((2 * x ^ 2 + 1) * Real.sqrt (x ^ 2 + 2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith
        nlinarith
    have hpref : 0 < Real.exp (-(x ^ 2)) / (Real.sqrt Real.pi * Real.sqrt (x ^ 2 + 2)) :=
      div_pos (Real.exp_pos _) (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) hw)
    nlinarith
  have hK_anti : StrictAnti K := strictAnti_of_hasDerivAt_neg hK_deriv hK'_neg
  have hK_lim : Tendsto K atTop (𝓝 0) := by
    have hexp0 : Tendsto (fun x : ℝ ↦ Real.exp (-(x ^ 2))) atTop (𝓝 0) :=
      Real.tendsto_exp_comp_nhds_zero.mpr
        (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by decide)))
    have hsub0 : Tendsto (fun x : ℝ ↦
        (1 / Real.sqrt Real.pi) * (Real.sqrt (x ^ 2 + 2) - x) * Real.exp (-(x ^ 2)))
        atTop (𝓝 0) := by
      have hub : Tendsto (fun x : ℝ ↦ (1 / Real.sqrt Real.pi) * 2 * Real.exp (-(x ^ 2)))
          atTop (𝓝 0) := by
        have h := hexp0.const_mul ((1 / Real.sqrt Real.pi) * 2); rwa [mul_zero] at h
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub ?_ ?_
      · refine Eventually.of_forall fun x ↦ ?_
        have hgt : x ≤ Real.sqrt (x ^ 2 + 2) := by
          rcases le_or_gt x 0 with hx0 | hx0
          · exact le_trans hx0 (Real.sqrt_nonneg _)
          · exact Real.le_sqrt_of_sq_le (by linarith)
        exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hgt)) (Real.exp_nonneg _)
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        have hconj : Real.sqrt (x ^ 2 + 2) - x ≤ 2 := by
          have hprod : (Real.sqrt (x ^ 2 + 2) - x) * (Real.sqrt (x ^ 2 + 2) + x) = 2 := by
            nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ x ^ 2 + 2 by positivity)]
          nlinarith [Real.sqrt_nonneg (x ^ 2 + 2)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hconj (show 0 ≤ 1 / Real.sqrt Real.pi by positivity))
          (Real.exp_nonneg _)
    simpa [K] using TauCeti.Real.tendsto_erfc_atTop.sub hsub0
  have hK_pos : 0 < K t := by
    have h2 : 0 ≤ K (t + 1) := le_of_tendsto hK_lim
      ((eventually_ge_atTop (t + 1)).mono fun y hy ↦
        (eq_or_lt_of_le hy).elim (fun h ↦ h ▸ le_rfl) (fun h ↦ (hK_anti h).le))
    linarith [hK_anti (show t < t + 1 by linarith)]
  dsimp [K] at hK_pos
  rw [show TauCeti.Real.erfc t = 1 + TauCeti.Real.erf (-t) by
    rw [TauCeti.Real.erfc_def, TauCeti.Real.erf_neg]; ring] at hK_pos
  have hdiff_pos : 0 < Real.sqrt (t ^ 2 + 2) - t := by
    rcases le_or_gt t 0 with ht0 | ht0
    · linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < t ^ 2 + 2 by positivity)]
    · linarith [Real.lt_sqrt_of_sq_lt (show t ^ 2 < t ^ 2 + 2 by linarith)]
  have hconj : (Real.sqrt (t ^ 2 + 2) - t) * (Real.sqrt (t ^ 2 + 2) + t) = 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ t ^ 2 + 2 by positivity)]
  dsimp [hazardRatio]
  rw [show -((-t) ^ 2) = -(t ^ 2) by ring, div_lt_div_iff₀ (one_add_erf_pos (-t)) zero_lt_two]
  calc 1 / Real.sqrt Real.pi * Real.exp (-(t ^ 2)) * 2
      = 1 / Real.sqrt Real.pi * ((Real.sqrt (t ^ 2 + 2) - t) * (Real.sqrt (t ^ 2 + 2) + t)) *
          Real.exp (-(t ^ 2)) := by rw [hconj]; ring
    _ = (1 / Real.sqrt Real.pi * (Real.sqrt (t ^ 2 + 2) - t) * Real.exp (-(t ^ 2))) *
          (Real.sqrt (t ^ 2 + 2) + t) := by ring
    _ < (1 + TauCeti.Real.erf (-t)) * (Real.sqrt (t ^ 2 + 2) + t) :=
          mul_lt_mul_of_pos_right (by linarith) (by nlinarith [hdiff_pos, hconj])
    _ = (Real.sqrt (t ^ 2 + 2) + t) * (1 + TauCeti.Real.erf (-t)) := by ring

private lemma one_add_two_mul_meanProfile_pos (u : ℝ) : 0 < 1 + 2 * u * meanProfile u := by
  rcases le_or_gt 0 u with hu | hu
  · nlinarith [meanProfile_pos u]
  · have hkom := hazardRatio_neg_lt_komatu (-u)
    rw [neg_neg, show (-u) ^ 2 = u ^ 2 by ring] at hkom
    have hm : meanProfile u < 1 / (Real.sqrt (u ^ 2 + 2) - u) := by
      have hden : 0 < Real.sqrt (u ^ 2 + 2) - u := by
        linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < u ^ 2 + 2 by positivity)]
      have hconj :
          ((Real.sqrt (u ^ 2 + 2) + -u) / 2 - -u) * (Real.sqrt (u ^ 2 + 2) - u) = 1 := by
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ u ^ 2 + 2 by positivity)]
      rw [lt_div_iff₀ hden]; dsimp [meanProfile]; nlinarith [hkom, hden, hconj]
    have hden_gt : -2 * u < Real.sqrt (u ^ 2 + 2) - u := by
      linarith [Real.lt_sqrt_of_sq_lt (show (-u) ^ 2 < u ^ 2 + 2 by linarith)]
    have hm2 := lt_trans hm (one_div_lt_one_div_of_lt (by linarith) hden_gt)
    have hmul := mul_lt_mul_of_neg_left hm2 (show 2 * u < 0 by linarith)
    have hcancel : 2 * u * (1 / (-2 * u)) = -1 := by have hu0 : u ≠ 0 := hu.ne; field_simp
    linarith

private lemma sampford_lt_hazardRatio {u : ℝ} (hu : u < 0 ∨ 2 * u ^ 2 < 1) :
    (Real.sqrt (u ^ 2 + 4) - 3 * u) / 4 < hazardRatio u := by
  have hq_pos_of : ∀ y ≤ u, 0 < Real.sqrt (y ^ 2 + 4) - 3 * y := fun y hy ↦ by
    rcases le_or_gt y 0 with hy0 | hy0
    · linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < y ^ 2 + 4 by positivity)]
    · have hy_sq : 2 * y ^ 2 < 1 := hu.elim (fun h ↦ by linarith) (fun h ↦ by nlinarith)
      linarith [Real.lt_sqrt_of_sq_lt (show (3 * y) ^ 2 < y ^ 2 + 4 by nlinarith)]
  let q : ℝ → ℝ := fun y ↦ Real.sqrt (y ^ 2 + 4) - 3 * y
  let S : ℝ → ℝ := fun y ↦ (1 + TauCeti.Real.erf y) -
    4 * Real.exp (-(y ^ 2)) / (Real.sqrt Real.pi * q y)
  let S' : ℝ → ℝ := fun y ↦
    -(4 * Real.exp (-(y ^ 2)) / (Real.sqrt Real.pi * Real.sqrt (y ^ 2 + 4) * q y ^ 2)) *
      ((y ^ 2 + 1) * Real.sqrt (y ^ 2 + 4) + y * (y ^ 2 + 3))
  have hS_deriv : ∀ y ≤ u, HasDerivAt S (S' y) y := fun y hy ↦ by
    have hw_pos : 0 < y ^ 2 + 4 := by positivity
    have hsq4 : HasDerivAt (fun z : ℝ ↦ z ^ 2 + 4) (2 * y) y :=
      ((hasDerivAt_pow 2 y).add_const 4).congr_deriv (by ring)
    have hsqrt : HasDerivAt (fun z : ℝ ↦ Real.sqrt (z ^ 2 + 4)) (y / Real.sqrt (y ^ 2 + 4)) y :=
      ((Real.hasDerivAt_sqrt hw_pos.ne').comp y hsq4).congr_deriv (by
        have hw0 : Real.sqrt (y ^ 2 + 4) ≠ 0 := (Real.sqrt_pos.mpr hw_pos).ne'; field_simp)
    have hq_d : HasDerivAt q (y / Real.sqrt (y ^ 2 + 4) - 3) y :=
      hsqrt.sub (((hasDerivAt_id y).const_mul 3).congr_deriv (by ring))
    have hden_d : HasDerivAt (fun z : ℝ ↦ Real.sqrt Real.pi * q z)
        (Real.sqrt Real.pi * (y / Real.sqrt (y ^ 2 + 4) - 3)) y :=
      hq_d.const_mul (Real.sqrt Real.pi)
    have hpi0 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hq0 : q y ≠ 0 := (hq_pos_of y hy).ne'
    have hexp4 : HasDerivAt (fun z : ℝ ↦ 4 * Real.exp (-(z ^ 2)))
        (4 * (Real.exp (-(y ^ 2)) * (-2 * y))) y :=
      (((hasDerivAt_pow 2 y).fun_neg.congr_deriv (by ring)).exp).const_mul 4
    have herf1 : HasDerivAt (fun z : ℝ ↦ 1 + TauCeti.Real.erf z)
        (2 / Real.sqrt Real.pi * Real.exp (-(y ^ 2))) y :=
      ((TauCeti.Real.hasDerivAt_erf y).const_add 1).congr_deriv (by ring)
    refine (herf1.sub (hexp4.div hden_d (mul_ne_zero hpi0 hq0))).congr_deriv ?_
    dsimp only [S']
    have hw0 : Real.sqrt (y ^ 2 + 4) ≠ 0 := (Real.sqrt_pos.mpr hw_pos).ne'
    field_simp; dsimp [q]
    linear_combination 2 * (Real.sqrt (y ^ 2 + 4) - 2 * y) * (Real.sq_sqrt hw_pos.le)
  have hS'_neg : ∀ y ≤ u, S' y < 0 := fun y hy ↦ by
    dsimp [S']
    have hw : 0 < Real.sqrt (y ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
    have hqy : 0 < q y := hq_pos_of y hy
    have hfac : 0 < (y ^ 2 + 1) * Real.sqrt (y ^ 2 + 4) + y * (y ^ 2 + 3) := by
      have h1 : 0 < (y ^ 2 + 1) * Real.sqrt (y ^ 2 + 4) := mul_pos (by positivity) hw
      rcases le_or_gt 0 (y * (y ^ 2 + 3)) with hge | hlt
      · linarith
      · have hw_nn : 0 ≤ y ^ 2 + 4 := by positivity
        have : (-y * (y ^ 2 + 3)) ^ 2 < ((y ^ 2 + 1) * Real.sqrt (y ^ 2 + 4)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hw_nn]; nlinarith
        nlinarith
    have hpref : 0 < 4 * Real.exp (-(y ^ 2)) /
        (Real.sqrt Real.pi * Real.sqrt (y ^ 2 + 4) * q y ^ 2) :=
      div_pos (by positivity) (by positivity)
    nlinarith
  have hS_lt : ∀ a b, a < b → b ≤ u → S b < S a := fun a b hlt hbu ↦ by
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope S S' hlt
      (fun z hz ↦ (hS_deriv z (le_trans hz.2 hbu)).continuousAt.continuousWithinAt)
      (fun z hz ↦ hS_deriv z (le_trans hz.2.le hbu))
    have hneg_div : (S b - S a) / (b - a) < 0 := hslope ▸ hS'_neg c (le_trans hc.2.le hbu)
    by_contra h
    exact absurd hneg_div (not_lt.mpr (div_nonneg (by linarith [not_lt.mp h]) (sub_pos.mpr hlt).le))
  have hS_bot : Tendsto S atBot (𝓝 0) := by
    have herf_bot : Tendsto (fun y : ℝ ↦ 1 + TauCeti.Real.erf y) atBot (𝓝 0) := by
      simpa using TauCeti.Real.tendsto_erf_atBot.const_add (1 : ℝ)
    have hsq : Tendsto (fun y : ℝ ↦ y ^ 2) atBot atTop :=
      (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_neg_atBot_atTop |>.congr
        fun y ↦ by dsimp; ring
    have hexp0 : Tendsto (fun y : ℝ ↦ Real.exp (-(y ^ 2))) atBot (𝓝 0) :=
      Real.tendsto_exp_comp_nhds_zero.mpr (tendsto_neg_atTop_atBot.comp hsq)
    have hrem0 : Tendsto (fun y : ℝ ↦ 4 * Real.exp (-(y ^ 2)) / (Real.sqrt Real.pi * q y))
        atBot (𝓝 0) := by
      have hub : Tendsto (fun y : ℝ ↦ 4 / Real.sqrt Real.pi * Real.exp (-(y ^ 2)))
          atBot (𝓝 0) := by
        have h := hexp0.const_mul (4 / Real.sqrt Real.pi); rwa [mul_zero] at h
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub ?_ ?_
      · filter_upwards [eventually_le_atBot (-1 : ℝ)] with y hy
        have hqy : 1 ≤ q y := by dsimp [q]; linarith [Real.sqrt_nonneg (y ^ 2 + 4)]
        exact div_nonneg (by positivity) (mul_nonneg (Real.sqrt_nonneg _) (by linarith))
      · filter_upwards [eventually_le_atBot (-1 : ℝ)] with y hy
        have hqy : 1 ≤ q y := by dsimp [q]; linarith [Real.sqrt_nonneg (y ^ 2 + 4)]
        have hdiv : 4 / (Real.sqrt Real.pi * q y) ≤ 4 / Real.sqrt Real.pi := by
          rw [div_le_div_iff₀ (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (by linarith))
            (Real.sqrt_pos.mpr Real.pi_pos)]
          nlinarith [Real.sqrt_pos.mpr Real.pi_pos]
        calc 4 * Real.exp (-(y ^ 2)) / (Real.sqrt Real.pi * q y)
            = 4 / (Real.sqrt Real.pi * q y) * Real.exp (-(y ^ 2)) := by ring
          _ ≤ 4 / Real.sqrt Real.pi * Real.exp (-(y ^ 2)) :=
              mul_le_mul_of_nonneg_right hdiv (Real.exp_nonneg _)
    simpa [S] using herf_bot.sub hrem0
  have hSu_neg : S u < 0 := by
    have hle0 : S (u - 1) ≤ 0 := ge_of_tendsto hS_bot
      ((eventually_le_atBot (u - 1)).mono fun y hy ↦ (eq_or_lt_of_le hy).elim
        (fun h ↦ h ▸ le_rfl) (fun h ↦ (hS_lt y (u - 1) h (by linarith)).le))
    linarith [hS_lt (u - 1) u (by linarith) le_rfl]
  dsimp [S] at hSu_neg
  have hqu : 0 < q u := hq_pos_of u le_rfl
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  dsimp [hazardRatio]
  rw [div_lt_div_iff₀ (by norm_num) (one_add_erf_pos u)]
  have hlt : (1 + TauCeti.Real.erf u) * (Real.sqrt Real.pi * q u) < 4 * Real.exp (-(u ^ 2)) :=
    (lt_div_iff₀ (mul_pos hpi hqu)).mp (by linarith)
  calc (Real.sqrt (u ^ 2 + 4) - 3 * u) * (1 + TauCeti.Real.erf u)
      = ((1 + TauCeti.Real.erf u) * (Real.sqrt Real.pi * q u)) / Real.sqrt Real.pi := by
        dsimp [q]; field_simp
    _ < (4 * Real.exp (-(u ^ 2))) / Real.sqrt Real.pi := div_lt_div_of_pos_right hlt hpi
    _ = 1 / Real.sqrt Real.pi * Real.exp (-(u ^ 2)) * 4 := by ring

private lemma sampford_quadratic_pos (u : ℝ) :
    0 < 2 * u ^ 2 + 6 * u * hazardRatio u + 4 * hazardRatio u ^ 2 - 1 := by
  by_cases hcase : 0 ≤ u ∧ 1 ≤ 2 * u ^ 2
  · have hr := hazardRatio_pos u
    nlinarith [hcase.1, hcase.2, sq_pos_of_pos hr]
  · have hor : u < 0 ∨ 2 * u ^ 2 < 1 :=
      (lt_or_ge u 0).elim Or.inl fun hge ↦ Or.inr (lt_of_not_ge fun h2 ↦ hcase ⟨hge, h2⟩)
    have h4 : Real.sqrt (u ^ 2 + 4) < 4 * hazardRatio u + 3 * u := by
      linarith [sampford_lt_hazardRatio hor]
    have hsq : u ^ 2 + 4 < (4 * hazardRatio u + 3 * u) ^ 2 := by
      rw [sq (4 * hazardRatio u + 3 * u)]
      have := mul_self_lt_mul_self (Real.sqrt_nonneg _) h4
      rwa [Real.mul_self_sqrt (by positivity)] at this
    linarith

private lemma strictMono_meanProfile : StrictMono meanProfile :=
  strictMono_of_hasDerivAt_pos hasDerivAt_meanProfile varProfile_pos

private lemma strictMono_varProfile : StrictMono varProfile :=
  strictMono_of_hasDerivAt_pos hasDerivAt_varProfile fun u ↦
    mul_pos (mul_pos zero_lt_two (hazardRatio_pos u)) (sampford_quadratic_pos u)

private lemma two_mul_varProfile_sub_deriv_pos (u : ℝ) :
    0 < 2 * varProfile u - u *
      (2 * hazardRatio u * (2 * u ^ 2 + 6 * u * hazardRatio u + 4 * hazardRatio u ^ 2 - 1)) := by
  rcases le_or_gt u 0 with hu | hu
  · have hd := mul_pos (mul_pos zero_lt_two (hazardRatio_pos u)) (sampford_quadratic_pos u)
    nlinarith [varProfile_pos u]
  · have herf_lb : (2 * u / Real.sqrt Real.pi) * Real.exp (-(u ^ 2)) ≤ TauCeti.Real.erf u := by
      let c := (2 / Real.sqrt Real.pi) * Real.exp (-(u ^ 2))
      let g : ℝ → ℝ := fun y ↦ TauCeti.Real.erf y - c * y
      let g' : ℝ → ℝ := fun y ↦ 2 / Real.sqrt Real.pi * Real.exp (-(y ^ 2)) - c
      obtain ⟨z, hz, hslope⟩ := exists_hasDerivAt_eq_slope g g' hu
        (fun y _ ↦ (TauCeti.Real.continuous_erf.sub
          (continuous_const.mul continuous_id)).continuousAt.continuousWithinAt)
        (fun y _ ↦ (TauCeti.Real.hasDerivAt_erf y).sub
          (((hasDerivAt_id y).const_mul c).congr_deriv (by ring)))
      have hgz : 0 ≤ g' z :=
        sub_nonneg.mpr (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith [hz.1, hz.2])) (by positivity))
      have hgu : 0 ≤ g u - g 0 :=
        (div_nonneg_iff.mp (hslope ▸ hgz)).resolve_right (fun h ↦ by linarith [h.2]) |>.1
      dsimp [g, c] at hgu
      rw [TauCeti.Real.erf_zero, mul_zero, sub_zero, sub_zero] at hgu
      linarith [show (2 / Real.sqrt Real.pi) * Real.exp (-(u ^ 2)) * u =
        (2 * u / Real.sqrt Real.pi) * Real.exp (-(u ^ 2)) by ring]
    have hpi_gt : (7 / 4 : ℝ) ≤ Real.sqrt Real.pi :=
      Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_d2])
    have hexp_gt : 1 + u ^ 2 + u ^ 4 / 2 ≤ Real.exp (u ^ 2) := by
      have hsum := Real.sum_le_exp_of_nonneg (sq_nonneg u) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
        Nat.cast_one, pow_zero, pow_one, div_one] at hsum
      linarith [show (u ^ 2) ^ 2 = u ^ 4 by ring]
    let D : ℝ := (7 / 4 : ℝ) * (1 + u ^ 2 + u ^ 4 / 2) + 2 * u
    have hD_pos : 0 < D := by dsimp [D]; positivity
    have hr_le : hazardRatio u ≤ 1 / D := by
      dsimp [hazardRatio]
      rw [div_le_div_iff₀ (one_add_erf_pos u) hD_pos]
      have hexp_inv : Real.exp (-(u ^ 2)) * Real.exp (u ^ 2) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hpi0 : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
      have hprod : D * (Real.exp (-(u ^ 2)) / Real.sqrt Real.pi) ≤ 1 + TauCeti.Real.erf u := by
        calc D * (Real.exp (-(u ^ 2)) / Real.sqrt Real.pi)
            ≤ (Real.sqrt Real.pi * Real.exp (u ^ 2) + 2 * u) *
                (Real.exp (-(u ^ 2)) / Real.sqrt Real.pi) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              dsimp [D]; nlinarith [mul_le_mul hpi_gt hexp_gt (by positivity) hpi0.le]
          _ = 1 + (2 * u / Real.sqrt Real.pi) * Real.exp (-(u ^ 2)) := by
              have hpi_ne : Real.sqrt Real.pi ≠ 0 := hpi0.ne'
              field_simp; linear_combination Real.sqrt Real.pi * hexp_inv
          _ ≤ 1 + TauCeti.Real.erf u := by linarith
      calc 1 / Real.sqrt Real.pi * Real.exp (-(u ^ 2)) * D
          = D * (Real.exp (-(u ^ 2)) / Real.sqrt Real.pi) := by ring
        _ ≤ 1 * (1 + TauCeti.Real.erf u) := by linarith
    let r := hazardRatio u
    have hr_nn : 0 ≤ r := (hazardRatio_pos u).le
    rw [show 2 * varProfile u - u * (2 * r * (2 * u ^ 2 + 6 * u * r + 4 * r ^ 2 - 1)) =
        2 - ((2 * u + 4 * u ^ 3) * r + (4 + 12 * u ^ 2) * r ^ 2 + 8 * u * r ^ 3) by
      dsimp [varProfile, r]; ring]
    have hpoly_ub : (2 * u + 4 * u ^ 3) * r + (4 + 12 * u ^ 2) * r ^ 2 + 8 * u * r ^ 3 ≤
        (2 * u + 4 * u ^ 3) * (1 / D) + (4 + 12 * u ^ 2) * (1 / D) ^ 2 +
          8 * u * (1 / D) ^ 3 := by gcongr
    have hnum_pos : 0 < 2 * D ^ 3 - (2 * u + 4 * u ^ 3) * D ^ 2 -
        (4 + 12 * u ^ 2) * D - 8 * u := by
      rw [show 2 * D ^ 3 - (2 * u + 4 * u ^ 3) * D ^ 2 - (4 + 12 * u ^ 2) * D - 8 * u =
          (u ^ 6 - 2 * u ^ 5) ^ 2 + 3 * (u ^ 5 - u ^ 4) ^ 2 +
          (87 / 256 * u ^ 12 + 15 / 16 * u ^ 11 + 133 / 128 * u ^ 10 + 45 / 32 * u ^ 9 +
            911 / 128 * u ^ 8 + 49 / 8 * u ^ 7 + 147 / 8 * u ^ 6 + 83 / 4 * u ^ 5 +
            1519 / 64 * u ^ 4 + 33 * u ^ 3 + 1029 / 32 * u ^ 2 + 117 / 8 * u + 119 / 32) by
        dsimp [D]; ring]
      positivity
    have hD0 : D ≠ 0 := hD_pos.ne'
    have hlt2 : (2 * u + 4 * u ^ 3) * (1 / D) + (4 + 12 * u ^ 2) * (1 / D) ^ 2 +
        8 * u * (1 / D) ^ 3 < 2 := by
      rw [show (2 * u + 4 * u ^ 3) * (1 / D) + (4 + 12 * u ^ 2) * (1 / D) ^ 2 +
          8 * u * (1 / D) ^ 3 =
        ((2 * u + 4 * u ^ 3) * D ^ 2 + (4 + 12 * u ^ 2) * D + 8 * u) / D ^ 3 by field_simp,
        div_lt_iff₀ (pow_pos hD_pos 3)]
      linarith
    linarith

/-! ### 2. Asymptotic limits of the dimensionless profiles -/

private lemma tendsto_hazardRatio_atTop : Tendsto hazardRatio atTop (𝓝 0) := by
  have hsq : Tendsto (fun u : ℝ ↦ u ^ 2) atTop atTop := tendsto_pow_atTop (by decide)
  have hexp0 : Tendsto (fun u : ℝ ↦ Real.exp (-(u ^ 2))) atTop (𝓝 0) :=
    Real.tendsto_exp_comp_nhds_zero.mpr (tendsto_neg_atTop_atBot.comp hsq)
  have hnum : Tendsto (fun u : ℝ ↦ (1 / Real.sqrt Real.pi) * Real.exp (-(u ^ 2)))
      atTop (𝓝 0) := by
    have h := hexp0.const_mul (1 / Real.sqrt Real.pi)
    rwa [mul_zero] at h
  have hden : Tendsto (fun u : ℝ ↦ 1 + TauCeti.Real.erf u) atTop (𝓝 2) := by
    simpa [one_add_one_eq_two] using TauCeti.Real.tendsto_erf_atTop.const_add (1 : ℝ)
  have hdiv := hnum.div hden two_ne_zero
  rw [zero_div] at hdiv
  exact hdiv

private lemma tendsto_mul_hazardRatio_atTop :
    Tendsto (fun u : ℝ ↦ u * hazardRatio u) atTop (𝓝 0) := by
  have hnum : Tendsto (fun u : ℝ ↦ (1 / Real.sqrt Real.pi) * (u * Real.exp (-(u ^ 2))))
      atTop (𝓝 0) := by
    have h := tendsto_mul_exp_neg_sq_atTop.const_mul (1 / Real.sqrt Real.pi)
    rwa [mul_zero] at h
  have hden : Tendsto (fun u : ℝ ↦ 1 + TauCeti.Real.erf u) atTop (𝓝 2) := by
    simpa [one_add_one_eq_two] using TauCeti.Real.tendsto_erf_atTop.const_add (1 : ℝ)
  have hdiv := hnum.div hden two_ne_zero
  rw [zero_div] at hdiv
  refine hdiv.congr fun u ↦ ?_
  dsimp [hazardRatio]; ring

private lemma tendsto_varProfile_atTop : Tendsto varProfile atTop (𝓝 1) := by
  have h1 : Tendsto (fun u : ℝ ↦ 2 * hazardRatio u ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_hazardRatio_atTop.pow 2).const_mul 2
  have h2 : Tendsto (fun u : ℝ ↦ 2 * (u * hazardRatio u)) atTop (𝓝 0) := by
    simpa using tendsto_mul_hazardRatio_atTop.const_mul 2
  have hcomb : Tendsto (fun u : ℝ ↦ 1 - 2 * hazardRatio u ^ 2 - 2 * (u * hazardRatio u))
      atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ)).sub h1).sub h2
  exact hcomb.congr fun u ↦ by dsimp [varProfile]; ring

private lemma varProfile_le_one (u : ℝ) : varProfile u ≤ 1 := by
  by_contra h
  have hgt : 1 < varProfile u := not_le.mp h
  have h1 : varProfile u ≤ 1 := ge_of_tendsto tendsto_varProfile_atTop
    ((eventually_ge_atTop u).mono fun y hy ↦
      (eq_or_lt_of_le hy).elim (fun h' ↦ h' ▸ le_rfl) (fun h' ↦ (strictMono_varProfile h').le))
  linarith

private lemma meanProfile_neg_bounds {t : ℝ} (ht : 0 < t) :
    1 / (Real.sqrt (t ^ 2 + 4) + t) < meanProfile (-t) ∧
      meanProfile (-t) < 1 / (Real.sqrt (t ^ 2 + 2) + t) := by
  constructor
  · have hs := sampford_lt_hazardRatio (Or.inl (neg_lt_zero.mpr ht))
    rw [neg_sq, show Real.sqrt (t ^ 2 + 4) - 3 * (-t) = Real.sqrt (t ^ 2 + 4) + 3 * t by ring] at hs
    have hden : 0 < Real.sqrt (t ^ 2 + 4) + t := by positivity
    have hconj :
        ((Real.sqrt (t ^ 2 + 4) + 3 * t) / 4 - t) * (Real.sqrt (t ^ 2 + 4) + t) = 1 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ t ^ 2 + 4 by positivity)]
    rw [div_lt_iff₀ hden]
    dsimp [meanProfile]
    nlinarith [hs, hden, hconj]
  · have hk := hazardRatio_neg_lt_komatu t
    have hden : 0 < Real.sqrt (t ^ 2 + 2) + t := by positivity
    have hconj : ((Real.sqrt (t ^ 2 + 2) + t) / 2 - t) * (Real.sqrt (t ^ 2 + 2) + t) = 1 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ t ^ 2 + 2 by positivity)]
    rw [lt_div_iff₀ hden]
    dsimp [meanProfile]
    nlinarith [hk, hden, hconj]

private lemma tendsto_meanProfile_atBot : Tendsto meanProfile atBot (𝓝 0) := by
  have hneg : Tendsto (fun t : ℝ ↦ meanProfile (-t)) atTop (𝓝 0) := by
    have hub : Tendsto (fun t : ℝ ↦ 1 / (2 * t)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop zero_lt_two tendsto_id)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub ?_ ?_
    · exact Eventually.of_forall fun t ↦ (meanProfile_pos (-t)).le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hb := (meanProfile_neg_bounds ht).2
      have h2t : 2 * t ≤ Real.sqrt (t ^ 2 + 2) + t := by
        have : t ≤ Real.sqrt (t ^ 2 + 2) := Real.le_sqrt_of_sq_le (by linarith)
        linarith
      exact hb.le.trans (one_div_le_one_div_of_le (by positivity) h2t)
  exact (hneg.comp tendsto_neg_atBot_atTop).congr fun u ↦ by simp

private lemma tendsto_varProfile_atBot : Tendsto varProfile atBot (𝓝 0) := by
  have hprod : Tendsto (fun t : ℝ ↦ t * meanProfile (-t)) atTop (𝓝 (1 / 2)) := by
    have hlim_c (c : ℝ) :
        Tendsto (fun t : ℝ ↦ 1 / (Real.sqrt (1 + c / t ^ 2) + 1)) atTop (𝓝 (1 / 2)) := by
      have hc0 : Tendsto (fun t : ℝ ↦ c / t ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
      have hc1 : Tendsto (fun t : ℝ ↦ 1 + c / t ^ 2) atTop (𝓝 1) := by
        simpa using hc0.const_add (1 : ℝ)
      have h1 : Tendsto (fun t : ℝ ↦ Real.sqrt (1 + c / t ^ 2) + 1) atTop (𝓝 2) := by
        simpa [one_add_one_eq_two] using ((Real.continuous_sqrt.tendsto 1).comp hc1).add_const 1
      exact tendsto_const_nhds.div h1 two_ne_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim_c 4) (hlim_c 2) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hlb := mul_lt_mul_of_pos_left (meanProfile_neg_bounds ht).1 ht
      have hid : t * (1 / (Real.sqrt (t ^ 2 + 4) + t)) =
          1 / (Real.sqrt (1 + 4 / t ^ 2) + 1) := by
        have hsq : t ^ 2 + 4 = t ^ 2 * (1 + 4 / t ^ 2) := by
          have ht0 : t ≠ 0 := ht.ne'; field_simp
        rw [hsq, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
        have ht0 : t ≠ 0 := ht.ne'; field_simp
      linarith
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hub := mul_lt_mul_of_pos_left (meanProfile_neg_bounds ht).2 ht
      have hid : t * (1 / (Real.sqrt (t ^ 2 + 2) + t)) =
          1 / (Real.sqrt (1 + 2 / t ^ 2) + 1) := by
        have hsq : t ^ 2 + 2 = t ^ 2 * (1 + 2 / t ^ 2) := by
          have ht0 : t ≠ 0 := ht.ne'; field_simp
        rw [hsq, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
        have ht0 : t ≠ 0 := ht.ne'; field_simp
      linarith
  have hm0 : Tendsto (fun t : ℝ ↦ meanProfile (-t)) atTop (𝓝 0) :=
    tendsto_meanProfile_atBot.comp tendsto_neg_atTop_atBot
  have hv_neg : Tendsto (fun t : ℝ ↦ varProfile (-t)) atTop (𝓝 0) := by
    have hcomb := (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((hprod.const_mul 2).add ((hm0.pow 2).const_mul 2))
    rw [show (1 : ℝ) - (2 * (1 / 2) + 2 * 0 ^ 2) = 0 by ring] at hcomb
    refine hcomb.congr fun t ↦ ?_
    dsimp [varProfile, meanProfile]
    ring
  exact (hv_neg.comp tendsto_neg_atBot_atTop).congr fun u ↦ by simp

end ProfilesAndBounds

/-! ### 3. Parameter monotonicity and asymptotic theorems -/

section ParameterMonotonicityAndLimits

/-- The stationary spider mean `spiderMeanFormula α β σ` is strictly increasing in $\beta$ for
$\alpha > 0$ and $\sigma > 0$. -/
theorem strictMono_spiderMeanFormula_beta {α : ℝ} (hα : 0 < α) {σ : ℝ} (hσ : 0 < σ) :
    StrictMono (fun β ↦ spiderMeanFormula α β σ) := by
  intro β₁ β₂ hβ
  dsimp only
  rw [spiderMeanFormula_eq_meanProfile hα β₁ hσ, spiderMeanFormula_eq_meanProfile hα β₂ hσ]
  have hs : 0 < Real.sqrt α / σ := div_pos (Real.sqrt_pos.mpr hα) hσ
  have hc : 0 < σ / Real.sqrt α := div_pos hσ (Real.sqrt_pos.mpr hα)
  exact mul_lt_mul_of_pos_left (strictMono_meanProfile (mul_lt_mul_of_pos_left hβ hs)) hc

/-- For $\alpha > 0$ and $\sigma > 0$, `spiderMeanFormula α β σ` tends to $0$ as
$\beta \to -\infty$. -/
theorem tendsto_spiderMeanFormula_atBot {α : ℝ} (hα : 0 < α) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun β ↦ spiderMeanFormula α β σ) atBot (𝓝 0) := by
  have hs : 0 < Real.sqrt α / σ := div_pos (Real.sqrt_pos.mpr hα) hσ
  have hu : Tendsto (fun β : ℝ ↦ Real.sqrt α / σ * β) atBot atBot :=
    Tendsto.const_mul_atBot hs tendsto_id
  have hlim := (tendsto_meanProfile_atBot.comp hu).const_mul (σ / Real.sqrt α)
  rw [mul_zero] at hlim
  exact hlim.congr fun β ↦ (spiderMeanFormula_eq_meanProfile hα β hσ).symm

/-- For $\alpha > 0$ and $\sigma > 0$, `spiderMeanFormula α β σ / β` tends to $1$ as
$\beta \to +\infty$. -/
theorem tendsto_spiderMeanFormula_div_beta_atTop {α : ℝ} (hα : 0 < α) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun β ↦ spiderMeanFormula α β σ / β) atTop (𝓝 1) := by
  have hs : 0 < Real.sqrt α / σ := div_pos (Real.sqrt_pos.mpr hα) hσ
  have hu : Tendsto (fun β : ℝ ↦ Real.sqrt α / σ * β) atTop atTop :=
    Tendsto.const_mul_atTop hs tendsto_id
  have hrat : Tendsto (fun β : ℝ ↦ 1 + hazardRatio (Real.sqrt α / σ * β) /
      (Real.sqrt α / σ * β)) atTop (𝓝 1) := by
    simpa using ((tendsto_hazardRatio_atTop.comp hu).div_atTop hu).const_add 1
  refine hrat.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun β hβ ↦ ?_)
  dsimp only
  rw [spiderMeanFormula_eq_meanProfile hα β hσ]
  dsimp [meanProfile]
  have hα0 : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
  have hσ0 : σ ≠ 0 := hσ.ne'
  have hβ0 : β ≠ 0 := hβ.ne'
  field_simp

/-- For every $\beta \in \mathbb{R}$, `spiderMeanPrecision τ β` is strictly decreasing in the
precision parameter $\tau \in (0, \infty)$. -/
theorem strictAntiOn_spiderMeanPrecision (β : ℝ) :
    StrictAntiOn (fun τ ↦ spiderMeanPrecision τ β) (Ioi 0) := by
  let g : ℝ → ℝ := fun s ↦ meanProfile (s * β) / s
  let g' : ℝ → ℝ := fun s ↦
    -(hazardRatio (s * β) * (1 + 2 * (s * β) * meanProfile (s * β))) / s ^ 2
  have hg_deriv : ∀ s > 0, HasDerivAt g (g' s) s := by
    intro s hs
    have hlin : HasDerivAt (fun x : ℝ ↦ x * β) β s :=
      ((hasDerivAt_id s).mul_const β).congr_deriv (by ring)
    have hcomp := (hasDerivAt_meanProfile (s * β)).comp s hlin
    have hnum : HasDerivAt (fun x : ℝ ↦ meanProfile (x * β)) (varProfile (s * β) * β) s :=
      hcomp.congr_deriv (by ring)
    refine (hnum.div (hasDerivAt_id s) hs.ne').congr_deriv ?_
    dsimp [g', varProfile, meanProfile]
    have hs0 : s ≠ 0 := hs.ne'
    field_simp; ring
  have hg_anti : StrictAntiOn g (Ioi 0) :=
    strictAntiOn_Ioi_of_hasDerivAt_neg hg_deriv fun s hs ↦ by
      dsimp [g']
      have hpos : 0 < hazardRatio (s * β) * (1 + 2 * (s * β) * meanProfile (s * β)) / s ^ 2 :=
        div_pos (mul_pos (hazardRatio_pos _) (one_add_two_mul_meanProfile_pos _)) (sq_pos_of_pos hs)
      rw [neg_div]
      linarith
  intro τ₁ hτ₁ τ₂ hτ₂ hlt
  dsimp only
  rw [spiderMeanPrecision_eq_meanProfile hτ₁ β, spiderMeanPrecision_eq_meanProfile hτ₂ β]
  exact hg_anti (Real.sqrt_pos.mpr hτ₁) (Real.sqrt_pos.mpr hτ₂) (Real.sqrt_lt_sqrt hτ₁.le hlt)

/-- Direct $(\alpha, \sigma)$ precision comparison for `spiderMeanFormula`: increasing the
precision ratio $\alpha / \sigma^2$ strictly decreases the stationary mean. -/
theorem spiderMeanFormula_lt_of_div_sq_lt {α₁ α₂ σ₁ σ₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (β : ℝ) (hlt : α₁ / σ₁ ^ 2 < α₂ / σ₂ ^ 2) :
    spiderMeanFormula α₂ β σ₂ < spiderMeanFormula α₁ β σ₁ := by
  rw [spiderMeanFormula_eq_spiderMeanPrecision hα₁ β hσ₁,
    spiderMeanFormula_eq_spiderMeanPrecision hα₂ β hσ₂]
  exact strictAntiOn_spiderMeanPrecision β (div_pos hα₁ (sq_pos_of_pos hσ₁))
    (div_pos hα₂ (sq_pos_of_pos hσ₂)) hlt

/-- For every $\beta \in \mathbb{R}$, `spiderMeanPrecision τ β` tends to $+\infty$ as
$\tau \to 0^+$. -/
theorem tendsto_spiderMeanPrecision_nhdsGT_zero (β : ℝ) :
    Tendsto (fun τ ↦ spiderMeanPrecision τ β) (𝓝[>] 0) atTop := by
  have hsqrt0 : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) :=
    ((Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds).trans_eq
      (by rw [Real.sqrt_zero])
  have hsqrt_gt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within Real.sqrt hsqrt0
      (eventually_mem_nhdsWithin.mono fun τ hτ ↦ Real.sqrt_pos.mpr hτ)
  have hinv : Tendsto (fun τ : ℝ ↦ (Real.sqrt τ)⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp hsqrt_gt
  have hm_cont : Continuous meanProfile := continuous_id.add continuous_hazardRatio
  have hm_lim : Tendsto (fun τ : ℝ ↦ meanProfile (Real.sqrt τ * β)) (𝓝[>] 0)
      (𝓝 (meanProfile 0)) := by
    have h0 : Tendsto (fun τ : ℝ ↦ Real.sqrt τ * β) (𝓝[>] 0) (𝓝 0) := by
      simpa using hsqrt0.mul_const β
    exact (hm_cont.tendsto 0).comp h0
  refine (hm_lim.pos_mul_atTop (meanProfile_pos 0) hinv).congr'
    (eventually_mem_nhdsWithin.mono fun τ hτ ↦ ?_)
  dsimp only
  rw [spiderMeanPrecision_eq_meanProfile hτ β, div_eq_mul_inv]

/-- For $\beta > 0$, `spiderMeanPrecision τ β` tends to $\beta$ as $\tau \to +\infty$. -/
theorem tendsto_spiderMeanPrecision_atTop_of_pos {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun τ ↦ spiderMeanPrecision τ β) atTop (𝓝 β) := by
  have hsqrt : Tendsto Real.sqrt atTop atTop := Real.tendsto_sqrt_atTop
  have hu : Tendsto (fun τ : ℝ ↦ Real.sqrt τ * β) atTop atTop :=
    Tendsto.atTop_mul_const hβ hsqrt
  have hrem : Tendsto (fun τ : ℝ ↦ β + hazardRatio (Real.sqrt τ * β) / Real.sqrt τ)
      atTop (𝓝 β) := by
    simpa using ((tendsto_hazardRatio_atTop.comp hu).div_atTop hsqrt).const_add β
  refine hrem.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun τ hτ ↦ ?_)
  dsimp only
  rw [spiderMeanPrecision_eq_meanProfile hτ β]; dsimp [meanProfile]
  have hs0 : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
  field_simp

/-- For $\beta \le 0$, `spiderMeanPrecision τ β` tends to $0$ as $\tau \to +\infty$. -/
theorem tendsto_spiderMeanPrecision_atTop_of_nonpos {β : ℝ} (hβ : β ≤ 0) :
    Tendsto (fun τ ↦ spiderMeanPrecision τ β) atTop (𝓝 0) := by
  have hsqrt : Tendsto Real.sqrt atTop atTop := Real.tendsto_sqrt_atTop
  rcases eq_or_lt_of_le hβ with rfl | hβ_neg
  · refine (tendsto_const_nhds (x := meanProfile 0).div_atTop hsqrt).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun τ hτ ↦ ?_)
    dsimp only
    rw [spiderMeanPrecision_eq_meanProfile hτ 0, mul_zero]
  · have hu : Tendsto (fun τ : ℝ ↦ Real.sqrt τ * β) atTop atBot := by
      have hpos : Tendsto (fun τ : ℝ ↦ Real.sqrt τ * (-β)) atTop atTop :=
        Tendsto.atTop_mul_const (neg_pos.mpr hβ_neg) hsqrt
      exact (tendsto_neg_atTop_atBot.comp hpos).congr fun τ ↦ by dsimp; ring
    refine ((tendsto_meanProfile_atBot.comp hu).div_atTop hsqrt).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun τ hτ ↦ ?_)
    dsimp only
    exact (spiderMeanPrecision_eq_meanProfile hτ β).symm

/-- The stationary spider variance `spiderVarFormula α β σ` is strictly increasing in $\beta$ for
$\alpha > 0$ and $\sigma > 0$. -/
theorem strictMono_spiderVarFormula_beta {α : ℝ} (hα : 0 < α) {σ : ℝ} (hσ : 0 < σ) :
    StrictMono (fun β ↦ spiderVarFormula α β σ) := by
  intro β₁ β₂ hβ; dsimp only
  rw [spiderVarFormula_eq_varProfile hα β₁ σ, spiderVarFormula_eq_varProfile hα β₂ σ]
  exact mul_lt_mul_of_pos_left (strictMono_varProfile
    (mul_lt_mul_of_pos_left hβ (div_pos (Real.sqrt_pos.mpr hα) hσ)))
    (div_pos (sq_pos_of_pos hσ) (mul_pos zero_lt_two hα))

/-- For $\alpha > 0$ and $\sigma > 0$, `spiderVarFormula α β σ` tends to $0$ as
$\beta \to -\infty$. -/
theorem tendsto_spiderVarFormula_atBot {α : ℝ} (hα : 0 < α) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun β ↦ spiderVarFormula α β σ) atBot (𝓝 0) := by
  have hu : Tendsto (fun β : ℝ ↦ Real.sqrt α / σ * β) atBot atBot :=
    Tendsto.const_mul_atBot (div_pos (Real.sqrt_pos.mpr hα) hσ) tendsto_id
  have hlim := (tendsto_varProfile_atBot.comp hu).const_mul (σ ^ 2 / (2 * α))
  rw [mul_zero] at hlim
  exact hlim.congr fun β ↦ (spiderVarFormula_eq_varProfile hα β σ).symm

/-- For $\alpha > 0$ and $\sigma > 0$, `spiderVarFormula α β σ` tends to $\sigma^2 / (2 \alpha)$ as
$\beta \to +\infty$. -/
theorem tendsto_spiderVarFormula_atTop {α : ℝ} (hα : 0 < α) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun β ↦ spiderVarFormula α β σ) atTop (𝓝 (σ ^ 2 / (2 * α))) := by
  have hu : Tendsto (fun β : ℝ ↦ Real.sqrt α / σ * β) atTop atTop :=
    Tendsto.const_mul_atTop (div_pos (Real.sqrt_pos.mpr hα) hσ) tendsto_id
  have hlim := (tendsto_varProfile_atTop.comp hu).const_mul (σ ^ 2 / (2 * α))
  rw [mul_one] at hlim
  exact hlim.congr fun β ↦ (spiderVarFormula_eq_varProfile hα β σ).symm

/-- For every $\beta \in \mathbb{R}$, `spiderVarPrecision τ β` is strictly decreasing in the
precision parameter $\tau \in (0, \infty)$. -/
theorem strictAntiOn_spiderVarPrecision (β : ℝ) :
    StrictAntiOn (fun τ ↦ spiderVarPrecision τ β) (Ioi 0) := by
  let vp' : ℝ → ℝ := fun u ↦
    2 * hazardRatio u * (2 * u ^ 2 + 6 * u * hazardRatio u + 4 * hazardRatio u ^ 2 - 1)
  let g : ℝ → ℝ := fun s ↦ varProfile (s * β) / (2 * s ^ 2)
  let g' : ℝ → ℝ := fun s ↦
    -(2 * varProfile (s * β) - (s * β) * vp' (s * β)) / (2 * s ^ 3)
  have hg_deriv : ∀ s > 0, HasDerivAt g (g' s) s := fun s hs ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ x * β) β s :=
      ((hasDerivAt_id s).mul_const β).congr_deriv (by ring)
    have hcomp := (hasDerivAt_varProfile (s * β)).comp s hlin
    have hnum : HasDerivAt (fun x : ℝ ↦ varProfile (x * β)) (vp' (s * β) * β) s :=
      hcomp.congr_deriv (by ring)
    have hden : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 2) (4 * s) s :=
      ((hasDerivAt_pow 2 s).const_mul 2).congr_deriv (by ring)
    refine (hnum.div hden (by positivity)).congr_deriv ?_
    dsimp [g']; have hs0 : s ≠ 0 := hs.ne'; field_simp; ring
  have hg_anti : StrictAntiOn g (Ioi 0) :=
    strictAntiOn_Ioi_of_hasDerivAt_neg hg_deriv fun s hs ↦ by
      dsimp [g', vp']
      have hpos : 0 < (2 * varProfile (s * β) - (s * β) *
          (2 * hazardRatio (s * β) * (2 * (s * β) ^ 2 + 6 * (s * β) * hazardRatio (s * β) +
            4 * hazardRatio (s * β) ^ 2 - 1))) / (2 * s ^ 3) :=
        div_pos (two_mul_varProfile_sub_deriv_pos (s * β)) (by positivity)
      rw [neg_div]; linarith
  intro τ₁ hτ₁ τ₂ hτ₂ hlt; dsimp only
  have h := hg_anti (Real.sqrt_pos.mpr hτ₁) (Real.sqrt_pos.mpr hτ₂) (Real.sqrt_lt_sqrt hτ₁.le hlt)
  dsimp only [g] at h
  rwa [Real.sq_sqrt hτ₁.le, Real.sq_sqrt hτ₂.le,
    ← spiderVarPrecision_eq_varProfile hτ₁ β, ← spiderVarPrecision_eq_varProfile hτ₂ β] at h

/-- Direct $(\alpha, \sigma)$ precision comparison for `spiderVarFormula`: increasing the
precision ratio $\alpha / \sigma^2$ strictly decreases the stationary variance. -/
theorem spiderVarFormula_lt_of_div_sq_lt {α₁ α₂ σ₁ σ₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (β : ℝ) (hlt : α₁ / σ₁ ^ 2 < α₂ / σ₂ ^ 2) :
    spiderVarFormula α₂ β σ₂ < spiderVarFormula α₁ β σ₁ := by
  rw [spiderVarFormula_eq_spiderVarPrecision hα₁ β hσ₁,
    spiderVarFormula_eq_spiderVarPrecision hα₂ β hσ₂]
  exact strictAntiOn_spiderVarPrecision β (div_pos hα₁ (sq_pos_of_pos hσ₁))
    (div_pos hα₂ (sq_pos_of_pos hσ₂)) hlt

/-- For every $\beta \in \mathbb{R}$, `spiderVarPrecision τ β` tends to $+\infty$ as
$\tau \to 0^+$. -/
theorem tendsto_spiderVarPrecision_nhdsGT_zero (β : ℝ) :
    Tendsto (fun τ ↦ spiderVarPrecision τ β) (𝓝[>] 0) atTop := by
  have hsqrt0 : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) :=
    ((Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds).trans_eq
      (by rw [Real.sqrt_zero])
  have hv_cont : Continuous varProfile :=
    (continuous_const.sub (continuous_const.mul (continuous_hazardRatio.pow 2))).sub
      ((continuous_const.mul continuous_id).mul continuous_hazardRatio)
  have hv_lim : Tendsto (fun τ : ℝ ↦ varProfile (Real.sqrt τ * β)) (𝓝[>] 0)
      (𝓝 (varProfile 0)) := by
    have h0 : Tendsto (fun τ : ℝ ↦ Real.sqrt τ * β) (𝓝[>] 0) (𝓝 0) := by
      simpa using hsqrt0.mul_const β
    exact (hv_cont.tendsto 0).comp h0
  have hinv2 : Tendsto (fun τ : ℝ ↦ (2 * τ)⁻¹) (𝓝[>] 0) atTop := by
    have hid0 : Tendsto (fun τ : ℝ ↦ τ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have h0 : Tendsto (fun τ : ℝ ↦ 2 * τ) (𝓝[>] 0) (𝓝 0) := by
      simpa using hid0.const_mul (2 : ℝ)
    exact tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0
        (eventually_mem_nhdsWithin.mono fun τ hτ ↦ mul_pos zero_lt_two hτ))
  refine (hv_lim.pos_mul_atTop (varProfile_pos 0) hinv2).congr'
    (eventually_mem_nhdsWithin.mono fun τ hτ ↦ ?_)
  dsimp only
  rw [spiderVarPrecision_eq_varProfile hτ β, div_eq_mul_inv]

/-- For every $\beta \in \mathbb{R}$, `spiderVarPrecision τ β` tends to $0$ as
$\tau \to +\infty$. -/
theorem tendsto_spiderVarPrecision_atTop (β : ℝ) :
    Tendsto (fun τ ↦ spiderVarPrecision τ β) atTop (𝓝 0) := by
  have hub : Tendsto (fun τ : ℝ ↦ 1 / (2 * τ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop zero_lt_two tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
    rw [spiderVarPrecision_eq_varProfile hτ β]
    exact div_nonneg (varProfile_pos _).le (by positivity)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
    rw [spiderVarPrecision_eq_varProfile hτ β]
    exact div_le_div_of_nonneg_right (varProfile_le_one _) (by positivity)

end ParameterMonotonicityAndLimits

end Papers.arxiv_2201_03977
