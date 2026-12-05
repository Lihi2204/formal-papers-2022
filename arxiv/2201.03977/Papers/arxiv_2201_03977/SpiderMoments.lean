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

public import Papers.arxiv_2201_03977.SpiderStationary

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Stationary Spider Mean and Variance (`arXiv:2201.03977v1`, Section 5.1)

This module formalizes the closed-form stationary mean and variance of the radial coordinate $X$
for the Ornstein--Uhlenbeck spider diffusion (Proposition 5.4), both in $(\alpha, \beta, \sigma)$
coordinates and in precision coordinates $(\tau = \alpha / \sigma^2, \beta)$, proving exact
agreement with the half-line Lebesgue integrals against `spiderMarginalDensity` as well as strict
positivity for all $\alpha > 0$, $\beta \in \mathbb{R}$, and $\sigma > 0$.

## Main declarations

* `Papers.arxiv_2201_03977.spiderMeanFormula`, `Papers.arxiv_2201_03977.spiderVarFormula`,
  `Papers.arxiv_2201_03977.spiderMeanPrecision`, `Papers.arxiv_2201_03977.spiderVarPrecision`:
  closed-form stationary mean and variance in $(\alpha, \beta, \sigma)$ and $(\tau, \beta)$
  coordinates.
* `Papers.arxiv_2201_03977.spiderMeanFormula_ne_zero`,
  `Papers.arxiv_2201_03977.spiderMeanFormula_zero`,
  `Papers.arxiv_2201_03977.spiderVarFormula_zero`:
  factored $\beta \ne 0$ formula and $\beta = 0$ specializations.
* `Papers.arxiv_2201_03977.integral_mul_spiderMarginalDensity`,
  `Papers.arxiv_2201_03977.integral_sq_sub_spiderMarginalDensity`,
  `Papers.arxiv_2201_03977.spiderMeanFormula_pos`,
  `Papers.arxiv_2201_03977.spiderVarFormula_pos`:
  exact Lebesgue integral evaluations and strict positivity of mean and variance.

## Source correspondence

Corresponds to `paper_arxiv.tex` (`arXiv:2201.03977v1`), Section 5.1,
Proposition 5.4 (, lines 1716–1748):

*  and $\beta \ne 0$ closed forms:
  `spiderMeanFormula`, `spiderVarFormula`, `spiderMeanPrecision`, `spiderVarPrecision`,
  `spiderMeanFormula_eq_spiderMeanPrecision`, `spiderVarFormula_eq_spiderVarPrecision`,
  `spiderMeanFormula_ne_zero`, `spiderMeanFormula_zero`, `spiderVarFormula_zero`,
  `integral_mul_spiderMarginalDensity`, `integral_sq_sub_spiderMarginalDensity`,
  `spiderMeanFormula_pos`, `spiderVarFormula_pos`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_03977

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Closed-form stationary mean and variance expressions -/

section MomentFormulas

/-- Closed-form stationary mean
$\mathbb{E}[X] = \beta + \frac{\sigma}{\sqrt{\pi \alpha}}
  \frac{\exp(-\alpha \beta^2 / \sigma^2)}{1 + \mathrm{Erf}(\sqrt{\alpha}\beta / \sigma)}$. -/
def spiderMeanFormula (α β σ : ℝ) : ℝ :=
  β + σ / Real.sqrt (Real.pi * α) * Real.exp (-α * β ^ 2 / σ ^ 2) /
    (1 + TauCeti.Real.erf (Real.sqrt α * β / σ))

/-- Definitional expansion of `spiderMeanFormula`. -/
theorem spiderMeanFormula_def (α β σ : ℝ) :
    spiderMeanFormula α β σ =
      β + σ / Real.sqrt (Real.pi * α) * Real.exp (-α * β ^ 2 / σ ^ 2) /
        (1 + TauCeti.Real.erf (Real.sqrt α * β / σ)) := by rfl

/-- Closed-form stationary variance
$\mathrm{Var}[X] = \frac{\sigma^2}{2 \alpha} \left(1 - \frac{2}{\pi}
  \frac{\exp(-2 \alpha \beta^2 / \sigma^2)}{(1 + \mathrm{Erf}(\sqrt{\alpha}\beta / \sigma))^2}
  - \frac{2 \beta \sqrt{\alpha}}{\sqrt{\pi} \sigma}
    \frac{\exp(-\alpha \beta^2 / \sigma^2)}
      {1 + \mathrm{Erf}(\sqrt{\alpha}\beta / \sigma)}\right)$. -/
def spiderVarFormula (α β σ : ℝ) : ℝ :=
  σ ^ 2 / (2 * α) *
    (1 - 2 / Real.pi * Real.exp (-2 * α * β ^ 2 / σ ^ 2) /
        (1 + TauCeti.Real.erf (Real.sqrt α * β / σ)) ^ 2 -
      2 * β * Real.sqrt α / (Real.sqrt Real.pi * σ) * Real.exp (-α * β ^ 2 / σ ^ 2) /
        (1 + TauCeti.Real.erf (Real.sqrt α * β / σ)))

/-- Definitional expansion of `spiderVarFormula`. -/
theorem spiderVarFormula_def (α β σ : ℝ) :
    spiderVarFormula α β σ =
      σ ^ 2 / (2 * α) *
        (1 - 2 / Real.pi * Real.exp (-2 * α * β ^ 2 / σ ^ 2) /
            (1 + TauCeti.Real.erf (Real.sqrt α * β / σ)) ^ 2 -
          2 * β * Real.sqrt α / (Real.sqrt Real.pi * σ) * Real.exp (-α * β ^ 2 / σ ^ 2) /
            (1 + TauCeti.Real.erf (Real.sqrt α * β / σ))) := by rfl

/-- Precision-parametrized stationary mean $\mathbb{E}[X]$ as a function of
$\tau = \alpha / \sigma^2 > 0$ and $\beta \in \mathbb{R}$. -/
def spiderMeanPrecision (τ β : ℝ) : ℝ :=
  β + 1 / Real.sqrt (Real.pi * τ) * Real.exp (-τ * β ^ 2) /
    (1 + TauCeti.Real.erf (Real.sqrt τ * β))

/-- Definitional expansion of `spiderMeanPrecision`. -/
theorem spiderMeanPrecision_def (τ β : ℝ) :
    spiderMeanPrecision τ β =
      β + 1 / Real.sqrt (Real.pi * τ) * Real.exp (-τ * β ^ 2) /
        (1 + TauCeti.Real.erf (Real.sqrt τ * β)) := by rfl

/-- Precision-parametrized stationary variance $\mathrm{Var}[X]$ as a function of
$\tau = \alpha / \sigma^2 > 0$ and $\beta \in \mathbb{R}$. -/
def spiderVarPrecision (τ β : ℝ) : ℝ :=
  1 / (2 * τ) *
    (1 - 2 / Real.pi * Real.exp (-2 * τ * β ^ 2) /
        (1 + TauCeti.Real.erf (Real.sqrt τ * β)) ^ 2 -
      2 * β * Real.sqrt τ / Real.sqrt Real.pi * Real.exp (-τ * β ^ 2) /
        (1 + TauCeti.Real.erf (Real.sqrt τ * β)))

/-- Definitional expansion of `spiderVarPrecision`. -/
theorem spiderVarPrecision_def (τ β : ℝ) :
    spiderVarPrecision τ β =
      1 / (2 * τ) *
        (1 - 2 / Real.pi * Real.exp (-2 * τ * β ^ 2) /
            (1 + TauCeti.Real.erf (Real.sqrt τ * β)) ^ 2 -
          2 * β * Real.sqrt τ / Real.sqrt Real.pi * Real.exp (-τ * β ^ 2) /
            (1 + TauCeti.Real.erf (Real.sqrt τ * β))) := by rfl

/-- Reparametrization identity `spiderMeanFormula α β σ = spiderMeanPrecision (α / σ ^ 2) β`
for $\alpha > 0$ and $\sigma > 0$. -/
theorem spiderMeanFormula_eq_spiderMeanPrecision {α : ℝ} (hα : 0 < α) (β : ℝ)
    {σ : ℝ} (hσ : 0 < σ) :
    spiderMeanFormula α β σ = spiderMeanPrecision (α / σ ^ 2) β := by
  rw [spiderMeanFormula_def, spiderMeanPrecision_def]
  have hsqrt : Real.sqrt (α / σ ^ 2) = Real.sqrt α / σ := by
    rw [Real.sqrt_div hα.le, Real.sqrt_sq hσ.le]
  rw [Real.sqrt_mul Real.pi_pos.le, Real.sqrt_mul Real.pi_pos.le, hsqrt,
    show -(α / σ ^ 2) * β ^ 2 = -α * β ^ 2 / σ ^ 2 by ring,
    show Real.sqrt α / σ * β = Real.sqrt α * β / σ by ring]
  have hα0 : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
  have hσ0 : σ ≠ 0 := hσ.ne'
  have hpi0 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp

/-- Reparametrization identity `spiderVarFormula α β σ = spiderVarPrecision (α / σ ^ 2) β`
for $\alpha > 0$ and $\sigma > 0$. -/
theorem spiderVarFormula_eq_spiderVarPrecision {α : ℝ} (hα : 0 < α) (β : ℝ)
    {σ : ℝ} (hσ : 0 < σ) :
    spiderVarFormula α β σ = spiderVarPrecision (α / σ ^ 2) β := by
  rw [spiderVarFormula_def, spiderVarPrecision_def]
  have hsqrt : Real.sqrt (α / σ ^ 2) = Real.sqrt α / σ := by
    rw [Real.sqrt_div hα.le, Real.sqrt_sq hσ.le]
  rw [hsqrt, show -(α / σ ^ 2) * β ^ 2 = -α * β ^ 2 / σ ^ 2 by ring,
    show -2 * (α / σ ^ 2) * β ^ 2 = -2 * α * β ^ 2 / σ ^ 2 by ring,
    show Real.sqrt α / σ * β = Real.sqrt α * β / σ by ring]
  have hα0 : α ≠ 0 := hα.ne'
  have hσ0 : σ ≠ 0 := hσ.ne'
  have hpi0 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  congr 1
  · field_simp
  · congr 1
    field_simp

/-- Factored form of `spiderMeanFormula` when $\beta \ne 0$ and $\alpha > 0$. -/
theorem spiderMeanFormula_ne_zero {α : ℝ} (hα : 0 < α) {β : ℝ} (hβ : β ≠ 0) (σ : ℝ) :
    spiderMeanFormula α β σ =
      β * (1 + (1 / Real.sqrt Real.pi) * (σ / (Real.sqrt α * β)) *
        (Real.exp (-α * β ^ 2 / σ ^ 2) /
          (1 + TauCeti.Real.erf (Real.sqrt α * β / σ)))) := by
  rw [spiderMeanFormula_def, Real.sqrt_mul Real.pi_pos.le α]
  have hα0 : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
  have hpi0 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp

/-- Evaluation of `spiderMeanFormula` at $\beta = 0$:
$\mathbb{E}[X] = \sigma / \sqrt{\pi \alpha}$. -/
@[simp, grind =]
theorem spiderMeanFormula_zero (α σ : ℝ) :
    spiderMeanFormula α 0 σ = σ / Real.sqrt (Real.pi * α) := by
  simp [spiderMeanFormula_def, TauCeti.Real.erf_zero]

/-- Evaluation of `spiderVarFormula` at $\beta = 0$:
$\mathrm{Var}[X] = \frac{\sigma^2}{2 \alpha} (1 - 2 / \pi)$. -/
@[simp, grind =]
theorem spiderVarFormula_zero (α σ : ℝ) :
    spiderVarFormula α 0 σ = σ ^ 2 / (2 * α) * (1 - 2 / Real.pi) := by
  simp [spiderVarFormula_def, TauCeti.Real.erf_zero]

end MomentFormulas

/-! ### 2. Half-line Gaussian moment integrals and strict positivity -/

section MomentIntegrals

private lemma exponent_complete_square {α : ℝ} (hα : 0 ≤ α) (β : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (x : ℝ) :
    -(2 * α * x / σ ^ 2) * (x / 2 - β) =
      α * β ^ 2 / σ ^ 2 - (Real.sqrt α / σ * (x - β)) ^ 2 := by
  have hsq : (Real.sqrt α / σ * (x - β)) ^ 2 = α * (x - β) ^ 2 / σ ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt hα]; ring
  rw [hsq]; field_simp; ring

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

private lemma integral_and_integrable_Ici_sub_mul_exp {a : ℝ} (ha : 0 < a) (β : ℝ) :
    IntegrableOn (fun x ↦ (x - β) * Real.exp (-((a * (x - β)) ^ 2))) (Ici 0) ∧
      ∫ x in Ici (0 : ℝ), (x - β) * Real.exp (-((a * (x - β)) ^ 2)) =
        (1 / (2 * a ^ 2)) * Real.exp (-(a ^ 2 * β ^ 2)) := by
  let F : ℝ → ℝ := fun x ↦ -(1 / (2 * a ^ 2)) * Real.exp (-((a * (x - β)) ^ 2))
  have hderiv : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt F ((x - β) * Real.exp (-((a * (x - β)) ^ 2))) x := by
    intro x _
    have hlin : HasDerivAt (fun y ↦ a * (y - β)) a x := by
      simpa using ((hasDerivAt_id x).sub_const β).const_mul a
    have hq : HasDerivAt (fun y : ℝ ↦ -((a * (y - β)) ^ 2)) (-(2 * a ^ 2 * (x - β))) x :=
      (hlin.pow 2).fun_neg.congr_deriv (by ring)
    refine ((hq.exp).const_mul (-(1 / (2 * a ^ 2)))).congr_deriv ?_
    have ha0 : a ≠ 0 := ha.ne'; field_simp
  have hcont : ContinuousWithinAt F (Ici 0) 0 :=
    (continuous_const.mul (Real.continuous_exp.comp
      (((continuous_const.mul (continuous_id.sub continuous_const)).pow 2).neg))).continuousWithinAt
  have hsq : Tendsto (fun u : ℝ ↦ u ^ 2) atTop atTop := tendsto_pow_atTop (by decide)
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-((a * (x - β)) ^ 2))) atTop (𝓝 0) :=
      Real.tendsto_exp_comp_nhds_zero.mpr (tendsto_neg_atTop_atBot.comp
        (hsq.comp (Tendsto.const_mul_atTop ha (tendsto_atTop_add_const_right atTop (-β)
          tendsto_id))))
    have h0 := hexp.const_mul (-(1 / (2 * a ^ 2)))
    rwa [mul_zero] at h0
  have hint : IntegrableOn (fun x ↦ (x - β) * Real.exp (-((a * (x - β)) ^ 2))) (Ioi 0) := by
    let M := max β 0
    have hint_l : IntegrableOn (fun x ↦ (x - β) * Real.exp (-((a * (x - β)) ^ 2))) (Ioc 0 M) :=
      (((continuous_id.sub continuous_const).mul (Real.continuous_exp.comp
        (((continuous_const.mul (continuous_id.sub continuous_const)).pow 2).neg))).continuousOn
          |>.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hint_r : IntegrableOn (fun x ↦ (x - β) * Real.exp (-((a * (x - β)) ^ 2))) (Ioi M) :=
      integrableOn_Ioi_deriv_of_nonneg
        ((continuous_const.mul (Real.continuous_exp.comp
          (((continuous_const.mul
            (continuous_id.sub continuous_const)).pow 2).neg))).continuousWithinAt)
        (fun x hx ↦ hderiv x (lt_of_le_of_lt (le_max_right β 0) hx))
        (fun x hx ↦ mul_nonneg (by linarith [le_max_left β 0, mem_Ioi.mp hx])
          (Real.exp_nonneg _)) hlim
    rw [← Ioc_union_Ioi_eq_Ioi (le_max_right β 0)]; exact hint_l.union hint_r
  refine ⟨by rwa [integrableOn_Ici_iff_integrableOn_Ioi], ?_⟩
  rw [integral_Ici_eq_integral_Ioi, integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint hlim]
  dsimp [F]; rw [show -((a * ((0 : ℝ) - β)) ^ 2) = -(a ^ 2 * β ^ 2) by ring]; ring

private lemma integral_and_integrable_Ici_sq_sub_mul_exp {a : ℝ} (ha : 0 < a) (β : ℝ) :
    IntegrableOn (fun x ↦ (x - β) ^ 2 * Real.exp (-((a * (x - β)) ^ 2))) (Ici 0) ∧
      ∫ x in Ici (0 : ℝ), (x - β) ^ 2 * Real.exp (-((a * (x - β)) ^ 2)) =
        (1 / (2 * a ^ 2)) * (-β * Real.exp (-(a ^ 2 * β ^ 2)) +
          Real.sqrt Real.pi / (2 * a) * (1 + TauCeti.Real.erf (a * β))) := by
  let F : ℝ → ℝ := fun x ↦ (1 / (2 * a ^ 2)) *
    (-(x - β) * Real.exp (-((a * (x - β)) ^ 2)) +
      Real.sqrt Real.pi / (2 * a) * TauCeti.Real.erf (a * (x - β)))
  have hderiv : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt F ((x - β) ^ 2 * Real.exp (-((a * (x - β)) ^ 2))) x := by
    intro x _
    have hlin1 : HasDerivAt (fun y : ℝ ↦ -(y - β)) (-1) x :=
      ((hasDerivAt_id x).sub_const β).fun_neg
    have hlin : HasDerivAt (fun y : ℝ ↦ a * (y - β)) a x := by
      simpa using ((hasDerivAt_id x).sub_const β).const_mul a
    have hq : HasDerivAt (fun y : ℝ ↦ -((a * (y - β)) ^ 2)) (-(2 * a ^ 2 * (x - β))) x :=
      (hlin.pow 2).fun_neg.congr_deriv (by ring)
    have herf_d : HasDerivAt (fun y ↦ Real.sqrt Real.pi / (2 * a) *
        TauCeti.Real.erf (a * (y - β))) (Real.exp (-((a * (x - β)) ^ 2))) x := by
      refine (((TauCeti.Real.hasDerivAt_erf (a * (x - β))).comp x hlin).const_mul
        (Real.sqrt Real.pi / (2 * a))).congr_deriv ?_
      have ha0 : a ≠ 0 := ha.ne'
      have hpi0 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      field_simp
    refine (((hlin1.mul hq.exp).add herf_d).const_mul (1 / (2 * a ^ 2))).congr_deriv ?_
    have ha0 : a ≠ 0 := ha.ne'; field_simp; ring
  have hcont : ContinuousWithinAt F (Ici 0) 0 :=
    (continuous_const.mul (((continuous_id.sub continuous_const).neg.mul (Real.continuous_exp.comp
      (((continuous_const.mul (continuous_id.sub continuous_const)).pow 2).neg))).add
      (continuous_const.mul (TauCeti.Real.continuous_erf.comp
        (continuous_const.mul (continuous_id.sub continuous_const)))))).continuousWithinAt
  have hu : Tendsto (fun x : ℝ ↦ a * (x - β)) atTop atTop :=
    Tendsto.const_mul_atTop ha (tendsto_atTop_add_const_right atTop (-β) tendsto_id)
  have hlim : Tendsto F atTop (𝓝 ((1 / (2 * a ^ 2)) * (0 + Real.sqrt Real.pi / (2 * a) * 1))) := by
    refine tendsto_const_nhds.mul (Tendsto.add ?_
      (tendsto_const_nhds.mul (TauCeti.Real.tendsto_erf_atTop.comp hu)))
    have h0 : Tendsto (fun x : ℝ ↦ (-1 / a) * ((a * (x - β)) * Real.exp (-((a * (x - β)) ^ 2))))
        atTop (𝓝 0) := by
      simpa using (tendsto_mul_exp_neg_sq_atTop.comp hu).const_mul (-1 / a)
    refine h0.congr fun x ↦ ?_; have ha0 : a ≠ 0 := ha.ne'; field_simp
  have hnn : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ (x - β) ^ 2 * Real.exp (-((a * (x - β)) ^ 2)) :=
    fun _ _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)
  have hint_oi : IntegrableOn (fun x ↦ (x - β) ^ 2 * Real.exp (-((a * (x - β)) ^ 2))) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg hcont hderiv hnn hlim
  refine ⟨by rwa [integrableOn_Ici_iff_integrableOn_Ioi], ?_⟩
  rw [integral_Ici_eq_integral_Ioi, integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hnn hlim]
  dsimp [F]
  rw [show a * ((0 : ℝ) - β) = -(a * β) by ring, TauCeti.Real.erf_neg,
    show -((-(a * β)) ^ 2) = -(a ^ 2 * β ^ 2) by ring]
  ring

/-- Exact stationary mean $\int_{[0, \infty)} x \, w(x)\,dx = \mathrm{spiderMeanFormula}\,\alpha\,
\beta\,\sigma$ for $\alpha > 0$ and $\sigma > 0$. -/
theorem integral_mul_spiderMarginalDensity {α : ℝ} (hα : 0 < α) (β : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ x in Ici (0 : ℝ), x * spiderMarginalDensity α β σ x = spiderMeanFormula α β σ := by
  let a := Real.sqrt α / σ
  have ha : 0 < a := div_pos (Real.sqrt_pos.mpr hα) hσ
  let c := (1 / spiderNormConst α β σ) * Real.exp (α * β ^ 2 / σ ^ 2)
  have hw_eq : ∀ x, spiderMarginalDensity α β σ x = c * Real.exp (-((a * (x - β)) ^ 2)) := by
    intro x; rw [spiderMarginalDensity_def, exponent_complete_square hα.le β hσ.ne' x,
      sub_eq_add_neg, Real.exp_add]; dsimp [c, a]; ring
  have hsplit : ∀ x, x * spiderMarginalDensity α β σ x =
      β * spiderMarginalDensity α β σ x + c * ((x - β) * Real.exp (-((a * (x - β)) ^ 2))) := by
    intro x; rw [hw_eq x]; ring
  simp_rw [hsplit]
  have hint1 : IntegrableOn (fun x ↦ β * spiderMarginalDensity α β σ x) (Ici 0) :=
    (integrableOn_spiderMarginalDensity hα β hσ).const_mul β
  have hint2 := (integral_and_integrable_Ici_sub_mul_exp ha β).1.const_mul c
  rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul,
    integral_spiderMarginalDensity_eq_one hα β hσ,
    (integral_and_integrable_Ici_sub_mul_exp ha β).2, spiderMeanFormula_def]
  dsimp [c, a]
  rw [spiderNormConst_def, Real.sqrt_mul Real.pi_pos.le α]
  have ha_sq : (Real.sqrt α / σ) ^ 2 = α / σ ^ 2 := by rw [div_pow, Real.sq_sqrt hα.le]
  have herf_arg : Real.sqrt α / σ * β = Real.sqrt α * β / σ := by ring
  rw [herf_arg, ha_sq, show -(α / σ ^ 2 * β ^ 2) = -α * β ^ 2 / σ ^ 2 by ring]
  set E := 1 + TauCeti.Real.erf (Real.sqrt α * β / σ)
  set exPos := Real.exp (α * β ^ 2 / σ ^ 2)
  set exNeg := Real.exp (-α * β ^ 2 / σ ^ 2)
  have hE0 : E ≠ 0 := by
    dsimp [E]; linarith [(abs_lt.mp (TauCeti.Real.abs_erf_lt_one (Real.sqrt α * β / σ))).1]
  have hα0 : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
  have hα_ne : α ≠ 0 := hα.ne'
  have hσ0 : σ ≠ 0 := hσ.ne'
  have hpi0 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hexp0 : exPos ≠ 0 := by dsimp [exPos]; exact (Real.exp_pos _).ne'
  field_simp
  linear_combination σ * exNeg * Real.mul_self_sqrt hα.le

/-- Exact stationary variance
$\int_{[0, \infty)} (x - \mathbb{E}[X])^2 w(x)\,dx =
  \mathrm{spiderVarFormula}\,\alpha\,\beta\,\sigma$ for $\alpha > 0$ and $\sigma > 0$. -/
theorem integral_sq_sub_spiderMarginalDensity {α : ℝ} (hα : 0 < α) (β : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ x in Ici (0 : ℝ), (x - spiderMeanFormula α β σ) ^ 2 * spiderMarginalDensity α β σ x =
      spiderVarFormula α β σ := by
  let a := Real.sqrt α / σ
  have ha : 0 < a := div_pos (Real.sqrt_pos.mpr hα) hσ
  let c := (1 / spiderNormConst α β σ) * Real.exp (α * β ^ 2 / σ ^ 2)
  let δ := spiderMeanFormula α β σ - β
  have hw_eq : ∀ x, spiderMarginalDensity α β σ x = c * Real.exp (-((a * (x - β)) ^ 2)) := by
    intro x; rw [spiderMarginalDensity_def, exponent_complete_square hα.le β hσ.ne' x,
      sub_eq_add_neg, Real.exp_add]; dsimp [c, a]; ring
  have hsplit : ∀ x, (x - spiderMeanFormula α β σ) ^ 2 * spiderMarginalDensity α β σ x =
      (c * ((x - β) ^ 2 * Real.exp (-((a * (x - β)) ^ 2))) -
        2 * δ * (c * ((x - β) * Real.exp (-((a * (x - β)) ^ 2))))) +
        δ ^ 2 * spiderMarginalDensity α β σ x := by
    intro x; rw [hw_eq x]; dsimp [δ]; ring
  simp_rw [hsplit]
  have hint2 := (integral_and_integrable_Ici_sq_sub_mul_exp ha β).1.const_mul c
  have hint1 := ((integral_and_integrable_Ici_sub_mul_exp ha β).1.const_mul c).const_mul (2 * δ)
  have hint21 : IntegrableOn (fun x ↦ c * ((x - β) ^ 2 * Real.exp (-((a * (x - β)) ^ 2))) -
      2 * δ * (c * ((x - β) * Real.exp (-((a * (x - β)) ^ 2))))) (Ici 0) := hint2.sub hint1
  have hint0 := (integrableOn_spiderMarginalDensity hα β hσ).const_mul (δ ^ 2)
  rw [integral_add hint21 hint0, integral_sub hint2 hint1,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    (integral_and_integrable_Ici_sq_sub_mul_exp ha β).2,
    (integral_and_integrable_Ici_sub_mul_exp ha β).2,
    integral_spiderMarginalDensity_eq_one hα β hσ]
  let u := Real.sqrt α * β / σ
  let r := (1 / Real.sqrt Real.pi) * Real.exp (-(u ^ 2)) / (1 + TauCeti.Real.erf u)
  have haβ : a * β = u := by dsimp [a, u]; ring
  have hδ_eq : δ = (σ / Real.sqrt α) * r := by
    dsimp [δ, r, u]; rw [spiderMeanFormula_def, Real.sqrt_mul Real.pi_pos.le α]
    have hα0 : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
    have hpi0 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hexp_u : -((Real.sqrt α * β / σ) ^ 2) = -α * β ^ 2 / σ ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt hα.le]; ring
    rw [hexp_u]
    set E0 := 1 + TauCeti.Real.erf (Real.sqrt α * β / σ)
    set ex0 := Real.exp (-α * β ^ 2 / σ ^ 2)
    field_simp; ring
  have h1u : 1 + TauCeti.Real.erf u ≠ 0 := by
    linarith [(abs_lt.mp (TauCeti.Real.abs_erf_lt_one u)).1]
  have hc_simp : c = (2 * a / (Real.sqrt Real.pi * (1 + TauCeti.Real.erf u))) := by
    dsimp [c, a]; rw [spiderNormConst_def, show Real.sqrt α / σ * β = u by dsimp [u]; ring]
    have hα0 : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
    have hσ0 : σ ≠ 0 := hσ.ne'
    have hpi0 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hexp0 : Real.exp (α * β ^ 2 / σ ^ 2) ≠ 0 := (Real.exp_pos _).ne'
    field_simp
  have hterm1 : c * ((1 / (2 * a ^ 2)) * Real.exp (-(a ^ 2 * β ^ 2))) = (σ / Real.sqrt α) * r := by
    rw [hc_simp, show a ^ 2 * β ^ 2 = u ^ 2 by rw [← mul_pow, haβ]]
    dsimp [a, r]
    have hα0 : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
    have hσ0 : σ ≠ 0 := hσ.ne'
    have hpi0 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp
  have hterm2 : c * ((1 / (2 * a ^ 2)) * (-β * Real.exp (-(a ^ 2 * β ^ 2)) +
      Real.sqrt Real.pi / (2 * a) * (1 + TauCeti.Real.erf (a * β)))) =
      (σ ^ 2 / (2 * α)) * (1 - 2 * u * r) := by
    rw [hc_simp, haβ, show a ^ 2 * β ^ 2 = u ^ 2 by rw [← mul_pow, haβ]]
    set E := 1 + TauCeti.Real.erf u
    set exU := Real.exp (-(u ^ 2))
    have hE0 : E ≠ 0 := h1u
    have hr_ex : r = (1 / Real.sqrt Real.pi) * exU / E := rfl
    rw [hr_ex]
    dsimp [a, u]
    have hα0 : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
    have hα_ne : α ≠ 0 := hα.ne'
    have hσ0 : σ ≠ 0 := hσ.ne'
    have hpi0 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp
    rw [Real.sq_sqrt hα.le]
    ring
  rw [hterm2, hterm1, hδ_eq, mul_one, spiderVarFormula_def]
  have hr_sq : r ^ 2 = (1 / Real.pi) * Real.exp (-2 * α * β ^ 2 / σ ^ 2) /
      (1 + TauCeti.Real.erf u) ^ 2 := by
    dsimp [r, u]
    have hexp2 : Real.exp (-((Real.sqrt α * β / σ) ^ 2)) ^ 2 =
        Real.exp (-2 * α * β ^ 2 / σ ^ 2) := by
      rw [← Real.exp_nat_mul, Nat.cast_ofNat, div_pow, mul_pow, Real.sq_sqrt hα.le]
      congr 1; ring
    rw [div_pow, mul_pow, div_pow, one_pow, Real.sq_sqrt Real.pi_pos.le, hexp2]
  have hur : u * r = β * Real.sqrt α / (Real.sqrt Real.pi * σ) *
      Real.exp (-α * β ^ 2 / σ ^ 2) / (1 + TauCeti.Real.erf u) := by
    dsimp [r, u]
    have hexp1 : -((Real.sqrt α * β / σ) ^ 2) = -α * β ^ 2 / σ ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt hα.le]; ring
    rw [hexp1]; ring
  have hstep1 : ∀ u0 r0 : ℝ,
      σ ^ 2 / (2 * α) * (1 - 2 * u0 * r0) - 2 * (σ / Real.sqrt α * r0) * (σ / Real.sqrt α * r0) +
        (σ / Real.sqrt α * r0) ^ 2 =
      σ ^ 2 / (2 * α) * (1 - 2 * r0 ^ 2 - 2 * u0 * r0) := by
    intro u0 r0
    have hα0 : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
    have hα_ne : α ≠ 0 := hα.ne'
    field_simp
    rw [Real.sq_sqrt hα.le]
    ring
  rw [hstep1 u r, hr_sq, show 2 * u * r = 2 * (u * r) by ring, hur]
  dsimp [u]; ring

/-- Strict positivity $\mathbb{E}[X] > 0$ of `spiderMeanFormula` for $\alpha > 0, \sigma > 0$. -/
theorem spiderMeanFormula_pos {α : ℝ} (hα : 0 < α) (β : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    0 < spiderMeanFormula α β σ := by
  rw [← integral_mul_spiderMarginalDensity hα β hσ]
  let f : ℝ → ℝ := fun x ↦ x * spiderMarginalDensity α β σ x
  have hnn : ∀ᵐ x ∂(volume.restrict (Ici (0 : ℝ))), 0 ≤ f x := by
    rw [ae_restrict_iff' measurableSet_Ici]
    exact Eventually.of_forall fun x hx ↦
      mul_nonneg hx (spiderMarginalDensity_pos hα β hσ x).le
  have hint : IntegrableOn f (Ici 0) := by
    let a := Real.sqrt α / σ
    have ha : 0 < a := div_pos (Real.sqrt_pos.mpr hα) hσ
    let c := (1 / spiderNormConst α β σ) * Real.exp (α * β ^ 2 / σ ^ 2)
    have hw_eq : ∀ x, spiderMarginalDensity α β σ x = c * Real.exp (-((a * (x - β)) ^ 2)) := by
      intro x; rw [spiderMarginalDensity_def, exponent_complete_square hα.le β hσ.ne' x,
        sub_eq_add_neg, Real.exp_add]; dsimp [c, a]; ring
    have heq : f = fun x ↦ β * spiderMarginalDensity α β σ x +
        c * ((x - β) * Real.exp (-((a * (x - β)) ^ 2))) := by
      ext x; dsimp [f]; rw [hw_eq x]; ring
    rw [heq]
    exact ((integrableOn_spiderMarginalDensity hα β hσ).const_mul β).add
      ((integral_and_integrable_Ici_sub_mul_exp ha β).1.const_mul c)
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hint]
  have hsub : Ioo (1 : ℝ) 2 ⊆ Function.support f ∩ Ici 0 := fun x hx ↦
    ⟨(mul_pos (by linarith [hx.1]) (spiderMarginalDensity_pos hα β hσ x)).ne',
      mem_Ici.mpr (by linarith [hx.1])⟩
  exact lt_of_lt_of_le (by simp) (measure_mono hsub)

/-- Strict positivity $\mathrm{Var}[X] > 0$ of `spiderVarFormula` for $\alpha > 0, \sigma > 0$. -/
theorem spiderVarFormula_pos {α : ℝ} (hα : 0 < α) (β : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    0 < spiderVarFormula α β σ := by
  rw [← integral_sq_sub_spiderMarginalDensity hα β hσ]
  let m := spiderMeanFormula α β σ
  let f : ℝ → ℝ := fun x ↦ (x - m) ^ 2 * spiderMarginalDensity α β σ x
  have hnn : ∀ x, 0 ≤ f x := fun x ↦
    mul_nonneg (sq_nonneg _) (spiderMarginalDensity_pos hα β hσ x).le
  have hint : IntegrableOn f (Ici 0) := by
    let a := Real.sqrt α / σ
    have ha : 0 < a := div_pos (Real.sqrt_pos.mpr hα) hσ
    let c := (1 / spiderNormConst α β σ) * Real.exp (α * β ^ 2 / σ ^ 2)
    let δ := m - β
    have hw_eq : ∀ x, spiderMarginalDensity α β σ x = c * Real.exp (-((a * (x - β)) ^ 2)) := by
      intro x; rw [spiderMarginalDensity_def, exponent_complete_square hα.le β hσ.ne' x,
        sub_eq_add_neg, Real.exp_add]; dsimp [c, a]; ring
    have heq : f = fun x ↦ (c * ((x - β) ^ 2 * Real.exp (-((a * (x - β)) ^ 2))) -
        2 * δ * (c * ((x - β) * Real.exp (-((a * (x - β)) ^ 2))))) +
        δ ^ 2 * spiderMarginalDensity α β σ x := by
      ext x; dsimp [f, δ]; rw [hw_eq x]; ring
    rw [heq]
    exact (((integral_and_integrable_Ici_sq_sub_mul_exp ha β).1.const_mul c).sub
      (((integral_and_integrable_Ici_sub_mul_exp ha β).1.const_mul c).const_mul (2 * δ))).add
      ((integrableOn_spiderMarginalDensity hα β hσ).const_mul (δ ^ 2))
  rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hnn) hint]
  let x₀ := max m 0 + 1
  have hsub : Ioo x₀ (x₀ + 1) ⊆ Function.support f ∩ Ici 0 := by
    intro x hx
    have hx0 : max m 0 + 1 < x := hx.1
    refine ⟨?_, mem_Ici.mpr (by linarith [hx0, le_max_right m 0])⟩
    have hxm : x - m ≠ 0 := by linarith [hx0, le_max_left m 0]
    exact (mul_pos (sq_pos_of_ne_zero hxm) (spiderMarginalDensity_pos hα β hσ x)).ne'
  exact lt_of_lt_of_le (by simp) (measure_mono hsub)

end MomentIntegrals

end Papers.arxiv_2201_03977
