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

public import Papers.arxiv_2201_03977.DiffusionApproximation
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Stationary Spider Density, Uniqueness, and Unimodality (`arXiv:2201.03977v1`, Section 5.1)

This module formalizes the steady-state Ornstein--Uhlenbeck spider distribution, exact half-line
Gaussian normalization, stationary Fokker--Planck ODE uniqueness, long-time convergence of the
zero-drift reflected kernel, origin probability-current balance, symmetric Ehrenfest doubling, and
sharp unimodality on $[0, \infty)$:

## Main declarations

* `Papers.arxiv_2201_03977.spiderNormConst`, `Papers.arxiv_2201_03977.spiderMarginalDensity`,
  `Papers.arxiv_2201_03977.spiderJointDensity`,
  `Papers.arxiv_2201_03977.integral_spiderMarginalDensity_eq_one`,
  `Papers.arxiv_2201_03977.isSpiderDiffusionDensity_spiderJointDensity`,
  `Papers.arxiv_2201_03977.eq_spiderJointDensity_of_stationary_ode`,
  `Papers.arxiv_2201_03977.tendsto_reflectedZeroDriftSpiderKernel_atTop`:
  stationary spider density, exact Gaussian normalization, stationarity, ODE uniqueness, and
  long-time convergence of `reflectedZeroDriftSpiderKernel`.
* `Papers.arxiv_2201_03977.spiderJointDensity_origin_currentBalance`,
  `Papers.arxiv_2201_03977.classicalEhrenfestDiffDensity`,
  `Papers.arxiv_2201_03977.spiderMarginalDensity_zero_beta_eq_two_mul`,
  `Papers.arxiv_2201_03977.strictMonoOn_spiderMarginalDensity`,
  `Papers.arxiv_2201_03977.strictAntiOn_spiderMarginalDensity`,
  `Papers.arxiv_2201_03977.isMaxOn_spiderMarginalDensity_max`,
  `Papers.arxiv_2201_03977.exists_neg_beta_mode_ne_beta`:
  origin current balance, $\beta = 0$ comparison, and sharp unimodality on $[0, \infty)$.

## Source correspondence

Corresponds to `paper_arxiv.tex` (`arXiv:2201.03977v1`), Section 5.1
(lines 1603–1714):

* , , ,
  , ,  (Proposition 5.3):
  `spiderNormConst`, `spiderMarginalDensity`, `spiderJointDensity`,
  `integral_spiderMarginalDensity_eq_one`, `sum_integral_spiderJointDensity_eq_one`,
  `isSpiderDiffusionDensity_spiderJointDensity`, `cumulativeSpiderDensity_spiderJointDensity`,
  `eq_spiderJointDensity_of_stationary_ode`, `tendsto_reflectedZeroDriftSpiderKernel_atTop`.
* Remark 5.2 (lines 1694–1700): `spiderJointDensity_origin_currentBalance`.
* Remark 5.3 (lines 1702–1713): `classicalEhrenfestDiffDensity`,
  `spiderMarginalDensity_zero_beta_eq_two_mul`, `strictMonoOn_spiderMarginalDensity`,
  `strictAntiOn_spiderMarginalDensity`, `isMaxOn_spiderMarginalDensity_max`,
  `spiderMarginalDensity_eq_max_iff`, `isMaxOn_spiderMarginalDensity_of_nonneg`,
  `exists_neg_beta_mode_ne_beta`.

## Formalization Notes

* In `arXiv:2201.03977v1`, Section 5.1, Remark 5.3 (line 1703), the statement that $w(x)$ on
  $[0, \infty)$ has mode at $x = \beta$ holds when $\beta \ge 0$; for $\beta < 0$, $\beta \notin
  [0, \infty)$ and $w(x)$ is strictly decreasing on $[0, \infty)$ with unique maximum at
  $x = 0 = \max(\beta, 0)$ (`isMaxOn_spiderMarginalDensity_max`, `exists_neg_beta_mode_ne_beta`).
  See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_03977

open Filter MeasureTheory Set
open scoped BigOperators Matrix Topology

/-! ### 1. Stationary spider density, Gaussian normalization, and ODE uniqueness -/

section StationaryDensity

/-- Normalizing constant $Q = \frac{\sigma \sqrt{\pi}}{2 \sqrt{\alpha}}
  (1 + \mathrm{Erf}(\frac{\sqrt{\alpha}}{\sigma}\beta)) \exp(\frac{\alpha \beta^2}{\sigma^2})$. -/
def spiderNormConst (α β σ : ℝ) : ℝ :=
  σ * Real.sqrt Real.pi / (2 * Real.sqrt α) *
    (1 + TauCeti.Real.erf (Real.sqrt α / σ * β)) * Real.exp (α * β ^ 2 / σ ^ 2)

/-- Definitional expansion of `spiderNormConst`. -/
theorem spiderNormConst_def (α β σ : ℝ) :
    spiderNormConst α β σ = σ * Real.sqrt Real.pi / (2 * Real.sqrt α) *
      (1 + TauCeti.Real.erf (Real.sqrt α / σ * β)) * Real.exp (α * β ^ 2 / σ ^ 2) := by rfl

/-- Stationary marginal radial density
$w(x) = \frac{1}{Q} \exp(-\frac{2 \alpha x}{\sigma^2}(\frac{x}{2} - \beta))$ on $[0, \infty)$. -/
def spiderMarginalDensity (α β σ x : ℝ) : ℝ :=
  (1 / spiderNormConst α β σ) * Real.exp (-(2 * α * x / σ ^ 2) * (x / 2 - β))

/-- Definitional expansion of `spiderMarginalDensity`. -/
theorem spiderMarginalDensity_def (α β σ x : ℝ) :
    spiderMarginalDensity α β σ x =
      (1 / spiderNormConst α β σ) * Real.exp (-(2 * α * x / σ ^ 2) * (x / 2 - β)) := by rfl

/-- Stationary joint spider density $w(x, j) = w(x) \pi_j$ on
$[0, \infty) \times \mathrm{Fin}\, d$. -/
def spiderJointDensity (d : ℕ) (α β σ : ℝ) (π : Fin d → ℝ) (x : ℝ) (j : Fin d) : ℝ :=
  spiderMarginalDensity α β σ x * π j

/-- Definitional expansion of `spiderJointDensity`. -/
theorem spiderJointDensity_def (d : ℕ) (α β σ : ℝ) (π : Fin d → ℝ) (x : ℝ) (j : Fin d) :
    spiderJointDensity d α β σ π x j = spiderMarginalDensity α β σ x * π j := by rfl

/-- Strict positivity $Q > 0$ of `spiderNormConst` for $\alpha > 0$ and $\sigma > 0$. -/
theorem spiderNormConst_pos {α : ℝ} (hα : 0 < α) (β : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    0 < spiderNormConst α β σ := by
  rw [spiderNormConst_def]
  have h1 : 0 < 1 + TauCeti.Real.erf (Real.sqrt α / σ * β) := by
    linarith [(abs_lt.mp (TauCeti.Real.abs_erf_lt_one (Real.sqrt α / σ * β))).1]
  exact mul_pos (mul_pos (div_pos (mul_pos hσ (Real.sqrt_pos.mpr Real.pi_pos))
    (mul_pos zero_lt_two (Real.sqrt_pos.mpr hα))) h1) (Real.exp_pos _)

/-- Strict positivity $w(x) > 0$ of `spiderMarginalDensity` for $\alpha > 0$ and $\sigma > 0$. -/
theorem spiderMarginalDensity_pos {α : ℝ} (hα : 0 < α) (β : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    0 < spiderMarginalDensity α β σ x := by
  rw [spiderMarginalDensity_def]
  exact mul_pos (one_div_pos.mpr (spiderNormConst_pos hα β hσ)) (Real.exp_pos _)

private lemma exponent_complete_square {α : ℝ} (hα : 0 ≤ α) (β : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (x : ℝ) :
    -(2 * α * x / σ ^ 2) * (x / 2 - β) =
      α * β ^ 2 / σ ^ 2 - (Real.sqrt α / σ * (x - β)) ^ 2 := by
  have hsq : (Real.sqrt α / σ * (x - β)) ^ 2 = α * (x - β) ^ 2 / σ ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt hα]; ring
  rw [hsq]; field_simp; ring

private lemma integral_Ici_exp_neg_sq_linear {a : ℝ} (ha : 0 < a) (β : ℝ) :
    ∫ x in Ici (0 : ℝ), Real.exp (-((a * (x - β)) ^ 2)) =
      Real.sqrt Real.pi / (2 * a) * (1 + TauCeti.Real.erf (a * β)) := by
  rw [integral_Ici_eq_integral_Ioi]
  let F : ℝ → ℝ := fun x ↦ (Real.sqrt Real.pi / (2 * a)) * TauCeti.Real.erf (a * (x - β))
  have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt F (Real.exp (-((a * (x - β)) ^ 2))) x := by
    intro x _
    have hlin : HasDerivAt (fun y ↦ a * (y - β)) a x := by
      simpa using ((hasDerivAt_id x).sub_const β).const_mul a
    refine (((TauCeti.Real.hasDerivAt_erf (a * (x - β))).comp x hlin).const_mul
      (Real.sqrt Real.pi / (2 * a))).congr_deriv ?_
    have ha0 : a ≠ 0 := ha.ne'
    have hpi0 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp
  have hcont : ContinuousWithinAt F (Ici 0) 0 :=
    (continuous_const.mul (TauCeti.Real.continuous_erf.comp
      (continuous_const.mul (continuous_id.sub continuous_const)))).continuousWithinAt
  have hlim : Tendsto F atTop (𝓝 ((Real.sqrt Real.pi / (2 * a)) * 1)) :=
    tendsto_const_nhds.mul (TauCeti.Real.tendsto_erf_atTop.comp
      (Tendsto.const_mul_atTop ha (tendsto_atTop_add_const_right atTop (-β) tendsto_id)))
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv (fun _ _ ↦ Real.exp_nonneg _) hlim]
  dsimp [F]; rw [show a * ((0 : ℝ) - β) = -(a * β) by ring, TauCeti.Real.erf_neg]; ring

/-- Unnormalized half-line Gaussian integral
$\int_{[0, \infty)} \exp(-\frac{2 \alpha x}{\sigma^2}(\frac{x}{2} - \beta))\,dx = Q$. -/
theorem integral_unnormalized_spiderMarginalDensity {α : ℝ} (hα : 0 < α) (β : ℝ)
    {σ : ℝ} (hσ : 0 < σ) :
    ∫ x in Ici (0 : ℝ), Real.exp (-(2 * α * x / σ ^ 2) * (x / 2 - β)) =
      spiderNormConst α β σ := by
  have heq : ∀ x : ℝ, Real.exp (-(2 * α * x / σ ^ 2) * (x / 2 - β)) =
      Real.exp (α * β ^ 2 / σ ^ 2) * Real.exp (-((Real.sqrt α / σ * (x - β)) ^ 2)) := by
    intro x; rw [exponent_complete_square hα.le β hσ.ne' x, sub_eq_add_neg, Real.exp_add]
  simp_rw [heq]
  rw [integral_const_mul, integral_Ici_exp_neg_sq_linear (div_pos (Real.sqrt_pos.mpr hα) hσ) β,
    spiderNormConst_def]
  have hα0 : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
  have hσ0 : σ ≠ 0 := hσ.ne'
  field_simp

/-- Integrability of `spiderMarginalDensity α β σ` on $[0, \infty)$ for $\alpha > 0, \sigma > 0$. -/
theorem integrableOn_spiderMarginalDensity {α : ℝ} (hα : 0 < α) (β : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    IntegrableOn (spiderMarginalDensity α β σ) (Ici 0) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  let a := Real.sqrt α / σ
  have ha : 0 < a := div_pos (Real.sqrt_pos.mpr hα) hσ
  let F : ℝ → ℝ := fun x ↦ (Real.sqrt Real.pi / (2 * a)) * TauCeti.Real.erf (a * (x - β))
  have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt F (Real.exp (-((a * (x - β)) ^ 2))) x := by
    intro x _
    have hlin : HasDerivAt (fun y ↦ a * (y - β)) a x := by
      simpa using ((hasDerivAt_id x).sub_const β).const_mul a
    refine (((TauCeti.Real.hasDerivAt_erf (a * (x - β))).comp x hlin).const_mul
      (Real.sqrt Real.pi / (2 * a))).congr_deriv ?_
    have ha0 : a ≠ 0 := ha.ne'
    have hpi0 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp
  have hcont : ContinuousWithinAt F (Ici 0) 0 :=
    (continuous_const.mul (TauCeti.Real.continuous_erf.comp
      (continuous_const.mul (continuous_id.sub continuous_const)))).continuousWithinAt
  have hlim : Tendsto F atTop (𝓝 ((Real.sqrt Real.pi / (2 * a)) * 1)) :=
    tendsto_const_nhds.mul (TauCeti.Real.tendsto_erf_atTop.comp
      (Tendsto.const_mul_atTop ha (tendsto_atTop_add_const_right atTop (-β) tendsto_id)))
  have hint_core : IntegrableOn (fun x ↦ Real.exp (-((a * (x - β)) ^ 2))) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg hcont hderiv (fun _ _ ↦ Real.exp_nonneg _) hlim
  rw [show spiderMarginalDensity α β σ =
      fun x ↦ ((1 / spiderNormConst α β σ) * Real.exp (α * β ^ 2 / σ ^ 2)) *
        Real.exp (-((a * (x - β)) ^ 2)) by
    ext x; rw [spiderMarginalDensity_def, exponent_complete_square hα.le β hσ.ne' x,
      sub_eq_add_neg, Real.exp_add]; ring]
  exact hint_core.const_mul _

/-- Exact normalization $\int_{[0, \infty)} w(x)\,dx = 1$ of `spiderMarginalDensity`. -/
theorem integral_spiderMarginalDensity_eq_one {α : ℝ} (hα : 0 < α) (β : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ x in Ici (0 : ℝ), spiderMarginalDensity α β σ x = 1 := by
  simp_rw [spiderMarginalDensity_def]
  rw [integral_const_mul, integral_unnormalized_spiderMarginalDensity hα β hσ]
  exact one_div_mul_cancel (spiderNormConst_pos hα β hσ).ne'

/-- Joint normalization $\sum_{j=1}^d \int_{[0, \infty)} w(x, j)\,dx = 1$ when
$\sum_j \pi_j = 1$. -/
theorem sum_integral_spiderJointDensity_eq_one {d : ℕ} {α : ℝ} (hα : 0 < α) (β : ℝ)
    {σ : ℝ} (hσ : 0 < σ) {π : Fin d → ℝ} (hπ : ∑ j : Fin d, π j = 1) :
    ∑ j : Fin d, ∫ x in Ici (0 : ℝ), spiderJointDensity d α β σ π x j = 1 := by
  have hterm : ∀ j : Fin d, ∫ x in Ici (0 : ℝ), spiderJointDensity d α β σ π x j = π j := by
    intro j; simp_rw [spiderJointDensity_def, mul_comm _ (π j)]
    rw [integral_const_mul, integral_spiderMarginalDensity_eq_one hα β hσ, mul_one]
  simp_rw [hterm, hπ]

/-- First spatial derivative $w'(x) = -\frac{2 \alpha}{\sigma^2} (x - \beta) w(x)$. -/
theorem hasDerivAt_spiderMarginalDensity (α β : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (x : ℝ) :
    HasDerivAt (spiderMarginalDensity α β σ)
      (-(2 * α / σ ^ 2) * (x - β) * spiderMarginalDensity α β σ x) x := by
  have hpoly : HasDerivAt (fun y ↦ -(2 * α * y / σ ^ 2) * (y / 2 - β))
      (-(2 * α / σ ^ 2) * (x - β)) x := by
    rw [show (fun y : ℝ ↦ -(2 * α * y / σ ^ 2) * (y / 2 - β)) =
      fun y : ℝ ↦ -(α / σ ^ 2) * y ^ 2 + (2 * α * β / σ ^ 2) * y by ext y; field_simp; ring]
    exact (((hasDerivAt_pow 2 x).const_mul (-(α / σ ^ 2))).add
      ((hasDerivAt_id x).const_mul (2 * α * β / σ ^ 2))).congr_deriv (by field_simp; ring)
  rw [show spiderMarginalDensity α β σ =
      fun y ↦ (1 / spiderNormConst α β σ) * Real.exp (-(2 * α * y / σ ^ 2) * (y / 2 - β)) by
    ext y; exact spiderMarginalDensity_def α β σ y]
  exact ((hpoly.exp).const_mul (1 / spiderNormConst α β σ)).congr_deriv (by dsimp only; ring)

/-- Stationary Fokker--Planck identity $\mathcal{L}^* w(x) = 0$ for `spiderMarginalDensity`. -/
theorem spiderFokkerPlanckOp_spiderMarginalDensity (α β : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (x : ℝ) :
    spiderFokkerPlanckOp α β σ (spiderMarginalDensity α β σ) x = 0 := by
  have hd1 := hasDerivAt_spiderMarginalDensity α β hσ x
  have hderiv_eq : deriv (spiderMarginalDensity α β σ) =
      fun y ↦ -(2 * α / σ ^ 2) * (y - β) * spiderMarginalDensity α β σ y := by
    ext y; exact (hasDerivAt_spiderMarginalDensity α β hσ y).deriv
  have hd2 : HasDerivAt (deriv (spiderMarginalDensity α β σ))
      ((-(2 * α / σ ^ 2) + (-(2 * α / σ ^ 2) * (x - β)) ^ 2) *
        spiderMarginalDensity α β σ x) x := by
    rw [hderiv_eq]
    have hlin : HasDerivAt (fun y : ℝ ↦ -(2 * α / σ ^ 2) * (y - β)) (-(2 * α / σ ^ 2)) x := by
      simpa using ((hasDerivAt_id x).sub_const β).const_mul (-(2 * α / σ ^ 2))
    exact (hlin.mul hd1).congr_deriv (by ring)
  rw [spiderFokkerPlanckOp_eq_expanded α β σ hd1.differentiableAt, hd1.deriv, hd2.deriv]
  field_simp; ring

/-- `spiderJointDensity` defines a stationary solution of `IsSpiderDiffusionDensity` whenever
$\alpha > 0$, $\sigma > 0$, and $\pi$ is a stationary measure of $C$. -/
theorem isSpiderDiffusionDensity_spiderJointDensity {d : ℕ} {α : ℝ} (hα : 0 < α)
    (β : ℝ) {σ : ℝ} (hσ : 0 < σ) {C : Matrix (Fin d) (Fin d) ℝ} {π : Fin d → ℝ}
    (hπ : ProbabilityTheory.IsStationaryMeasure C π) :
    IsSpiderDiffusionDensity d α β σ C
      (fun x j _t ↦ spiderJointDensity d α β σ π x j) where
  interior_pde x _hx t _ht j := by
    have hd1 : HasDerivAt (fun y ↦ spiderJointDensity d α β σ π y j)
        (-(2 * α / σ ^ 2) * (x - β) * spiderMarginalDensity α β σ x * π j) x := by
      simpa [spiderJointDensity_def] using
        (hasDerivAt_spiderMarginalDensity α β hσ.ne' x).mul_const (π j)
    have hderiv_w : deriv (spiderMarginalDensity α β σ) =
        fun y ↦ -(2 * α / σ ^ 2) * (y - β) * spiderMarginalDensity α β σ y := by
      ext y; exact (hasDerivAt_spiderMarginalDensity α β hσ.ne' y).deriv
    have hderiv_eq : deriv (fun y ↦ spiderJointDensity d α β σ π y j) =
        fun y ↦ deriv (spiderMarginalDensity α β σ) y * π j := by
      ext y; simp only [spiderJointDensity_def]
      exact (((hasDerivAt_spiderMarginalDensity α β hσ.ne' y).differentiableAt.hasDerivAt).mul_const
        (π j)).deriv
    have hdw_diff : DifferentiableAt ℝ (deriv (spiderMarginalDensity α β σ)) x := by
      rw [hderiv_w]
      exact (((differentiableAt_id.sub_const β).const_mul _).mul
        (hasDerivAt_spiderMarginalDensity α β hσ.ne' x).differentiableAt)
    have hfp : spiderFokkerPlanckOp α β σ (fun y ↦ spiderJointDensity d α β σ π y j) x = 0 := by
      rw [spiderFokkerPlanckOp_eq_expanded α β σ hd1.differentiableAt, hderiv_eq,
        (hdw_diff.hasDerivAt.mul_const (π j)).deriv]
      have h0 := spiderFokkerPlanckOp_spiderMarginalDensity α β hσ.ne' x
      rw [spiderFokkerPlanckOp_eq_expanded α β σ
        (hasDerivAt_spiderMarginalDensity α β hσ.ne' x).differentiableAt] at h0
      simp only [spiderJointDensity_def]; linear_combination π j * h0
    exact ⟨hd1.differentiableAt, by rw [hderiv_eq]; exact hdw_diff.mul_const (π j),
      by rw [hfp]; exact hasDerivAt_const t _⟩
  origin_diffWithin _t _ht j := by
    have hd0 : HasDerivAt (fun y ↦ spiderJointDensity d α β σ π y j)
        (-(2 * α / σ ^ 2) * (0 - β) * spiderMarginalDensity α β σ 0 * π j) 0 := by
      simpa [spiderJointDensity_def] using
        (hasDerivAt_spiderMarginalDensity α β hσ.ne' 0).mul_const (π j)
    exact hd0.differentiableAt.differentiableWithinAt
  origin_reflection _t _ht := by
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have hd0 : HasDerivAt (fun y ↦ spiderJointDensity d α β σ π y l)
        (-(2 * α / σ ^ 2) * (0 - β) * spiderMarginalDensity α β σ 0 * π l) 0 := by
      simpa [spiderJointDensity_def] using
        (hasDerivAt_spiderMarginalDensity α β hσ.ne' 0).mul_const (π l)
    rw [derivWithin_Ici_zero_eq_deriv hd0.differentiableAt, hd0.deriv, spiderJointDensity_def]
    have hσ0 : σ ≠ 0 := hσ.ne'
    field_simp; ring
  origin_switching _t _ht j := by
    simp only [spiderJointDensity_def]
    have hstat : ∑ l : Fin d, π l * C l j = π j := by
      simpa [Matrix.vecMul, dotProduct] using
        congr_fun (ProbabilityTheory.isStationaryMeasure_iff C π |>.mp hπ) j
    rw [← hstat, Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
  tendsto_atTop _t _ht j := by
    let a := Real.sqrt α / σ
    have ha : 0 < a := div_pos (Real.sqrt_pos.mpr hα) hσ
    have hsq : Tendsto (fun u : ℝ ↦ u ^ 2) atTop atTop := tendsto_pow_atTop (by decide)
    have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-((a * (x - β)) ^ 2))) atTop (𝓝 0) := by
      rw [Real.tendsto_exp_comp_nhds_zero]
      exact tendsto_neg_atTop_atBot.comp (hsq.comp
        (Tendsto.const_mul_atTop ha (tendsto_atTop_add_const_right atTop (-β) tendsto_id)))
    rw [show (fun x ↦ spiderJointDensity d α β σ π x j) =
        fun x ↦ ((1 / spiderNormConst α β σ) * Real.exp (α * β ^ 2 / σ ^ 2) * π j) *
          Real.exp (-((a * (x - β)) ^ 2)) by
      ext x; rw [spiderJointDensity_def, spiderMarginalDensity_def,
        exponent_complete_square hα.le β hσ.ne' x, sub_eq_add_neg, Real.exp_add]; ring]
    simpa using hexp.const_mul _

/-- Summing `spiderJointDensity` over all rays yields `spiderMarginalDensity` when
$\sum_j \pi_j = 1$. -/
theorem cumulativeSpiderDensity_spiderJointDensity {d : ℕ} (α β σ : ℝ) {π : Fin d → ℝ}
    (hπ : ∑ j : Fin d, π j = 1) (x t : ℝ) :
    cumulativeSpiderDensity d (fun y j _s ↦ spiderJointDensity d α β σ π y j) x t =
      spiderMarginalDensity α β σ x := by
  simp only [cumulativeSpiderDensity_def, spiderJointDensity_def, ← Finset.mul_sum, hπ, mul_one]

private lemma eq_of_hasDerivAt_zero_on_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b)) (hderiv : ∀ z ∈ Ioo a b, HasDerivAt f 0 z) :
    f b = f a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rfl
  · obtain ⟨c, _hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hlt hcont hderiv
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have hsub : f b - f a = 0 := (div_eq_zero_iff.mp hslope.symm).resolve_right hba
    linarith

/-- ODE uniqueness of the stationary spider profile: if $w$ is continuous on $[0, \infty)$, $C^2$
on $(0, \infty)$ solving $\mathcal{L}^* (w(\cdot, j)) = 0$, has vanishing flux at $+\infty$, and
satisfies $w(0, j) = \sum_l C_{l, j} w(0, l)$, then $\pi_j := \int_{[0, \infty)} w(x, j)\,dx$ is
$C$-stationary and $w(x, j) = w(x) \pi_j$ on $[0, \infty)$. -/
theorem eq_spiderJointDensity_of_stationary_ode {d : ℕ} {α : ℝ} (hα : 0 < α) (β : ℝ)
    {σ : ℝ} (hσ : 0 < σ) {C : Matrix (Fin d) (Fin d) ℝ} {w : ℝ → Fin d → ℝ}
    (hw_cont : ∀ j, ContinuousOn (fun x ↦ w x j) (Ici 0))
    (hw_diff1 : ∀ j, ∀ ⦃x : ℝ⦄, 0 < x → DifferentiableAt ℝ (fun y ↦ w y j) x)
    (hw_diff2 : ∀ j, ∀ ⦃x : ℝ⦄, 0 < x → DifferentiableAt ℝ (deriv (fun y ↦ w y j)) x)
    (hw_ode : ∀ j, ∀ ⦃x : ℝ⦄, 0 < x → spiderFokkerPlanckOp α β σ (fun y ↦ w y j) x = 0)
    (hw_flux : ∀ j, Tendsto (fun x ↦
      (σ ^ 2 / 2) * deriv (fun y ↦ w y j) x + α * (x - β) * w x j) atTop (𝓝 0))
    (hw_switch : ∀ j, w 0 j = ∑ l : Fin d, C l j * w 0 l) :
    let π : Fin d → ℝ := fun j ↦ ∫ x in Ici (0 : ℝ), w x j
    ProbabilityTheory.IsStationaryMeasure C π ∧
      ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ j : Fin d, w x j = spiderJointDensity d α β σ π x j := by
  intro π
  have hflux_zero : ∀ j, ∀ ⦃x : ℝ⦄, 0 < x →
      (σ ^ 2 / 2) * deriv (fun y ↦ w y j) x + α * (x - β) * w x j = 0 := by
    intro j x hx
    let J : ℝ → ℝ := fun y ↦ (σ ^ 2 / 2) * deriv (fun z ↦ w z j) y + α * (y - β) * w y j
    have hJ_deriv : ∀ y > (0 : ℝ), HasDerivAt J 0 y := by
      intro y hy
      have hlin : HasDerivAt (fun z : ℝ ↦ α * (z - β)) α y := by
        simpa using ((hasDerivAt_id y).sub_const β).const_mul α
      refine (((hw_diff2 j hy).hasDerivAt.const_mul (σ ^ 2 / 2)).add
        (hlin.mul (hw_diff1 j hy).hasDerivAt)).congr_deriv ?_
      have h0 := hw_ode j hy
      rw [spiderFokkerPlanckOp_eq_expanded α β σ (hw_diff1 j hy)] at h0; linarith
    have hJ_ev : J =ᶠ[atTop] fun _ ↦ J x := by
      filter_upwards [eventually_ge_atTop x] with y hy
      exact eq_of_hasDerivAt_zero_on_Icc hy
        (fun z hz ↦ (hJ_deriv z (lt_of_lt_of_le hx hz.1)).continuousAt.continuousWithinAt)
        (fun z hz ↦ hJ_deriv z (lt_trans hx hz.1))
    exact (tendsto_nhds_unique ((hw_flux j).congr' hJ_ev) tendsto_const_nhds).symm
  have hw_formula : ∀ j, ∀ ⦃x : ℝ⦄, 0 ≤ x →
      w x j = w 0 j * Real.exp (-(2 * α * x / σ ^ 2) * (x / 2 - β)) := by
    intro j
    let E_pos : ℝ → ℝ := fun y ↦ Real.exp ((2 * α * y / σ ^ 2) * (y / 2 - β))
    let G : ℝ → ℝ := fun y ↦ w y j * E_pos y
    have hG_cont : ContinuousOn G (Ici 0) :=
      (hw_cont j).mul (Real.continuous_exp.comp
        ((continuous_const.mul continuous_id |>.div_const _).mul
          ((continuous_id.div_const 2).sub continuous_const))).continuousOn
    have hG_deriv : ∀ y > (0 : ℝ), HasDerivAt G 0 y := by
      intro y hy
      have hpoly : HasDerivAt (fun z : ℝ ↦ (2 * α * z / σ ^ 2) * (z / 2 - β))
          ((2 * α / σ ^ 2) * (y - β)) y := by
        rw [show (fun z : ℝ ↦ (2 * α * z / σ ^ 2) * (z / 2 - β)) =
          fun z : ℝ ↦ (α / σ ^ 2) * z ^ 2 - (2 * α * β / σ ^ 2) * z by ext z; field_simp]
        exact (((hasDerivAt_pow 2 y).const_mul (α / σ ^ 2)).sub
          ((hasDerivAt_id y).const_mul (2 * α * β / σ ^ 2))).congr_deriv (by field_simp; ring)
      refine ((hw_diff1 j hy).hasDerivAt.mul hpoly.exp).congr_deriv ?_
      have hfl := hflux_zero j hy
      have hσ0 : σ ≠ 0 := hσ.ne'
      have hdw : deriv (fun z ↦ w z j) y = -(2 * α / σ ^ 2) * (y - β) * w y j := by
        field_simp at hfl ⊢; linarith
      rw [hdw]; ring
    intro x hx
    have hGx : G x = w 0 j := by
      have hG0 : G 0 = w 0 j := by simp [G, E_pos]
      rw [← hG0]
      exact eq_of_hasDerivAt_zero_on_Icc hx (hG_cont.mono Icc_subset_Ici_self)
        (fun z hz ↦ hG_deriv z hz.1)
    calc w x j = G x * Real.exp (-(2 * α * x / σ ^ 2) * (x / 2 - β)) := by
          dsimp [G, E_pos]; rw [mul_assoc, ← Real.exp_add]; simp
      _ = w 0 j * Real.exp (-(2 * α * x / σ ^ 2) * (x / 2 - β)) := by rw [hGx]
  have hπ_eq : ∀ j : Fin d, π j = w 0 j * spiderNormConst α β σ := by
    intro j; dsimp [π]
    rw [setIntegral_congr_fun measurableSet_Ici (fun x hx ↦ hw_formula j hx),
      integral_const_mul, integral_unnormalized_spiderMarginalDensity hα β hσ]
  have hQ_ne : spiderNormConst α β σ ≠ 0 := (spiderNormConst_pos hα β hσ).ne'
  refine ⟨?_, fun x hx j ↦ ?_⟩
  · rw [ProbabilityTheory.isStationaryMeasure_iff]; ext j
    simp only [Matrix.vecMul, dotProduct, hπ_eq]
    rw [show ∑ l : Fin d, (w 0 l * spiderNormConst α β σ) * C l j =
        (∑ l : Fin d, C l j * w 0 l) * spiderNormConst α β σ by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ ↦ by ring, ← hw_switch j]
  · rw [hw_formula j hx, spiderJointDensity_def, spiderMarginalDensity_def, hπ_eq j]; field_simp

end StationaryDensity

/-! ### 2. Origin current balance, symmetric Ehrenfest doubling, and sharp unimodality -/

section ModeAndComparison

/-- Stationary probability-current balance at the spider vertex:
$\sum_{l \ne j} C_{l, j} w(0, l) = \sum_{l \ne j} C_{j, l} w(0, j)$. -/
theorem spiderJointDensity_origin_currentBalance {d : ℕ} (α β σ : ℝ)
    {C : Matrix (Fin d) (Fin d) ℝ} (hC : ProbabilityTheory.IsStochasticMatrix C)
    {π : Fin d → ℝ} (hπ : ProbabilityTheory.IsStationaryMeasure C π) (j : Fin d) :
    ∑ l ∈ Finset.univ.erase j, C l j * spiderJointDensity d α β σ π 0 l =
      ∑ l ∈ Finset.univ.erase j, C j l * spiderJointDensity d α β σ π 0 j := by
  refine (originSwitching_iff_currentBalance hC
    (fun l ↦ spiderJointDensity d α β σ π 0 l) j).mp ?_
  simp only [spiderJointDensity_def]
  have hstat : ∑ l : Fin d, π l * C l j = π j := by
    simpa [Matrix.vecMul, dotProduct] using
      congr_fun (ProbabilityTheory.isStationaryMeasure_iff C π |>.mp hπ) j
  rw [← hstat, Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- Stationary Gaussian density
$\widetilde{W}(x) = \frac{\sqrt{\alpha}}{\sigma \sqrt{\pi}} \exp(-\frac{\alpha x^2}{\sigma^2})$
of the unrestricted Ehrenfest diffusion on $\mathbb{R}$. -/
def classicalEhrenfestDiffDensity (α σ x : ℝ) : ℝ :=
  Real.sqrt α / (σ * Real.sqrt Real.pi) * Real.exp (-α * x ^ 2 / σ ^ 2)

/-- Definitional expansion of `classicalEhrenfestDiffDensity`. -/
theorem classicalEhrenfestDiffDensity_def (α σ x : ℝ) :
    classicalEhrenfestDiffDensity α σ x =
      Real.sqrt α / (σ * Real.sqrt Real.pi) * Real.exp (-α * x ^ 2 / σ ^ 2) := by rfl

/-- Symmetric doubling identity $w(x) = 2 \widetilde{W}(x)$ when
$\beta = 0, \alpha > 0, \sigma > 0$. -/
theorem spiderMarginalDensity_zero_beta_eq_two_mul {α : ℝ} (hα : 0 < α) {σ : ℝ} (hσ : 0 < σ)
    (x : ℝ) :
    spiderMarginalDensity α 0 σ x = 2 * classicalEhrenfestDiffDensity α σ x := by
  rw [spiderMarginalDensity_def, spiderNormConst_def, classicalEhrenfestDiffDensity_def]
  simp only [mul_zero, TauCeti.Real.erf_zero, add_zero, zero_pow (by decide : 2 ≠ 0),
    zero_div, Real.exp_zero, mul_one, sub_zero]
  have hα0 : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
  have hσ0 : σ ≠ 0 := hσ.ne'
  have hpi0 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [show -(2 * α * x / σ ^ 2) * (x / 2) = -α * x ^ 2 / σ ^ 2 by ring]; field_simp

/-- Strict increase of `spiderMarginalDensity α β σ` on $[0, \max(\beta, 0)]$. -/
theorem strictMonoOn_spiderMarginalDensity {α : ℝ} (hα : 0 < α) (β : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    StrictMonoOn (spiderMarginalDensity α β σ) (Icc 0 (max β 0)) := by
  intro x hx y hy hxy
  rw [spiderMarginalDensity_def, spiderMarginalDensity_def]
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_)
    (one_div_pos.mpr (spiderNormConst_pos hα β hσ))
  rw [exponent_complete_square hα.le β hσ.ne' x, exponent_complete_square hα.le β hσ.ne' y]
  have hβ_pos : 0 < β := by
    by_contra h
    rw [max_eq_right (not_lt.mp h)] at hy
    linarith [hx.1, hy.2]
  have hβ : y ≤ β := by
    have hm : max β 0 = β := max_eq_left hβ_pos.le
    linarith [hy.2]
  have ha : 0 < Real.sqrt α / σ := div_pos (Real.sqrt_pos.mpr hα) hσ
  have hlt : Real.sqrt α / σ * (β - y) < Real.sqrt α / σ * (β - x) :=
    mul_lt_mul_of_pos_left (by linarith) ha
  have hnn : 0 ≤ Real.sqrt α / σ * (β - y) := mul_nonneg ha.le (by linarith)
  have hsq : (Real.sqrt α / σ * (y - β)) ^ 2 < (Real.sqrt α / σ * (x - β)) ^ 2 := by
    rw [show (Real.sqrt α / σ * (y - β)) ^ 2 = (Real.sqrt α / σ * (β - y)) ^ 2 by ring,
      show (Real.sqrt α / σ * (x - β)) ^ 2 = (Real.sqrt α / σ * (β - x)) ^ 2 by ring]
    nlinarith
  linarith

/-- Strict decrease of `spiderMarginalDensity α β σ` on $[\max(\beta, 0), \infty)$. -/
theorem strictAntiOn_spiderMarginalDensity {α : ℝ} (hα : 0 < α) (β : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    StrictAntiOn (spiderMarginalDensity α β σ) (Ici (max β 0)) := by
  intro x hx y _hy hxy
  rw [spiderMarginalDensity_def, spiderMarginalDensity_def]
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_)
    (one_div_pos.mpr (spiderNormConst_pos hα β hσ))
  rw [exponent_complete_square hα.le β hσ.ne' x, exponent_complete_square hα.le β hσ.ne' y]
  have hxβ : β ≤ x := le_trans (le_max_left β 0) hx
  have ha : 0 < Real.sqrt α / σ := div_pos (Real.sqrt_pos.mpr hα) hσ
  have hlt : Real.sqrt α / σ * (x - β) < Real.sqrt α / σ * (y - β) :=
    mul_lt_mul_of_pos_left (by linarith) ha
  have hnn : 0 ≤ Real.sqrt α / σ * (x - β) := mul_nonneg ha.le (by linarith)
  nlinarith

/-- `max β 0` is a global maximizer of `spiderMarginalDensity α β σ` on $[0, \infty)$. -/
theorem isMaxOn_spiderMarginalDensity_max {α : ℝ} (hα : 0 < α) (β : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    IsMaxOn (spiderMarginalDensity α β σ) (Ici 0) (max β 0) := by
  intro x hx
  rcases lt_trichotomy x (max β 0) with hlt | rfl | hgt
  · exact (strictMonoOn_spiderMarginalDensity hα β hσ ⟨hx, hlt.le⟩
      ⟨le_max_right β 0, le_rfl⟩ hlt).le
  · exact le_rfl
  · exact (strictAntiOn_spiderMarginalDensity hα β hσ le_rfl hgt.le hgt).le

/-- Unique-mode characterization on $[0, \infty)$: `spiderMarginalDensity α β σ` attains its
maximum on $[0, \infty)$ uniquely at $x = \max(\beta, 0)$. -/
theorem spiderMarginalDensity_eq_max_iff {α : ℝ} (hα : 0 < α) (β : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {x : ℝ} (hx : x ∈ Ici (0 : ℝ)) :
    spiderMarginalDensity α β σ x = spiderMarginalDensity α β σ (max β 0) ↔ x = max β 0 := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  rcases lt_trichotomy x (max β 0) with hlt | h | hgt
  · exact absurd heq (strictMonoOn_spiderMarginalDensity hα β hσ
      ⟨hx, hlt.le⟩ ⟨le_max_right β 0, le_rfl⟩ hlt).ne
  · exact h
  · exact absurd heq (strictAntiOn_spiderMarginalDensity hα β hσ le_rfl hgt.le hgt).ne

/-- When $\beta \ge 0$, the unique mode of `spiderMarginalDensity α β σ` on $[0, \infty)$ is
$x = \beta$. -/
theorem isMaxOn_spiderMarginalDensity_of_nonneg {α : ℝ} (hα : 0 < α) {β : ℝ} (hβ : 0 ≤ β)
    {σ : ℝ} (hσ : 0 < σ) :
    IsMaxOn (spiderMarginalDensity α β σ) (Ici 0) β := by
  simpa [max_eq_left hβ] using isMaxOn_spiderMarginalDensity_max hα β hσ

/-- Counterexample for $\beta < 0$ ($\alpha = 1, \beta = -1, \sigma = 1$):
$\beta \notin [0, \infty)$ and `spiderMarginalDensity 1 (-1) 1` is strictly decreasing on
$[0, \infty)$ with unique maximum at $x = 0 \ne \beta$. -/
theorem exists_neg_beta_mode_ne_beta :
    (-1 : ℝ) ∉ Ici (0 : ℝ) ∧
      StrictAntiOn (spiderMarginalDensity 1 (-1) 1) (Ici 0) ∧
      IsMaxOn (spiderMarginalDensity 1 (-1) 1) (Ici 0) 0 ∧
      ∀ x ∈ Ici (0 : ℝ),
        spiderMarginalDensity 1 (-1) 1 x = spiderMarginalDensity 1 (-1) 1 0 ↔ x = 0 := by
  have hmax : max (-1 : ℝ) 0 = 0 := max_eq_right (by norm_num)
  exact ⟨by simp, by simpa [hmax] using strictAntiOn_spiderMarginalDensity one_pos (-1) one_pos,
    by simpa [hmax] using isMaxOn_spiderMarginalDensity_max one_pos (-1) one_pos,
    fun x hx ↦ by simpa [hmax] using spiderMarginalDensity_eq_max_iff one_pos (-1) one_pos hx⟩

end ModeAndComparison


/-- Long-time convergence $\lim_{t \to +\infty} f(x, j, t) = w(x, j)$ for the explicit zero-drift
reflected Ornstein--Uhlenbeck transition density `reflectedZeroDriftSpiderKernel`. -/
theorem tendsto_reflectedZeroDriftSpiderKernel_atTop {d : ℕ} {α : ℝ} (hα : 0 < α)
    {σ : ℝ} (hσ : 0 < σ) (π : Fin d → ℝ) (x : ℝ) (j : Fin d) :
    Tendsto (fun t ↦ reflectedZeroDriftSpiderKernel d α σ π x j t) atTop
      (𝓝 (spiderJointDensity d α 0 σ π x j)) := by
  let s_inf : ℝ := σ ^ 2 / (2 * α)
  have hs_pos : 0 < s_inf := div_pos (sq_pos_of_pos hσ) (mul_pos zero_lt_two hα)
  have hs_lim : Tendsto (spiderTransientVar α σ) atTop (𝓝 s_inf) := by
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-2 * α * t)) atTop (𝓝 0) := by
      rw [Real.tendsto_exp_comp_nhds_zero]
      exact (Tendsto.const_mul_atTop_of_neg (by linarith : -2 * α < 0) tendsto_id).congr
        fun t ↦ by dsimp
    have h1 : Tendsto (fun t : ℝ ↦ s_inf * (1 - Real.exp (-2 * α * t))) atTop
        (𝓝 (s_inf * (1 - 0))) := tendsto_const_nhds.mul (tendsto_const_nhds.sub hexp)
    rw [sub_zero, mul_one] at h1
    exact h1.congr fun t ↦ (spiderTransientVar_def α σ t).symm
  have h2pis_ne : 2 * Real.pi * s_inf ≠ 0 := (mul_pos (mul_pos zero_lt_two Real.pi_pos) hs_pos).ne'
  have hsqrt_ne : Real.sqrt (2 * Real.pi * s_inf) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos (mul_pos zero_lt_two Real.pi_pos) hs_pos)).ne'
  have hpref : Tendsto (fun t ↦ π j * (2 / Real.sqrt (2 * Real.pi * spiderTransientVar α σ t)))
      atTop (𝓝 (π j * (2 / Real.sqrt (2 * Real.pi * s_inf)))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.div
      ((Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.mul hs_lim)) hsqrt_ne)
  have hexp_lim : Tendsto (fun t ↦ Real.exp (-(x ^ 2) / (2 * spiderTransientVar α σ t)))
      atTop (𝓝 (Real.exp (-(x ^ 2) / (2 * s_inf)))) :=
    (Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.div
      (tendsto_const_nhds.mul hs_lim) (mul_pos zero_lt_two hs_pos).ne')
  have hlim := (hpref.mul hexp_lim).congr fun t ↦
    (reflectedZeroDriftSpiderKernel_def d α σ π x j t).symm
  refine hlim.trans_eq ?_
  rw [spiderJointDensity_def, spiderMarginalDensity_zero_beta_eq_two_mul hα hσ x,
    classicalEhrenfestDiffDensity_def]
  have h2pis : 2 * Real.pi * s_inf = Real.pi * σ ^ 2 / α := by
    dsimp [s_inf]; have hα0 : α ≠ 0 := hα.ne'; field_simp
  have hsqrt_eq : Real.sqrt (2 * Real.pi * s_inf) = Real.sqrt Real.pi * σ / Real.sqrt α := by
    rw [h2pis, Real.sqrt_div (mul_nonneg Real.pi_pos.le (sq_nonneg σ)),
      Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hσ.le]
  have hexp_arg : -(x ^ 2) / (2 * s_inf) = -α * x ^ 2 / σ ^ 2 := by
    dsimp [s_inf]; have hα0 : α ≠ 0 := hα.ne'; have hσ0 : σ ≠ 0 := hσ.ne'; field_simp
  rw [hsqrt_eq, hexp_arg]
  have hαs : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
  have hσ0 : σ ≠ 0 := hσ.ne'
  have hpis : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp

end Papers.arxiv_2201_03977
