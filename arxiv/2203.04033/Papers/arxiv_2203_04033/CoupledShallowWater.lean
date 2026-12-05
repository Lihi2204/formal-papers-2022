module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas J. Bridges, Daniel J. Ratliff,
   "Reappraisal of Whitham's 1967 theory for wave-mean flow interaction in shallow water",
   arXiv:2203.04033 (v1), https://arxiv.org/abs/2203.04033. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_04033.AveragedLagrangian
public import PaperLib.Analysis.PDE.ShallowWater
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Coupled Shallow-Water Modulation Equations

Formalization of Section 1 (`(\ref{wmes-summary-introduction})`, lines 144–162) and Section 4
(, lines 586–790) of
`r_W67_b_goode.tex` (`arXiv:2203.04033v1`), covering:

- Linear dispersion primitives `linearFreq`, `phaseSpeed`, `linearFreqDeriv` (group velocity
  `c_g = ω₀'(k)`), `stokesB0` (`(\ref{B0-def})`, line 657), `hasDerivAt_linearFreq`,
  `stokesB0_eq_group_sub_half_phase`, and `stokesB0_div_depth_phaseSpeed`.
- Exact partial derivatives of `averagedLagrangian` with respect to `b`, `γ`, `u`, `ω`, and `a`
  (`(\ref{L-meanflow-derivs})`, lines 625–631, and `(\ref{L-waveflow-derivs})`, lines 672–680),
  `hasDerivAt_waveLinearTerm_k`, `averagedLagrangian_deriv_a_eq_zero_iff`, and
  `coupledDispersionFreq` (`(\ref{omega-nonl})`, line 666).
- Reduction of the mean-flow and wave-flow modulation triads (`(\ref{wme-plus-amp-eqns-2})`,
  `(\ref{wme-plus-amp-eqns-1})`) to coupled shallow-water systems (`(\ref{b-beta-swes})`,
  `(\ref{HV-coupled-eqn})`, `(\ref{wmes-swes-Veqn})`, `(\ref{g-prime-def})`,
  `(\ref{wmes-summary})`, `(\ref{wmes-summary-1})`, `(\ref{wmes-summary-introduction})`), plus
  `PDE.ShallowWater.momentum_flux_div_decomp` balance laws.

All results are proved under standard Lean axioms.

## Formalization Notes

1. At `(\ref{L-meanflow-derivs})` (line 629), `mathscr{L}_u` is printed as
   `u(h₀ + b) - (ω + u k) E / (g T₁)` instead of `u(h₀ + b) + (ω - u k) E / (g T₁)`;
   formalized in `averagedLagrangian_deriv_u_tex_erratum`.
2. At `(\ref{omega-nonl})` (line 666), the nonlinear dispersion frequency is printed with
   `ω₀ - u k` instead of the positive branch `ω₀ + u k`; formalized in
   `coupledDispersionFreq_tex_erratum`.
3. In `(\ref{wmes-swes-Veqn})` (line 720), `V = u + ω₀'(k)` is differentiated with constant
   background flow `u₀` (matching line 786); for space-time varying `u(t, x)`, the exact
   chain-rule discrepancy is recorded in `wave_coupled_varying_u_discrepancy`.
-/

public section

namespace Papers.arxiv_2203_04033

noncomputable section

/-! ### 1. Linear Dispersion Primitives -/

/-- Linear gravity-wave dispersion frequency `ω₀(g, k, h₀) = sqrt(g k tanh(k h₀))`. -/
def linearFreq (g k h₀ : ℝ) : ℝ := Real.sqrt (g * k * Real.tanh (k * h₀))

theorem linearFreq_def :
    linearFreq = fun g k h₀ ↦ Real.sqrt (g * k * Real.tanh (k * h₀)) := by
  funext g k h₀; exact linearFreq.eq_1 g k h₀

@[simp] theorem linearFreq_apply (g k h₀ : ℝ) :
    linearFreq g k h₀ = Real.sqrt (g * k * Real.tanh (k * h₀)) :=
  linearFreq.eq_1 g k h₀

/-- Linear gravity-wave phase speed `c₀(g, k, h₀) = ω₀(g, k, h₀) / k`. -/
def phaseSpeed (g k h₀ : ℝ) : ℝ := linearFreq g k h₀ / k

theorem phaseSpeed_def : phaseSpeed = fun g k h₀ ↦ linearFreq g k h₀ / k := by
  funext g k h₀; exact phaseSpeed.eq_1 g k h₀

@[simp] theorem phaseSpeed_apply (g k h₀ : ℝ) : phaseSpeed g k h₀ = linearFreq g k h₀ / k :=
  phaseSpeed.eq_1 g k h₀

/-- Linear gravity-wave group velocity `ω₀'(k) = (g tanh(k h₀) + g k h₀ (1 - tanh(k h₀)^2)) /
(2 ω₀)`. -/
def linearFreqDeriv (g k h₀ : ℝ) : ℝ :=
  (g * Real.tanh (k * h₀) + g * k * h₀ * (1 - Real.tanh (k * h₀) ^ 2)) /
    (2 * linearFreq g k h₀)

theorem linearFreqDeriv_def :
    linearFreqDeriv = fun g k h₀ ↦
      (g * Real.tanh (k * h₀) + g * k * h₀ * (1 - Real.tanh (k * h₀) ^ 2)) /
        (2 * linearFreq g k h₀) := by
  funext g k h₀; exact linearFreqDeriv.eq_1 g k h₀

@[simp] theorem linearFreqDeriv_apply (g k h₀ : ℝ) :
    linearFreqDeriv g k h₀ =
      (g * Real.tanh (k * h₀) + g * k * h₀ * (1 - Real.tanh (k * h₀) ^ 2)) /
        (2 * linearFreq g k h₀) :=
  linearFreqDeriv.eq_1 g k h₀

/-- Mean-flow/wave coupling coefficient `B₀ = (ω₀ h₀ / 2) ((1 - tanh(k h₀)^2) / tanh(k h₀))`. -/
def stokesB0 (g k h₀ : ℝ) : ℝ :=
  linearFreq g k h₀ * h₀ / 2 * ((1 - Real.tanh (k * h₀) ^ 2) / Real.tanh (k * h₀))

theorem stokesB0_def :
    stokesB0 = fun g k h₀ ↦
      linearFreq g k h₀ * h₀ / 2 * ((1 - Real.tanh (k * h₀) ^ 2) / Real.tanh (k * h₀)) := by
  funext g k h₀; exact stokesB0.eq_1 g k h₀

@[simp] theorem stokesB0_apply (g k h₀ : ℝ) :
    stokesB0 g k h₀ =
      linearFreq g k h₀ * h₀ / 2 * ((1 - Real.tanh (k * h₀) ^ 2) / Real.tanh (k * h₀)) :=
  stokesB0.eq_1 g k h₀

private theorem hasDerivAt_tanh_real (x : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have hcosh : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hquot : HasDerivAt (fun s ↦ Real.sinh s / Real.cosh s)
      ((Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2) x :=
    (Real.hasDerivAt_sinh x).fun_div (Real.hasDerivAt_cosh x) hcosh
  have hfun : Real.tanh = fun s ↦ Real.sinh s / Real.cosh s := by
    ext s; exact Real.tanh_eq_sinh_div_cosh s
  rw [hfun]; convert hquot using 1
  have h1 := Real.cosh_sq_sub_sinh_sq x
  field_simp [hcosh]

private theorem tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos x)

private theorem tanh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.mpr hx) (Real.cosh_pos x).le

private theorem tanh_lt_one_of_pos {x : ℝ} (hx : 0 < x) : Real.tanh x < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos x)]
  have h1 : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
  have hsum : 0 < Real.cosh x + Real.sinh x :=
    add_pos (Real.cosh_pos x) (Real.sinh_pos_iff.mpr hx)
  nlinarith

/-- Strict positivity of `linearFreq g k h₀` when `0 < g`, `0 < k`, and `0 < h₀`. -/
theorem linearFreq_pos {g k h₀ : ℝ} (hg : 0 < g) (hk : 0 < k) (hh₀ : 0 < h₀) :
    0 < linearFreq g k h₀ := by
  rw [linearFreq_apply]
  exact Real.sqrt_pos.mpr (mul_pos (mul_pos hg hk) (tanh_pos_of_pos (mul_pos hk hh₀)))

/-- Strict positivity of `phaseSpeed g k h₀` when `0 < g`, `0 < k`, and `0 < h₀`. -/
theorem phaseSpeed_pos {g k h₀ : ℝ} (hg : 0 < g) (hk : 0 < k) (hh₀ : 0 < h₀) :
    0 < phaseSpeed g k h₀ := by
  rw [phaseSpeed_apply]; exact div_pos (linearFreq_pos hg hk hh₀) hk

/-- Squared dispersion relation `ω₀^2 = g k tanh(k h₀)` for nonnegative `g, k, h₀`. -/
theorem linearFreq_sq {g k h₀ : ℝ} (hg : 0 ≤ g) (hk : 0 ≤ k) (hh₀ : 0 ≤ h₀) :
    linearFreq g k h₀ ^ 2 = g * k * Real.tanh (k * h₀) := by
  rw [linearFreq_apply]
  exact Real.sq_sqrt (mul_nonneg (mul_nonneg hg hk) (tanh_nonneg_of_nonneg (mul_nonneg hk hh₀)))

/-- Exact wavenumber derivative `HasDerivAt` of `k' ↦ linearFreq g k' h₀` for positive
`g`, `k`, `h₀`. -/
theorem hasDerivAt_linearFreq {g k h₀ : ℝ} (hg : 0 < g) (hk : 0 < k) (hh₀ : 0 < h₀) :
    HasDerivAt (fun k' ↦ linearFreq g k' h₀) (linearFreqDeriv g k h₀) k := by
  have hgk : HasDerivAt (fun k' : ℝ ↦ g * k') g k := by
    simpa using (hasDerivAt_id k).const_mul g
  have hkh : HasDerivAt (fun k' : ℝ ↦ k' * h₀) h₀ k := by
    simpa using (hasDerivAt_id k).mul_const h₀
  have htanh : HasDerivAt (fun k' : ℝ ↦ Real.tanh (k' * h₀))
      ((1 - Real.tanh (k * h₀) ^ 2) * h₀) k := by
    change HasDerivAt (Real.tanh ∘ fun k' : ℝ ↦ k' * h₀) _ k
    exact HasDerivAt.comp k (hasDerivAt_tanh_real (k * h₀)) hkh
  have harg : g * k * Real.tanh (k * h₀) ≠ 0 :=
    (mul_pos (mul_pos hg hk) (tanh_pos_of_pos (mul_pos hk hh₀))).ne'
  have hprod := (hgk.fun_mul htanh).sqrt harg
  simp_rw [linearFreq_apply]
  convert hprod using 1
  rw [linearFreqDeriv_apply, linearFreq_apply]; ring

/-- Group-velocity minus half phase-speed identity `B₀ = ω₀'(k) - (1/2) c₀`. -/
theorem stokesB0_eq_group_sub_half_phase {g k h₀ : ℝ} (hg : 0 < g) (hk : 0 < k) (hh₀ : 0 < h₀) :
    stokesB0 g k h₀ = linearFreqDeriv g k h₀ - (1 / 2 : ℝ) * phaseSpeed g k h₀ := by
  have hT₁ : Real.tanh (k * h₀) ≠ 0 := (tanh_pos_of_pos (mul_pos hk hh₀)).ne'
  have hω : linearFreq g k h₀ ≠ 0 := (linearFreq_pos hg hk hh₀).ne'
  have hsq : linearFreq g k h₀ ^ 2 = g * k * Real.tanh (k * h₀) :=
    linearFreq_sq hg.le hk.le hh₀.le
  rw [stokesB0_apply, linearFreqDeriv_apply, phaseSpeed_apply]
  field_simp [hk.ne', hT₁, hω]; rw [hsq]; field_simp [hT₁]; ring

/-- Normalized coupling ratio `B₀ / (h₀ c₀) = (1/2) k (1 - tanh(k h₀)^2) / tanh(k h₀)`. -/
theorem stokesB0_div_depth_phaseSpeed {g k h₀ : ℝ} (hg : 0 < g) (hk : 0 < k) (hh₀ : 0 < h₀) :
    stokesB0 g k h₀ / (h₀ * phaseSpeed g k h₀) =
      (1 / 2 : ℝ) * k * ((1 - Real.tanh (k * h₀) ^ 2) / Real.tanh (k * h₀)) := by
  have hT₁ : Real.tanh (k * h₀) ≠ 0 := (tanh_pos_of_pos (mul_pos hk hh₀)).ne'
  have hω : linearFreq g k h₀ ≠ 0 := (linearFreq_pos hg hk hh₀).ne'
  rw [stokesB0_apply, phaseSpeed_apply]; field_simp [hh₀.ne', hk.ne', hT₁, hω]

/-! ### 2. Derivatives of `averagedLagrangian` and Nonlinear Dispersion -/

/-- Exact `b`-derivative `HasDerivAt` of `averagedLagrangian`. -/
theorem hasDerivAt_averagedLagrangian_b (a b ω k γ u g h₀ : ℝ) :
    HasDerivAt (fun b' ↦ averagedLagrangian a b' ω k γ u g h₀)
      (u ^ 2 / 2 - γ + g * b +
        (1 / 2 : ℝ) * k * waveEnergyDensity g a *
          ((1 - Real.tanh (k * h₀) ^ 2) / Real.tanh (k * h₀))) b := by
  simp_rw [averagedLagrangian_apply]
  have ht1 : HasDerivAt (fun b' : ℝ ↦ ((1 / 2 : ℝ) * u ^ 2 - γ) * (h₀ + b'))
      (((1 / 2 : ℝ) * u ^ 2 - γ) * 1) b :=
    ((hasDerivAt_id b).const_add h₀).const_mul ((1 / 2 : ℝ) * u ^ 2 - γ)
  have ht2 := (hasDerivAt_pow 2 b).const_mul ((1 / 2 : ℝ) * g)
  have ht3 : HasDerivAt (fun b' : ℝ ↦ (1 / 2 : ℝ) * k * waveEnergyDensity g a *
      ((1 - Real.tanh (k * h₀) ^ 2) / Real.tanh (k * h₀)) * b')
      ((1 / 2 : ℝ) * k * waveEnergyDensity g a *
        ((1 - Real.tanh (k * h₀) ^ 2) / Real.tanh (k * h₀))) b := by
    simpa using (hasDerivAt_id b).const_mul _
  convert (((ht1.fun_add ht2).fun_add ht3).fun_add (hasDerivAt_const b _)).fun_add
    (hasDerivAt_const b _) using 1
  push_cast; ring

/-- Partial derivative `∂_b averagedLagrangian`. -/
theorem averagedLagrangian_deriv_b (a b ω k γ u g h₀ : ℝ) :
    deriv (fun b' ↦ averagedLagrangian a b' ω k γ u g h₀) b =
      u ^ 2 / 2 - γ + g * b +
        (1 / 2 : ℝ) * k * waveEnergyDensity g a *
          ((1 - Real.tanh (k * h₀) ^ 2) / Real.tanh (k * h₀)) :=
  (hasDerivAt_averagedLagrangian_b a b ω k γ u g h₀).deriv

/-- Exact `γ`-derivative `HasDerivAt` of `averagedLagrangian`. -/
theorem hasDerivAt_averagedLagrangian_gamma (a b ω k γ u g h₀ : ℝ) :
    HasDerivAt (fun γ' ↦ averagedLagrangian a b ω k γ' u g h₀) (-(h₀ + b)) γ := by
  simp_rw [averagedLagrangian_apply]
  have ht1 : HasDerivAt (fun γ' : ℝ ↦ ((1 / 2 : ℝ) * u ^ 2 - γ') * (h₀ + b))
      ((0 - 1) * (h₀ + b)) γ :=
    ((hasDerivAt_const γ ((1 / 2 : ℝ) * u ^ 2)).fun_sub (hasDerivAt_id γ)).mul_const (h₀ + b)
  convert (((ht1.fun_add (hasDerivAt_const γ _)).fun_add (hasDerivAt_const γ _)).fun_add
    (hasDerivAt_const γ _)).fun_add (hasDerivAt_const γ _) using 1
  ring

/-- Partial derivative `∂_γ averagedLagrangian`. -/
theorem averagedLagrangian_deriv_gamma (a b ω k γ u g h₀ : ℝ) :
    deriv (fun γ' ↦ averagedLagrangian a b ω k γ' u g h₀) γ = -(h₀ + b) :=
  (hasDerivAt_averagedLagrangian_gamma a b ω k γ u g h₀).deriv

/-- Exact `u`-derivative `HasDerivAt` of `averagedLagrangian` (with repaired positive sign
`+ (ω - u k) E / (g tanh(k h₀))`). -/
theorem hasDerivAt_averagedLagrangian_u (a b ω k γ u g h₀ : ℝ) :
    HasDerivAt (fun u' ↦ averagedLagrangian a b ω k γ u' g h₀)
      (u * (h₀ + b) + (ω - u * k) * waveEnergyDensity g a / (g * Real.tanh (k * h₀))) u := by
  simp_rw [averagedLagrangian_apply]
  have ht1 : HasDerivAt (fun u' : ℝ ↦ ((1 / 2 : ℝ) * u' ^ 2 - γ) * (h₀ + b))
      (((1 / 2 : ℝ) * ((2 : ℕ) * u ^ 1) - 0) * (h₀ + b)) u :=
    (((hasDerivAt_pow 2 u).const_mul (1 / 2 : ℝ)).fun_sub (hasDerivAt_const u γ)).mul_const _
  have hlin : HasDerivAt (fun u' : ℝ ↦ ω - u' * k) (0 - 1 * k) u :=
    (hasDerivAt_const u ω).fun_sub ((hasDerivAt_id u).mul_const k)
  have ht4 : HasDerivAt (fun u' : ℝ ↦ (1 / 2 : ℝ) * waveEnergyDensity g a *
      (1 - (ω - u' * k) ^ 2 / (g * k * Real.tanh (k * h₀))))
      ((1 / 2 : ℝ) * waveEnergyDensity g a *
        (0 - ((2 : ℕ) * (ω - u * k) ^ 1 * (0 - 1 * k)) / (g * k * Real.tanh (k * h₀)))) u :=
    ((hasDerivAt_const u 1).fun_sub
      ((hlin.pow 2).div_const (g * k * Real.tanh (k * h₀)))).const_mul _
  convert (((ht1.fun_add (hasDerivAt_const u _)).fun_add (hasDerivAt_const u _)).fun_add
    ht4).fun_add (hasDerivAt_const u _) using 1
  push_cast
  by_cases hk : k = 0
  · subst hk; simp
  · by_cases hdenom : g * Real.tanh (k * h₀) = 0
    · have hgk : g * k * Real.tanh (k * h₀) = 0 := by
        calc g * k * Real.tanh (k * h₀) = g * Real.tanh (k * h₀) * k := by ring
          _ = 0 := by rw [hdenom, zero_mul]
      simp [hdenom, hgk]
    · field_simp [hk, hdenom]; ring

/-- Partial derivative `∂_u averagedLagrangian`. -/
theorem averagedLagrangian_deriv_u (a b ω k γ u g h₀ : ℝ) :
    deriv (fun u' ↦ averagedLagrangian a b ω k γ u' g h₀) u =
      u * (h₀ + b) + (ω - u * k) * waveEnergyDensity g a / (g * Real.tanh (k * h₀)) :=
  (hasDerivAt_averagedLagrangian_u a b ω k γ u g h₀).deriv

/-- Counterexample witnessing the sign discrepancy in the printed formula for `∂_u L` in the
source manuscript (`u (h₀ + b) - (ω + u k) E / (g T₁)` evaluates to `-1 / (2 tanh 1) < 0` at
`a = 1, b = 0, ω = 1, k = 1, γ = 0, u = 0, g = 1, h₀ = 1`, whereas the true partial derivative is
`1 / (2 tanh 1) > 0`). -/
theorem averagedLagrangian_deriv_u_tex_erratum :
    let E := waveEnergyDensity 1 1
    let T₁ := Real.tanh ((1 : ℝ) * 1)
    let printedLu : ℝ := (0 : ℝ) * (1 + 0) - (1 + 0 * 1) * E / (1 * T₁)
    let trueLu : ℝ := deriv (fun u' ↦ averagedLagrangian 1 0 1 1 0 u' 1 1) 0
    printedLu = -1 / (2 * Real.tanh 1) ∧ printedLu < 0 ∧
      trueLu = 1 / (2 * Real.tanh 1) ∧ 0 < trueLu ∧ printedLu ≠ trueLu := by
  have hTpos : 0 < Real.tanh 1 := tanh_pos_of_pos zero_lt_one
  have hprinted :
      (0 : ℝ) * (1 + 0) - (1 + 0 * 1) * waveEnergyDensity 1 1 / (1 * Real.tanh (1 * 1)) =
        -1 / (2 * Real.tanh 1) := by
    rw [waveEnergyDensity_apply]; simp only [one_mul, add_zero, zero_sub, one_pow, mul_one]; ring
  have htrue :
      deriv (fun u' ↦ averagedLagrangian 1 0 1 1 0 u' 1 1) 0 = 1 / (2 * Real.tanh 1) := by
    rw [averagedLagrangian_deriv_u, waveEnergyDensity_apply]
    simp only [one_mul, add_zero, sub_zero, one_pow, mul_one]; ring
  have hneg : (-1 : ℝ) / (2 * Real.tanh 1) < 0 :=
    div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have hpos : (0 : ℝ) < 1 / (2 * Real.tanh 1) := div_pos zero_lt_one (by positivity)
  refine ⟨hprinted, ?_, htrue, ?_, ?_⟩ <;> linarith

/-- Exact `ω`-derivative `HasDerivAt` of `averagedLagrangian`. -/
theorem hasDerivAt_averagedLagrangian_omega (a b ω k γ u g h₀ : ℝ) :
    HasDerivAt (fun ω' ↦ averagedLagrangian a b ω' k γ u g h₀)
      (-(ω - u * k) * waveEnergyDensity g a / (g * k * Real.tanh (k * h₀))) ω := by
  simp_rw [averagedLagrangian_apply]
  have hlin : HasDerivAt (fun ω' : ℝ ↦ ω' - u * k) (1 - 0) ω :=
    (hasDerivAt_id ω).fun_sub (hasDerivAt_const ω (u * k))
  have ht4 : HasDerivAt (fun ω' : ℝ ↦ (1 / 2 : ℝ) * waveEnergyDensity g a *
      (1 - (ω' - u * k) ^ 2 / (g * k * Real.tanh (k * h₀))))
      ((1 / 2 : ℝ) * waveEnergyDensity g a *
        (0 - ((2 : ℕ) * (ω - u * k) ^ 1 * (1 - 0)) / (g * k * Real.tanh (k * h₀)))) ω :=
    ((hasDerivAt_const ω 1).fun_sub
      ((hlin.pow 2).div_const (g * k * Real.tanh (k * h₀)))).const_mul _
  convert ((((hasDerivAt_const ω _).fun_add (hasDerivAt_const ω _)).fun_add
    (hasDerivAt_const ω _)).fun_add ht4).fun_add (hasDerivAt_const ω _) using 1
  push_cast; ring

/-- Partial derivative `∂_ω averagedLagrangian`. -/
theorem averagedLagrangian_deriv_omega (a b ω k γ u g h₀ : ℝ) :
    deriv (fun ω' ↦ averagedLagrangian a b ω' k γ u g h₀) ω =
      -(ω - u * k) * waveEnergyDensity g a / (g * k * Real.tanh (k * h₀)) :=
  (hasDerivAt_averagedLagrangian_omega a b ω k γ u g h₀).deriv

/-- Specialization of `∂_ω averagedLagrangian` on the linear dispersion branch
`ω - u k = ω₀`, yielding `-E / ω₀`. -/
theorem averagedLagrangian_deriv_omega_at_linearFreq {a b ω k γ u g h₀ : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hh₀ : 0 < h₀) (hdisp : ω - u * k = linearFreq g k h₀) :
    deriv (fun ω' ↦ averagedLagrangian a b ω' k γ u g h₀) ω =
      -waveEnergyDensity g a / linearFreq g k h₀ := by
  have hω : linearFreq g k h₀ ≠ 0 := (linearFreq_pos hg hk hh₀).ne'
  have hsq : linearFreq g k h₀ ^ 2 = g * k * Real.tanh (k * h₀) :=
    linearFreq_sq hg.le hk.le hh₀.le
  rw [averagedLagrangian_deriv_omega, hdisp, ← hsq]; field_simp [hω]

/-- Exact `k`-derivative `HasDerivAt` of the leading-order kinetic wave Lagrangian term
`(1/2) E (1 - (ω - u k)^2 / (g k tanh(k h₀)))` for positive `g, k, h₀`. -/
theorem hasDerivAt_waveLinearTerm_k {E ω u g k h₀ : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hh₀ : 0 < h₀) :
    HasDerivAt
      (fun k' ↦ (1 / 2 : ℝ) * E * (1 - (ω - u * k') ^ 2 / (g * k' * Real.tanh (k' * h₀))))
      (((ω - u * k) / (g * k * Real.tanh (k * h₀))) *
        (u + linearFreqDeriv g k h₀ * (ω - u * k) / linearFreq g k h₀) * E) k := by
  have hlin : HasDerivAt (fun k' : ℝ ↦ ω - u * k') (0 - u * 1) k :=
    (hasDerivAt_const k ω).fun_sub ((hasDerivAt_id k).const_mul u)
  have hnum : HasDerivAt (fun k' : ℝ ↦ (ω - u * k') ^ 2)
      ((2 : ℕ) * (ω - u * k) ^ 1 * (0 - u * 1)) k := hlin.pow 2
  have hgk : HasDerivAt (fun k' : ℝ ↦ g * k') g k := by
    simpa using (hasDerivAt_id k).const_mul g
  have hkh : HasDerivAt (fun k' : ℝ ↦ k' * h₀) h₀ k := by
    simpa using (hasDerivAt_id k).mul_const h₀
  have htanh : HasDerivAt (fun k' : ℝ ↦ Real.tanh (k' * h₀))
      ((1 - Real.tanh (k * h₀) ^ 2) * h₀) k := by
    change HasDerivAt (Real.tanh ∘ fun k' : ℝ ↦ k' * h₀) _ k
    exact HasDerivAt.comp k (hasDerivAt_tanh_real (k * h₀)) hkh
  have hT₁ : Real.tanh (k * h₀) ≠ 0 := (tanh_pos_of_pos (mul_pos hk hh₀)).ne'
  have hden_ne : g * k * Real.tanh (k * h₀) ≠ 0 :=
    (mul_pos (mul_pos hg hk) (tanh_pos_of_pos (mul_pos hk hh₀))).ne'
  have htot := ((hasDerivAt_const k 1).fun_sub
    (hnum.fun_div (hgk.fun_mul htanh) hden_ne)).const_mul ((1 / 2 : ℝ) * E)
  convert htot using 1
  have hω : linearFreq g k h₀ ≠ 0 := (linearFreq_pos hg hk hh₀).ne'
  have hsq : linearFreq g k h₀ ^ 2 = g * k * Real.tanh (k * h₀) :=
    linearFreq_sq hg.le hk.le hh₀.le
  rw [linearFreqDeriv_apply]; push_cast
  field_simp [hg.ne', hk.ne', hT₁, hω]; rw [hsq]; ring

/-- On the linear dispersion branch `ω - u k = ω₀`, the `k`-derivative of the leading-order
wave Lagrangian term equals `(u + ω₀'(k)) E / ω₀ = c_g E / ω₀`. -/
theorem waveLinearTerm_deriv_k_at_linearFreq {E ω u g k h₀ : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hh₀ : 0 < h₀) (hdisp : ω - u * k = linearFreq g k h₀) :
    deriv (fun k' ↦ (1 / 2 : ℝ) * E * (1 - (ω - u * k') ^ 2 / (g * k' * Real.tanh (k' * h₀)))) k =
      (u + linearFreqDeriv g k h₀) * E / linearFreq g k h₀ := by
  have hT₁ : Real.tanh (k * h₀) ≠ 0 := (tanh_pos_of_pos (mul_pos hk hh₀)).ne'
  have hω : linearFreq g k h₀ ≠ 0 := (linearFreq_pos hg hk hh₀).ne'
  have hsq : linearFreq g k h₀ ^ 2 = g * k * Real.tanh (k * h₀) :=
    linearFreq_sq hg.le hk.le hh₀.le
  rw [(hasDerivAt_waveLinearTerm_k (E := E) (ω := ω) (u := u) hg hk hh₀).deriv, hdisp, ← hsq]
  field_simp [hg.ne', hk.ne', hT₁, hω]

/-- Exact `a`-derivative `HasDerivAt` of `averagedLagrangian`. -/
theorem hasDerivAt_averagedLagrangian_a (a b ω k γ u g h₀ : ℝ) :
    HasDerivAt (fun a' ↦ averagedLagrangian a' b ω k γ u g h₀)
      (g * a *
        ((1 / 2 : ℝ) * k * ((1 - Real.tanh (k * h₀) ^ 2) / Real.tanh (k * h₀)) * b +
          (1 / 2 : ℝ) * (1 - (ω - u * k) ^ 2 / (g * k * Real.tanh (k * h₀))) +
          waveEnergyDensity g a *
            (k ^ 2 * stokesD0 (Real.tanh (k * h₀)) / (g * Real.tanh (k * h₀))))) a := by
  simp_rw [averagedLagrangian_apply]
  have hE : HasDerivAt (fun a' : ℝ ↦ waveEnergyDensity g a') (g * a) a := by
    simp_rw [waveEnergyDensity_apply]
    convert (hasDerivAt_pow 2 a).const_mul ((1 / 2 : ℝ) * g) using 1
    push_cast; ring
  have ht3 := ((hE.const_mul ((1 / 2 : ℝ) * k)).mul_const
    ((1 - Real.tanh (k * h₀) ^ 2) / Real.tanh (k * h₀))).mul_const b
  have ht4 := (hE.const_mul (1 / 2 : ℝ)).mul_const
    (1 - (ω - u * k) ^ 2 / (g * k * Real.tanh (k * h₀)))
  have ht5 := ((hE.pow 2).const_mul (1 / 2 : ℝ)).mul_const
    (k ^ 2 * stokesD0 (Real.tanh (k * h₀)) / (g * Real.tanh (k * h₀)))
  convert ((((hasDerivAt_const a _).fun_add (hasDerivAt_const a _)).fun_add ht3).fun_add
    ht4).fun_add ht5 using 1
  push_cast; ring

/-- Partial derivative `∂_a averagedLagrangian`. -/
theorem averagedLagrangian_deriv_a (a b ω k γ u g h₀ : ℝ) :
    deriv (fun a' ↦ averagedLagrangian a' b ω k γ u g h₀) a =
      g * a *
        ((1 / 2 : ℝ) * k * ((1 - Real.tanh (k * h₀) ^ 2) / Real.tanh (k * h₀)) * b +
          (1 / 2 : ℝ) * (1 - (ω - u * k) ^ 2 / (g * k * Real.tanh (k * h₀))) +
          waveEnergyDensity g a *
            (k ^ 2 * stokesD0 (Real.tanh (k * h₀)) / (g * Real.tanh (k * h₀)))) :=
  (hasDerivAt_averagedLagrangian_a a b ω k γ u g h₀).deriv

/-- Characterization of the wave amplitude stationarity condition `∂_a averagedLagrangian = 0`
as the exact nonlinear dispersion relation. -/
theorem averagedLagrangian_deriv_a_eq_zero_iff {a b ω k γ u g h₀ : ℝ}
    (ha : a ≠ 0) (hg : 0 < g) (hk : 0 < k) (hh₀ : 0 < h₀) :
    deriv (fun a' ↦ averagedLagrangian a' b ω k γ u g h₀) a = 0 ↔
      (ω - u * k) ^ 2 =
        linearFreq g k h₀ ^ 2 +
          2 * linearFreq g k h₀ *
            ((k * stokesB0 g k h₀ / h₀) * b +
              (k ^ 2 * stokesD0 (Real.tanh (k * h₀)) / phaseSpeed g k h₀) *
                waveEnergyDensity g a) := by
  have hT₁ : Real.tanh (k * h₀) ≠ 0 := (tanh_pos_of_pos (mul_pos hk hh₀)).ne'
  have hω : linearFreq g k h₀ ≠ 0 := (linearFreq_pos hg hk hh₀).ne'
  have hsq : linearFreq g k h₀ ^ 2 = g * k * Real.tanh (k * h₀) :=
    linearFreq_sq hg.le hk.le hh₀.le
  have hga : g * a ≠ 0 := mul_ne_zero hg.ne' ha
  have hden : 2 * g * k * Real.tanh (k * h₀) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hg.ne') hk.ne') hT₁
  have hid :
      deriv (fun a' ↦ averagedLagrangian a' b ω k γ u g h₀) a =
        g * a *
          ((linearFreq g k h₀ ^ 2 +
            2 * linearFreq g k h₀ *
              ((k * stokesB0 g k h₀ / h₀) * b +
                (k ^ 2 * stokesD0 (Real.tanh (k * h₀)) / phaseSpeed g k h₀) *
                  waveEnergyDensity g a) -
            (ω - u * k) ^ 2) / (2 * g * k * Real.tanh (k * h₀))) := by
    rw [averagedLagrangian_deriv_a, stokesB0_apply, phaseSpeed_apply]
    field_simp [hg.ne', hk.ne', hh₀.ne', hT₁, hω]; rw [hsq]; ring
  rw [hid, mul_eq_zero, div_eq_zero_iff]
  constructor
  · rintro (h0 | (hnum | h0))
    · exact False.elim (hga h0)
    · linarith
    · exact False.elim (hden h0)
  · intro heq; right; left; linarith

/-- Leading-order nonlinear dispersion frequency `ω = ω₀ + u k + (k B₀ / h₀) b + (k^2 D₀ / c₀) E`
with repaired positive Doppler shift `+ u k`. -/
def coupledDispersionFreq (u k b a g h₀ D₀ : ℝ) : ℝ :=
  linearFreq g k h₀ + u * k + (k * stokesB0 g k h₀ / h₀) * b +
    (k ^ 2 * D₀ / phaseSpeed g k h₀) * waveEnergyDensity g a

theorem coupledDispersionFreq_def :
    coupledDispersionFreq = fun u k b a g h₀ D₀ ↦
      linearFreq g k h₀ + u * k + (k * stokesB0 g k h₀ / h₀) * b +
        (k ^ 2 * D₀ / phaseSpeed g k h₀) * waveEnergyDensity g a := by
  funext u k b a g h₀ D₀; exact coupledDispersionFreq.eq_1 u k b a g h₀ D₀

@[simp] theorem coupledDispersionFreq_apply (u k b a g h₀ D₀ : ℝ) :
    coupledDispersionFreq u k b a g h₀ D₀ =
      linearFreq g k h₀ + u * k + (k * stokesB0 g k h₀ / h₀) * b +
        (k ^ 2 * D₀ / phaseSpeed g k h₀) * waveEnergyDensity g a :=
  coupledDispersionFreq.eq_1 u k b a g h₀ D₀

/-- Exact quadratic residual between `(coupledDispersionFreq - u k)^2` and the linear-in-`(b, E)`
nonlinear dispersion relation. -/
theorem coupledDispersionFreq_sq_residual (u k b a g h₀ D₀ : ℝ) :
    (coupledDispersionFreq u k b a g h₀ D₀ - u * k) ^ 2 =
      linearFreq g k h₀ ^ 2 +
        2 * linearFreq g k h₀ *
          ((k * stokesB0 g k h₀ / h₀) * b +
            (k ^ 2 * D₀ / phaseSpeed g k h₀) * waveEnergyDensity g a) +
        ((k * stokesB0 g k h₀ / h₀) * b +
          (k ^ 2 * D₀ / phaseSpeed g k h₀) * waveEnergyDensity g a) ^ 2 := by
  rw [coupledDispersionFreq_apply]; ring

/-- Counterexample witnessing the sign discrepancy in the printed nonlinear dispersion formula
`ω₀ - u k` at `b = 0`, `a = 0`: at `u = 1, k = 1, g = 1, h₀ = 1`, the printed expression violates
both `ω - u k = ω₀` and `(ω - u k)^2 = ω₀^2`, whereas `coupledDispersionFreq` satisfies both. -/
theorem coupledDispersionFreq_tex_erratum (D₀ : ℝ) :
    let ωPrinted : ℝ := linearFreq 1 1 1 - 1 * 1
    let ωRepaired : ℝ := coupledDispersionFreq 1 1 0 0 1 1 D₀
    (ωPrinted - 1 * 1) ^ 2 ≠ linearFreq 1 1 1 ^ 2 ∧
      ωPrinted - 1 * 1 ≠ linearFreq 1 1 1 ∧
      (ωRepaired - 1 * 1) ^ 2 = linearFreq 1 1 1 ^ 2 ∧
      ωRepaired - 1 * 1 = linearFreq 1 1 1 := by
  have hTlt : Real.tanh 1 < 1 := tanh_lt_one_of_pos zero_lt_one
  have h1 : linearFreq 1 1 1 = Real.sqrt (Real.tanh 1) := by simp [linearFreq_apply]
  have hωlt : linearFreq 1 1 1 < 1 := by
    rw [h1]
    calc Real.sqrt (Real.tanh 1) < Real.sqrt 1 :=
          Real.sqrt_lt_sqrt (tanh_pos_of_pos zero_lt_one).le hTlt
      _ = 1 := Real.sqrt_one
  have hrep : coupledDispersionFreq 1 1 0 0 1 1 D₀ - 1 * 1 = linearFreq 1 1 1 := by
    simp [coupledDispersionFreq_apply, waveEnergyDensity_apply]
  refine ⟨?_, ?_, ?_, hrep⟩
  · intro heq
    have hdiff : ((linearFreq 1 1 1 - 1 * 1) - 1 * 1) ^ 2 - linearFreq 1 1 1 ^ 2 =
        4 * (1 - linearFreq 1 1 1) := by ring
    rw [heq, sub_self] at hdiff; linarith
  · intro heq; linarith
  · rw [hrep]

/-! ### 3. Coupled Shallow-Water Reductions -/

/-- Modified gravity `g' = (2 ω₀ / g) ω₀'' ω₂` for the wave shallow-water system. -/
def coupledModifiedGravity (ω₀ ω₀'' ω₂ g : ℝ) : ℝ := (2 * ω₀ / g) * ω₀'' * ω₂

theorem coupledModifiedGravity_def :
    coupledModifiedGravity = fun ω₀ ω₀'' ω₂ g ↦ (2 * ω₀ / g) * ω₀'' * ω₂ := by
  funext ω₀ ω₀'' ω₂ g; exact coupledModifiedGravity.eq_1 ω₀ ω₀'' ω₂ g

@[simp] theorem coupledModifiedGravity_apply (ω₀ ω₀'' ω₂ g : ℝ) :
    coupledModifiedGravity ω₀ ω₀'' ω₂ g = (2 * ω₀ / g) * ω₀'' * ω₂ :=
  coupledModifiedGravity.eq_1 ω₀ ω₀'' ω₂ g

/-- For `ω₀ > 0` and `g > 0`, `sign(g') = sign(ω₀'' ω₂)`. -/
theorem sign_coupledModifiedGravity {ω₀ ω₀'' ω₂ g : ℝ} (hω₀ : 0 < ω₀) (hg : 0 < g) :
    Real.sign (coupledModifiedGravity ω₀ ω₀'' ω₂ g) = Real.sign (ω₀'' * ω₂) := by
  have hfac : 0 < 2 * ω₀ / g := div_pos (mul_pos two_pos hω₀) hg
  rw [coupledModifiedGravity_apply, mul_assoc]
  rcases lt_trichotomy (ω₀'' * ω₂) 0 with hneg | hzero | hpos
  · rw [Real.sign_of_neg hneg, Real.sign_of_neg (mul_neg_of_pos_of_neg hfac hneg)]
  · rw [hzero, mul_zero, Real.sign_zero]
  · rw [Real.sign_of_pos hpos, Real.sign_of_pos (mul_pos hfac hpos)]

/-- Stokes nonlinear frequency specialization: when `ω₂ = (g / (2 ω₀)) k^3 D₀`, the modified
gravity simplifies to `g' = k^3 D₀ ω₀''`. -/
theorem coupledModifiedGravity_stokes_eq {ω₀ ω₀'' ω₂ g k D₀ : ℝ}
    (hω₀ : ω₀ ≠ 0) (hg : g ≠ 0) (hω₂ : ω₂ = (g / (2 * ω₀)) * k ^ 3 * D₀) :
    coupledModifiedGravity ω₀ ω₀'' ω₂ g = k ^ 3 * D₀ * ω₀'' := by
  rw [coupledModifiedGravity_apply, hω₂]; field_simp [hω₀, hg]

/-- First coupling flux `F₁ = -k H` in the coupled shallow-water form of the modulation
equations. -/
def couplingFlux1 (k H : ℝ) : ℝ := -k * H

theorem couplingFlux1_def : couplingFlux1 = fun k H ↦ -k * H := by
  funext k H; exact couplingFlux1.eq_1 k H

@[simp] theorem couplingFlux1_apply (k H : ℝ) : couplingFlux1 k H = -k * H :=
  couplingFlux1.eq_1 k H

/-- Second coupling flux `F₂ = -(k B₀ / h₀) H` in the coupled shallow-water form of the
modulation equations. -/
def couplingFlux2 (k B₀ h₀ H : ℝ) : ℝ := -(k * B₀ * H / h₀)

theorem couplingFlux2_def : couplingFlux2 = fun k B₀ h₀ H ↦ -(k * B₀ * H / h₀) := by
  funext k B₀ h₀ H; exact couplingFlux2.eq_1 k B₀ h₀ H

@[simp] theorem couplingFlux2_apply (k B₀ h₀ H : ℝ) :
    couplingFlux2 k B₀ h₀ H = -(k * B₀ * H / h₀) :=
  couplingFlux2.eq_1 k B₀ h₀ H

/-- Third coupling flux `F₃(h, u) = 0` in the coupled shallow-water form of the modulation
equations. -/
def couplingFlux3 (_h _u : ℝ) : ℝ := 0

theorem couplingFlux3_def : couplingFlux3 = fun _h _u : ℝ ↦ (0 : ℝ) := by
  funext h u; exact couplingFlux3.eq_1 h u

@[simp] theorem couplingFlux3_apply (h u : ℝ) : couplingFlux3 h u = 0 :=
  couplingFlux3.eq_1 h u

/-- Fourth coupling flux `F₄(h, u) = -(k V_k u + V_k (k B₀ / h₀) (h - h₀))` in the coupled
shallow-water form of the modulation equations. -/
def couplingFlux4 (k B₀ h₀ V_k h u : ℝ) : ℝ :=
  -(k * V_k * u + V_k * (k * B₀ / h₀) * (h - h₀))

theorem couplingFlux4_def :
    couplingFlux4 = fun k B₀ h₀ V_k h u ↦ -(k * V_k * u + V_k * (k * B₀ / h₀) * (h - h₀)) := by
  funext k B₀ h₀ V_k h u; exact couplingFlux4.eq_1 k B₀ h₀ V_k h u

@[simp] theorem couplingFlux4_apply (k B₀ h₀ V_k h u : ℝ) :
    couplingFlux4 k B₀ h₀ V_k h u = -(k * V_k * u + V_k * (k * B₀ / h₀) * (h - h₀)) :=
  couplingFlux4.eq_1 k B₀ h₀ V_k h u

/-- Mean-flow reduction to forced shallow-water equations: from `∂_b L = 0`, wave-action
conservation `∂_x L_u - ∂_t L_γ = 0`, and `u_t + γ_x = 0` together with `ω₀ = k₀ c₀`,
`E = ω₀ H`, and `(1/2) k₀ (1 - tanh(k₀ h₀)^2) / tanh(k₀ h₀) = B₀ / (h₀ c₀)`, deduce the
forced mean-flow shallow-water equations for `(b, u)` and `(h, h u)` (with `h = h₀ + b`) via
`PDE.ShallowWater.momentum_flux_div_decomp`. -/
theorem meanFlow_coupled_wme_to_shallowWater
    {b u γ H E : ℝ → ℝ → ℝ} {g h₀ k₀ ω₀ c₀ B₀ t x : ℝ}
    (hc₀ : c₀ ≠ 0) (hω₀ : ω₀ = k₀ * c₀) (hE : ∀ y, E t y = ω₀ * H t y)
    (hB₀ : (1 / 2 : ℝ) * k₀ * ((1 - Real.tanh (k₀ * h₀) ^ 2) / Real.tanh (k₀ * h₀)) =
      B₀ / (h₀ * c₀))
    (hb_t : DifferentiableAt ℝ (fun s ↦ b s x) t) (hb_x : DifferentiableAt ℝ (b t) x)
    (hu_t : DifferentiableAt ℝ (fun s ↦ u s x) t) (hu_x : DifferentiableAt ℝ (u t) x)
    (hH_x : DifferentiableAt ℝ (H t) x)
    (hLb : ∀ y, u t y ^ 2 / 2 - γ t y + g * b t y +
      (1 / 2 : ℝ) * k₀ * E t y * ((1 - Real.tanh (k₀ * h₀) ^ 2) / Real.tanh (k₀ * h₀)) = 0)
    (haction : deriv (fun y ↦ u t y * (h₀ + b t y) + E t y / c₀) x -
      deriv (fun s ↦ -(h₀ + b s x)) t = 0)
    (hmom : deriv (fun s ↦ u s x) t + deriv (γ t) x = 0) :
    let h : ℝ → ℝ → ℝ := fun s y ↦ h₀ + b s y
    (deriv (fun s ↦ b s x) t + deriv (fun y ↦ u t y * (h₀ + b t y)) x =
        -deriv (fun y ↦ E t y / c₀) x ∧
      deriv (fun s ↦ b s x) t + deriv (fun y ↦ u t y * (h₀ + b t y)) x =
        -deriv (fun y ↦ k₀ * H t y) x) ∧
    (deriv (fun s ↦ u s x) t + u t x * deriv (u t) x + g * deriv (b t) x =
        -deriv (fun y ↦ B₀ * E t y / (h₀ * c₀)) x ∧
      deriv (fun s ↦ u s x) t + u t x * deriv (u t) x + g * deriv (b t) x =
        -deriv (fun y ↦ k₀ * B₀ * H t y / h₀) x) ∧
    (deriv (fun s ↦ h s x) t + deriv (fun y ↦ h t y * u t y) x =
        -deriv (fun y ↦ k₀ * H t y) x ∧
      deriv (fun s ↦ h s x * u s x) t +
        deriv (fun y ↦ h t y * u t y ^ 2 + g / 2 * h t y ^ 2) x =
        -h t x * deriv (fun y ↦ k₀ * B₀ * H t y / h₀) x -
          u t x * deriv (fun y ↦ k₀ * H t y) x) := by
  have hE_div : (fun y ↦ E t y / c₀) = fun y ↦ k₀ * H t y := by
    ext y; rw [hE y, hω₀]; field_simp [hc₀]
  have hBE_div : (fun y ↦ B₀ * E t y / (h₀ * c₀)) = fun y ↦ k₀ * B₀ * H t y / h₀ := by
    ext y; rw [hE y, hω₀]; field_simp [hc₀]
  have hγ_eq : γ t = fun y ↦ u t y ^ 2 / 2 + g * b t y + B₀ * E t y / (h₀ * c₀) := by
    ext y; have hLby := hLb y
    have hcoup :
        (1 / 2 : ℝ) * k₀ * E t y * ((1 - Real.tanh (k₀ * h₀) ^ 2) / Real.tanh (k₀ * h₀)) =
          B₀ * E t y / (h₀ * c₀) := by
      calc (1 / 2 : ℝ) * k₀ * E t y * ((1 - Real.tanh (k₀ * h₀) ^ 2) / Real.tanh (k₀ * h₀))
          = ((1 / 2 : ℝ) * k₀ * ((1 - Real.tanh (k₀ * h₀) ^ 2) / Real.tanh (k₀ * h₀))) *
              E t y := by ring
        _ = (B₀ / (h₀ * c₀)) * E t y := by rw [hB₀]
        _ = B₀ * E t y / (h₀ * c₀) := by ring
    linarith
  have hd_ub : DifferentiableAt ℝ (fun y ↦ u t y * (h₀ + b t y)) x :=
    hu_x.mul ((differentiableAt_const h₀).add hb_x)
  have hd_Ec : DifferentiableAt ℝ (fun y ↦ E t y / c₀) x := by
    rw [hE_div]; exact hH_x.const_mul k₀
  have hd_neg_hb : deriv (fun s ↦ -(h₀ + b s x)) t = -deriv (fun s ↦ b s x) t :=
    ((hb_t.hasDerivAt.const_add h₀).neg).deriv
  have hd_add1 : deriv (fun y ↦ u t y * (h₀ + b t y) + E t y / c₀) x =
      deriv (fun y ↦ u t y * (h₀ + b t y)) x + deriv (fun y ↦ E t y / c₀) x :=
    (hd_ub.hasDerivAt.add hd_Ec.hasDerivAt).deriv
  have hb_eqn1 : deriv (fun s ↦ b s x) t + deriv (fun y ↦ u t y * (h₀ + b t y)) x =
      -deriv (fun y ↦ E t y / c₀) x := by rw [hd_add1, hd_neg_hb] at haction; linarith
  have hb_eqn2 : deriv (fun s ↦ b s x) t + deriv (fun y ↦ u t y * (h₀ + b t y)) x =
      -deriv (fun y ↦ k₀ * H t y) x := by rw [hb_eqn1, hE_div]
  have hd_u2b : HasDerivAt (fun y ↦ u t y ^ 2 / 2 + g * b t y)
      (u t x * deriv (u t) x + g * deriv (b t) x) x := by
    convert ((hu_x.hasDerivAt.pow 2).div_const 2).add (hb_x.hasDerivAt.const_mul g) using 1
    push_cast; ring
  have hd_BE : DifferentiableAt ℝ (fun y ↦ B₀ * E t y / (h₀ * c₀)) x := by
    rw [hBE_div]; exact (hH_x.const_mul (k₀ * B₀)).div_const h₀
  have hd_γ : deriv (γ t) x =
      u t x * deriv (u t) x + g * deriv (b t) x + deriv (fun y ↦ B₀ * E t y / (h₀ * c₀)) x := by
    rw [hγ_eq]; exact (hd_u2b.add hd_BE.hasDerivAt).deriv
  have hu_eqn1 : deriv (fun s ↦ u s x) t + u t x * deriv (u t) x + g * deriv (b t) x =
      -deriv (fun y ↦ B₀ * E t y / (h₀ * c₀)) x := by rw [hd_γ] at hmom; linarith
  have hu_eqn2 : deriv (fun s ↦ u s x) t + u t x * deriv (u t) x + g * deriv (b t) x =
      -deriv (fun y ↦ k₀ * B₀ * H t y / h₀) x := by rw [hu_eqn1, hBE_div]
  let h : ℝ → ℝ → ℝ := fun s y ↦ h₀ + b s y
  have hh_t : DifferentiableAt ℝ (fun s ↦ h s x) t := (differentiableAt_const h₀).add hb_t
  have hh_x : DifferentiableAt ℝ (h t) x := (differentiableAt_const h₀).add hb_x
  have hht_eq : deriv (fun s ↦ h s x) t = deriv (fun s ↦ b s x) t :=
    (hb_t.hasDerivAt.const_add h₀).deriv
  have hhu_eq : (fun y ↦ h t y * u t y) = fun y ↦ u t y * (h₀ + b t y) :=
    funext fun _ ↦ mul_comm _ _
  have hhx_eq : deriv (h t) x = deriv (b t) x := (hb_x.hasDerivAt.const_add h₀).deriv
  have hmass_sw : deriv (fun s ↦ h s x) t + deriv (fun y ↦ h t y * u t y) x =
      -deriv (fun y ↦ k₀ * H t y) x := by rw [hht_eq, hhu_eq]; exact hb_eqn2
  have hmom_sw :
      deriv (fun s ↦ h s x * u s x) t +
          deriv (fun y ↦ h t y * u t y ^ 2 + g / 2 * h t y ^ 2) x =
        -h t x * deriv (fun y ↦ k₀ * B₀ * H t y / h₀) x -
          u t x * deriv (fun y ↦ k₀ * H t y) x := by
    have hdec := PDE.ShallowWater.momentum_flux_div_decomp g hh_t hu_t hh_x hu_x
    rw [hdec, hmass_sw, hhx_eq, hu_eqn2]; ring
  exact ⟨⟨hb_eqn1, hb_eqn2⟩, ⟨hu_eqn1, hu_eqn2⟩, ⟨hmass_sw, hmom_sw⟩⟩

/-- Wave-component reduction to forced shallow-water equations under constant background flow `u₀`
in `V(s, y) = u₀ + ω₀'(k(s, y))`: from wave-action conservation `(E / ω₀)_t + (V E / ω₀)_x = 0`
and the coupled wavenumber equation `k_t + V k_x + (k₀^3 D₀ H)_x = -(kB₀_fn(k) b)_x - k u_x`,
deduce `H_t + (V H)_x = 0` and
`V_t + V V_x + g' H_x = -k₀ V_k u_x - V_k (k₀ B₀ / h₀) b_x - kB₀_k b V_x`. -/
theorem wave_coupled_wme_to_shallowWater
    {k H E b u : ℝ → ℝ → ℝ} {ω₀' kB₀_fn : ℝ → ℝ}
    {u₀ ω₀ ω₀'' ω₂ g h₀ D₀ k₀ B₀ kB₀_k t x : ℝ}
    (hg : g ≠ 0) (hω₀ : ω₀ ≠ 0) (hω₂ : ω₂ = (g / (2 * ω₀)) * k₀ ^ 3 * D₀)
    (hE : ∀ s y, E s y = ω₀ * H s y) (hk₀ : k t x = k₀)
    (hV_k : HasDerivAt ω₀' ω₀'' (k t x)) (hkB₀_val : kB₀_fn (k t x) = k t x * B₀ / h₀)
    (hkB₀_deriv : HasDerivAt kB₀_fn kB₀_k (k t x))
    (hk_t : DifferentiableAt ℝ (fun s ↦ k s x) t) (hk_x : DifferentiableAt ℝ (k t) x)
    (hH_x : DifferentiableAt ℝ (H t) x) (hb_x : DifferentiableAt ℝ (b t) x)
    (haction : deriv (fun s ↦ E s x / ω₀) t +
      deriv (fun y ↦ (u₀ + ω₀' (k t y)) * (E t y / ω₀)) x = 0)
    (hk_eqn : deriv (fun s ↦ k s x) t + (u₀ + ω₀' (k t x)) * deriv (k t) x +
        deriv (fun y ↦ (k₀ ^ 3 * D₀) * H t y) x =
      -deriv (fun y ↦ kB₀_fn (k t y) * b t y) x - k t x * deriv (u t) x) :
    let V : ℝ → ℝ → ℝ := fun s y ↦ u₀ + ω₀' (k s y)
    let g' : ℝ := coupledModifiedGravity ω₀ ω₀'' ω₂ g
    (deriv (fun s ↦ H s x) t + deriv (fun y ↦ V t y * H t y) x = 0) ∧
    (deriv (fun s ↦ V s x) t + V t x * deriv (V t) x + g' * deriv (H t) x =
      -k₀ * ω₀'' * deriv (u t) x - ω₀'' * (k₀ * B₀ / h₀) * deriv (b t) x -
        kB₀_k * b t x * deriv (V t) x) := by
  have hE_div : ∀ s y, E s y / ω₀ = H s y := fun s y ↦ by rw [hE s y]; field_simp [hω₀]
  have hH_eqn : deriv (fun s ↦ H s x) t + deriv (fun y ↦ (u₀ + ω₀' (k t y)) * H t y) x = 0 := by
    have h1 : (fun s ↦ E s x / ω₀) = fun s ↦ H s x := funext fun s ↦ hE_div s x
    have h2 : (fun y ↦ (u₀ + ω₀' (k t y)) * (E t y / ω₀)) =
        fun y ↦ (u₀ + ω₀' (k t y)) * H t y := funext fun y ↦ by rw [hE_div t y]
    rw [h1, h2] at haction; exact haction
  have hVt : deriv (fun s ↦ u₀ + ω₀' (k s x)) t = ω₀'' * deriv (fun s ↦ k s x) t :=
    ((hV_k.comp t hk_t.hasDerivAt).const_add u₀).deriv
  have hVx : deriv (fun y ↦ u₀ + ω₀' (k t y)) x = ω₀'' * deriv (k t) x :=
    ((hV_k.comp x hk_x.hasDerivAt).const_add u₀).deriv
  have hHx : deriv (fun y ↦ (k₀ ^ 3 * D₀) * H t y) x = (k₀ ^ 3 * D₀) * deriv (H t) x :=
    (hH_x.hasDerivAt.const_mul (k₀ ^ 3 * D₀)).deriv
  have hkB₀_b : deriv (fun y ↦ kB₀_fn (k t y) * b t y) x =
      kB₀_k * deriv (k t) x * b t x + (k₀ * B₀ / h₀) * deriv (b t) x := by
    have hd : HasDerivAt (fun y ↦ kB₀_fn (k t y) * b t y)
        (kB₀_k * deriv (k t) x * b t x + kB₀_fn (k t x) * deriv (b t) x) x :=
      (hkB₀_deriv.comp x hk_x.hasDerivAt).mul hb_x.hasDerivAt
    rw [hd.deriv, hkB₀_val, hk₀]
  have hg' : coupledModifiedGravity ω₀ ω₀'' ω₂ g = k₀ ^ 3 * D₀ * ω₀'' :=
    coupledModifiedGravity_stokes_eq hω₀ hg hω₂
  have hV_eqn :
      deriv (fun s ↦ u₀ + ω₀' (k s x)) t +
          (u₀ + ω₀' (k t x)) * deriv (fun y ↦ u₀ + ω₀' (k t y)) x +
          coupledModifiedGravity ω₀ ω₀'' ω₂ g * deriv (H t) x =
        -k₀ * ω₀'' * deriv (u t) x - ω₀'' * (k₀ * B₀ / h₀) * deriv (b t) x -
          kB₀_k * b t x * deriv (fun y ↦ u₀ + ω₀' (k t y)) x := by
    rw [hHx, hkB₀_b, hk₀] at hk_eqn
    have hmul := congrArg (ω₀'' * ·) hk_eqn
    rw [hVt, hVx, hg', hk₀]; linear_combination hmul
  exact ⟨hH_eqn, hV_eqn⟩

/-- Chain-rule discrepancy when `V(s, y) = u(s, y) + ω₀'(k(s, y))` includes space-time varying
mean flow `u(s, y)` instead of a constant background velocity `u₀`. -/
theorem wave_coupled_varying_u_discrepancy
    {u k b : ℝ → ℝ → ℝ} {ω₀' : ℝ → ℝ} {ω₀'' kB₀_k t x : ℝ}
    (hV_k : HasDerivAt ω₀' ω₀'' (k t x))
    (hu_t : DifferentiableAt ℝ (fun s ↦ u s x) t) (hu_x : DifferentiableAt ℝ (u t) x)
    (hk_t : DifferentiableAt ℝ (fun s ↦ k s x) t) (hk_x : DifferentiableAt ℝ (k t) x) :
    let V : ℝ → ℝ → ℝ := fun s y ↦ u s y + ω₀' (k s y)
    (deriv (fun s ↦ V s x) t + V t x * deriv (V t) x =
      (deriv (fun s ↦ u s x) t + V t x * deriv (u t) x) +
        ω₀'' * (deriv (fun s ↦ k s x) t + V t x * deriv (k t) x)) ∧
    (kB₀_k * b t x * deriv (V t) x =
      kB₀_k * b t x * deriv (u t) x + kB₀_k * b t x * (ω₀'' * deriv (k t) x)) := by
  have hVt : deriv (fun s ↦ u s x + ω₀' (k s x)) t =
      deriv (fun s ↦ u s x) t + ω₀'' * deriv (fun s ↦ k s x) t :=
    (hu_t.hasDerivAt.add (hV_k.comp t hk_t.hasDerivAt)).deriv
  have hVx : deriv (fun y ↦ u t y + ω₀' (k t y)) x =
      deriv (u t) x + ω₀'' * deriv (k t) x :=
    (hu_x.hasDerivAt.add (hV_k.comp x hk_x.hasDerivAt)).deriv
  dsimp only; rw [hVt, hVx]; constructor <;> ring

/-- Full four-equation coupled shallow-water modulation system combining the mean-flow and
wave-flow reductions, together with their `couplingFlux1..4` representations. -/
theorem coupled_wme_summary
    {b u γ H E k : ℝ → ℝ → ℝ} {ω₀' kB₀_fn : ℝ → ℝ}
    {u₀ g h₀ k₀ ω₀ c₀ B₀ ω₀'' ω₂ D₀ kB₀_k t x : ℝ}
    (hg : g ≠ 0) (hc₀ : c₀ ≠ 0) (hω₀_ne : ω₀ ≠ 0) (hω₀ : ω₀ = k₀ * c₀)
    (hω₂ : ω₂ = (g / (2 * ω₀)) * k₀ ^ 3 * D₀) (hE : ∀ s y, E s y = ω₀ * H s y)
    (hB₀ : (1 / 2 : ℝ) * k₀ * ((1 - Real.tanh (k₀ * h₀) ^ 2) / Real.tanh (k₀ * h₀)) =
      B₀ / (h₀ * c₀))
    (hk₀ : k t x = k₀) (hV_k : HasDerivAt ω₀' ω₀'' (k t x))
    (hkB₀_val : kB₀_fn (k t x) = k t x * B₀ / h₀)
    (hkB₀_deriv : HasDerivAt kB₀_fn kB₀_k (k t x))
    (hb_t : DifferentiableAt ℝ (fun s ↦ b s x) t) (hb_x : DifferentiableAt ℝ (b t) x)
    (hu_t : DifferentiableAt ℝ (fun s ↦ u s x) t) (hu_x : DifferentiableAt ℝ (u t) x)
    (hH_x : DifferentiableAt ℝ (H t) x)
    (hk_t : DifferentiableAt ℝ (fun s ↦ k s x) t) (hk_x : DifferentiableAt ℝ (k t) x)
    (hLb : ∀ y, u t y ^ 2 / 2 - γ t y + g * b t y +
      (1 / 2 : ℝ) * k₀ * E t y * ((1 - Real.tanh (k₀ * h₀) ^ 2) / Real.tanh (k₀ * h₀)) = 0)
    (hmean_action : deriv (fun y ↦ u t y * (h₀ + b t y) + E t y / c₀) x -
      deriv (fun s ↦ -(h₀ + b s x)) t = 0)
    (hmom : deriv (fun s ↦ u s x) t + deriv (γ t) x = 0)
    (hwave_action : deriv (fun s ↦ E s x / ω₀) t +
      deriv (fun y ↦ (u₀ + ω₀' (k t y)) * (E t y / ω₀)) x = 0)
    (hk_eqn : deriv (fun s ↦ k s x) t + (u₀ + ω₀' (k t x)) * deriv (k t) x +
        deriv (fun y ↦ (k₀ ^ 3 * D₀) * H t y) x =
      -deriv (fun y ↦ kB₀_fn (k t y) * b t y) x - k t x * deriv (u t) x) :
    let h : ℝ → ℝ → ℝ := fun s y ↦ h₀ + b s y
    let V : ℝ → ℝ → ℝ := fun s y ↦ u₀ + ω₀' (k s y)
    let g' : ℝ := coupledModifiedGravity ω₀ ω₀'' ω₂ g
    (deriv (fun s ↦ b s x) t + deriv (fun y ↦ u t y * (h₀ + b t y)) x =
        -deriv (fun y ↦ k₀ * H t y) x) ∧
    (deriv (fun s ↦ u s x) t + u t x * deriv (u t) x + g * deriv (b t) x =
        -deriv (fun y ↦ k₀ * B₀ * H t y / h₀) x) ∧
    (deriv (fun s ↦ H s x) t + deriv (fun y ↦ V t y * H t y) x = 0) ∧
    (deriv (fun s ↦ V s x) t + V t x * deriv (V t) x + g' * deriv (H t) x =
        -k₀ * ω₀'' * deriv (u t) x - ω₀'' * (k₀ * B₀ / h₀) * deriv (b t) x -
          kB₀_k * b t x * deriv (V t) x) ∧
    (deriv (fun s ↦ h s x) t + deriv (fun y ↦ h t y * u t y) x =
        deriv (fun y ↦ couplingFlux1 k₀ (H t y)) x) ∧
    (deriv (fun s ↦ u s x) t + u t x * deriv (u t) x + g * deriv (h t) x =
        deriv (fun y ↦ couplingFlux2 k₀ B₀ h₀ (H t y)) x) ∧
    (deriv (fun s ↦ H s x) t + deriv (fun y ↦ V t y * H t y) x =
        deriv (fun y ↦ couplingFlux3 (h t y) (u t y)) x) ∧
    (deriv (fun s ↦ V s x) t + V t x * deriv (V t) x + g' * deriv (H t) x =
        deriv (fun y ↦ couplingFlux4 k₀ B₀ h₀ ω₀'' (h t y) (u t y)) x -
          kB₀_k * b t x * deriv (V t) x) := by
  have hmean := meanFlow_coupled_wme_to_shallowWater hc₀ hω₀ (hE t) hB₀
    hb_t hb_x hu_t hu_x hH_x hLb hmean_action hmom
  have hwave := wave_coupled_wme_to_shallowWater hg hω₀_ne hω₂ hE hk₀ hV_k hkB₀_val
    hkB₀_deriv hk_t hk_x hH_x hb_x hwave_action hk_eqn
  have hflux1 : deriv (fun y ↦ couplingFlux1 k₀ (H t y)) x = -deriv (fun y ↦ k₀ * H t y) x := by
    simp only [couplingFlux1_apply]
    have hd1 : HasDerivAt (fun y ↦ -(k₀ * H t y)) (-(k₀ * deriv (H t) x)) x :=
      (hH_x.hasDerivAt.const_mul k₀).neg
    have hd2 : HasDerivAt (fun y ↦ k₀ * H t y) (k₀ * deriv (H t) x) x :=
      hH_x.hasDerivAt.const_mul k₀
    rw [show (fun y ↦ -k₀ * H t y) = fun y ↦ -(k₀ * H t y) from funext fun _ ↦ by ring,
      hd1.deriv, hd2.deriv]
  have hflux2 : deriv (fun y ↦ couplingFlux2 k₀ B₀ h₀ (H t y)) x =
      -deriv (fun y ↦ k₀ * B₀ * H t y / h₀) x := by
    simp only [couplingFlux2_apply]
    have hd2 : HasDerivAt (fun y ↦ k₀ * B₀ * H t y / h₀) ((k₀ * B₀ * deriv (H t) x) / h₀) x :=
      (hH_x.hasDerivAt.const_mul (k₀ * B₀)).div_const h₀
    have hd1 : HasDerivAt (fun y ↦ -(k₀ * B₀ * H t y / h₀))
        (-((k₀ * B₀ * deriv (H t) x) / h₀)) x := hd2.neg
    rw [hd1.deriv, hd2.deriv]
  have hflux3 : deriv (fun y ↦ couplingFlux3 (h₀ + b t y) (u t y)) x = 0 := by
    simp only [couplingFlux3_apply, deriv_const]
  have hflux4 : deriv (fun y ↦ couplingFlux4 k₀ B₀ h₀ ω₀'' (h₀ + b t y) (u t y)) x =
      -k₀ * ω₀'' * deriv (u t) x - ω₀'' * (k₀ * B₀ / h₀) * deriv (b t) x := by
    simp only [couplingFlux4_apply, add_sub_cancel_left]
    have hd : HasDerivAt (fun y ↦ -(k₀ * ω₀'' * u t y + ω₀'' * (k₀ * B₀ / h₀) * b t y))
        (-(k₀ * ω₀'' * deriv (u t) x + ω₀'' * (k₀ * B₀ / h₀) * deriv (b t) x)) x :=
      ((hu_x.hasDerivAt.const_mul (k₀ * ω₀'')).add
        (hb_x.hasDerivAt.const_mul (ω₀'' * (k₀ * B₀ / h₀)))).neg
    rw [hd.deriv]; ring
  have hhx : deriv (fun y ↦ h₀ + b t y) x = deriv (b t) x := (hb_x.hasDerivAt.const_add h₀).deriv
  refine ⟨hmean.1.2, hmean.2.1.2, hwave.1, hwave.2,
    hflux1 ▸ hmean.2.2.1, hhx ▸ hflux2 ▸ hmean.2.1.2, hflux3 ▸ hwave.1, hflux4 ▸ hwave.2⟩

/-- Linearized coupled shallow-water modulation equations around the uniform state `b = 0`,
`u = 0`, `V = c_g`, expanding the wavenumber-dependent coupling `(k B₀(k) H / h₀)_x` via
`k_x = V_x / V_k`. -/
theorem linearized_coupled_wme_summary
    {b u H k : ℝ → ℝ → ℝ} {ω₀' kB₀_num : ℝ → ℝ}
    {u₀ ω₀ ω₀'' ω₂ g h₀ k₀ B₀ kB₀_deriv c_g t x : ℝ}
    (hb0 : b t x = 0) (hu0 : u t x = 0) (hcg : u₀ + ω₀' (k t x) = c_g) (hVk_ne : ω₀'' ≠ 0)
    (hV_k : HasDerivAt ω₀' ω₀'' (k t x)) (hkB₀_val : kB₀_num (k t x) = k₀ * B₀)
    (hkB₀_deriv : HasDerivAt kB₀_num kB₀_deriv (k t x))
    (hb_x : DifferentiableAt ℝ (b t) x) (hu_x : DifferentiableAt ℝ (u t) x)
    (hH_x : DifferentiableAt ℝ (H t) x) (hk_x : DifferentiableAt ℝ (k t) x)
    (heq1 : deriv (fun s ↦ b s x) t + deriv (fun y ↦ u t y * (h₀ + b t y)) x =
      -deriv (fun y ↦ k₀ * H t y) x)
    (heq2 : deriv (fun s ↦ u s x) t + u t x * deriv (u t) x + g * deriv (b t) x =
      -deriv (fun y ↦ kB₀_num (k t y) * H t y / h₀) x)
    (heq3 : deriv (fun s ↦ H s x) t + deriv (fun y ↦ (u₀ + ω₀' (k t y)) * H t y) x = 0)
    (heq4 : deriv (fun s ↦ u₀ + ω₀' (k s x)) t +
        (u₀ + ω₀' (k t x)) * deriv (fun y ↦ u₀ + ω₀' (k t y)) x +
        coupledModifiedGravity ω₀ ω₀'' ω₂ g * deriv (H t) x =
      -k₀ * ω₀'' * deriv (u t) x - ω₀'' * (k₀ * B₀ / h₀) * deriv (b t) x -
        (kB₀_deriv / h₀) * b t x * deriv (fun y ↦ u₀ + ω₀' (k t y)) x) :
    let V : ℝ → ℝ → ℝ := fun s y ↦ u₀ + ω₀' (k s y)
    let g' : ℝ := coupledModifiedGravity ω₀ ω₀'' ω₂ g
    (deriv (fun s ↦ b s x) t + h₀ * deriv (u t) x = -k₀ * deriv (H t) x) ∧
    (deriv (fun s ↦ u s x) t + g * deriv (b t) x =
      -(k₀ * B₀ / h₀) * deriv (H t) x - (kB₀_deriv / (h₀ * ω₀'')) * H t x * deriv (V t) x) ∧
    (deriv (fun s ↦ H s x) t + c_g * deriv (H t) x + H t x * deriv (V t) x = 0) ∧
    (deriv (fun s ↦ V s x) t + c_g * deriv (V t) x + g' * deriv (H t) x =
      -k₀ * ω₀'' * deriv (u t) x - ω₀'' * (k₀ * B₀ / h₀) * deriv (b t) x) := by
  have hd_ub : deriv (fun y ↦ u t y * (h₀ + b t y)) x = h₀ * deriv (u t) x := by
    have hd : HasDerivAt (fun y ↦ u t y * (h₀ + b t y))
        (deriv (u t) x * (h₀ + b t x) + u t x * (0 + deriv (b t) x)) x :=
      hu_x.hasDerivAt.mul ((hasDerivAt_const x h₀).add hb_x.hasDerivAt)
    rw [hd.deriv, hb0, hu0]; ring
  have hd_kH : deriv (fun y ↦ k₀ * H t y) x = k₀ * deriv (H t) x :=
    (hH_x.hasDerivAt.const_mul k₀).deriv
  have hd_Vx : deriv (fun y ↦ u₀ + ω₀' (k t y)) x = ω₀'' * deriv (k t) x :=
    ((hV_k.comp x hk_x.hasDerivAt).const_add u₀).deriv
  have hd_kB₀H : deriv (fun y ↦ kB₀_num (k t y) * H t y / h₀) x =
      (k₀ * B₀ / h₀) * deriv (H t) x + (kB₀_deriv / (h₀ * ω₀'')) * H t x *
        deriv (fun y ↦ u₀ + ω₀' (k t y)) x := by
    have hd : HasDerivAt (fun y ↦ kB₀_num (k t y) * H t y / h₀)
        ((kB₀_deriv * deriv (k t) x * H t x + kB₀_num (k t x) * deriv (H t) x) / h₀) x :=
      ((hkB₀_deriv.comp x hk_x.hasDerivAt).mul hH_x.hasDerivAt).div_const h₀
    rw [hd.deriv, hkB₀_val, hd_Vx]; field_simp [hVk_ne]; ring
  have hd_VH : deriv (fun y ↦ (u₀ + ω₀' (k t y)) * H t y) x =
      c_g * deriv (H t) x + H t x * deriv (fun y ↦ u₀ + ω₀' (k t y)) x := by
    have hd_V : HasDerivAt (fun y ↦ u₀ + ω₀' (k t y)) (ω₀'' * deriv (k t) x) x :=
      (hV_k.comp x hk_x.hasDerivAt).const_add u₀
    have hd : HasDerivAt (fun y ↦ (u₀ + ω₀' (k t y)) * H t y)
        ((ω₀'' * deriv (k t) x) * H t x + (u₀ + ω₀' (k t x)) * deriv (H t) x) x :=
      hd_V.mul hH_x.hasDerivAt
    rw [hd.deriv, ← hd_Vx, hcg]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hd_ub, hd_kH] at heq1; linarith
  · rw [hu0, hd_kB₀H] at heq2; linarith
  · rw [hd_VH] at heq3; linarith
  · rw [hcg, hb0] at heq4; linarith

end

end Papers.arxiv_2203_04033
