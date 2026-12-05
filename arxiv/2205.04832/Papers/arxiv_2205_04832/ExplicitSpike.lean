/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annalisa Iuorio, Christian Kuehn,
   "Single-spike solutions to the 1D shadow Gierer-Meinhardt problem", arXiv:2205.04832 (v1),
   https://arxiv.org/abs/2205.04832, DOI: https://doi.org/10.1016/j.aml.2022.108147. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import PaperLib.Analysis.PlanarHamiltonian.Basic
public import Papers.arxiv_2205_04832.GeneralizedHyperbolic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Explicit Single-Spike Solution and Whole-Line / Radial PDE Verification

Formalizes the explicit rescaled and unrescaled single-spike profiles `\eqref{eq:1psol}`,
`\eqref{eq:1psolx}`, and `\eqref{eq:p2}` from Sections 1–2 of Annalisa Iuorio and Christian
Kuehn, *Single-spike solutions to the 1D shadow Gierer-Meinhardt problem* (`arXiv:2205.04832v1`),
together with their smoothness, derivatives, monotonicity around the peak, decay at `±∞`,
whole-line PDE satisfaction, and the `n`-dimensional radial Laplacian identity mentioned after
`\eqref{eq:inspN1}`.

## Main declarations

* `Papers.arxiv_2205_04832.spikeSol`, `Papers.arxiv_2205_04832.spikeSolX`,
  `Papers.arxiv_2205_04832.spikeSolP2`: explicit rescaled (`\eqref{eq:1psol}`),
  original-variable (`\eqref{eq:1psolx}`), and `p = 2` (`\eqref{eq:p2}`) single-spike profiles
  with `_def`/`_apply` APIs.
* `Papers.arxiv_2205_04832.spikeAnsatz_eq_spikeSol`,
  `Papers.arxiv_2205_04832.spikeSol_two_eq`,
  `Papers.arxiv_2205_04832.spikeSolX_two_zero_eq_spikeSolP2`: bridges to the Section 2 ansatz
  and the classical `p = 2` `\mathrm{sech}^2` formula.
* `Papers.arxiv_2205_04832.spikeSol_pos`, `Papers.arxiv_2205_04832.spikeSol_symm`,
  `Papers.arxiv_2205_04832.spikeSol_at_peak`,
  `Papers.arxiv_2205_04832.tendsto_spikeSol_atTop`,
  `Papers.arxiv_2205_04832.tendsto_spikeSol_atBot`: positivity, even symmetry about `ρ*`, peak
  amplitude, and far-field decay.
* `Papers.arxiv_2205_04832.contDiff_spikeSol`, `Papers.arxiv_2205_04832.hasDerivAt_spikeSol`,
  `Papers.arxiv_2205_04832.hasSecondDerivAt_spikeSol`,
  `Papers.arxiv_2205_04832.strictMonoOn_spikeSol`,
  `Papers.arxiv_2205_04832.strictAntiOn_spikeSol`: `C^∞` regularity, tanh-form derivative,
  second derivative `u - u^p`, and strict unimodal monotonicity around `ρ*`.
* `Papers.arxiv_2205_04832.IsRescaledSpikeODE`,
  `Papers.arxiv_2205_04832.IsRescaledInnerSpikeSol`,
  `Papers.arxiv_2205_04832.isRescaledSpikeODE_iff_isAngularODESol`: canonical ODE predicates
  (`\eqref{eq:inspN1}`) and bridge to `ODE.IsAngularODESol`.
* `Papers.arxiv_2205_04832.laplacian_lift_fin_one`,
  `Papers.arxiv_2205_04832.laplacian_radial_euclidean`,
  `Papers.arxiv_2205_04832.laplacian_radial_euclidean_one`,
  `Papers.arxiv_2205_04832.IsShadowGMWholeLineSol`,
  `Papers.arxiv_2205_04832.isShadowGMWholeLineSol_spikeSolX`: 1D and `n`-D radial Laplacian
  formulas (`line 126`) and whole-line shadow GM verification.

## Source correspondence

* Source file: `Arxiv_IK.tex`, Sections 1–2 (`lines 89–173`).
* `\eqref{eq:p2}` (`lines 104–106`) & `line 172`: `Papers.arxiv_2205_04832.spikeSolP2`,
  `Papers.arxiv_2205_04832.spikeSol_two_eq`,
  `Papers.arxiv_2205_04832.spikeSolX_two_zero_eq_spikeSolP2`.
* `\eqref{eq:inspN1}` (`lines 118–125`): `Papers.arxiv_2205_04832.IsRescaledSpikeODE`,
  `Papers.arxiv_2205_04832.IsRescaledInnerSpikeSol`,
  `Papers.arxiv_2205_04832.isRescaledSpikeODE_spikeSol`,
  `Papers.arxiv_2205_04832.isRescaledInnerSpikeSol_spikeSol`.
* `line 126` (higher-dimensional extra term `(n - 1) / ρ * u'`):
  `Papers.arxiv_2205_04832.laplacian_lift_fin_one`,
  `Papers.arxiv_2205_04832.laplacian_radial_euclidean`,
  `Papers.arxiv_2205_04832.laplacian_radial_euclidean_one`.
* `\eqref{eq:1psol}` (`lines 164–167`): `Papers.arxiv_2205_04832.spikeSol`,
  `Papers.arxiv_2205_04832.spikeAnsatz_eq_spikeSol`,
  `Papers.arxiv_2205_04832.tendsto_spikeSol_atTop`,
  `Papers.arxiv_2205_04832.tendsto_spikeSol_atBot`.
* `\eqref{eq:1psolx}` (`lines 169–171`): `Papers.arxiv_2205_04832.spikeSolX`,
  `Papers.arxiv_2205_04832.spikeSolX_eq_spikeSol`,
  `Papers.arxiv_2205_04832.isShadowGMWholeLineSol_spikeSolX`.

## Formalization Notes

See `Papers/arxiv_2205_04832/BoundaryAsymptotics.lean` and `Papers/arxiv_2205_04832/README.md`
(`## Formalization Notes`) for the finite-domain Neumann boundary discrepancy at `x = ±L` of
`\eqref{eq:p2}` and `\eqref{eq:1psolx}`. On all of `ℝ`, `spikeSolX` and `spikeSolP2` satisfy the
elliptic PDE `ε^2 Δu - u + u^p = 0` identically
(`Papers.arxiv_2205_04832.isShadowGMWholeLineSol_spikeSolX`).
-/

public section

namespace Papers.arxiv_2205_04832

open Filter InnerProductSpace Laplacian Set Topology
open scoped Gradient

/-! ### 1. Explicit Single-Spike Profiles (`\eqref{eq:p2}`, `\eqref{eq:1psol}`) -/

/-- Explicit rescaled single-spike profile `\eqref{eq:1psol}`:
`u_s(ρ) = ((1 + cosh((1 - p)(ρ - ρ*))) / (1 + p)) ^ (1 / (1 - p))`. -/
noncomputable def spikeSol (p ρStar ρ : ℝ) : ℝ :=
  ((1 + Real.cosh ((1 - p) * (ρ - ρStar))) / (1 + p)) ^ (1 / (1 - p))

/-- Explicit functional defining formula for `Papers.arxiv_2205_04832.spikeSol`. -/
theorem spikeSol_def (p ρStar : ℝ) :
    spikeSol p ρStar = fun ρ ↦
      ((1 + Real.cosh ((1 - p) * (ρ - ρStar))) / (1 + p)) ^ (1 / (1 - p)) := by
  rfl

@[simp, grind =]
theorem spikeSol_apply (p ρStar ρ : ℝ) :
    spikeSol p ρStar ρ =
      ((1 + Real.cosh ((1 - p) * (ρ - ρStar))) / (1 + p)) ^ (1 / (1 - p)) := by
  rfl

/-- Explicit single-spike profile in original coordinates `\eqref{eq:1psolx}`:
`u_s(x) = ((1 + cosh((1 - p)(|x - x*| / ε))) / (1 + p)) ^ (1 / (1 - p))`. -/
noncomputable def spikeSolX (p ε xStar x : ℝ) : ℝ :=
  ((1 + Real.cosh ((1 - p) * (|x - xStar| / ε))) / (1 + p)) ^ (1 / (1 - p))

/-- Explicit functional defining formula for `Papers.arxiv_2205_04832.spikeSolX`. -/
theorem spikeSolX_def (p ε xStar : ℝ) :
    spikeSolX p ε xStar = fun x ↦
      ((1 + Real.cosh ((1 - p) * (|x - xStar| / ε))) / (1 + p)) ^ (1 / (1 - p)) := by
  rfl

@[simp, grind =]
theorem spikeSolX_apply (p ε xStar x : ℝ) :
    spikeSolX p ε xStar x =
      ((1 + Real.cosh ((1 - p) * (|x - xStar| / ε))) / (1 + p)) ^ (1 / (1 - p)) := by
  rfl

/-- Classical explicit `p = 2` spike profile `\eqref{eq:p2}`: `(3 / 2) * sech^2(x / (2 ε))`. -/
noncomputable def spikeSolP2 (ε x : ℝ) : ℝ :=
  (3 / 2 : ℝ) / Real.cosh (x / (2 * ε)) ^ 2

/-- Explicit functional defining formula for `Papers.arxiv_2205_04832.spikeSolP2`. -/
theorem spikeSolP2_def (ε : ℝ) :
    spikeSolP2 ε = fun x ↦ (3 / 2 : ℝ) / Real.cosh (x / (2 * ε)) ^ 2 := by
  rfl

@[simp, grind =]
theorem spikeSolP2_apply (ε x : ℝ) :
    spikeSolP2 ε x = (3 / 2 : ℝ) / Real.cosh (x / (2 * ε)) ^ 2 := by
  rfl

/-- Section 2 ansatz bridge (`\eqref{eq:1psol}`): substituting `(k, m, A)` yields `spikeSol`. -/
theorem spikeAnsatz_eq_spikeSol {p q : ℝ} (hp : 1 < p) (hq : 0 < q) (ρStar ρ : ℝ) :
    let A := Real.exp (-ρStar) * (2 / (q ^ 2 * (1 + p))) ^ (1 / (1 - p))
    let k := (p - 1) / 2
    let m := 2 * A ^ (p - 1) / (q * (p + 1))
    let s := 2 / (p - 1)
    spikeAnsatz A (Real.exp 1) m q k s ρ = spikeSol p ρStar ρ := by
  rw [spikeSol_apply]
  exact spikeAnsatz_eq_explicit_of_kmA hp hq ρStar ρ

/-! ### 2. Algebraic Positivity, Symmetry, Special Cases, and Peak Amplitudes -/

private lemma one_add_cosh_div_pos {p t : ℝ} (hp : -1 < p) :
    0 < (1 + Real.cosh t) / (1 + p) :=
  div_pos (by linarith [Real.one_le_cosh t]) (by linarith)

/-- Strict positivity of `spikeSol p ρStar` on `ℝ` for `-1 < p`. -/
theorem spikeSol_pos {p : ℝ} (hp : -1 < p) (ρStar ρ : ℝ) : 0 < spikeSol p ρStar ρ := by
  rw [spikeSol_apply]
  exact Real.rpow_pos_of_pos (one_add_cosh_div_pos hp) _

/-- Strict positivity of `spikeSolX p ε xStar` on `ℝ` for `-1 < p`. -/
theorem spikeSolX_pos {p : ℝ} (hp : -1 < p) (ε xStar x : ℝ) : 0 < spikeSolX p ε xStar x := by
  rw [spikeSolX_apply]
  exact Real.rpow_pos_of_pos (one_add_cosh_div_pos hp) _

/-- Strict positivity of the `p = 2` profile `spikeSolP2 ε` on `ℝ`. -/
theorem spikeSolP2_pos (ε x : ℝ) : 0 < spikeSolP2 ε x := by
  rw [spikeSolP2_apply]
  exact div_pos (by norm_num) (sq_pos_of_pos (Real.cosh_pos _))

/-- Even symmetry of `spikeSol p ρStar` around its peak `ρ*`. -/
theorem spikeSol_symm (p ρStar ρ : ℝ) :
    spikeSol p ρStar (2 * ρStar - ρ) = spikeSol p ρStar ρ := by
  simp only [spikeSol_apply]
  have h : (1 - p) * (2 * ρStar - ρ - ρStar) = -((1 - p) * (ρ - ρStar)) := by ring
  rw [h, Real.cosh_neg]

/-- Even symmetry of `spikeSolX p ε xStar` around its peak `x*`. -/
theorem spikeSolX_symm (p ε xStar x : ℝ) :
    spikeSolX p ε xStar (2 * xStar - x) = spikeSolX p ε xStar x := by
  simp only [spikeSolX_apply]
  have h : |2 * xStar - x - xStar| = |x - xStar| := by
    rw [show 2 * xStar - x - xStar = -(x - xStar) by ring, abs_neg]
  rw [h]

/-- Under `0 < ε`, the absolute value in `\eqref{eq:1psolx}` drops by evenness of `cosh`,
identifying `spikeSolX p ε xStar x` with `spikeSol p (xStar / ε) (x / ε)` everywhere on `ℝ`. -/
theorem spikeSolX_eq_spikeSol {p ε : ℝ} (hε : 0 < ε) (xStar x : ℝ) :
    spikeSolX p ε xStar x = spikeSol p (xStar / ε) (x / ε) := by
  rw [spikeSolX_apply, spikeSol_apply]
  have hdiff : x / ε - xStar / ε = (x - xStar) / ε := by ring
  have habs : |x - xStar| / ε = |(x - xStar) / ε| := by
    rw [abs_div, abs_of_pos hε]
  rw [hdiff, habs]
  rcases abs_choice ((x - xStar) / ε) with hpos | hneg
  · rw [hpos]
  · rw [show (1 - p) * |(x - xStar) / ε| = -((1 - p) * ((x - xStar) / ε)) by rw [hneg]; ring,
      Real.cosh_neg]

private lemma one_add_cosh_eq_two_mul_cosh_sq_half (t : ℝ) :
    1 + Real.cosh t = 2 * Real.cosh (t / 2) ^ 2 := by
  have h2 : t = 2 * (t / 2) := by ring
  nth_rw 1 [h2]
  rw [Real.cosh_two_mul]
  linarith [Real.cosh_sq_sub_sinh_sq (t / 2)]

/-- Classical `p = 2` rescaled `\mathrm{sech}^2` form of `spikeSol`. -/
theorem spikeSol_two_eq (ρStar ρ : ℝ) :
    spikeSol 2 ρStar ρ = (3 / 2 : ℝ) / Real.cosh ((ρ - ρStar) / 2) ^ 2 := by
  rw [spikeSol_apply, show (1 : ℝ) / (1 - (2 : ℝ)) = (-1 : ℝ) by norm_num,
    one_add_cosh_eq_two_mul_cosh_sq_half]
  have harg : (1 - (2 : ℝ)) * (ρ - ρStar) / 2 = -((ρ - ρStar) / 2) := by ring
  rw [harg, Real.cosh_neg, Real.rpow_neg_one, inv_div]
  have hc : Real.cosh ((ρ - ρStar) / 2) ^ 2 ≠ 0 := (sq_pos_of_pos (Real.cosh_pos _)).ne'
  field_simp [hc]
  ring

/-- Line 172 (`\eqref{eq:1psolx}` coincides with `\eqref{eq:p2}` when `p = 2` and `x* = 0`). -/
theorem spikeSolX_two_zero_eq_spikeSolP2 {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    spikeSolX 2 ε 0 x = spikeSolP2 ε x := by
  rw [spikeSolX_eq_spikeSol hε 0 x, zero_div, spikeSol_two_eq, spikeSolP2_apply, sub_zero,
    show x / ε / 2 = x / (2 * ε) by ring]

/-- Peak amplitude at `ρ = ρ*` (`1 < p`): `((1 + p) / 2) ^ (1 / (p - 1))`. -/
theorem spikeSol_at_peak {p : ℝ} (hp : 1 < p) (ρStar : ℝ) :
    spikeSol p ρStar ρStar = ((1 + p) / 2) ^ (1 / (p - 1)) := by
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp.ne
  rw [spikeSol_apply, sub_self, mul_zero, Real.cosh_zero, show (1 : ℝ) + 1 = 2 by norm_num,
    ← inv_div (1 + p) 2, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
  congr 1
  field_simp [hp1, h1p]
  ring

/-- Peak amplitude in `x`-coordinates: `spikeSolX p ε xStar xStar = ((1 + p) / 2) ^ (1 / (p - 1))`.
-/
theorem spikeSolX_at_peak {p : ℝ} (hp : 1 < p) (ε xStar : ℝ) :
    spikeSolX p ε xStar xStar = ((1 + p) / 2) ^ (1 / (p - 1)) := by
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp.ne
  rw [spikeSolX_apply, sub_self, abs_zero, zero_div, mul_zero, Real.cosh_zero,
    show (1 : ℝ) + 1 = 2 by norm_num, ← inv_div (1 + p) 2,
    Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
  congr 1
  field_simp [hp1, h1p]
  ring

/-- Exact Figure 1 peak heights for `p = 2, 3, 4`. -/
theorem spikeSol_peak_values (ρStar : ℝ) :
    spikeSol 2 ρStar ρStar = 3 / 2 ∧
      spikeSol 3 ρStar ρStar = Real.sqrt 2 ∧
      spikeSol 4 ρStar ρStar = (5 / 2 : ℝ) ^ (1 / 3 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [spikeSol_at_peak (by norm_num) ρStar]; norm_num
  · rw [spikeSol_at_peak (by norm_num) ρStar, Real.sqrt_eq_rpow]; norm_num
  · rw [spikeSol_at_peak (by norm_num) ρStar]; norm_num

/-! ### 3. Far-Field Decay, Smoothness, Derivatives, and Unimodal Monotonicity -/

private lemma tendsto_cosh_atTop : Tendsto Real.cosh atTop atTop := by
  have heq : Real.cosh = fun t ↦ (Real.exp t + Real.exp (-t)) / 2 := funext Real.cosh_eq
  rw [heq]
  exact (Tendsto.atTop_add Real.tendsto_exp_atTop
    (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)).atTop_div_const zero_lt_two

/-- Decay of `spikeSol p ρStar` as `ρ → +∞` (`\eqref{eq:inspN1limit}` at `ρ_l = +∞`). -/
theorem tendsto_spikeSol_atTop {p : ℝ} (hp : 1 < p) (ρStar : ℝ) :
    Tendsto (spikeSol p ρStar) atTop (𝓝 0) := by
  have hshift : Tendsto (fun ρ : ℝ ↦ ρ - ρStar) atTop atTop :=
    (tendsto_id.atTop_add (tendsto_const_nhds (x := -ρStar))).congr
      fun ρ ↦ (sub_eq_add_neg ρ ρStar).symm
  have hneg : Tendsto (fun ρ ↦ (1 - p) * (ρ - ρStar)) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (by linarith) hshift
  have hcosh : Tendsto (fun ρ ↦ Real.cosh ((1 - p) * (ρ - ρStar))) atTop atTop := by
    have hpos : Tendsto (fun ρ ↦ -((1 - p) * (ρ - ρStar))) atTop atTop :=
      tendsto_neg_atBot_atTop.comp hneg
    exact (tendsto_cosh_atTop.comp hpos).congr fun ρ ↦ Real.cosh_neg _
  have hfrac : Tendsto (fun ρ ↦ (1 + Real.cosh ((1 - p) * (ρ - ρStar))) / (1 + p)) atTop atTop :=
    ((tendsto_const_nhds.add_atTop hcosh).atTop_div_const (by linarith))
  have hpow : Tendsto (fun ρ ↦
      ((1 + Real.cosh ((1 - p) * (ρ - ρStar))) / (1 + p)) ^ (1 / (p - 1))) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < 1 / (p - 1))).comp hfrac
  have hinv : Tendsto (fun ρ ↦
      (((1 + Real.cosh ((1 - p) * (ρ - ρStar))) / (1 + p)) ^ (1 / (p - 1)))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hpow
  refine hinv.congr' (.of_forall fun ρ ↦ ?_)
  rw [spikeSol_apply, ← Real.rpow_neg (one_add_cosh_div_pos (by linarith)).le]
  congr 1
  field_simp [show p - 1 ≠ 0 by linarith, show 1 - p ≠ 0 by linarith]
  ring

/-- Decay of `spikeSol p ρStar` as `ρ → -∞`. -/
theorem tendsto_spikeSol_atBot {p : ℝ} (hp : 1 < p) (ρStar : ℝ) :
    Tendsto (spikeSol p ρStar) atBot (𝓝 0) := by
  have href : Tendsto (fun ρ : ℝ ↦ 2 * ρStar - ρ) atBot atTop := by
    have h1 : Tendsto (fun ρ : ℝ ↦ -ρ + 2 * ρStar) atBot atTop :=
      tendsto_neg_atBot_atTop.atTop_add tendsto_const_nhds
    exact h1.congr fun ρ ↦ by ring
  exact ((tendsto_spikeSol_atTop hp ρStar).comp href).congr fun ρ ↦ spikeSol_symm p ρStar ρ

/-- Decay of `spikeSolX p ε xStar` as `x → ±∞`. -/
theorem tendsto_spikeSolX_atTop {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε) (xStar : ℝ) :
    Tendsto (spikeSolX p ε xStar) atTop (𝓝 0) := by
  have href : Tendsto (fun x : ℝ ↦ x / ε) atTop atTop :=
    tendsto_id.atTop_div_const hε
  exact ((tendsto_spikeSol_atTop hp (xStar / ε)).comp href).congr
    fun x ↦ (spikeSolX_eq_spikeSol hε xStar x).symm

/-- Decay of `spikeSolX p ε xStar` as `x → -∞`. -/
theorem tendsto_spikeSolX_atBot {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε) (xStar : ℝ) :
    Tendsto (spikeSolX p ε xStar) atBot (𝓝 0) := by
  have href : Tendsto (fun x : ℝ ↦ x / ε) atBot atBot :=
    tendsto_id.atBot_div_const hε
  exact ((tendsto_spikeSol_atBot hp (xStar / ε)).comp href).congr
    fun x ↦ (spikeSolX_eq_spikeSol hε xStar x).symm

/-- Global `C^∞` smoothness of `spikeSol p ρStar` when `1 < p`. -/
theorem contDiff_spikeSol {p : ℝ} (hp : 1 < p) (ρStar : ℝ) :
    ContDiff ℝ ⊤ (spikeSol p ρStar) := by
  have hfun : spikeSol p ρStar =
      fun ρ ↦ ((1 + Real.cosh ((1 - p) * (ρ - ρStar))) / (1 + p)) ^ (1 / (1 - p)) :=
    spikeSol_def p ρStar
  rw [hfun]
  refine ContDiff.rpow_const_of_ne ?_ fun ρ ↦ (one_add_cosh_div_pos (by linarith)).ne'
  refine (contDiff_const.add ?_).div_const (1 + p)
  exact (contDiff_const.mul (contDiff_id.sub contDiff_const)).cosh

/-- Global `C^∞` smoothness of `spikeSolX p ε xStar` when `1 < p` and `0 < ε`. -/
theorem contDiff_spikeSolX {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε) (xStar : ℝ) :
    ContDiff ℝ ⊤ (spikeSolX p ε xStar) := by
  have hfun : spikeSolX p ε xStar = fun x ↦ spikeSol p (xStar / ε) (x / ε) :=
    funext fun x ↦ spikeSolX_eq_spikeSol hε xStar x
  rw [hfun]
  exact (contDiff_spikeSol hp (xStar / ε)).comp (contDiff_id.div_const ε)

private lemma sinh_two_mul_div_one_add_cosh (t : ℝ) :
    Real.sinh (2 * t) / (1 + Real.cosh (2 * t)) = Real.tanh t := by
  have h1c : 1 + Real.cosh (2 * t) = 2 * Real.cosh t ^ 2 := by
    rw [Real.cosh_two_mul]
    linarith [Real.cosh_sq_sub_sinh_sq t]
  rw [Real.sinh_two_mul, h1c, Real.tanh_eq_sinh_div_cosh]
  have hc : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  field_simp [hc]

private lemma sinh_eq_zero_iff (t : ℝ) : Real.sinh t = 0 ↔ t = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Real.sinh_zero]⟩
  by_contra ht
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · have hn : 0 < Real.sinh (-t) := Real.sinh_pos_iff.mpr (neg_pos.mpr hneg)
    rw [Real.sinh_neg, h, neg_zero] at hn
    exact lt_irrefl 0 hn
  · have hp : 0 < Real.sinh t := Real.sinh_pos_iff.mpr hpos
    linarith

/-- First-derivative relation for `spikeSol p ρStar` on `ℝ` (`1 < p`). -/
theorem hasDerivAt_spikeSol {p : ℝ} (hp : 1 < p) (ρStar ρ : ℝ) :
    HasDerivAt (spikeSol p ρStar)
      (-Real.tanh ((p - 1) / 2 * (ρ - ρStar)) * spikeSol p ρStar ρ) ρ := by
  rw [spikeSol_def]
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp.ne
  have hp1p : 1 + p ≠ 0 := by linarith
  set f : ℝ → ℝ := fun r ↦ (1 + Real.cosh ((1 - p) * (r - ρStar))) / (1 + p)
  have hf_pos : 0 < f ρ := one_add_cosh_div_pos (by linarith)
  have hf_deriv : HasDerivAt f
      (((1 - p) * Real.sinh ((1 - p) * (ρ - ρStar))) / (1 + p)) ρ := by
    have hi : HasDerivAt (fun r ↦ (1 - p) * (r - ρStar)) (1 - p) ρ := by
      simpa using ((hasDerivAt_id ρ).sub_const ρStar).const_mul (1 - p)
    have hc : HasDerivAt (fun r ↦ 1 + Real.cosh ((1 - p) * (r - ρStar)))
        (Real.sinh ((1 - p) * (ρ - ρStar)) * (1 - p)) ρ :=
      (hi.cosh).const_add 1
    exact (hc.div_const (1 + p)).congr_deriv (by ring)
  have hpow := hf_deriv.rpow_const (Or.inl hf_pos.ne') (p := 1 / (1 - p))
  refine hpow.congr_deriv ?_
  have hsplit : f ρ ^ (1 / (1 - p) - 1) = f ρ ^ (1 / (1 - p)) * (f ρ)⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hf_pos, Real.rpow_neg_one]
  have htanh : Real.sinh ((1 - p) * (ρ - ρStar)) / (1 + Real.cosh ((1 - p) * (ρ - ρStar))) =
      -Real.tanh ((p - 1) / 2 * (ρ - ρStar)) := by
    have h2 : (1 - p) * (ρ - ρStar) = 2 * (-((p - 1) / 2 * (ρ - ρStar))) := by ring
    rw [h2, sinh_two_mul_div_one_add_cosh, Real.tanh_neg]
  have hcpos : 0 < 1 + Real.cosh ((1 - p) * (ρ - ρStar)) := by
    linarith [Real.one_le_cosh ((1 - p) * (ρ - ρStar))]
  rw [hsplit, ← htanh]
  dsimp only [f]
  field_simp [h1p, hp1p, hcpos.ne']

/-- Explicit tanh-factorized formula for `deriv (spikeSol p ρStar) ρ`. -/
theorem deriv_spikeSol {p : ℝ} (hp : 1 < p) (ρStar ρ : ℝ) :
    deriv (spikeSol p ρStar) ρ =
      -Real.tanh ((p - 1) / 2 * (ρ - ρStar)) * spikeSol p ρStar ρ :=
  (hasDerivAt_spikeSol hp ρStar ρ).deriv

/-- Gradient-to-value bound: `|u_s'(ρ)| < u_s(ρ)` everywhere on `ℝ` since `|tanh| < 1`. -/
theorem abs_deriv_spikeSol_lt {p : ℝ} (hp : 1 < p) (ρStar ρ : ℝ) :
    |deriv (spikeSol p ρStar) ρ| < spikeSol p ρStar ρ := by
  have hu : 0 < spikeSol p ρStar ρ := spikeSol_pos (by linarith) ρStar ρ
  have ht : |Real.tanh ((p - 1) / 2 * (ρ - ρStar))| < 1 :=
    abs_lt.mpr ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
  rw [deriv_spikeSol hp ρStar ρ, abs_mul, abs_neg, abs_of_pos hu]
  exact (mul_lt_iff_lt_one_left hu).mpr ht

/-- Second derivative of `spikeSol p ρStar`: `u_s''(ρ) = u_s(ρ) - u_s(ρ)^p` everywhere on `ℝ`. -/
theorem hasSecondDerivAt_spikeSol {p : ℝ} (hp : 1 < p) (ρStar ρ : ℝ) :
    HasDerivAt (deriv (spikeSol p ρStar)) (spikeSol p ρStar ρ - spikeSol p ρStar ρ ^ p) ρ := by
  have hfun : deriv (spikeSol p ρStar) =
      fun r ↦ -Real.tanh ((p - 1) / 2 * (r - ρStar)) * spikeSol p ρStar r :=
    funext fun r ↦ deriv_spikeSol hp ρStar r
  rw [hfun]
  set y : ℝ := (p - 1) / 2 * (ρ - ρStar)
  have hy_deriv : HasDerivAt (fun r ↦ (p - 1) / 2 * (r - ρStar)) ((p - 1) / 2) ρ := by
    simpa using ((hasDerivAt_id ρ).sub_const ρStar).const_mul ((p - 1) / 2)
  have htanh_deriv : HasDerivAt Real.tanh (Real.cosh y ^ 2)⁻¹ y := by
    rw [show Real.tanh = fun t ↦ Real.sinh t / Real.cosh t from funext Real.tanh_eq_sinh_div_cosh]
    refine ((Real.hasDerivAt_sinh y).div (Real.hasDerivAt_cosh y)
      (Real.cosh_pos y).ne').congr_deriv ?_
    have hc : Real.cosh y ^ 2 - Real.sinh y ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq y
    have hnum : Real.cosh y * Real.cosh y - Real.sinh y * Real.sinh y = 1 := by
      linarith [hc]
    rw [hnum, one_div]
  have hneg_tanh : HasDerivAt (fun r ↦ -Real.tanh ((p - 1) / 2 * (r - ρStar)))
      (-((p - 1) / 2 * (Real.cosh y ^ 2)⁻¹)) ρ := by
    have hcomp := (htanh_deriv.comp ρ hy_deriv).neg
    refine (hcomp.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv ?_
    ring
  have hprod := hneg_tanh.mul (hasDerivAt_spikeSol hp ρStar ρ)
  refine hprod.congr_deriv ?_
  have hu : 0 < spikeSol p ρStar ρ := spikeSol_pos (by linarith) ρStar ρ
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp.ne
  have h1c : 1 + Real.cosh ((1 - p) * (ρ - ρStar)) = 2 * Real.cosh y ^ 2 := by
    rw [show (1 - p) * (ρ - ρStar) = 2 * (-y) by dsimp [y]; ring,
      Real.cosh_two_mul, Real.cosh_neg, Real.sinh_neg]
    linarith [Real.cosh_sq_sub_sinh_sq y]
  have hurpow : spikeSol p ρStar ρ ^ p =
      spikeSol p ρStar ρ * (2 / (1 + p) * Real.cosh y ^ 2)⁻¹ := by
    have hbase_pos : 0 < (1 + Real.cosh ((1 - p) * (ρ - ρStar))) / (1 + p) :=
      one_add_cosh_div_pos (by linarith)
    have hrpow_p1 : spikeSol p ρStar ρ ^ (p - 1) = (2 / (1 + p) * Real.cosh y ^ 2)⁻¹ := by
      rw [spikeSol_apply, ← Real.rpow_mul hbase_pos.le,
        show 1 / (1 - p) * (p - 1) = (-1 : ℝ) by field_simp [hp1, h1p]; ring,
        Real.rpow_neg_one, h1c]
      congr 1
      ring
    calc
      spikeSol p ρStar ρ ^ p = spikeSol p ρStar ρ ^ (1 + (p - 1)) := by ring_nf
      _ = spikeSol p ρStar ρ ^ (1 : ℝ) * spikeSol p ρStar ρ ^ (p - 1) :=
          Real.rpow_add hu 1 (p - 1)
      _ = spikeSol p ρStar ρ * (2 / (1 + p) * Real.cosh y ^ 2)⁻¹ := by
          rw [Real.rpow_one, hrpow_p1]
  have htanh_sq : Real.tanh y ^ 2 = 1 - (Real.cosh y ^ 2)⁻¹ := by
    rw [Real.tanh_eq_sinh_div_cosh]
    have hc : Real.cosh y ^ 2 - Real.sinh y ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq y
    field_simp [(Real.cosh_pos y).ne']
    linarith
  have hcne : Real.cosh y ^ 2 ≠ 0 := (sq_pos_of_pos (Real.cosh_pos y)).ne'
  have hp1p : 1 + p ≠ 0 := by linarith
  rw [hurpow]
  calc
    -((p - 1) / 2 * (Real.cosh y ^ 2)⁻¹) * spikeSol p ρStar ρ +
        -Real.tanh y * (-Real.tanh y * spikeSol p ρStar ρ)
      = (Real.tanh y ^ 2 - (p - 1) / 2 * (Real.cosh y ^ 2)⁻¹) * spikeSol p ρStar ρ := by ring
    _ = ((1 - (Real.cosh y ^ 2)⁻¹) - (p - 1) / 2 * (Real.cosh y ^ 2)⁻¹) *
          spikeSol p ρStar ρ := by rw [htanh_sq]
    _ = spikeSol p ρStar ρ - spikeSol p ρStar ρ * (2 / (1 + p) * Real.cosh y ^ 2)⁻¹ := by
          field_simp [hcne, hp1p]
          ring

/-- Peak localization (`\eqref{eq:inspN1peak}`): `u_s'(ρ) = 0` iff `ρ = ρ*`. -/
theorem deriv_spikeSol_eq_zero_iff {p : ℝ} (hp : 1 < p) (ρStar ρ : ℝ) :
    deriv (spikeSol p ρStar) ρ = 0 ↔ ρ = ρStar := by
  rw [deriv_spikeSol hp ρStar ρ, mul_eq_zero,
    or_iff_left (spikeSol_pos (by linarith) ρStar ρ).ne', neg_eq_zero,
    show Real.tanh ((p - 1) / 2 * (ρ - ρStar)) = 0 ↔ (p - 1) / 2 * (ρ - ρStar) = 0 by
      rw [Real.tanh_eq_sinh_div_cosh, div_eq_zero_iff, or_iff_left (Real.cosh_pos _).ne',
        sinh_eq_zero_iff]]
  rw [mul_eq_zero, or_iff_right (show (p - 1) / 2 ≠ 0 by linarith), sub_eq_zero]

/-- Strict increase of `spikeSol p ρStar` on `(-∞, ρ*]`. -/
theorem strictMonoOn_spikeSol {p : ℝ} (hp : 1 < p) (ρStar : ℝ) :
    StrictMonoOn (spikeSol p ρStar) (Iic ρStar) := by
  refine strictMonoOn_of_deriv_pos (convex_Iic ρStar)
    (contDiff_spikeSol hp ρStar).continuous.continuousOn fun ρ hρ ↦ ?_
  rw [interior_Iic] at hρ
  rw [deriv_spikeSol hp ρStar ρ]
  have hneg : (p - 1) / 2 * (ρ - ρStar) < 0 :=
    mul_neg_of_pos_of_neg (by linarith) (by linarith [mem_Iio.mp hρ])
  have htanh : Real.tanh ((p - 1) / 2 * (ρ - ρStar)) < 0 := by
    have hpos : 0 < Real.tanh (-((p - 1) / 2 * (ρ - ρStar))) := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.mpr (neg_pos.mpr hneg)) (Real.cosh_pos _)
    rwa [Real.tanh_neg, neg_pos] at hpos
  exact mul_pos (neg_pos.mpr htanh) (spikeSol_pos (by linarith) ρStar ρ)

/-- Strict decrease of `spikeSol p ρStar` on `[ρ*, ∞)`. -/
theorem strictAntiOn_spikeSol {p : ℝ} (hp : 1 < p) (ρStar : ℝ) :
    StrictAntiOn (spikeSol p ρStar) (Ici ρStar) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici ρStar)
    (contDiff_spikeSol hp ρStar).continuous.continuousOn fun ρ hρ ↦ ?_
  rw [interior_Ici] at hρ
  rw [deriv_spikeSol hp ρStar ρ]
  have hpos : 0 < (p - 1) / 2 * (ρ - ρStar) :=
    mul_pos (by linarith) (by linarith [mem_Ioi.mp hρ])
  have htanh : 0 < Real.tanh ((p - 1) / 2 * (ρ - ρStar)) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hpos) (Real.cosh_pos _)
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr htanh) (spikeSol_pos (by linarith) ρStar ρ)

/-- Global maximum of `spikeSol p ρStar` is uniquely attained at `ρ*`. -/
theorem isMaxOn_spikeSol {p : ℝ} (hp : 1 < p) (ρStar : ℝ) :
    IsMaxOn (spikeSol p ρStar) Set.univ ρStar := fun ρ _ ↦ by
  rcases le_total ρ ρStar with hle | hge
  · exact (strictMonoOn_spikeSol hp ρStar).monotoneOn hle le_rfl hle
  · exact (strictAntiOn_spikeSol hp ρStar).antitoneOn le_rfl hge hge

/-- First-derivative relation for `spikeSolX p ε xStar` (`1 < p`, `0 < ε`). -/
theorem hasDerivAt_spikeSolX {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε) (xStar x : ℝ) :
    HasDerivAt (spikeSolX p ε xStar)
      (-(Real.tanh ((p - 1) / 2 * ((x - xStar) / ε)) / ε) * spikeSolX p ε xStar x) x := by
  have heq : (fun y ↦ spikeSol p (xStar / ε) (y / ε)) = spikeSolX p ε xStar :=
    funext fun y ↦ (spikeSolX_eq_spikeSol hε xStar y).symm
  have hd : HasDerivAt (fun y : ℝ ↦ y / ε) ε⁻¹ x := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id x).div_const ε
  have hcomp := (hasDerivAt_spikeSol hp (xStar / ε) (x / ε)).comp x hd
  refine (hcomp.congr_of_eventuallyEq (.of_forall fun y ↦ (congrFun heq y).symm)).congr_deriv ?_
  rw [spikeSolX_eq_spikeSol hε xStar x, show x / ε - xStar / ε = (x - xStar) / ε by ring]
  ring

/-- Explicit tanh-factorized formula for `deriv (spikeSolX p ε xStar) x`. -/
theorem deriv_spikeSolX {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε) (xStar x : ℝ) :
    deriv (spikeSolX p ε xStar) x =
      -(Real.tanh ((p - 1) / 2 * ((x - xStar) / ε)) / ε) * spikeSolX p ε xStar x :=
  (hasDerivAt_spikeSolX hp hε xStar x).deriv

/-- Unique critical point of `spikeSolX p ε xStar`: derivative vanishes iff `x = x*`. -/
theorem deriv_spikeSolX_eq_zero_iff {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε) (xStar x : ℝ) :
    deriv (spikeSolX p ε xStar) x = 0 ↔ x = xStar := by
  rw [deriv_spikeSolX hp hε xStar x, mul_eq_zero,
    or_iff_left (spikeSolX_pos (by linarith) ε xStar x).ne', neg_eq_zero,
    div_eq_zero_iff, or_iff_left hε.ne',
    show Real.tanh ((p - 1) / 2 * ((x - xStar) / ε)) = 0 ↔
        (p - 1) / 2 * ((x - xStar) / ε) = 0 by
      rw [Real.tanh_eq_sinh_div_cosh, div_eq_zero_iff, or_iff_left (Real.cosh_pos _).ne',
        sinh_eq_zero_iff]]
  rw [mul_eq_zero, or_iff_right (show (p - 1) / 2 ≠ 0 by linarith),
    div_eq_zero_iff, or_iff_left hε.ne', sub_eq_zero]

/-! ### 4. Canonical Rescaled ODE, Whole-Line PDE, and `n`-D Radial Laplacian -/

/-- Canonical classical solution predicate for the rescaled Gierer-Meinhardt ODE
`\eqref{eq:inspN1eq}` + `\eqref{eq:inspN1pos}` (`u'' - u + u^p = 0`, `u > 0` on `ℝ`). -/
def IsRescaledSpikeODE (p : ℝ) (u : ℝ → ℝ) : Prop :=
  (∀ ρ : ℝ, HasDerivAt u (deriv u ρ) ρ ∧ HasDerivAt (deriv u) (u ρ - u ρ ^ p) ρ) ∧
    (∀ ρ : ℝ, 0 < u ρ)

/-- Explicit defining formula for `Papers.arxiv_2205_04832.IsRescaledSpikeODE`. -/
theorem isRescaledSpikeODE_def (p : ℝ) (u : ℝ → ℝ) :
    IsRescaledSpikeODE p u =
      ((∀ ρ : ℝ, HasDerivAt u (deriv u ρ) ρ ∧ HasDerivAt (deriv u) (u ρ - u ρ ^ p) ρ) ∧
        (∀ ρ : ℝ, 0 < u ρ)) := by
  rfl

@[simp, grind =]
theorem isRescaledSpikeODE_iff (p : ℝ) (u : ℝ → ℝ) :
    IsRescaledSpikeODE p u ↔
      ((∀ ρ : ℝ, HasDerivAt u (deriv u ρ) ρ ∧ HasDerivAt (deriv u) (u ρ - u ρ ^ p) ρ) ∧
        (∀ ρ : ℝ, 0 < u ρ)) := by
  exact Iff.rfl

/-- Canonical rescaled inner-spike BVP predicate `\eqref{eq:inspN1}` with peak at `ρ*` and
far-field decay at `+∞`. -/
def IsRescaledInnerSpikeSol (p ρStar : ℝ) (u : ℝ → ℝ) : Prop :=
  IsRescaledSpikeODE p u ∧ deriv u ρStar = 0 ∧ Tendsto u atTop (𝓝 0)

/-- Explicit defining formula for `Papers.arxiv_2205_04832.IsRescaledInnerSpikeSol`. -/
theorem isRescaledInnerSpikeSol_def (p ρStar : ℝ) (u : ℝ → ℝ) :
    IsRescaledInnerSpikeSol p ρStar u =
      (IsRescaledSpikeODE p u ∧ deriv u ρStar = 0 ∧ Tendsto u atTop (𝓝 0)) := by
  rfl

@[simp, grind =]
theorem isRescaledInnerSpikeSol_iff (p ρStar : ℝ) (u : ℝ → ℝ) :
    IsRescaledInnerSpikeSol p ρStar u ↔
      (IsRescaledSpikeODE p u ∧ deriv u ρStar = 0 ∧ Tendsto u atTop (𝓝 0)) := by
  exact Iff.rfl

/-- `spikeSol p ρStar` satisfies `\eqref{eq:inspN1}` globally for every `1 < p` and `ρ* : ℝ`. -/
theorem isRescaledSpikeODE_spikeSol {p : ℝ} (hp : 1 < p) (ρStar : ℝ) :
    IsRescaledSpikeODE p (spikeSol p ρStar) := by
  exact ⟨fun ρ ↦ ⟨(hasDerivAt_spikeSol hp ρStar ρ).congr_deriv (deriv_spikeSol hp ρStar ρ).symm,
      hasSecondDerivAt_spikeSol hp ρStar ρ⟩,
    fun ρ ↦ spikeSol_pos (by linarith) ρStar ρ⟩

/-- `spikeSol p ρStar` satisfies the rescaled inner-spike BVP `\eqref{eq:inspN1}` for every
`1 < p` and `ρ* : ℝ`. -/
theorem isRescaledInnerSpikeSol_spikeSol {p : ℝ} (hp : 1 < p) (ρStar : ℝ) :
    IsRescaledInnerSpikeSol p ρStar (spikeSol p ρStar) := by
  exact ⟨isRescaledSpikeODE_spikeSol hp ρStar,
    (deriv_spikeSol_eq_zero_iff hp ρStar ρStar).mpr rfl,
    tendsto_spikeSol_atTop hp ρStar⟩

/-- Positive solutions of `u'' - u + u^p = 0` are equivalently positive solutions of the
signed-power planar Hamiltonian ODE `ODE.IsAngularODESol (-1) (-1) p`. -/
theorem isRescaledSpikeODE_iff_isAngularODESol (p : ℝ) (u : ℝ → ℝ) :
    IsRescaledSpikeODE p u ↔ ODE.IsAngularODESol (-1) (-1) p u ∧ ∀ ρ : ℝ, 0 < u ρ := by
  rw [isRescaledSpikeODE_iff, ODE.isAngularODESol_iff]
  refine ⟨fun ⟨hode, hpos⟩ ↦ ⟨fun ρ ↦ ⟨(hode ρ).1, ?_⟩, hpos⟩,
    fun ⟨hode, hpos⟩ ↦ ⟨fun ρ ↦ ⟨(hode ρ).1, ?_⟩, hpos⟩⟩
  · have hF : ODE.planarForceQ (-1) (-1) p (u ρ) = u ρ - u ρ ^ p := by
      rw [ODE.planarForceQ_of_pos (hpos ρ)]; ring
    simpa only [hF] using (hode ρ).2
  · have hF : ODE.planarForceQ (-1) (-1) p (u ρ) = u ρ - u ρ ^ p := by
      rw [ODE.planarForceQ_of_pos (hpos ρ)]; ring
    simpa only [hF] using (hode ρ).2

private noncomputable def finOneIsometry : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun r := EuclideanSpace.single 0 r
  left_inv x := by ext i; fin_cases i; simp
  right_inv r := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    rw [PiLp.norm_eq_of_L2]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
    rfl

/-- On `EuclideanSpace ℝ (Fin 1)`, the Laplacian of a lifted scalar function `g : ℝ → ℝ` equals
the second derivative `deriv (deriv g) (x 0)` unconditionally. -/
theorem laplacian_lift_fin_one (g : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    Δ (fun y : EuclideanSpace ℝ (Fin 1) ↦ g (y 0)) x = deriv (deriv g) (x 0) := by
  have hcomp : (fun y : EuclideanSpace ℝ (Fin 1) ↦ g (y 0)) = g ∘ finOneIsometry := rfl
  have hfin : finOneIsometry x = x 0 := rfl
  rw [hcomp, TauCeti.laplacian_comp_linearIsometryEquiv_right finOneIsometry g,
    Function.comp_apply, hfin, laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ]
  simp

/-- Multidimensional radial Laplacian identity (`line 126`): for any `n : ℕ`, `x ≠ 0` in
`EuclideanSpace ℝ (Fin n)`, and radial profile `f` twice differentiable at `‖x‖`,
`Δ (f ∘ ‖·‖) x = f''(‖x‖) + ((n - 1) / ‖x‖) * f'(‖x‖)`. -/
theorem laplacian_radial_euclidean (n : ℕ) {f : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) (hf : ContDiffAt ℝ 2 f ‖x‖) :
    Δ (fun y : EuclideanSpace ℝ (Fin n) ↦ f ‖y‖) x =
      deriv (deriv f) ‖x‖ + ((n : ℝ) - 1) / ‖x‖ * deriv f ‖x‖ := by
  have hcomp : (fun y : EuclideanSpace ℝ (Fin n) ↦ f ‖y‖) =
      (f ∘ Real.sqrt) ∘ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) := by
    ext y; simp [Real.sqrt_sq (norm_nonneg y)]
  rw [hcomp]
  have hrx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsq_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hrx
  have hsqrt_x : Real.sqrt (‖x‖ ^ 2) = ‖x‖ := Real.sqrt_sq hrx.le
  have hsqrt : ContDiffAt ℝ 2 Real.sqrt (‖x‖ ^ 2) := Real.contDiffAt_sqrt hsq_pos.ne'
  have hF : ContDiffAt ℝ 2 (f ∘ Real.sqrt) (‖x‖ ^ 2) :=
    ContDiffAt.comp (‖x‖ ^ 2) (by rwa [hsqrt_x]) hsqrt
  have hq : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) x :=
    (contDiff_norm_sq ℝ).contDiffAt
  rw [ContDiffAt.laplacian_comp (F := f ∘ Real.sqrt)
    (q := fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) (x := x) hF hq]
  have hgrad : ∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) x = (2 : ℝ) • x := by
    refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr ?_)
    have hs := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    convert hs using 2
    ext v
    simp [InnerProductSpace.toDual_apply_apply, nsmul_eq_mul, smul_eq_mul]
  have hgrad_norm : ‖∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) x‖ ^ 2 = 4 * ‖x‖ ^ 2 := by
    rw [hgrad, norm_smul, Real.norm_of_nonneg (by positivity)]
    ring
  have hlap : Δ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) x = 2 * (n : ℝ) := by
    rw [TauCeti.laplacian_norm_sq x, finrank_euclideanSpace_fin]
  have hfd_ev : ∀ᶠ y in 𝓝 ‖x‖, DifferentiableAt ℝ f y :=
    (hf.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hfd_s : ∀ᶠ s in 𝓝 (‖x‖ ^ 2), DifferentiableAt ℝ f (Real.sqrt s) :=
    (Real.continuous_sqrt.continuousAt).tendsto.eventually (by rwa [hsqrt_x])
  have hderiv_ev : deriv (f ∘ Real.sqrt) =ᶠ[𝓝 (‖x‖ ^ 2)]
      fun s ↦ deriv f (Real.sqrt s) * (2 * Real.sqrt s)⁻¹ := by
    filter_upwards [hfd_s, eventually_ne_nhds hsq_pos.ne'] with s hfs hs0
    simpa [one_div] using (hfs.hasDerivAt.comp s (Real.hasDerivAt_sqrt hs0)).deriv
  have hderiv1 : deriv (f ∘ Real.sqrt) (‖x‖ ^ 2) = deriv f ‖x‖ / (2 * ‖x‖) := by
    rw [hderiv_ev.eq_of_nhds, hsqrt_x, div_eq_mul_inv]
  have hdf' : DifferentiableAt ℝ (deriv f) ‖x‖ :=
    (hf.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hd_left : HasDerivAt (fun s ↦ deriv f (Real.sqrt s))
      (deriv (deriv f) ‖x‖ * (2 * ‖x‖)⁻¹) (‖x‖ ^ 2) := by
    have hdf1 : HasDerivAt (deriv f) (deriv (deriv f) (Real.sqrt (‖x‖ ^ 2)))
        (Real.sqrt (‖x‖ ^ 2)) := by
      rw [hsqrt_x]
      exact hdf'.hasDerivAt
    have hc := (hdf1.comp (‖x‖ ^ 2) (Real.hasDerivAt_sqrt hsq_pos.ne')).congr_of_eventuallyEq
      (.of_forall fun _ ↦ rfl)
    rwa [hsqrt_x, one_div] at hc
  have hsqrtx_ne : Real.sqrt (‖x‖ ^ 2) ≠ 0 := by rw [hsqrt_x]; exact hrx.ne'
  have hd_right : HasDerivAt (fun s ↦ (2 * Real.sqrt s)⁻¹)
      (-(4 * ‖x‖ ^ 3)⁻¹) (‖x‖ ^ 2) := by
    have hs := (Real.hasDerivAt_sqrt hsq_pos.ne').const_mul 2
    have hinv := hs.inv (mul_ne_zero two_ne_zero hsqrtx_ne)
    refine hinv.congr_deriv ?_
    rw [hsqrt_x]
    field_simp [hrx.ne']
    ring
  have hd_prod : HasDerivAt (fun s ↦ deriv f (Real.sqrt s) * (2 * Real.sqrt s)⁻¹)
      (deriv (deriv f) ‖x‖ * (2 * ‖x‖)⁻¹ * (2 * ‖x‖)⁻¹ + deriv f ‖x‖ * (-(4 * ‖x‖ ^ 3)⁻¹))
      (‖x‖ ^ 2) := by
    have hp := (hd_left.mul hd_right).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
    refine hp.congr_deriv ?_
    rw [hsqrt_x]
  have hderiv2 : deriv (deriv (f ∘ Real.sqrt)) (‖x‖ ^ 2) =
      deriv (deriv f) ‖x‖ / (4 * ‖x‖ ^ 2) - deriv f ‖x‖ / (4 * ‖x‖ ^ 3) := by
    have heq := hderiv_ev.deriv.eq_of_nhds
    rw [heq, hd_prod.deriv]
    field_simp [hrx.ne']
    ring
  rw [hgrad_norm, hlap, hderiv1, hderiv2]
  field_simp [hrx.ne']
  ring

/-- For `n = 1`, the extra radial term `((n - 1) / ‖x‖) * f'(‖x‖)` in
`laplacian_radial_euclidean` vanishes identically (`line 126`). -/
theorem laplacian_radial_euclidean_one {f : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x ≠ 0) (hf : ContDiffAt ℝ 2 f ‖x‖) :
    Δ (fun y : EuclideanSpace ℝ (Fin 1) ↦ f ‖y‖) x = deriv (deriv f) ‖x‖ := by
  simpa using laplacian_radial_euclidean 1 hx hf

/-- Canonical whole-line classical solution predicate for the 1D shadow Gierer-Meinhardt PDE
`ε^2 Δu - u + u^p = 0`, `u > 0` on `EuclideanSpace ℝ (Fin 1)`. -/
def IsShadowGMWholeLineSol (p ε : ℝ) (u : EuclideanSpace ℝ (Fin 1) → ℝ) : Prop :=
  ContDiff ℝ 2 u ∧ (∀ x, 0 < u x) ∧ ∀ x, ε ^ 2 * Δ u x - u x + u x ^ p = 0

/-- Explicit defining formula for `Papers.arxiv_2205_04832.IsShadowGMWholeLineSol`. -/
theorem isShadowGMWholeLineSol_def (p ε : ℝ) (u : EuclideanSpace ℝ (Fin 1) → ℝ) :
    IsShadowGMWholeLineSol p ε u =
      (ContDiff ℝ 2 u ∧ (∀ x, 0 < u x) ∧ ∀ x, ε ^ 2 * Δ u x - u x + u x ^ p = 0) := by
  rfl

@[simp, grind =]
theorem isShadowGMWholeLineSol_iff (p ε : ℝ) (u : EuclideanSpace ℝ (Fin 1) → ℝ) :
    IsShadowGMWholeLineSol p ε u ↔
      ContDiff ℝ 2 u ∧ (∀ x, 0 < u x) ∧ ∀ x, ε ^ 2 * Δ u x - u x + u x ^ p = 0 := by
  exact Iff.rfl

/-- `spikeSolX p ε xStar` solves the 1D shadow Gierer-Meinhardt elliptic PDE on all of `ℝ` for
every `1 < p`, `0 < ε`, and peak position `x* : ℝ`. -/
theorem isShadowGMWholeLineSol_spikeSolX {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε) (xStar : ℝ) :
    IsShadowGMWholeLineSol p ε (fun x : EuclideanSpace ℝ (Fin 1) ↦ spikeSolX p ε xStar (x 0)) := by
  have hsmooth1d : ContDiff ℝ ⊤ (spikeSolX p ε xStar) := contDiff_spikeSolX hp hε xStar
  have hproj : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  refine ⟨(hsmooth1d.comp hproj).of_le (by norm_num),
    fun x ↦ spikeSolX_pos (by linarith) ε xStar (x 0), fun x ↦ ?_⟩
  rw [laplacian_lift_fin_one (spikeSolX p ε xStar) x]
  have hd1 : deriv (spikeSolX p ε xStar) =
      fun y ↦ ε⁻¹ * deriv (spikeSol p (xStar / ε)) (y / ε) := by
    ext y
    rw [deriv_spikeSolX hp hε xStar y, deriv_spikeSol hp (xStar / ε) (y / ε),
      spikeSolX_eq_spikeSol hε xStar y, show y / ε - xStar / ε = (y - xStar) / ε by ring]
    ring
  have hd2 : deriv (deriv (spikeSolX p ε xStar)) (x 0) =
      (ε ^ 2)⁻¹ * (spikeSol p (xStar / ε) (x 0 / ε) -
        spikeSol p (xStar / ε) (x 0 / ε) ^ p) := by
    rw [hd1]
    have hx : HasDerivAt (fun z : ℝ ↦ z / ε) ε⁻¹ (x 0) := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id (x 0)).div_const ε
    have hcomp := ((hasSecondDerivAt_spikeSol hp (xStar / ε) (x 0 / ε)).comp (x 0) hx).const_mul ε⁻¹
    have hderiv_eq : (fun y ↦ ε⁻¹ * deriv (spikeSol p (xStar / ε)) (y / ε)) =
        (fun z ↦ ε⁻¹ * (deriv (spikeSol p (xStar / ε)) ∘ (fun y ↦ y / ε)) z) := rfl
    rw [hderiv_eq, hcomp.deriv]
    ring
  change ε ^ 2 * deriv (deriv (spikeSolX p ε xStar)) (x 0) -
      spikeSolX p ε xStar (x 0) + spikeSolX p ε xStar (x 0) ^ p = 0
  rw [hd2, spikeSolX_eq_spikeSol hε xStar (x 0)]
  field_simp [hε.ne']
  ring

/-- The classical `p = 2` profile `\eqref{eq:p2}` satisfies the whole-line shadow GM PDE. -/
theorem isShadowGMWholeLineSol_spikeSolP2 {ε : ℝ} (hε : 0 < ε) :
    IsShadowGMWholeLineSol 2 ε (fun x : EuclideanSpace ℝ (Fin 1) ↦ spikeSolP2 ε (x 0)) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ spikeSolP2 ε (x 0)) =
      fun x : EuclideanSpace ℝ (Fin 1) ↦ spikeSolX 2 ε 0 (x 0) := by
    ext x; exact (spikeSolX_two_zero_eq_spikeSolP2 hε (x 0)).symm
  rw [heq]
  exact isShadowGMWholeLineSol_spikeSolX (by norm_num) hε 0

/-! ### 5. Non-Vacuity and Non-Tautology Sanity Checks -/

/-- Non-vacuity check: the constant equilibrium `u ≡ 1` satisfies `IsRescaledSpikeODE p`. -/
theorem isRescaledSpikeODE_const_one (p : ℝ) : IsRescaledSpikeODE p (fun _ ↦ 1) := by
  refine ⟨fun ρ ↦ ⟨(hasDerivAt_const ρ (1 : ℝ)).congr_deriv (deriv_const ρ (1 : ℝ)).symm,
    ?_⟩, fun _ ↦ zero_lt_one⟩
  rw [show deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 from funext fun _ ↦ deriv_const _ 1]
  simpa using hasDerivAt_const ρ (0 : ℝ)

/-- Non-tautology check: `u ≡ 0` fails strict positivity in `IsRescaledSpikeODE p`. -/
theorem not_isRescaledSpikeODE_const_zero (p : ℝ) : ¬ IsRescaledSpikeODE p 0 := by
  rintro ⟨_, hpos⟩
  exact (hpos 0).false

/-- Non-vacuity check: the constant equilibrium `u ≡ 1` satisfies `IsShadowGMWholeLineSol`. -/
theorem isShadowGMWholeLineSol_const_one (p ε : ℝ) :
    IsShadowGMWholeLineSol p ε (fun _ ↦ 1) := by
  refine ⟨contDiff_const, fun _ ↦ zero_lt_one, fun x ↦ ?_⟩
  rw [laplacian_const]
  simp

/-- Non-tautology check: for `1 < p`, `u ≡ 2` is not a whole-line solution. -/
theorem not_isShadowGMWholeLineSol_const_two (p ε : ℝ) (hp : 1 < p) :
    ¬ IsShadowGMWholeLineSol p ε (fun _ ↦ 2) := by
  rintro ⟨_, _, hpde⟩
  have h := hpde 0
  rw [laplacian_const] at h
  simp only [Pi.zero_apply, mul_zero, zero_sub] at h
  have h2p : (2 : ℝ) < (2 : ℝ) ^ p := by
    conv_lhs => rw [← Real.rpow_one (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two hp
  linarith

end Papers.arxiv_2205_04832
