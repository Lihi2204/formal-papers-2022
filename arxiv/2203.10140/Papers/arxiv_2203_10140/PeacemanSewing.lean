module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akif Ibragimov, Ernest Zakirov, Ilya
   Indrupskiy, Daniil Anikeev, "Fundamentals in Peaceman Model for Well-Block radius For
   Non-Linear Flows Near Well", arXiv:2203.10140, https://arxiv.org/abs/2203.10140. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10140.DiscreteBalance
public import Papers.arxiv_2203_10140.RadialFlow
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Topology.Order.IntermediateValue

/-!
# Peaceman Sewing, Annular Well-Posedness, Forchheimer Gluing, and Dake Correction

This module formalizes the Peaceman well-block radius sewing framework for both linear Darcy flow
and nonlinear two-term Forchheimer flow, together with the corrected Dake inflow formula and
simulator bias analysis, from Ibragimov, Zakirov, Indrupskiy, and Anikeev, *Fundamentals in
Peaceman Model for Well-Block radius For Non-Linear Flows Near Well* (`arXiv:2203.10140`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Linear Peaceman radius**: `peacemanDarcyRadius`, `peaceman_darcy_radius_iff`,
  `peaceman_darcy_radius_eq_iff`, `log_div_gt_pi_div_two_iff`,
  `peaceman_darcy_radius_sharp_zero_rate`.
- **2D annular BVP well-posedness & reconstruction**: `IsStrictlyWellPosedPeaceman`,
  `peaceman_basic_strictlyWellPosed`, `peaceman_basic_inner_trace_iff`,
  `fdWellMatrix_strictlyWellPosed_iff`, `darcy_reconstruction_case1_eq_case2`,
  `darcy_reconstruction_at_threshold`, `darcy_reconstruction_continuousAt_threshold`,
  `darcy_reconstruction_consistent_disk`.
- **Nonlinear Forchheimer gluing & `δ`**: `forchheimerPeacemanRadius`, `forchheimerDeltaFun`,
  `forchheimer_gluing_of_deltaEq`, `forchheimer_gluing_iff`, `forchheimer_gluing_exists_iff`,
  `existsUnique_forchheimerDelta_Ioo`, `existsUnique_forchheimerDelta`, `forchheimerDelta`,
  `forchheimerDelta_spec`, `forchheimerDelta_eq_one`, `forchheimerDelta_unique`,
  `peacemanDarcyRadius_lt_forchheimerPeacemanRadius`, `forchheimerDelta_strictAnti_beta`,
  `forchheimerPeacemanRadius_strictMono_beta`, `tendsto_forchheimerDelta_beta_nhdsGT_zero`,
  `tendsto_forchheimerPeacemanRadius_beta_nhdsGT_zero`.
- **Dake correction & end-to-end gluing**: `dakeFactor`, `dakeSimulatorDrop`, `dakeExactDrop`,
  `dake_dimensionless_approx`, `dake_correct_of_forchheimer_gluing`,
  `dakeSimulatorDrop_sub_dakeExactDrop`, `dakeExactDrop_lt_dakeSimulatorDrop`,
  `tendsto_dakeSimulatorDrop_sub_dakeExactDrop_atTop`,
  `tendsto_dakeSimulatorDrop_sub_dakeExactDrop_nhdsGT_zero`,
  `tendsto_dakeSimulatorDrop_sub_dakeExactDrop_rate_atTop`,
  `fdWellMatrix_forchheimer_dake_wellPressure`.

## Source correspondence (`AAPeaceman_Find_Arch.tex`)

- Sec. 4.1 (`Theorem \ref{peac-wel-blok-R}`): `peacemanDarcyRadius`, `peaceman_darcy_radius_iff`.
- Sec. 4.3 (`Theorem \ref{Peaceman-basic}` & remarks): `IsStrictlyWellPosedPeaceman`,
  `peaceman_basic_strictlyWellPosed`, `peaceman_basic_inner_trace_iff`,
  `darcy_reconstruction_case1_eq_case2`, `darcy_reconstruction_consistent_disk`.
- Sec. 4.4 (`Theorem \ref{glue-radial-Forch}` & remarks): `forchheimerPeacemanRadius`,
  `forchheimerDeltaFun`, `forchheimer_gluing_iff`, `forchheimerDelta`,
  `forchheimerDelta_strictAnti_beta`, `tendsto_forchheimerDelta_beta_nhdsGT_zero`.
- Sec. 5.1 (`\eqref{D-factor}`–`\eqref{Dake_correct}`): `dakeFactor`, `dakeSimulatorDrop`,
  `dakeExactDrop`, `dake_correct_of_forchheimer_gluing`, `dakeSimulatorDrop_sub_dakeExactDrop`,
  `fdWellMatrix_forchheimer_dake_wellPressure`.

## Formalization Notes

* Sec. 4.3 (line 687) asserts `\lim_{\Delta \to 0} p_0(\Delta)` exists finitely; for `q > 0` with
  fixed `p_w` (`\eqref{p-w-Delat}`), `p_0(\Delta) \to -\infty` as `\Delta \to 0^+` while
  `p_0(\Delta) - (\alpha q / (2\pi)) \ln(R_0(\Delta)/r_w) = p(r_w)`.
* Sec. 5.1 (`\eqref{Dake_correct_derivation1}`, line 852) prints `-` instead of `+` before
  `(\beta q / (2\alpha\pi)) (1/(\Delta e^{-\delta \pi/2}) - 1/\Delta)`. See
  `README.md#formalization-notes`.
-/

public section

noncomputable section

open Complex Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped Interval

namespace Papers.arxiv_2203_10140

/-! ### Part 1: Linear Peaceman Well-Block Radius and Algebraic Sewing -/

section LinearPeaceman

/-- Classical Peaceman well-block radius `R₀(Δ) = Δ * exp (-π / 2)` for grid spacing `Δ`. -/
@[expose] def peacemanDarcyRadius (Δ : ℝ) : ℝ := Δ * Real.exp (-(Real.pi / 2))

/-- Defining formula for `peacemanDarcyRadius`. -/
theorem peacemanDarcyRadius_def (Δ : ℝ) :
    peacemanDarcyRadius Δ = Δ * Real.exp (-(Real.pi / 2)) := rfl

/-- Positivity of `peacemanDarcyRadius` when `0 < Δ`. -/
theorem peacemanDarcyRadius_pos {Δ : ℝ} (hΔ : 0 < Δ) : 0 < peacemanDarcyRadius Δ :=
  mul_pos hΔ (Real.exp_pos _)

/-- Nonvanishing of `peacemanDarcyRadius` when `Δ ≠ 0`. -/
theorem peacemanDarcyRadius_ne_zero {Δ : ℝ} (hΔ : Δ ≠ 0) : peacemanDarcyRadius Δ ≠ 0 :=
  mul_ne_zero hΔ (Real.exp_ne_zero _)

/-- Strict inequality `peacemanDarcyRadius Δ < Δ` when `0 < Δ`. -/
theorem peacemanDarcyRadius_lt {Δ : ℝ} (hΔ : 0 < Δ) : peacemanDarcyRadius Δ < Δ := by
  rw [peacemanDarcyRadius_def]
  simpa only [mul_one] using mul_lt_mul_of_pos_left
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (half_pos Real.pi_pos))) hΔ

/-- Logarithmic aspect ratio `log (Δ / peacemanDarcyRadius Δ) = π / 2` for `Δ ≠ 0`. -/
theorem log_div_peacemanDarcyRadius {Δ : ℝ} (hΔ : Δ ≠ 0) :
    Real.log (Δ / peacemanDarcyRadius Δ) = Real.pi / 2 := by
  rw [peacemanDarcyRadius_def, div_mul_eq_div_div, div_self hΔ, one_div, ← Real.exp_neg,
    neg_neg, Real.log_exp]

/-- Equivalence `log (Δ / R₀) = π / 2 ↔ R₀ = peacemanDarcyRadius Δ` for `0 < Δ` and `0 < R₀`. -/
theorem log_div_eq_pi_div_two_iff {Δ R₀ : ℝ} (hΔ : 0 < Δ) (hR₀ : 0 < R₀) :
    Real.log (Δ / R₀) = Real.pi / 2 ↔ R₀ = peacemanDarcyRadius Δ := by
  rw [peacemanDarcyRadius_def]
  refine ⟨fun hlog ↦ ?_, fun hR ↦ ?_⟩
  · have hexp : Δ / R₀ = Real.exp (Real.pi / 2) := by rw [← hlog, Real.exp_log (div_pos hΔ hR₀)]
    have hmul : Δ = Real.exp (Real.pi / 2) * R₀ := (div_eq_iff hR₀.ne').mp hexp
    rw [hmul, mul_assoc, mul_comm R₀, ← mul_assoc, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, one_mul]
  · rw [hR, div_mul_eq_div_div, div_self hΔ.ne', one_div, ← Real.exp_neg, neg_neg, Real.log_exp]

/-- Equivalence between `log (Δ / R_w) > π / 2` and `R_w < peacemanDarcyRadius Δ < Δ` for
`0 < Δ` and `0 < R_w`. -/
theorem log_div_gt_pi_div_two_iff {Δ R_w : ℝ} (hΔ : 0 < Δ) (hRw : 0 < R_w) :
    Real.pi / 2 < Real.log (Δ / R_w) ↔
      R_w < peacemanDarcyRadius Δ ∧ peacemanDarcyRadius Δ < Δ := by
  rw [and_iff_left (peacemanDarcyRadius_lt hΔ), peacemanDarcyRadius_def, Real.exp_neg,
    ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos _), ← Real.exp_lt_exp,
    Real.exp_log (div_pos hΔ hRw), lt_div_iff₀ hRw, mul_comm]

/-- **Algebraic Peaceman well-block radius theorem**: for positive `k, h, μ`, nonzero rate `q`,
and positive `R_w, Δ, R₀`, given `p₁ - p₀ = (α / 4) * q` and outer radial law at `Δ`, the inner
radial law at `R₀` holds if and only if `log (Δ / R₀) = π / 2`. -/
theorem peaceman_darcy_radius_iff {k h μ q R_w Δ R₀ p₀ p₁ p_w : ℝ}
    (hk : 0 < k) (hh : 0 < h) (hμ : 0 < μ) (hq : q ≠ 0)
    (hRw : 0 < R_w) (hΔ : 0 < Δ) (hR₀ : 0 < R₀)
    (hbal : p₁ - p₀ = (peacemanAlpha k h μ / 4) * q)
    (hpw1 : p_w = (peacemanAlpha k h μ * q / (2 * Real.pi)) * Real.log (R_w / Δ) + p₁) :
    p_w = (peacemanAlpha k h μ * q / (2 * Real.pi)) * Real.log (R_w / R₀) + p₀ ↔
      Real.log (Δ / R₀) = Real.pi / 2 := by
  set α := peacemanAlpha k h μ
  have hα : α ≠ 0 := (peacemanAlpha_pos hk hh hμ).ne'
  have hfac : α * q / (2 * Real.pi) ≠ 0 :=
    div_ne_zero (mul_ne_zero hα hq) (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have hlog_eq : Real.log (R_w / R₀) - Real.log (R_w / Δ) = Real.log (Δ / R₀) := by
    rw [Real.log_div hRw.ne' hR₀.ne', Real.log_div hRw.ne' hΔ.ne',
      Real.log_div hΔ.ne' hR₀.ne']; ring
  have hpi := Real.pi_ne_zero
  have hdiff : (α * q / (2 * Real.pi)) * Real.log (R_w / R₀) + p₀ -
      ((α * q / (2 * Real.pi)) * Real.log (R_w / Δ) + p₁) =
      (α * q / (2 * Real.pi)) * (Real.log (Δ / R₀) - Real.pi / 2) := by
    have hp : p₀ - p₁ = -(α / 4 * q) := by linarith
    calc (α * q / (2 * Real.pi)) * Real.log (R_w / R₀) + p₀ -
          ((α * q / (2 * Real.pi)) * Real.log (R_w / Δ) + p₁)
        = (α * q / (2 * Real.pi)) * (Real.log (R_w / R₀) - Real.log (R_w / Δ)) + (p₀ - p₁) := by
          ring
      _ = (α * q / (2 * Real.pi)) * Real.log (Δ / R₀) - (α / 4) * q := by rw [hlog_eq, hp]; ring
      _ = (α * q / (2 * Real.pi)) * (Real.log (Δ / R₀) - Real.pi / 2) := by field_simp; ring
  refine ⟨fun hpw0 ↦ ?_, fun hlog ↦ ?_⟩
  · have hz : (α * q / (2 * Real.pi)) * (Real.log (Δ / R₀) - Real.pi / 2) = 0 := by linarith [hdiff]
    rcases mul_eq_zero.mp hz with h | h
    · exact absurd h hfac
    · linarith
  · have hz : (α * q / (2 * Real.pi)) * (Real.log (Δ / R₀) - Real.pi / 2) = 0 := by
      rw [hlog, sub_self, mul_zero]
    linarith [hdiff]

/-- Equivalent form of `peaceman_darcy_radius_iff` characterizing `R₀ = peacemanDarcyRadius Δ`. -/
theorem peaceman_darcy_radius_eq_iff {k h μ q R_w Δ R₀ p₀ p₁ p_w : ℝ}
    (hk : 0 < k) (hh : 0 < h) (hμ : 0 < μ) (hq : q ≠ 0)
    (hRw : 0 < R_w) (hΔ : 0 < Δ) (hR₀ : 0 < R₀)
    (hbal : p₁ - p₀ = (peacemanAlpha k h μ / 4) * q)
    (hpw1 : p_w = (peacemanAlpha k h μ * q / (2 * Real.pi)) * Real.log (R_w / Δ) + p₁) :
    p_w = (peacemanAlpha k h μ * q / (2 * Real.pi)) * Real.log (R_w / R₀) + p₀ ↔
      R₀ = peacemanDarcyRadius Δ :=
  (peaceman_darcy_radius_iff hk hh hμ hq hRw hΔ hR₀ hbal hpw1).trans
    (log_div_eq_pi_div_two_iff hΔ hR₀)

/-- Sharpness at zero flow rate `q = 0`: every `R₀` solves the Peaceman algebraic equations
identically (in particular `R₀ = Δ ≠ peacemanDarcyRadius Δ` when `0 < Δ`). -/
theorem peaceman_darcy_radius_sharp_zero_rate {k h μ R_w Δ R₀ p₀ p₁ p_w : ℝ}
    (hbal : p₁ - p₀ = (peacemanAlpha k h μ / 4) * 0)
    (hpw1 : p_w = (peacemanAlpha k h μ * 0 / (2 * Real.pi)) * Real.log (R_w / Δ) + p₁) :
    p_w = (peacemanAlpha k h μ * 0 / (2 * Real.pi)) * Real.log (R_w / R₀) + p₀ ∧
      (0 < Δ → Δ ≠ peacemanDarcyRadius Δ) := by
  simp only [mul_zero, zero_div, zero_mul, zero_add] at hbal hpw1 ⊢
  exact ⟨by linarith, fun hΔ ↦ (peacemanDarcyRadius_lt hΔ).ne'⟩

end LinearPeaceman

/-! ### Part 2: 2D Annular BVP Strict Well-Posedness & Well-Pressure Reconstruction -/

section AnnularWellPosedness

/-- **Strict well-posedness of the Peaceman annular sewing problem**:
on open neighborhoods `U₀`, `U₁` covering `closure (planarAnnulus θ R₀)` and
`closure (planarAnnulus θ Δ)` (`0 < θ < R₀ < Δ`), `u₀` and `u₁` are harmonic (`HarmonicOnNhd`),
take constant traces on `‖z‖ = θ`, satisfy outer Dirichlet conditions `u₀ = p₀` on `‖z‖ = R₀` and
`u₁ = p₁` on `‖z‖ = Δ`, carry exact Darcy flux `q` across `circleMap 0 θ`, agree on `‖z‖ = θ`,
and satisfy `p₁ - p₀ = (peacemanAlpha k h μ / 4) * q`. -/
@[expose] def IsStrictlyWellPosedPeaceman
    (k h μ q Δ R₀ θ p₀ p₁ : ℝ) (u₀ u₁ : ℂ → ℝ) (U₀ U₁ : Set ℂ) : Prop :=
  0 < θ ∧ θ < R₀ ∧ R₀ < Δ ∧ IsOpen U₀ ∧ IsOpen U₁ ∧
    closure (planarAnnulus θ R₀) ⊆ U₀ ∧ closure (planarAnnulus θ Δ) ⊆ U₁ ∧
    HarmonicOnNhd u₀ U₀ ∧ HarmonicOnNhd u₁ U₁ ∧
    (∃ c₀ : ℝ, ∀ z : ℂ, ‖z‖ = θ → u₀ z = c₀) ∧ (∃ c₁ : ℝ, ∀ z : ℂ, ‖z‖ = θ → u₁ z = c₁) ∧
    (∀ z : ℂ, ‖z‖ = R₀ → u₀ z = p₀) ∧ (∀ z : ℂ, ‖z‖ = Δ → u₁ z = p₁) ∧
    (h * (k / μ) * (∫ t in (0 : ℝ)..(2 * Real.pi),
      PaperLib.Green.normalDerivFlux 1 u₀ (circleMap 0 θ) t) = q) ∧
    (h * (k / μ) * (∫ t in (0 : ℝ)..(2 * Real.pi),
      PaperLib.Green.normalDerivFlux 1 u₁ (circleMap 0 θ) t) = q) ∧
    (∀ z : ℂ, ‖z‖ = θ → u₁ z = u₀ z) ∧ p₁ - p₀ = (peacemanAlpha k h μ / 4) * q

/-- Defining equality for `IsStrictlyWellPosedPeaceman`. -/
theorem isStrictlyWellPosedPeaceman_def
    (k h μ q Δ R₀ θ p₀ p₁ : ℝ) (u₀ u₁ : ℂ → ℝ) (U₀ U₁ : Set ℂ) :
    IsStrictlyWellPosedPeaceman k h μ q Δ R₀ θ p₀ p₁ u₀ u₁ U₀ U₁ =
      (0 < θ ∧ θ < R₀ ∧ R₀ < Δ ∧ IsOpen U₀ ∧ IsOpen U₁ ∧
        closure (planarAnnulus θ R₀) ⊆ U₀ ∧ closure (planarAnnulus θ Δ) ⊆ U₁ ∧
        HarmonicOnNhd u₀ U₀ ∧ HarmonicOnNhd u₁ U₁ ∧
        (∃ c₀ : ℝ, ∀ z : ℂ, ‖z‖ = θ → u₀ z = c₀) ∧ (∃ c₁ : ℝ, ∀ z : ℂ, ‖z‖ = θ → u₁ z = c₁) ∧
        (∀ z : ℂ, ‖z‖ = R₀ → u₀ z = p₀) ∧ (∀ z : ℂ, ‖z‖ = Δ → u₁ z = p₁) ∧
        (h * (k / μ) * (∫ t in (0 : ℝ)..(2 * Real.pi),
          PaperLib.Green.normalDerivFlux 1 u₀ (circleMap 0 θ) t) = q) ∧
        (h * (k / μ) * (∫ t in (0 : ℝ)..(2 * Real.pi),
          PaperLib.Green.normalDerivFlux 1 u₁ (circleMap 0 θ) t) = q) ∧
        (∀ z : ℂ, ‖z‖ = θ → u₁ z = u₀ z) ∧ p₁ - p₀ = (peacemanAlpha k h μ / 4) * q) := rfl

/-- Characterization of `IsStrictlyWellPosedPeaceman`. -/
theorem isStrictlyWellPosedPeaceman_iff
    (k h μ q Δ R₀ θ p₀ p₁ : ℝ) (u₀ u₁ : ℂ → ℝ) (U₀ U₁ : Set ℂ) :
    IsStrictlyWellPosedPeaceman k h μ q Δ R₀ θ p₀ p₁ u₀ u₁ U₀ U₁ ↔
      0 < θ ∧ θ < R₀ ∧ R₀ < Δ ∧ IsOpen U₀ ∧ IsOpen U₁ ∧
        closure (planarAnnulus θ R₀) ⊆ U₀ ∧ closure (planarAnnulus θ Δ) ⊆ U₁ ∧
        HarmonicOnNhd u₀ U₀ ∧ HarmonicOnNhd u₁ U₁ ∧
        (∃ c₀ : ℝ, ∀ z : ℂ, ‖z‖ = θ → u₀ z = c₀) ∧ (∃ c₁ : ℝ, ∀ z : ℂ, ‖z‖ = θ → u₁ z = c₁) ∧
        (∀ z : ℂ, ‖z‖ = R₀ → u₀ z = p₀) ∧ (∀ z : ℂ, ‖z‖ = Δ → u₁ z = p₁) ∧
        (h * (k / μ) * (∫ t in (0 : ℝ)..(2 * Real.pi),
          PaperLib.Green.normalDerivFlux 1 u₀ (circleMap 0 θ) t) = q) ∧
        (h * (k / μ) * (∫ t in (0 : ℝ)..(2 * Real.pi),
          PaperLib.Green.normalDerivFlux 1 u₁ (circleMap 0 θ) t) = q) ∧
        (∀ z : ℂ, ‖z‖ = θ → u₁ z = u₀ z) ∧ p₁ - p₀ = (peacemanAlpha k h μ / 4) * q := Iff.rfl

private lemma closure_planarAnnulus_subset_compl_zero {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    closure (planarAnnulus a b) ⊆ ({0}ᶜ : Set ℂ) := fun z hz hz0 ↦ by
  rw [closure_planarAnnulus ha.le hab] at hz
  have hle : a ≤ ‖z‖ := hz.1
  rw [mem_singleton_iff.mp hz0, norm_zero] at hle; linarith

/-- **Strict well-posedness connecting `fdWellMatrix` and 2D annular radial Darcy flows**:
for `k, h, μ > 0`, `L > 0`, `M > 0`, and `0 < θ` with `exp(π/2) * θ < Δ = L / M`, setting
`R₀ = peacemanDarcyRadius Δ`, `p₀ = fdWellMatrix k h μ q L M (0, 0)`, and
`p₁ = fdWellMatrix k h μ q L M (1, 0)` yields strictly well-posed 2D harmonic radial solutions
`u₀, u₁` on `({0}ᶜ : Set ℂ)` conserving Darcy flux `q` across every circle in `[θ, R₀]` and
`[θ, Δ]`. -/
theorem peaceman_basic_strictlyWellPosed {k h μ q L θ : ℝ} {M : ℕ}
    (hk : 0 < k) (hh : 0 < h) (hμ : 0 < μ) (hL : 0 < L) (hM : 0 < M) (hθ : 0 < θ)
    (hΔ_gt : Real.exp (Real.pi / 2) * θ < L / (M : ℝ)) :
    let Δ := L / (M : ℝ); let R₀ := peacemanDarcyRadius Δ; let α := peacemanAlpha k h μ
    let p₀ := fdWellMatrix k h μ q L M (0, 0); let p₁ := fdWellMatrix k h μ q L M (1, 0)
    let u₀ := planarRadialDarcyPressure α q R₀ p₀; let u₁ := planarRadialDarcyPressure α q Δ p₁
    IsStrictlyWellPosedPeaceman k h μ q Δ R₀ θ p₀ p₁ u₀ u₁ ({0}ᶜ : Set ℂ) ({0}ᶜ : Set ℂ) ∧
      (∀ r : ℝ, θ ≤ r → r ≤ R₀ → h * (k / μ) * (∫ t in (0 : ℝ)..(2 * Real.pi),
        PaperLib.Green.normalDerivFlux 1 u₀ (circleMap 0 r) t) = q) ∧
      (∀ r : ℝ, θ ≤ r → r ≤ Δ → h * (k / μ) * (∫ t in (0 : ℝ)..(2 * Real.pi),
        PaperLib.Green.normalDerivFlux 1 u₁ (circleMap 0 r) t) = q) := by
  intro Δ R₀ α p₀ p₁ u₀ u₁
  have hΔ : 0 < Δ := div_pos hL (Nat.cast_pos.mpr hM)
  have hθR₀ : θ < R₀ := by
    dsimp only [R₀]
    rw [peacemanDarcyRadius_def, Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos _)]
    simpa only [mul_comm] using hΔ_gt
  have hR₀Δ := peacemanDarcyRadius_lt hΔ; have hR₀ := lt_trans hθ hθR₀
  have hbal : p₁ - p₀ = (α / 4) * q := fdWellMatrix_material_balance hk.ne' hh.ne' hμ.ne' hL hM
  have hflux_u0 : ∀ r : ℝ, 0 < r → h * (k / μ) * (∫ t in (0 : ℝ)..(2 * Real.pi),
      PaperLib.Green.normalDerivFlux 1 u₀ (circleMap 0 r) t) = q := fun r hr ↦ by
    dsimp only [u₀, α]; rw [peacemanAlpha_def]
    exact planarRadialDarcyPressure_darcy_flux_thickness hk.ne' hμ.ne' hh.ne' hR₀ hr
  have hflux_u1 : ∀ r : ℝ, 0 < r → h * (k / μ) * (∫ t in (0 : ℝ)..(2 * Real.pi),
      PaperLib.Green.normalDerivFlux 1 u₁ (circleMap 0 r) t) = q := fun r hr ↦ by
    dsimp only [u₁, α]; rw [peacemanAlpha_def]
    exact planarRadialDarcyPressure_darcy_flux_thickness hk.ne' hμ.ne' hh.ne' hΔ hr
  have htrace : ∀ z : ℂ, ‖z‖ = θ → u₁ z = u₀ z := fun z hz ↦ by
    dsimp only [u₁, u₀]
    rw [planarRadialDarcyPressure_eq_of_norm_eq hz, planarRadialDarcyPressure_eq_of_norm_eq hz,
      darcyRadialPressure_def, darcyRadialPressure_def]
    have hlog : Real.log (θ / Δ) - Real.log (θ / R₀) = -(Real.pi / 2) := by
      rw [Real.log_div hθ.ne' hΔ.ne', Real.log_div hθ.ne' hR₀.ne']
      have h1 : Real.log θ - Real.log Δ - (Real.log θ - Real.log R₀) = Real.log (R₀ / Δ) := by
        rw [Real.log_div hR₀.ne' hΔ.ne']; ring
      dsimp only [R₀] at h1 ⊢
      rw [h1, peacemanDarcyRadius_def, mul_div_cancel_left₀ _ hΔ.ne', Real.log_exp]
    have hpi := Real.pi_ne_zero
    have hlin : (α * q / (2 * Real.pi)) * (Real.log (θ / Δ) - Real.log (θ / R₀)) + (p₁ - p₀) =
        0 := by rw [hlog, hbal]; field_simp; ring
    linarith
  refine ⟨⟨hθ, hθR₀, hR₀Δ, isClosed_singleton.isOpen_compl, isClosed_singleton.isOpen_compl,
    closure_planarAnnulus_subset_compl_zero hθ hθR₀,
    closure_planarAnnulus_subset_compl_zero hθ (lt_trans hθR₀ hR₀Δ),
    planarRadialDarcyPressure_harmonicOnNhd_compl_zero α q R₀ p₀,
    planarRadialDarcyPressure_harmonicOnNhd_compl_zero α q Δ p₁,
    ⟨darcyRadialPressure α q R₀ p₀ θ, fun _ hz ↦ planarRadialDarcyPressure_eq_of_norm_eq hz⟩,
    ⟨darcyRadialPressure α q Δ p₁ θ, fun _ hz ↦ planarRadialDarcyPressure_eq_of_norm_eq hz⟩,
    fun _ hz ↦ by dsimp only [u₀]; rw [planarRadialDarcyPressure_eq_of_norm_eq hz,
      darcyRadialPressure_self hR₀.ne'],
    fun _ hz ↦ by dsimp only [u₁]; rw [planarRadialDarcyPressure_eq_of_norm_eq hz,
      darcyRadialPressure_self hΔ.ne'],
    hflux_u0 θ hθ, hflux_u1 θ hθ, htrace, hbal⟩,
    fun r hr _ ↦ hflux_u0 r (lt_of_lt_of_le hθ hr),
    fun r hr _ ↦ hflux_u1 r (lt_of_lt_of_le hθ hr)⟩

/-- **Characterization of strict well-posedness for arbitrary harmonic BVP solutions**:
for `k, h, μ > 0`, `q ≠ 0`, `0 < θ < R₀ < Δ`, and `p₁ - p₀ = (α / 4) * q`, harmonic solutions
`u₀, u₁` satisfying the annular BVPs coincide on `‖z‖ = θ` iff `R₀ = peacemanDarcyRadius Δ`. -/
theorem peaceman_basic_inner_trace_iff {k h μ q Δ R₀ θ p₀ p₁ : ℝ}
    {u₀ u₁ : ℂ → ℝ} {U₀ U₁ : Set ℂ}
    (hk : 0 < k) (hh : 0 < h) (hμ : 0 < μ) (hq : q ≠ 0)
    (hθ : 0 < θ) (hθR₀ : θ < R₀) (hR₀Δ : R₀ < Δ)
    (hbal : p₁ - p₀ = (peacemanAlpha k h μ / 4) * q)
    (hU₀ : IsOpen U₀) (hU₁ : IsOpen U₁)
    (hsub₀ : closure (planarAnnulus θ R₀) ⊆ U₀) (hsub₁ : closure (planarAnnulus θ Δ) ⊆ U₁)
    (hu₀ : HarmonicOnNhd u₀ U₀) (hu₁ : HarmonicOnNhd u₁ U₁)
    (hinner₀ : ∃ c₀ : ℝ, ∀ z : ℂ, ‖z‖ = θ → u₀ z = c₀)
    (hinner₁ : ∃ c₁ : ℝ, ∀ z : ℂ, ‖z‖ = θ → u₁ z = c₁)
    (houter₀ : ∀ z : ℂ, ‖z‖ = R₀ → u₀ z = p₀) (houter₁ : ∀ z : ℂ, ‖z‖ = Δ → u₁ z = p₁)
    (hflux₀ : h * (k / μ) * (∫ t in (0 : ℝ)..(2 * Real.pi),
        PaperLib.Green.normalDerivFlux 1 u₀ (circleMap 0 θ) t) = q)
    (hflux₁ : h * (k / μ) * (∫ t in (0 : ℝ)..(2 * Real.pi),
        PaperLib.Green.normalDerivFlux 1 u₁ (circleMap 0 θ) t) = q) :
    (∀ z : ℂ, ‖z‖ = θ → u₁ z = u₀ z) ↔ R₀ = peacemanDarcyRadius Δ := by
  set α := peacemanAlpha k h μ; have hα : α ≠ 0 := (peacemanAlpha_pos hk hh hμ).ne'
  have hθΔ := lt_trans hθR₀ hR₀Δ; have hR₀ := lt_trans hθ hθR₀; have hΔ := lt_trans hθ hθΔ
  have hinv : α⁻¹ = h * (k / μ) := by dsimp only [α]; rw [peacemanAlpha_def]; field_simp
  have hu0_eq := bvp_annulus_darcy_solution hθ hθR₀ hα hU₀
    (fun z hz₁ hz₂ ↦ hsub₀ ((closure_planarAnnulus hθ.le hθR₀).symm ▸ ⟨hz₁, hz₂⟩))
    hu₀ hinner₀ houter₀ (hinv ▸ hflux₀)
  have hu1_eq := bvp_annulus_darcy_solution hθ hθΔ hα hU₁
    (fun z hz₁ hz₂ ↦ hsub₁ ((closure_planarAnnulus hθ.le hθΔ).symm ▸ ⟨hz₁, hz₂⟩))
    hu₁ hinner₁ houter₁ (hinv ▸ hflux₁)
  have hnormθ : ‖(θ : ℂ)‖ = θ := by rw [Complex.norm_real, Real.norm_of_nonneg hθ.le]
  have hz0 : u₀ (θ : ℂ) = (α * q / (2 * Real.pi)) * Real.log (θ / R₀) + p₀ := by
    rw [hu0_eq (θ : ℂ) hnormθ.ge (hnormθ.le.trans hθR₀.le),
      planarRadialDarcyPressure_eq_of_norm_eq hnormθ, darcyRadialPressure_def]
  have hz1 : u₁ (θ : ℂ) = (α * q / (2 * Real.pi)) * Real.log (θ / Δ) + p₁ := by
    rw [hu1_eq (θ : ℂ) hnormθ.ge (hnormθ.le.trans hθΔ.le),
      planarRadialDarcyPressure_eq_of_norm_eq hnormθ, darcyRadialPressure_def]
  have hiff := peaceman_darcy_radius_eq_iff hk hh hμ hq hθ hΔ hR₀ hbal hz1
  refine ⟨fun htrace ↦ hiff.mp ((htrace (θ : ℂ) hnormθ).trans hz0), fun hR z hz ↦ ?_⟩
  have h1 : u₁ z = u₁ (θ : ℂ) := by
    rw [hu1_eq z hz.ge (hz.le.trans hθΔ.le), planarRadialDarcyPressure_eq_of_norm_eq hz,
      darcyRadialPressure_def, ← hz1]
  have h0 : u₀ z = u₀ (θ : ℂ) := by
    rw [hu0_eq z hz.ge (hz.le.trans hθR₀.le), planarRadialDarcyPressure_eq_of_norm_eq hz,
      darcyRadialPressure_def, ← hz0]
  rw [h1, h0, hz0, hiff.mpr hR]

/-- Existence of strictly well-posed annular harmonic BVP solutions for the `fdWellMatrix` data
at `Δ = L / M` and `R₀` occurs if and only if `R₀ = peacemanDarcyRadius Δ` (for `q ≠ 0`). -/
theorem fdWellMatrix_strictlyWellPosed_iff {k h μ q L R₀ θ : ℝ} {M : ℕ}
    (hk : 0 < k) (hh : 0 < h) (hμ : 0 < μ) (hq : q ≠ 0) (hL : 0 < L) (hM : 0 < M)
    (hθ : 0 < θ) (hθR₀ : θ < R₀) (hR₀Δ : R₀ < L / (M : ℝ)) :
    (∃ u₀ u₁ U₀ U₁, IsStrictlyWellPosedPeaceman k h μ q (L / (M : ℝ)) R₀ θ
        (fdWellMatrix k h μ q L M (0, 0)) (fdWellMatrix k h μ q L M (1, 0)) u₀ u₁ U₀ U₁) ↔
      R₀ = peacemanDarcyRadius (L / (M : ℝ)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨u₀, u₁, U₀, U₁, _, _, _, hU₀, hU₁, hsub₀, hsub₁, hu₀, hu₁, hc₀, hc₁, ho₀, ho₁,
      hf₀, hf₁, htrace, hbal⟩
    exact (peaceman_basic_inner_trace_iff hk hh hμ hq hθ hθR₀ hR₀Δ hbal hU₀ hU₁ hsub₀ hsub₁
      hu₀ hu₁ hc₀ hc₁ ho₀ ho₁ hf₀ hf₁).mp htrace
  · rintro rfl
    have hΔ : Real.exp (Real.pi / 2) * θ < L / (M : ℝ) := by
      rw [peacemanDarcyRadius_def, Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos _)]
        at hθR₀; linarith
    exact ⟨_, _, _, _, (peaceman_basic_strictlyWellPosed hk hh hμ hL hM hθ hΔ).1⟩

/-- Equality of Case 1 (`Δ > exp(π/2) r_w`) and Case 2 (`r_w ≤ Δ ≤ exp(π/2) r_w`) well-pressure
reconstructions for all `0 < r_w, 0 < Δ` whenever `p₁ - p₀ = (α / 4) * q`. -/
theorem darcy_reconstruction_case1_eq_case2 {k h μ q r_w Δ p₀ p₁ : ℝ}
    (hrw : 0 < r_w) (hΔ : 0 < Δ) (hbal : p₁ - p₀ = (peacemanAlpha k h μ / 4) * q) :
    darcyRadialPressure (peacemanAlpha k h μ) q (peacemanDarcyRadius Δ) p₀ r_w =
        darcyRadialPressure (peacemanAlpha k h μ) q Δ p₁ r_w ∧
      darcyRadialPressure (peacemanAlpha k h μ) q (peacemanDarcyRadius Δ) p₀ r_w =
        p₀ - (peacemanAlpha k h μ * q / (2 * Real.pi)) *
          Real.log (peacemanDarcyRadius Δ / r_w) ∧
      darcyRadialPressure (peacemanAlpha k h μ) q Δ (p₀ + (peacemanAlpha k h μ / 4) * q) r_w =
        p₀ + (peacemanAlpha k h μ / 4) * q -
          (peacemanAlpha k h μ * q / (2 * Real.pi)) * Real.log (Δ / r_w) := by
  set α := peacemanAlpha k h μ; have hpi := Real.pi_ne_zero
  have hR₀ : 0 < peacemanDarcyRadius Δ := peacemanDarcyRadius_pos hΔ
  refine ⟨?_, ?_, ?_⟩
  · rw [darcyRadialPressure_def, darcyRadialPressure_def, peacemanDarcyRadius_def,
      Real.log_div hrw.ne' (mul_pos hΔ (Real.exp_pos _)).ne',
      Real.log_mul hΔ.ne' (Real.exp_ne_zero _), Real.log_exp, Real.log_div hrw.ne' hΔ.ne']
    have hp1 : p₁ = p₀ + (α / 4) * q := by linarith
    rw [hp1]; field_simp; ring
  · rw [darcyRadialPressure_def, Real.log_div hrw.ne' hR₀.ne', Real.log_div hR₀.ne' hrw.ne']; ring
  · rw [darcyRadialPressure_def, Real.log_div hrw.ne' hΔ.ne', Real.log_div hΔ.ne' hrw.ne']; ring

/-- At the threshold `Δ = exp(π/2) * r_w`, `peacemanDarcyRadius Δ = r_w` and both reconstruction
formulas equal `p₀`. -/
theorem darcy_reconstruction_at_threshold {k h μ q r_w p₀ : ℝ} (hrw : 0 < r_w) :
    let Δ₀ := Real.exp (Real.pi / 2) * r_w
    peacemanDarcyRadius Δ₀ = r_w ∧
      darcyRadialPressure (peacemanAlpha k h μ) q (peacemanDarcyRadius Δ₀) p₀ r_w = p₀ ∧
      darcyRadialPressure (peacemanAlpha k h μ) q Δ₀ (p₀ + (peacemanAlpha k h μ / 4) * q) r_w =
        p₀ := by
  intro Δ₀
  have hR₀ : peacemanDarcyRadius Δ₀ = r_w := by
    dsimp only [Δ₀]; rw [peacemanDarcyRadius_def, mul_right_comm, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, one_mul]
  have hΔ₀ : 0 < Δ₀ := mul_pos (Real.exp_pos _) hrw
  refine ⟨hR₀, by rw [hR₀, darcyRadialPressure_self hrw.ne'], ?_⟩
  rw [← (darcy_reconstruction_case1_eq_case2 hrw hΔ₀ (p₁ := p₀ + (peacemanAlpha k h μ / 4) * q)
    (by ring)).1, hR₀, darcyRadialPressure_self hrw.ne']

/-- Continuity of the piecewise well-pressure reconstruction at `Δ₀ = exp(π/2) * r_w` whenever `p₀`
is continuous at `Δ₀`. -/
theorem darcy_reconstruction_continuousAt_threshold {k h μ q r_w : ℝ} {p₀ : ℝ → ℝ}
    (hrw : 0 < r_w) (hp₀ : ContinuousAt p₀ (Real.exp (Real.pi / 2) * r_w)) :
    let Δ₀ := Real.exp (Real.pi / 2) * r_w
    let pw : ℝ → ℝ := fun Δ ↦ if Δ₀ < Δ then
        darcyRadialPressure (peacemanAlpha k h μ) q (peacemanDarcyRadius Δ) (p₀ Δ) r_w
      else
        darcyRadialPressure (peacemanAlpha k h μ) q Δ (p₀ Δ + (peacemanAlpha k h μ / 4) * q) r_w
    ContinuousAt pw Δ₀ := by
  intro Δ₀ pw
  have hΔ₀ : 0 < Δ₀ := mul_pos (Real.exp_pos _) hrw
  let g : ℝ → ℝ := fun Δ ↦
    darcyRadialPressure (peacemanAlpha k h μ) q Δ (p₀ Δ + (peacemanAlpha k h μ / 4) * q) r_w
  have heq : pw =ᶠ[𝓝 Δ₀] g := by
    filter_upwards [isOpen_Ioi.mem_nhds hΔ₀] with Δ (hΔ : 0 < Δ)
    dsimp only [pw, g]; split_ifs
    · exact (darcy_reconstruction_case1_eq_case2 hrw hΔ (by ring)).1
    · rfl
  refine ContinuousAt.congr ?_ heq.symm
  have hcont_log : ContinuousAt (fun Δ ↦ Real.log (r_w / Δ)) Δ₀ :=
    (Real.continuousAt_log (div_pos hrw hΔ₀).ne').comp
      (continuousAt_const.div continuousAt_id hΔ₀.ne')
  have hcont_g : ContinuousAt (fun Δ ↦
      (peacemanAlpha k h μ * q / (2 * Real.pi)) * Real.log (r_w / Δ) +
        (p₀ Δ + (peacemanAlpha k h μ / 4) * q)) Δ₀ :=
    (continuousAt_const.mul hcont_log).add (hp₀.add continuousAt_const)
  simpa only [g, darcyRadialPressure_def] using hcont_g

/-- **Consistency on the continuum disk potential and behavior as `Δ → 0⁺`**:
evaluating `p₁(Δ) = planarRadialDarcyPressure α q R_e p_e (Δ : ℂ)` at `z = (Δ, 0)` and setting
`p₀(Δ) = p₁(Δ) - (α / 4) * q` makes `p₀(Δ) - (α q / (2π)) log (peacemanDarcyRadius Δ / r_w)` equal
to `p(r_w)` for all `Δ > 0`, while `p₀(Δ) → -∞` as `Δ → 0⁺` for `α, q > 0`. -/
theorem darcy_reconstruction_consistent_disk {α q R_e p_e r_w : ℝ}
    (hα : 0 < α) (hq : 0 < q) (hRe : 0 < R_e) (hrw : 0 < r_w) :
    let p_disk := planarRadialDarcyPressure α q R_e p_e
    let p₁ : ℝ → ℝ := fun Δ ↦ p_disk (Δ : ℂ); let p₀ : ℝ → ℝ := fun Δ ↦ p₁ Δ - (α / 4) * q
    (∀ Δ : ℝ, 0 < Δ → p₀ Δ - (α * q / (2 * Real.pi)) * Real.log (peacemanDarcyRadius Δ / r_w) =
        p_disk (r_w : ℂ)) ∧ Tendsto p₀ (𝓝[>] (0 : ℝ)) atBot := by
  intro p_disk p₁ p₀; have hpi := Real.pi_ne_zero
  have hconst : ∀ Δ : ℝ, 0 < Δ →
      p₀ Δ - (α * q / (2 * Real.pi)) * Real.log (peacemanDarcyRadius Δ / r_w) =
        p_disk (r_w : ℂ) := fun Δ hΔ ↦ by
    have hnormΔ : ‖(Δ : ℂ)‖ = Δ := by rw [Complex.norm_real, Real.norm_of_nonneg hΔ.le]
    have hnormrw : ‖(r_w : ℂ)‖ = r_w := by rw [Complex.norm_real, Real.norm_of_nonneg hrw.le]
    dsimp only [p₀, p₁, p_disk]
    rw [planarRadialDarcyPressure_eq_of_norm_eq hnormΔ,
      planarRadialDarcyPressure_eq_of_norm_eq hnormrw, darcyRadialPressure_def,
      darcyRadialPressure_def, peacemanDarcyRadius_def,
      Real.log_div (mul_pos hΔ (Real.exp_pos _)).ne' hrw.ne',
      Real.log_mul hΔ.ne' (Real.exp_ne_zero _), Real.log_exp,
      Real.log_div hΔ.ne' hRe.ne', Real.log_div hrw.ne' hRe.ne']
    field_simp; ring
  have hev : p₀ =ᶠ[𝓝[>] (0 : ℝ)] fun Δ ↦ (α * q / (2 * Real.pi)) * Real.log Δ +
      (p_e - (α * q / (2 * Real.pi)) * Real.log R_e - (α / 4) * q) := by
    filter_upwards [self_mem_nhdsWithin] with Δ (hΔ : 0 < Δ)
    have hnormΔ : ‖(Δ : ℂ)‖ = Δ := by rw [Complex.norm_real, Real.norm_of_nonneg hΔ.le]
    dsimp only [p₀, p₁, p_disk]
    rw [planarRadialDarcyPressure_eq_of_norm_eq hnormΔ, darcyRadialPressure_def,
      Real.log_div hΔ.ne' hRe.ne']; ring
  exact ⟨hconst, Tendsto.congr' hev.symm
    ((Real.tendsto_log_nhdsGT_zero.const_mul_atBot (by positivity)).atBot_add tendsto_const_nhds)⟩

end AnnularWellPosedness

/-! ### Part 3: Nonlinear Forchheimer Gluing, Unique Factor `δ`, and Asymptotics -/

section ForchheimerGluing

/-- Forchheimer well-block radius `R₀(Δ, δ) = Δ * exp (-δ π / 2)`. -/
@[expose] def forchheimerPeacemanRadius (Δ δ : ℝ) : ℝ := Δ * Real.exp (-(δ * (Real.pi / 2)))

/-- Defining formula for `forchheimerPeacemanRadius`. -/
theorem forchheimerPeacemanRadius_def (Δ δ : ℝ) :
    forchheimerPeacemanRadius Δ δ = Δ * Real.exp (-(δ * (Real.pi / 2))) := rfl

/-- At `δ = 0`, `forchheimerPeacemanRadius Δ 0 = Δ`. -/
@[simp, grind =] theorem forchheimerPeacemanRadius_zero (Δ : ℝ) :
    forchheimerPeacemanRadius Δ 0 = Δ := by rw [forchheimerPeacemanRadius_def]; simp

/-- At `δ = 1`, `forchheimerPeacemanRadius Δ 1 = peacemanDarcyRadius Δ`. -/
@[simp, grind =] theorem forchheimerPeacemanRadius_one (Δ : ℝ) :
    forchheimerPeacemanRadius Δ 1 = peacemanDarcyRadius Δ := by
  rw [forchheimerPeacemanRadius_def, peacemanDarcyRadius_def, one_mul]

/-- Positivity of `forchheimerPeacemanRadius Δ δ` when `0 < Δ`. -/
theorem forchheimerPeacemanRadius_pos {Δ : ℝ} (hΔ : 0 < Δ) (δ : ℝ) :
    0 < forchheimerPeacemanRadius Δ δ := mul_pos hΔ (Real.exp_pos _)

/-- Nonvanishing of `forchheimerPeacemanRadius Δ δ` when `Δ ≠ 0`. -/
theorem forchheimerPeacemanRadius_ne_zero {Δ : ℝ} (hΔ : Δ ≠ 0) (δ : ℝ) :
    forchheimerPeacemanRadius Δ δ ≠ 0 := mul_ne_zero hΔ (Real.exp_ne_zero _)

/-- Strict antitonicity of `δ ↦ forchheimerPeacemanRadius Δ δ` when `0 < Δ`. -/
theorem forchheimerPeacemanRadius_strictAnti {Δ : ℝ} (hΔ : 0 < Δ) :
    StrictAnti (forchheimerPeacemanRadius Δ) := fun _ _ hab ↦ by
  simp only [forchheimerPeacemanRadius_def]
  exact mul_lt_mul_of_pos_left
    (Real.exp_strictMono (neg_lt_neg (mul_lt_mul_of_pos_right hab (half_pos Real.pi_pos)))) hΔ

/-- Functional equation map `δ + (β q / (α π² Δ)) (exp (δ π / 2) - 1)`. -/
@[expose] def forchheimerDeltaFun (α β q Δ δ : ℝ) : ℝ :=
  δ + (β * q / (α * Real.pi ^ 2 * Δ)) * (Real.exp (δ * (Real.pi / 2)) - 1)

/-- Defining formula for `forchheimerDeltaFun`. -/
theorem forchheimerDeltaFun_def (α β q Δ δ : ℝ) :
    forchheimerDeltaFun α β q Δ δ =
      δ + (β * q / (α * Real.pi ^ 2 * Δ)) * (Real.exp (δ * (Real.pi / 2)) - 1) := rfl

/-- Evaluation at `δ = 0`: `forchheimerDeltaFun α β q Δ 0 = 0`. -/
@[simp, grind =] theorem forchheimerDeltaFun_zero (α β q Δ : ℝ) :
    forchheimerDeltaFun α β q Δ 0 = 0 := by rw [forchheimerDeltaFun_def]; simp

/-- Evaluation at `δ = 1`. -/
theorem forchheimerDeltaFun_one (α β q Δ : ℝ) :
    forchheimerDeltaFun α β q Δ 1 = 1 + (β * q / (α * Real.pi ^ 2 * Δ)) *
      (Real.exp (Real.pi / 2) - 1) := by rw [forchheimerDeltaFun_def, one_mul]

/-- In the Darcy limit `β = 0`, `forchheimerDeltaFun α 0 q Δ δ = δ`. -/
@[simp, grind =] theorem forchheimerDeltaFun_zero_beta (α q Δ δ : ℝ) :
    forchheimerDeltaFun α 0 q Δ δ = δ := by rw [forchheimerDeltaFun_def]; simp

/-- Continuity of `δ ↦ forchheimerDeltaFun α β q Δ δ`. -/
theorem forchheimerDeltaFun_continuous (α β q Δ : ℝ) :
    Continuous (forchheimerDeltaFun α β q Δ) := by
  change Continuous fun δ ↦ δ + (β * q / (α * Real.pi ^ 2 * Δ)) * (Real.exp (δ * (Real.pi / 2)) - 1)
  exact continuous_id.add (continuous_const.mul
    ((Real.continuous_exp.comp (continuous_id.mul continuous_const)).sub continuous_const))

/-- Strict monotonicity of `δ ↦ forchheimerDeltaFun α β q Δ δ` for `α, Δ > 0` and `β, q ≥ 0`. -/
theorem forchheimerDeltaFun_strictMono {α β q Δ : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hq : 0 ≤ q) (hΔ : 0 < Δ) :
    StrictMono (forchheimerDeltaFun α β q Δ) := fun a b hab ↦ by
  have hc : 0 ≤ β * q / (α * Real.pi ^ 2 * Δ) := by positivity
  have hmono : Real.exp (a * (Real.pi / 2)) - 1 ≤ Real.exp (b * (Real.pi / 2)) - 1 :=
    sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab.le
      (half_pos Real.pi_pos).le)) 1
  simp only [forchheimerDeltaFun_def]
  exact add_lt_add_of_lt_of_le hab (mul_le_mul_of_nonneg_left hmono hc)

private lemma forchheimer_gluing_identity {α β q Δ R_w δ : ℝ}
    (hα : 0 < α) (hΔ : 0 < Δ) (hRw : 0 < R_w) :
    let R₀ := forchheimerPeacemanRadius Δ δ
    ((α * q / (2 * Real.pi)) * Real.log (Δ / R_w) +
        (β * q ^ 2 / (4 * Real.pi ^ 2)) * (1 / R_w - 1 / Δ)) -
      ((α * q / (2 * Real.pi)) * Real.log (R₀ / R_w) +
        (β * q ^ 2 / (4 * Real.pi ^ 2)) * (1 / R_w - 1 / R₀)) =
      (α / 4) * q * forchheimerDeltaFun α β q Δ δ := by
  intro R₀; have hR₀ := forchheimerPeacemanRadius_pos hΔ δ
  have hlog : Real.log (Δ / R_w) - Real.log (R₀ / R_w) = δ * (Real.pi / 2) := by
    rw [Real.log_div hΔ.ne' hRw.ne', Real.log_div hR₀.ne' hRw.ne',
      forchheimerPeacemanRadius_def, Real.log_mul hΔ.ne' (Real.exp_ne_zero _), Real.log_exp]; ring
  have hinv : (1 / R_w - 1 / Δ) - (1 / R_w - 1 / R₀) = (Real.exp (δ * (Real.pi / 2)) - 1) / Δ := by
    dsimp only [R₀]
    rw [forchheimerPeacemanRadius_def, one_div (Δ * Real.exp (-(δ * (Real.pi / 2)))),
      mul_inv, ← Real.exp_neg, neg_neg]; ring
  have hdiff : ((α * q / (2 * Real.pi)) * Real.log (Δ / R_w) +
        (β * q ^ 2 / (4 * Real.pi ^ 2)) * (1 / R_w - 1 / Δ)) -
      ((α * q / (2 * Real.pi)) * Real.log (R₀ / R_w) +
        (β * q ^ 2 / (4 * Real.pi ^ 2)) * (1 / R_w - 1 / R₀)) =
      (α * q / (2 * Real.pi)) * (Real.log (Δ / R_w) - Real.log (R₀ / R_w)) +
        (β * q ^ 2 / (4 * Real.pi ^ 2)) * ((1 / R_w - 1 / Δ) - (1 / R_w - 1 / R₀)) := by ring
  rw [hdiff, hlog, hinv, forchheimerDeltaFun_def]
  have hpi := Real.pi_ne_zero; field_simp [hα.ne', hΔ.ne']; ring

/-- **Forchheimer gluing theorem (sufficient direction)**: if `forchheimerDeltaFun α β q Δ δ = 1`,
`R₀ = forchheimerPeacemanRadius Δ δ`, `p₁ - p₀ = (α / 4) * q`, and `p₁ - p_w` matches the radial
Forchheimer drop on `(R_w, Δ)`, then `p₀ - p_w` matches the radial Forchheimer on `(R_w, R₀)`. -/
theorem forchheimer_gluing_of_deltaEq {α β q Δ R_w δ p₀ p₁ p_w : ℝ}
    (hα : 0 < α) (hΔ : 0 < Δ) (hRw : 0 < R_w) (hbal : p₁ - p₀ = (α / 4) * q)
    (hp₁w : p₁ - p_w = (α * q / (2 * Real.pi)) * Real.log (Δ / R_w) +
      (β * q ^ 2 / (4 * Real.pi ^ 2)) * (1 / R_w - 1 / Δ))
    (hδ : forchheimerDeltaFun α β q Δ δ = 1) :
    let R₀ := forchheimerPeacemanRadius Δ δ
    p₁ - p₀ = (α / 4) * q ∧ p₀ - p_w = (α * q / (2 * Real.pi)) * Real.log (R₀ / R_w) +
      (β * q ^ 2 / (4 * Real.pi ^ 2)) * (1 / R_w - 1 / R₀) := by
  intro R₀
  have hid := forchheimer_gluing_identity (q := q) (β := β) (δ := δ) hα hΔ hRw
  dsimp only at hid; rw [hδ, mul_one, ← hbal, ← hp₁w] at hid; exact ⟨hbal, by linarith⟩

/-- **Forchheimer gluing equivalence**: given `0 < α, Δ, R_w`, `q ≠ 0`, `p₁ - p₀ = (α / 4) * q`,
and the radial Forchheimer drop `p₁ - p_w` on `(R_w, Δ)`, `p₀ - p_w` matches the radial Forchheimer
law at `R₀ = forchheimerPeacemanRadius Δ δ` iff `forchheimerDeltaFun α β q Δ δ = 1`. -/
theorem forchheimer_gluing_iff {α β q Δ R_w δ p₀ p₁ p_w : ℝ}
    (hα : 0 < α) (hΔ : 0 < Δ) (hRw : 0 < R_w) (hq : q ≠ 0) (hbal : p₁ - p₀ = (α / 4) * q)
    (hp₁w : p₁ - p_w = (α * q / (2 * Real.pi)) * Real.log (Δ / R_w) +
      (β * q ^ 2 / (4 * Real.pi ^ 2)) * (1 / R_w - 1 / Δ)) :
    let R₀ := forchheimerPeacemanRadius Δ δ
    p₀ - p_w = (α * q / (2 * Real.pi)) * Real.log (R₀ / R_w) +
      (β * q ^ 2 / (4 * Real.pi ^ 2)) * (1 / R_w - 1 / R₀) ↔
      forchheimerDeltaFun α β q Δ δ = 1 := by
  intro R₀; have hid := forchheimer_gluing_identity (q := q) (β := β) (δ := δ) hα hΔ hRw
  dsimp only at hid
  refine ⟨fun hp0w ↦ ?_, fun hδ ↦ (forchheimer_gluing_of_deltaEq hα hΔ hRw hbal hp₁w hδ).2⟩
  rw [← hp₁w, ← hp0w] at hid
  exact mul_left_cancel₀ (mul_ne_zero (div_ne_zero hα.ne' (by norm_num : (4 : ℝ) ≠ 0)) hq)
    (by linarith)

/-- Existential Forchheimer gluing equivalence: there exists `p₀` solving `p₁ - p₀ = (α / 4) * q`
and the radial Forchheimer drop at `R₀ = forchheimerPeacemanRadius Δ δ` iff
`forchheimerDeltaFun α β q Δ δ = 1`. -/
theorem forchheimer_gluing_exists_iff {α β q Δ R_w δ p₁ p_w : ℝ}
    (hα : 0 < α) (hΔ : 0 < Δ) (hRw : 0 < R_w) (hq : q ≠ 0)
    (hp₁w : p₁ - p_w = (α * q / (2 * Real.pi)) * Real.log (Δ / R_w) +
      (β * q ^ 2 / (4 * Real.pi ^ 2)) * (1 / R_w - 1 / Δ)) :
    let R₀ := forchheimerPeacemanRadius Δ δ
    (∃ p₀ : ℝ, p₁ - p₀ = (α / 4) * q ∧
      p₀ - p_w = (α * q / (2 * Real.pi)) * Real.log (R₀ / R_w) +
        (β * q ^ 2 / (4 * Real.pi ^ 2)) * (1 / R_w - 1 / R₀)) ↔
      forchheimerDeltaFun α β q Δ δ = 1 := by
  intro R₀
  refine ⟨fun ⟨p₀, hbal, hp0w⟩ ↦ (forchheimer_gluing_iff hα hΔ hRw hq hbal hp₁w).mp hp0w,
    fun hδ ↦ ⟨p₁ - (α / 4) * q, forchheimer_gluing_of_deltaEq hα hΔ hRw (by ring) hp₁w hδ⟩⟩

/-- **Existence and uniqueness of `δ ∈ (0, 1)`** solving `forchheimerDeltaFun α β q Δ δ = 1` for
all `α, β, q, Δ > 0`. -/
theorem existsUnique_forchheimerDelta_Ioo {α β q Δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hq : 0 < q) (hΔ : 0 < Δ) :
    ∃! δ : ℝ, (0 < δ ∧ δ < 1) ∧ forchheimerDeltaFun α β q Δ δ = 1 := by
  have hf0 : forchheimerDeltaFun α β q Δ 0 = 0 := forchheimerDeltaFun_zero α β q Δ
  have hf1 : 1 < forchheimerDeltaFun α β q Δ 1 := by
    rw [forchheimerDeltaFun_one]
    have hexp := sub_pos.mpr (Real.one_lt_exp_iff.mpr (half_pos Real.pi_pos))
    linarith [mul_pos (by positivity : 0 < β * q / (α * Real.pi ^ 2 * Δ)) hexp]
  obtain ⟨δ, hδ_Icc, hδ_eq⟩ := intermediate_value_Icc zero_le_one
    (forchheimerDeltaFun_continuous α β q Δ).continuousOn ⟨by linarith, hf1.le⟩
  have hne0 : δ ≠ 0 := fun h ↦ by rw [h, hf0] at hδ_eq; norm_num at hδ_eq
  have hne1 : δ ≠ 1 := fun h ↦ by rw [h] at hδ_eq; linarith
  exact ⟨δ, ⟨⟨lt_of_le_of_ne hδ_Icc.1 hne0.symm, lt_of_le_of_ne hδ_Icc.2 hne1⟩, hδ_eq⟩,
    fun δ' ⟨_, hδ'_eq⟩ ↦
      (forchheimerDeltaFun_strictMono hα hβ.le hq.le hΔ).injective (hδ'_eq.trans hδ_eq.symm)⟩

/-- **Global existence and uniqueness on `ℝ`** of `δ` solving `forchheimerDeltaFun α β q Δ δ = 1`
for all `α, β, q, Δ > 0`. -/
theorem existsUnique_forchheimerDelta {α β q Δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hq : 0 < q) (hΔ : 0 < Δ) :
    ∃! δ : ℝ, forchheimerDeltaFun α β q Δ δ = 1 := by
  obtain ⟨δ, hδ, _⟩ := existsUnique_forchheimerDelta_Ioo hα hβ hq hΔ
  exact ⟨δ, hδ.2, fun δ' hδ'_eq ↦
    (forchheimerDeltaFun_strictMono hα hβ.le hq.le hΔ).injective (hδ'_eq.trans hδ.2.symm)⟩

/-- Canonical unique solution `δ(α, β, q, Δ)` to `forchheimerDeltaFun α β q Δ δ = 1` for
`α, β, q, Δ > 0` (defaulting to `1` outside the positive orthant). -/
@[expose] def forchheimerDelta (α β q Δ : ℝ) : ℝ :=
  if h : 0 < α ∧ 0 < β ∧ 0 < q ∧ 0 < Δ then
    (existsUnique_forchheimerDelta_Ioo h.1 h.2.1 h.2.2.1 h.2.2.2).exists.choose
  else 1

/-- Defining specification of `forchheimerDelta` for `α, β, q, Δ > 0`. -/
theorem forchheimerDelta_spec {α β q Δ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hq : 0 < q) (hΔ : 0 < Δ) :
    (0 < forchheimerDelta α β q Δ ∧ forchheimerDelta α β q Δ < 1) ∧
      forchheimerDeltaFun α β q Δ (forchheimerDelta α β q Δ) = 1 := by
  rw [forchheimerDelta]; split_ifs with h
  · exact (existsUnique_forchheimerDelta_Ioo h.1 h.2.1 h.2.2.1 h.2.2.2).exists.choose_spec
  · exact absurd ⟨hα, hβ, hq, hΔ⟩ h

/-- Open-interval membership `forchheimerDelta α β q Δ ∈ Ioo 0 1` for `α, β, q, Δ > 0`. -/
theorem forchheimerDelta_mem_Ioo {α β q Δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hq : 0 < q) (hΔ : 0 < Δ) :
    forchheimerDelta α β q Δ ∈ Ioo 0 1 := (forchheimerDelta_spec hα hβ hq hΔ).1

/-- Strict positivity `0 < forchheimerDelta α β q Δ` for `α, β, q, Δ > 0`. -/
theorem forchheimerDelta_pos {α β q Δ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hq : 0 < q) (hΔ : 0 < Δ) :
    0 < forchheimerDelta α β q Δ := (forchheimerDelta_spec hα hβ hq hΔ).1.1

/-- Strict upper bound `forchheimerDelta α β q Δ < 1` for `α, β, q, Δ > 0`. -/
theorem forchheimerDelta_lt_one {α β q Δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hq : 0 < q) (hΔ : 0 < Δ) :
    forchheimerDelta α β q Δ < 1 := (forchheimerDelta_spec hα hβ hq hΔ).1.2

/-- In the Darcy limit `β = 0`, `forchheimerDelta α 0 q Δ = 1`. -/
@[simp, grind =] theorem forchheimerDelta_zero_beta (α q Δ : ℝ) : forchheimerDelta α 0 q Δ = 1 := by
  rw [forchheimerDelta]; split_ifs with h <;> [exact absurd h.2.1 (lt_irrefl 0); rfl]

/-- In the zero-rate limit `q = 0`, `forchheimerDelta α β 0 Δ = 1`. -/
@[simp, grind =] theorem forchheimerDelta_zero_rate (α β Δ : ℝ) : forchheimerDelta α β 0 Δ = 1 := by
  rw [forchheimerDelta]; split_ifs with h <;> [exact absurd h.2.2.1 (lt_irrefl 0); rfl]

/-- Equation satisfaction `forchheimerDeltaFun α β q Δ (forchheimerDelta α β q Δ) = 1` for all
`α, Δ > 0` and `β, q ≥ 0`. -/
theorem forchheimerDelta_eq_one {α β q Δ : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hq : 0 ≤ q) (hΔ : 0 < Δ) :
    forchheimerDeltaFun α β q Δ (forchheimerDelta α β q Δ) = 1 := by
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · simp [forchheimerDelta_zero_beta]
  · rcases eq_or_lt_of_le hq with rfl | hq_pos
    · rw [forchheimerDelta_zero_rate, forchheimerDeltaFun_def]; simp
    · exact (forchheimerDelta_spec hα hβ_pos hq_pos hΔ).2

/-- Uniqueness characterization of `forchheimerDelta` for `α, Δ > 0` and `β, q ≥ 0`. -/
theorem forchheimerDelta_unique {α β q Δ δ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hq : 0 ≤ q)
    (hΔ : 0 < Δ) (hδ : forchheimerDeltaFun α β q Δ δ = 1) : δ = forchheimerDelta α β q Δ :=
  (forchheimerDeltaFun_strictMono hα hβ hq hΔ).injective
    (hδ.trans (forchheimerDelta_eq_one hα hβ hq hΔ).symm)

/-- Strict comparison `R_{0,Darcy} < R_{0,Forch} < Δ` for all `α, β, q, Δ > 0`. -/
theorem peacemanDarcyRadius_lt_forchheimerPeacemanRadius {α β q Δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hq : 0 < q) (hΔ : 0 < Δ) :
    peacemanDarcyRadius Δ < forchheimerPeacemanRadius Δ (forchheimerDelta α β q Δ) ∧
      forchheimerPeacemanRadius Δ (forchheimerDelta α β q Δ) < Δ := by
  have hmem := forchheimerDelta_mem_Ioo hα hβ hq hΔ
  have hanti := forchheimerPeacemanRadius_strictAnti hΔ
  exact ⟨by simpa only [forchheimerPeacemanRadius_one] using hanti hmem.2,
    by simpa only [forchheimerPeacemanRadius_zero] using hanti hmem.1⟩

/-- Upper bound `R_{0,Forch} < Δ` for all `α, β, q, Δ > 0`. -/
theorem forchheimerPeacemanRadius_lt_grid {α β q Δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hq : 0 < q) (hΔ : 0 < Δ) :
    forchheimerPeacemanRadius Δ (forchheimerDelta α β q Δ) < Δ :=
  (peacemanDarcyRadius_lt_forchheimerPeacemanRadius hα hβ hq hΔ).2

private lemma forchheimerDelta_strictAnti_of_lt {α Δ β₁ β₂ q₁ q₂ : ℝ}
    (hα : 0 < α) (hΔ : 0 < Δ) (hβ₁ : 0 < β₁) (hq₁ : 0 < q₁)
    (hβ : β₁ ≤ β₂) (hq : q₁ ≤ q₂) (hlt_prod : β₁ * q₁ < β₂ * q₂) :
    forchheimerDelta α β₂ q₂ Δ < forchheimerDelta α β₁ q₁ Δ := by
  have hβ₂ := lt_of_lt_of_le hβ₁ hβ; have hq₂ := lt_of_lt_of_le hq₁ hq
  set δ₁ := forchheimerDelta α β₁ q₁ Δ
  have hhexp : 0 < Real.exp (δ₁ * (Real.pi / 2)) - 1 := sub_pos.mpr
    (Real.one_lt_exp_iff.mpr (mul_pos (forchheimerDelta_pos hα hβ₁ hq₁ hΔ) (half_pos Real.pi_pos)))
  have hlt : forchheimerDeltaFun α β₁ q₁ Δ δ₁ < forchheimerDeltaFun α β₂ q₂ Δ δ₁ := by
    simp only [forchheimerDeltaFun_def]; gcongr
  rw [forchheimerDelta_eq_one hα hβ₁.le hq₁.le hΔ,
    ← forchheimerDelta_eq_one hα hβ₂.le hq₂.le hΔ] at hlt
  exact (forchheimerDeltaFun_strictMono hα hβ₂.le hq₂.le hΔ).lt_iff_lt.mp hlt

/-- Strict antitonicity of `β ↦ forchheimerDelta α β q Δ` on `(0, ∞)`. -/
theorem forchheimerDelta_strictAnti_beta {α q Δ β₁ β₂ : ℝ}
    (hα : 0 < α) (hq : 0 < q) (hΔ : 0 < Δ) (hβ₁ : 0 < β₁) (hβ : β₁ < β₂) :
    forchheimerDelta α β₂ q Δ < forchheimerDelta α β₁ q Δ :=
  forchheimerDelta_strictAnti_of_lt hα hΔ hβ₁ hq hβ.le le_rfl (mul_lt_mul_of_pos_right hβ hq)

/-- Strict monotonicity of `β ↦ forchheimerPeacemanRadius Δ (forchheimerDelta α β q Δ)` on
`(0, ∞)`. -/
theorem forchheimerPeacemanRadius_strictMono_beta {α q Δ β₁ β₂ : ℝ}
    (hα : 0 < α) (hq : 0 < q) (hΔ : 0 < Δ) (hβ₁ : 0 < β₁) (hβ : β₁ < β₂) :
    forchheimerPeacemanRadius Δ (forchheimerDelta α β₁ q Δ) <
      forchheimerPeacemanRadius Δ (forchheimerDelta α β₂ q Δ) :=
  forchheimerPeacemanRadius_strictAnti hΔ (forchheimerDelta_strictAnti_beta hα hq hΔ hβ₁ hβ)

/-- Strict antitonicity of `q ↦ forchheimerDelta α β q Δ` on `(0, ∞)`. -/
theorem forchheimerDelta_strictAnti_rate {α β Δ q₁ q₂ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hΔ : 0 < Δ) (hq₁ : 0 < q₁) (hq : q₁ < q₂) :
    forchheimerDelta α β q₂ Δ < forchheimerDelta α β q₁ Δ :=
  forchheimerDelta_strictAnti_of_lt hα hΔ hβ hq₁ le_rfl hq.le (mul_lt_mul_of_pos_left hq hβ)

/-- Strict monotonicity of `q ↦ forchheimerPeacemanRadius Δ (forchheimerDelta α β q Δ)` on
`(0, ∞)`. -/
theorem forchheimerPeacemanRadius_strictMono_rate {α β Δ q₁ q₂ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hΔ : 0 < Δ) (hq₁ : 0 < q₁) (hq : q₁ < q₂) :
    forchheimerPeacemanRadius Δ (forchheimerDelta α β q₁ Δ) <
      forchheimerPeacemanRadius Δ (forchheimerDelta α β q₂ Δ) :=
  forchheimerPeacemanRadius_strictAnti hΔ (forchheimerDelta_strictAnti_rate hα hβ hΔ hq₁ hq)

/-- **Darcy limit for `δ`**: as `β → 0⁺`, `forchheimerDelta α β q Δ → 1`. -/
theorem tendsto_forchheimerDelta_beta_nhdsGT_zero {α q Δ : ℝ} (hα : 0 < α) (hq : 0 < q)
    (hΔ : 0 < Δ) : Tendsto (fun β ↦ forchheimerDelta α β q Δ) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  let C : ℝ := (q / (α * Real.pi ^ 2 * Δ)) * (Real.exp (Real.pi / 2) - 1)
  have hlower : ∀ᶠ β in 𝓝[>] (0 : ℝ), 1 - C * β ≤ forchheimerDelta α β q Δ := by
    filter_upwards [self_mem_nhdsWithin] with β (hβ : 0 < β)
    have hspec := forchheimerDelta_spec hα hβ hq hΔ
    have hle : forchheimerDelta α β q Δ * (Real.pi / 2) ≤ Real.pi / 2 := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hspec.1.2.le (half_pos Real.pi_pos).le
    have hexp : Real.exp (forchheimerDelta α β q Δ * (Real.pi / 2)) - 1 ≤
        Real.exp (Real.pi / 2) - 1 := by linarith [Real.exp_le_exp.mpr hle]
    have hterm : (β * q / (α * Real.pi ^ 2 * Δ)) *
        (Real.exp (forchheimerDelta α β q Δ * (Real.pi / 2)) - 1) ≤ C * β :=
      (mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq (by dsimp only [C]; ring)
    have heq := hspec.2; rw [forchheimerDeltaFun_def] at heq; linarith
  have hupper : ∀ᶠ β in 𝓝[>] (0 : ℝ), forchheimerDelta α β q Δ ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin] with β (hβ : 0 < β)
    exact (forchheimerDelta_lt_one hα hβ hq hΔ).le
  have hcont_l : Continuous (fun β : ℝ ↦ 1 - C * β) :=
    continuous_const.sub (continuous_const.mul continuous_id)
  have htend_l : Tendsto (fun β : ℝ ↦ 1 - C * β) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa only [mul_zero, sub_zero] using (hcont_l.tendsto 0).mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_l tendsto_const_nhds hlower hupper

/-- **Darcy limit for `R₀`**: as `β → 0⁺`, `forchheimerPeacemanRadius Δ (forchheimerDelta α β q Δ)`
converges to `peacemanDarcyRadius Δ`. -/
theorem tendsto_forchheimerPeacemanRadius_beta_nhdsGT_zero {α q Δ : ℝ} (hα : 0 < α) (hq : 0 < q)
    (hΔ : 0 < Δ) : Tendsto (fun β ↦ forchheimerPeacemanRadius Δ (forchheimerDelta α β q Δ))
      (𝓝[>] (0 : ℝ)) (𝓝 (peacemanDarcyRadius Δ)) := by
  have hcont : Continuous (forchheimerPeacemanRadius Δ) := by
    change Continuous fun δ ↦ Δ * Real.exp (-(δ * (Real.pi / 2)))
    exact continuous_const.mul (Real.continuous_exp.comp (continuous_id.mul continuous_const).neg)
  have h1 : Tendsto (forchheimerPeacemanRadius Δ) (𝓝 1) (𝓝 (peacemanDarcyRadius Δ)) := by
    rw [← forchheimerPeacemanRadius_one Δ]; exact hcont.tendsto 1
  exact h1.comp (tendsto_forchheimerDelta_beta_nhdsGT_zero hα hq hΔ)

end ForchheimerGluing

/-! ### Part 4: Dake Formula, Simulator Bias, and End-to-End Discrete Gluing -/

section DakeCorrection

/-- Dake turbulence / non-Darcy D-factor `D = (β / α) * (1 / (2π R_w))`. -/
@[expose] def dakeFactor (α β R_w : ℝ) : ℝ := (β / α) * (1 / (2 * Real.pi * R_w))

/-- Defining formula for `dakeFactor`. -/
theorem dakeFactor_def (α β R_w : ℝ) :
    dakeFactor α β R_w = (β / α) * (1 / (2 * Real.pi * R_w)) := rfl

/-- Standard reservoir-simulator Dake well-block pressure drop using `peacemanDarcyRadius Δ` and
neglecting `1 / Δ`: `(α q / (2π)) * (log (peacemanDarcyRadius Δ / R_w) + D * q)`. -/
@[expose] def dakeSimulatorDrop (α β q R_w Δ : ℝ) : ℝ :=
  (α * q / (2 * Real.pi)) * (Real.log (peacemanDarcyRadius Δ / R_w) + dakeFactor α β R_w * q)

/-- Defining formula for `dakeSimulatorDrop`. -/
theorem dakeSimulatorDrop_def (α β q R_w Δ : ℝ) :
    dakeSimulatorDrop α β q R_w Δ = (α * q / (2 * Real.pi)) *
      (Real.log (peacemanDarcyRadius Δ / R_w) + dakeFactor α β R_w * q) := rfl

/-- Expanded form of `dakeSimulatorDrop` for `α ≠ 0` and `R_w ≠ 0`. -/
theorem dakeSimulatorDrop_eq {α β q R_w Δ : ℝ} (hα : α ≠ 0) (hRw : R_w ≠ 0) :
    dakeSimulatorDrop α β q R_w Δ = (α * q / (2 * Real.pi)) *
      Real.log (peacemanDarcyRadius Δ / R_w) + (β * q ^ 2 / (4 * Real.pi ^ 2)) * (1 / R_w) := by
  rw [dakeSimulatorDrop_def, dakeFactor_def]; have hpi := Real.pi_ne_zero; field_simp; ring

/-- Exact grid-dependent Forchheimer well-block pressure drop:
`(α q / (2π)) * log (peacemanDarcyRadius Δ / R_w) + (β q² / (4π²)) * (1 / R_w - 1 / Δ)`. -/
@[expose] def dakeExactDrop (α β q R_w Δ : ℝ) : ℝ :=
  (α * q / (2 * Real.pi)) * Real.log (peacemanDarcyRadius Δ / R_w) +
    (β * q ^ 2 / (4 * Real.pi ^ 2)) * (1 / R_w - 1 / Δ)

/-- Defining formula for `dakeExactDrop`. -/
theorem dakeExactDrop_def (α β q R_w Δ : ℝ) :
    dakeExactDrop α β q R_w Δ = (α * q / (2 * Real.pi)) * Real.log (peacemanDarcyRadius Δ / R_w) +
      (β * q ^ 2 / (4 * Real.pi ^ 2)) * (1 / R_w - 1 / Δ) := rfl

/-- Dimensionless Dake approximation neglecting `1 / R_e`:
`2π (p_e - p_w) / (α q) = log (R_e / R_w) + dakeFactor α β R_w * q`. -/
theorem dake_dimensionless_approx {α β q R_w R_e p_e p_w : ℝ}
    (hα : α ≠ 0) (hq : q ≠ 0) (hRw : R_w ≠ 0)
    (hdrop : p_e - p_w = (α * q / (2 * Real.pi)) * Real.log (R_e / R_w) +
      (β * q ^ 2 / (4 * Real.pi ^ 2)) * (1 / R_w)) :
    2 * Real.pi * (p_e - p_w) / (α * q) = Real.log (R_e / R_w) + dakeFactor α β R_w * q := by
  rw [hdrop, dakeFactor_def]; have hpi := Real.pi_ne_zero; field_simp; ring

/-- **Exact Dake formula derivation from Forchheimer gluing**: combining the near-well Forchheimer
drop at `R₀ = forchheimerPeacemanRadius Δ δ` with `forchheimerDeltaFun α β q Δ δ = 1` yields the
repaired intermediate form (with `+` before `(β q / (2απ)) (1/R₀ - 1/Δ)`), the algebraic
cancellation rearrangement, and `p₀ - p_w = dakeExactDrop α β q R_w Δ`. -/
theorem dake_correct_of_forchheimer_gluing {α β q Δ R_w δ p₀ p_w : ℝ}
    (hα : 0 < α) (hΔ : 0 < Δ) (hRw : 0 < R_w) (hδ : forchheimerDeltaFun α β q Δ δ = 1)
    (hp0w : p₀ - p_w = (α * q / (2 * Real.pi)) * Real.log (forchheimerPeacemanRadius Δ δ / R_w) +
      (β * q ^ 2 / (4 * Real.pi ^ 2)) * (1 / R_w - 1 / forchheimerPeacemanRadius Δ δ)) :
    let R₀ := forchheimerPeacemanRadius Δ δ
    p₀ - p_w = (α * q / (2 * Real.pi)) * (Real.log (Δ / R_w) - Real.pi / 2 +
        (β * q / (2 * α * Real.pi)) * (1 / R₀ - 1 / Δ)) +
        (β * q ^ 2 / (4 * Real.pi ^ 2)) * (1 / R_w - 1 / R₀) ∧
      p₀ - p_w = (α * q / (2 * Real.pi)) * Real.log (peacemanDarcyRadius Δ / R_w) +
        (β * q ^ 2 / (4 * Real.pi ^ 2)) * (1 / R_w - 1 / R₀ - 1 / Δ + 1 / R₀) ∧
      p₀ - p_w = dakeExactDrop α β q R_w Δ := by
  intro R₀; have hpi := Real.pi_ne_zero
  have hdelta_eq : δ = 1 - (β * q / (α * Real.pi ^ 2 * Δ)) *
      (Real.exp (δ * (Real.pi / 2)) - 1) := by rw [forchheimerDeltaFun_def] at hδ; linarith
  have hexp_inv : (Real.exp (δ * (Real.pi / 2)) - 1) / Δ = 1 / R₀ - 1 / Δ := by
    dsimp only [R₀]; rw [forchheimerPeacemanRadius_def,
      one_div (Δ * Real.exp (-(δ * (Real.pi / 2)))), mul_inv, ← Real.exp_neg, neg_neg]; ring
  have hlog_R₀ : Real.log (R₀ / R_w) =
      Real.log (Δ / R_w) - Real.pi / 2 + (β * q / (2 * α * Real.pi)) * (1 / R₀ - 1 / Δ) := by
    have hsplit : Real.log (R₀ / R_w) = Real.log (Δ / R_w) - δ * (Real.pi / 2) := by
      dsimp only [R₀]
      rw [forchheimerPeacemanRadius_def, Real.log_div (mul_pos hΔ (Real.exp_pos _)).ne' hRw.ne',
        Real.log_mul hΔ.ne' (Real.exp_ne_zero _), Real.log_exp, Real.log_div hΔ.ne' hRw.ne']; ring
    rw [hsplit, hdelta_eq, ← hexp_inv]; field_simp [hα.ne', hΔ.ne']; ring
  have hlog_peac : Real.log (Δ / R_w) - Real.pi / 2 = Real.log (peacemanDarcyRadius Δ / R_w) := by
    rw [peacemanDarcyRadius_def, Real.log_div (mul_pos hΔ (Real.exp_pos _)).ne' hRw.ne',
      Real.log_mul hΔ.ne' (Real.exp_ne_zero _), Real.log_exp, Real.log_div hΔ.ne' hRw.ne']; ring
  have hp1 : p₀ - p_w = (α * q / (2 * Real.pi)) * (Real.log (Δ / R_w) - Real.pi / 2 +
      (β * q / (2 * α * Real.pi)) * (1 / R₀ - 1 / Δ)) +
      (β * q ^ 2 / (4 * Real.pi ^ 2)) * (1 / R_w - 1 / R₀) := by
    rw [hp0w]; dsimp only [R₀]; rw [hlog_R₀]
  have hp2 : p₀ - p_w = (α * q / (2 * Real.pi)) * Real.log (peacemanDarcyRadius Δ / R_w) +
      (β * q ^ 2 / (4 * Real.pi ^ 2)) * (1 / R_w - 1 / R₀ - 1 / Δ + 1 / R₀) := by
    rw [hp1, mul_add, hlog_peac]
    have hcross : (α * q / (2 * Real.pi)) * ((β * q / (2 * α * Real.pi)) * (1 / R₀ - 1 / Δ)) =
        (β * q ^ 2 / (4 * Real.pi ^ 2)) * (1 / R₀ - 1 / Δ) := by field_simp [hα.ne']; ring
    rw [hcross]; ring
  exact ⟨hp1, hp2, by rw [hp2, dakeExactDrop_def]; ring⟩

/-- Exact discrepancy `dakeSimulatorDrop - dakeExactDrop = (β q² / (4π²)) * (1 / Δ)`. -/
theorem dakeSimulatorDrop_sub_dakeExactDrop {α β q R_w Δ : ℝ} (hα : α ≠ 0) (hRw : R_w ≠ 0) :
    dakeSimulatorDrop α β q R_w Δ - dakeExactDrop α β q R_w Δ =
      (β * q ^ 2 / (4 * Real.pi ^ 2)) * (1 / Δ) := by
  rw [dakeSimulatorDrop_eq hα hRw, dakeExactDrop_def]; ring

/-- Strict positivity of `dakeSimulatorDrop - dakeExactDrop` for `α, β, R_w, Δ > 0` and `q ≠ 0`. -/
theorem dakeExactDrop_lt_dakeSimulatorDrop {α β q R_w Δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hq : q ≠ 0) (hRw : 0 < R_w) (hΔ : 0 < Δ) :
    dakeExactDrop α β q R_w Δ < dakeSimulatorDrop α β q R_w Δ := by
  rw [← sub_pos, dakeSimulatorDrop_sub_dakeExactDrop hα.ne' hRw.ne']
  exact mul_pos (div_pos (mul_pos hβ (sq_pos_of_ne_zero hq)) (by positivity)) (one_div_pos.mpr hΔ)

/-- Asymptotic vanishing `dakeSimulatorDrop - dakeExactDrop → 0` as `Δ → ∞`. -/
theorem tendsto_dakeSimulatorDrop_sub_dakeExactDrop_atTop {α β q R_w : ℝ} (hα : α ≠ 0)
    (hRw : R_w ≠ 0) : Tendsto (fun Δ ↦ dakeSimulatorDrop α β q R_w Δ - dakeExactDrop α β q R_w Δ)
      atTop (𝓝 0) := by
  simp_rw [dakeSimulatorDrop_sub_dakeExactDrop hα hRw, one_div]
  simpa only [mul_zero] using
    (tendsto_const_nhds.mul (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (𝓝 0)))

/-- Unbounded growth `dakeSimulatorDrop - dakeExactDrop → +∞` as `Δ → 0⁺` for
`0 < α, 0 < β, q ≠ 0, 0 < R_w`. -/
theorem tendsto_dakeSimulatorDrop_sub_dakeExactDrop_nhdsGT_zero {α β q R_w : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hq : q ≠ 0) (hRw : 0 < R_w) :
    Tendsto (fun Δ ↦ dakeSimulatorDrop α β q R_w Δ - dakeExactDrop α β q R_w Δ)
      (𝓝[>] (0 : ℝ)) atTop := by
  simp_rw [dakeSimulatorDrop_sub_dakeExactDrop hα.ne' hRw.ne', one_div]
  exact (tendsto_inv_nhdsGT_zero : Tendsto (fun x : ℝ ↦ x⁻¹) (𝓝[>] 0) atTop).const_mul_atTop
    (div_pos (mul_pos hβ (sq_pos_of_ne_zero hq)) (by positivity))

/-- Unbounded quadratic growth of the simulator discrepancy as `q → ∞` for `0 < β, 0 < Δ`. -/
theorem tendsto_dakeSimulatorDrop_sub_dakeExactDrop_rate_atTop {α β R_w Δ : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hRw : 0 < R_w) (hΔ : 0 < Δ) :
    Tendsto (fun q ↦ dakeSimulatorDrop α β q R_w Δ - dakeExactDrop α β q R_w Δ) atTop atTop := by
  have heq : (fun q ↦ dakeSimulatorDrop α β q R_w Δ - dakeExactDrop α β q R_w Δ) =
      fun q ↦ (β / (4 * Real.pi ^ 2 * Δ)) * q ^ 2 := by
    ext q; rw [dakeSimulatorDrop_sub_dakeExactDrop hα.ne' hRw.ne']; ring
  rw [heq]; exact (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).const_mul_atTop (by positivity)

/-- **End-to-end discrete-to-Forchheimer well-pressure theorem**: combining the unconditional
five-point material balance of `DiscreteBalance.fdWellMatrix k h μ q L M` with `forchheimerDelta`
and Forchheimer gluing links `p₀ = fdWellMatrix ... (0, 0)` and `p₁ = fdWellMatrix ... (1, 0)` to
`forchheimerRadialPressure`, `dakeExactDrop`, and the simulator bias `(β q² / (4π²)) * (1 / Δ)`. -/
theorem fdWellMatrix_forchheimer_dake_wellPressure {k h μ β q L R_w p_w : ℝ} {M : ℕ}
    (hk : 0 < k) (hh : 0 < h) (hμ : 0 < μ) (hβ : 0 < β) (hq : 0 < q) (hL : 0 < L) (hM : 0 < M)
    (hRw : 0 < R_w) (hp₁ : forchheimerRadialPressure (peacemanAlpha k h μ) β q R_w p_w
      (L / (M : ℝ)) = fdWellMatrix k h μ q L M (1, 0)) :
    let α := peacemanAlpha k h μ; let Δ := L / (M : ℝ)
    let δ := forchheimerDelta α β q Δ; let R₀ := forchheimerPeacemanRadius Δ δ
    let p₀ := fdWellMatrix k h μ q L M (0, 0)
    (0 < δ ∧ δ < 1) ∧ (peacemanDarcyRadius Δ < R₀ ∧ R₀ < Δ) ∧
      forchheimerRadialPressure α β q R_w p_w R₀ = p₀ ∧
      forchheimerRadialPressureSigned α β q R_w p_w R₀ = p₀ ∧ p₀ - p_w = dakeExactDrop α β q R_w Δ ∧
      dakeSimulatorDrop α β q R_w Δ - (p₀ - p_w) = (β * q ^ 2 / (4 * Real.pi ^ 2)) * (1 / Δ) := by
  intro α Δ δ R₀ p₀
  have hα := peacemanAlpha_pos hk hh hμ; have hΔ : 0 < Δ := div_pos hL (Nat.cast_pos.mpr hM)
  have hbal : fdWellMatrix k h μ q L M (1, 0) - p₀ = (α / 4) * q :=
    fdWellMatrix_material_balance hk.ne' hh.ne' hμ.ne' hL hM
  have hp₁w : fdWellMatrix k h μ q L M (1, 0) - p_w = (α * q / (2 * Real.pi)) * Real.log (Δ / R_w) +
      (β * q ^ 2 / (4 * Real.pi ^ 2)) * (1 / R_w - 1 / Δ) := by
    rw [← hp₁, forchheimerRadialPressure_def]; ring
  have hδ_spec := forchheimerDelta_spec hα hβ hq hΔ
  have hglue := (forchheimer_gluing_of_deltaEq hα hΔ hRw hbal hp₁w hδ_spec.2).2
  have hp0_forch : forchheimerRadialPressure α β q R_w p_w R₀ = p₀ := by
    rw [forchheimerRadialPressure_def]; dsimp only [R₀]; linarith [hglue]
  have hdake := (dake_correct_of_forchheimer_gluing hα hΔ hRw hδ_spec.2 hglue).2.2
  exact ⟨hδ_spec.1, peacemanDarcyRadius_lt_forchheimerPeacemanRadius hα hβ hq hΔ, hp0_forch,
    by rw [forchheimerRadialPressureSigned_eq_of_nonneg hq.le, hp0_forch], hdake,
    by rw [hdake, dakeSimulatorDrop_sub_dakeExactDrop hα.ne' hRw.ne']⟩

end DakeCorrection

end Papers.arxiv_2203_10140

end
