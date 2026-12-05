module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoxiao Cui, Yonghui Xia, "Second-order
   differential equation with indefinite and repulsive singularities", arXiv:2204.03908 (v2),
   https://arxiv.org/abs/2204.03908, DOI: https://doi.org/10.1007/s40840-023-01497-z. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Analysis.ODE.PeriodicGreen.ConstantCoeff
public import PaperLib.Analysis.ODE.PeriodicGreen.Positivity
public import Papers.arxiv_2204_03908.MainTheorems

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Undamped Corollaries, Cheng–Cui Specialization, and Source Discrepancy Counterexamples

This module formalizes Corollaries 3.1, 3.2, and 3.3 for the undamped equation `(1.9)` under the
constant-coefficient Green positivity threshold `0 < ξ < π / ω` (inequality `(2.3)`), Remark 3.1
specializing Corollary 3.3 (`c ≡ 0`, both Case I and Case II) to the single-indefinite-singularity
equation `(1.7)` of Cheng and Cui (2021), and explicit compiling counterexamples for the corrupted
weight formula in Section 2 and the missing Case I inner-radius bound.

## Main declarations

- `Papers.arxiv_2204_03908.constUndampedCoeff`: canonical constant coefficient
  `fun _ ↦ transformExp ρ₁ * ξ ^ 2` matching `l ≡ ξ ^ 2`.
- `Papers.arxiv_2204_03908.h2Condition_const_zero_iff`: closed-form trigonometric
  characterization of `H2Condition` for `p ≡ 0` and `l ≡ ξ ^ 2` (`0 < ξ < π / ω`).
- `Papers.arxiv_2204_03908.corollary_3_1`,
  `Papers.arxiv_2204_03908.corollary_3_1_of_const_q`: undamped existence for `0 < ρ₂ < ρ₁`.
- `Papers.arxiv_2204_03908.corollary_3_2`,
  `Papers.arxiv_2204_03908.corollary_3_2_of_const_q`: undamped existence for `0 < ρ₁ < ρ₂`.
- `Papers.arxiv_2204_03908.corollary_3_3_case_one_of_innerBound`,
  `Papers.arxiv_2204_03908.corollary_3_3_case_one`,
  `Papers.arxiv_2204_03908.corollary_3_3_case_two`,
  `Papers.arxiv_2204_03908.corollary_3_3`,
  `Papers.arxiv_2204_03908.corollary_3_3_of_const_q`: undamped existence for `0 < ρ₁ = ρ₂` in
  Cases I and II.
- `Papers.arxiv_2204_03908.remark_chengCui2021_special_case`: specialization of Corollary 3.3
  (`c ≡ 0`, Cases I and II) to equation `(1.7)` (Remark 3.1).
- `Papers.arxiv_2204_03908.corruptedWeightWindow`,
  `Papers.arxiv_2204_03908.exists_counterexample_corruptedWeightWindow`: counterexample showing
  the corrupted `ς₁` integral formula in Section 2 fails to imply positivity of `G`.
- `Papers.arxiv_2204_03908.no_undampedSol_in_coneAnnulus_large_radius`: counterexample showing
  that Case I (`b_* + c_* ≥ 0`) cannot hold for arbitrary `r > 0` without choosing `r` small.

## Source correspondence

- `indefinite-repulsive-2022-4-27.tex`:
  - Section 2, line 159 (`ς₁` definition): `corruptedWeightWindow`,
    `exists_counterexample_corruptedWeightWindow`.
  - Section 3 (Corollary 3.1): `corollary_3_1`, `corollary_3_1_of_const_q`.
  - Section 3 (Corollary 3.2): `corollary_3_2`, `corollary_3_2_of_const_q`.
  - Section 3 (Corollary 3.3): `corollary_3_3_case_one_of_innerBound`,
    `corollary_3_3_case_one`, `corollary_3_3_case_two`, `corollary_3_3`,
    `corollary_3_3_of_const_q`, `no_undampedSol_in_coneAnnulus_large_radius`.
  - Section 3 (Remark 3.1, lines 496–498): `remark_chengCui2021_special_case`.

## Formalization notes

- In Corollary 3.3, the source writes `"equation (2.3)"` for inequality `(2.3)` (`ξ < π / ω`),
  leaves `r` and `R` unquantified in the statement, omits the smallness requirement on `r` in
  Case I and the largeness requirement on `R`, and refers to `y(t)` as a solution of `(1.9)`
  (whereas `y(t)` solves `(3.1)` and `x(t) = (y(t)) ^ α` solves `(1.9)`).
- In Section 2 (line 159), the source prints `ς(p)(ω) ∫₀^t p(s) ds` instead of
  `ς(p)(ω) ∫₀^t ς(p)(s) ds`; `exists_counterexample_corruptedWeightWindow` shows the printed
  integral conditions hold for `ω = 1`, `p ≡ 2`, `l ≡ -1` while `G < 0`.
-/

@[expose] public section
noncomputable section

open Filter Metric Set Topology
open scoped Interval

namespace Papers.arxiv_2204_03908

open FunctionalSpaces FixedPoint

/-! ### 1. Constant-Coefficient Potential and Closed-Form `(H₂)` -/

/-- Constant coefficient `q(t) = α * ξ ^ 2` corresponding to `l(t) = q(t) / α = ξ ^ 2`. -/
def constUndampedCoeff (ρ₁ ξ : ℝ) : ℝ → ℝ :=
  fun _ ↦ transformExp ρ₁ * ξ ^ 2

/-- Definitional equality expanding `Papers.arxiv_2204_03908.constUndampedCoeff`. -/
theorem constUndampedCoeff_def (ρ₁ ξ : ℝ) :
    constUndampedCoeff ρ₁ ξ = fun _ ↦ transformExp ρ₁ * ξ ^ 2 := rfl

@[simp, grind =]
theorem constUndampedCoeff_apply (ρ₁ ξ t : ℝ) :
    constUndampedCoeff ρ₁ ξ t = transformExp ρ₁ * ξ ^ 2 := rfl

private lemma constUndampedCoeff_div_transformExp {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁) (ξ : ℝ) :
    (fun t ↦ constUndampedCoeff ρ₁ ξ t / transformExp ρ₁) = fun _ ↦ ξ ^ 2 := by
  have hα := (transformExp_pos hρ₁).ne'
  ext _
  simp [constUndampedCoeff_apply, hα]

private lemma constUndampedCoeff_isPositivePeriodicGreen {ω ρ₁ ξ : ℝ} (hω : 0 < ω)
    (hρ₁ : 0 < ρ₁) (hξ : 0 < ξ) (hξω : ξ < Real.pi / ω) :
    ODE.IsPositivePeriodicGreen ω 0 (fun t ↦ constUndampedCoeff ρ₁ ξ t / transformExp ρ₁) := by
  rw [constUndampedCoeff_div_transformExp hρ₁ ξ]
  exact ODE.isPositivePeriodicGreen_const_zero hω hξ hξω

/-- Closed-form trigonometric equivalence for `H2Condition` when `p ≡ 0` and
`q ≡ transformExp ρ₁ * ξ ^ 2` with `0 < ξ < π / ω`. -/
theorem h2Condition_const_zero_iff {ω ρ₁ ξ : ℝ} (hω : 0 < ω) (hρ₁ : 0 < ρ₁) (hξ : 0 < ξ)
    (hξω : ξ < Real.pi / ω) :
    H2Condition ω 0 (constUndampedCoeff ρ₁ ξ) ρ₁ ↔
      (1 - transformExp ρ₁) *
          (1 / (2 * ξ * Real.sin (ξ * ω / 2)) +
            ξ * Real.tan (ξ * ω / 2) *
              (Real.cos (ξ * ω / 2) / (2 * ξ * Real.sin (ξ * ω / 2)))) *
          (ξ * Real.tan (ξ * ω / 2)) ^ 2 * ω /
        (Real.cos (ξ * ω / 2) / (1 + ξ * Real.sin (ξ * ω / 2))) < 1 := by
  rw [h2Condition_iff, constUndampedCoeff_div_transformExp hρ₁ ξ,
    ODE.periodicGreenMax_const_zero hω hξ hξω,
    ODE.periodicGreenMin_const_zero hω hξ hξω,
    ODE.periodicConeSigma_const_zero hω hξ hξω,
    ODE.periodicConeDelta_const_zero hω hξ hξω]

/-! ### 2. Corollaries 3.1, 3.2, and 3.3 for the Undamped Equation -/

section Corollaries

variable {ω r ρ₁ ρ₂ ξ q₀ : ℝ} {b c e : ℝ → ℝ}

/-- **Corollary 3.1**: under `0 < ρ₂ < ρ₁`, `0 < ξ < π / ω`, `(H₂)`, and `(H₁)` at `r > 0`, the
undamped singular equation `(1.9)` with `q ≡ transformExp ρ₁ * ξ ^ 2` has a positive
`ω`-periodic solution `x = y ^ α` with `y ∈ coneAnnulus K r R`. -/
theorem corollary_3_1 (hω : 0 < ω) (hρ₂ : 0 < ρ₂) (hρ : ρ₂ < ρ₁) (hξ : 0 < ξ)
    (hξω : ξ < Real.pi / ω) (hb_cont : Continuous b) (hb_per : Function.Periodic b ω)
    (hc_cont : Continuous c) (hc_per : Function.Periodic c ω) (hc_pos : ∀ t, 0 < c t)
    (he_cont : Continuous e) (he_per : Function.Periodic e ω) (he_pos : ∀ t, 0 < e t)
    (hH2 : H2Condition ω 0 (constUndampedCoeff ρ₁ ξ) ρ₁) (hr : 0 < r)
    (hH1 : H1Condition ω 0 (constUndampedCoeff ρ₁ ξ) b c e ρ₁ ρ₂ r) :
    ∃ R > r, ∃ y ∈ coneAnnulus (posPeriodicCone ω
        (ODE.periodicConeSigma ω 0 (fun t ↦ constUndampedCoeff ρ₁ ξ t / transformExp ρ₁))
        (ODE.periodicConeDelta ω 0 (fun t ↦ constUndampedCoeff ρ₁ ξ t / transformExp ρ₁))) r R,
      IsTransformedSol ω 0 (constUndampedCoeff ρ₁ ξ) b c e ρ₁ ρ₂ y ∧
        IsUndampedSol ω (constUndampedCoeff ρ₁ ξ) b c e ρ₁ ρ₂
          (fun t ↦ (y t) ^ transformExp ρ₁) := by
  have hpos := constUndampedCoeff_isPositivePeriodicGreen hω (hρ₂.trans hρ) hξ hξω
  obtain ⟨R, hrR, y, hy_ann, hy_t, hy_s⟩ := theorem_3_1 hω hρ₂ hρ continuous_const (fun _ ↦ rfl)
    continuous_const (fun _ ↦ rfl) hb_cont hb_per hc_cont hc_per hc_pos he_cont he_per he_pos
    hpos hH2 hr hH1
  exact ⟨R, hrR, y, hy_ann, hy_t, isUndampedSol_iff_isSol.mpr hy_s⟩

private lemma const_q_eq_constUndampedCoeff {ρ₁ q₀ : ℝ} (hρ₁ : 0 < ρ₁) (hq₀ : 0 < q₀) :
    0 < Real.sqrt (q₀ / transformExp ρ₁) ∧
      (fun _ : ℝ ↦ q₀) = constUndampedCoeff ρ₁ (Real.sqrt (q₀ / transformExp ρ₁)) ∧
      (fun t ↦ constUndampedCoeff ρ₁ (Real.sqrt (q₀ / transformExp ρ₁)) t / transformExp ρ₁) =
        fun _ ↦ q₀ / transformExp ρ₁ := by
  have hα := transformExp_pos hρ₁
  refine ⟨Real.sqrt_pos.mpr (div_pos hq₀ hα), funext fun _ ↦ ?_, funext fun _ ↦ ?_⟩
  · rw [constUndampedCoeff_apply, Real.sq_sqrt (div_pos hq₀ hα).le, mul_div_cancel₀ _ hα.ne']
  · rw [constUndampedCoeff_apply, Real.sq_sqrt (div_pos hq₀ hα).le, mul_div_cancel₀ _ hα.ne']

/-- Form of Corollary 3.1 parameterized directly by a positive constant `q₀` with
`√(q₀ / α) < π / ω`. -/
theorem corollary_3_1_of_const_q (hω : 0 < ω) (hρ₂ : 0 < ρ₂) (hρ : ρ₂ < ρ₁) (hq₀ : 0 < q₀)
    (hξω : Real.sqrt (q₀ / transformExp ρ₁) < Real.pi / ω)
    (hb_cont : Continuous b) (hb_per : Function.Periodic b ω)
    (hc_cont : Continuous c) (hc_per : Function.Periodic c ω) (hc_pos : ∀ t, 0 < c t)
    (he_cont : Continuous e) (he_per : Function.Periodic e ω) (he_pos : ∀ t, 0 < e t)
    (hH2 : H2Condition ω 0 (fun _ ↦ q₀) ρ₁) (hr : 0 < r)
    (hH1 : H1Condition ω 0 (fun _ ↦ q₀) b c e ρ₁ ρ₂ r) :
    ∃ R > r, ∃ y ∈ coneAnnulus (posPeriodicCone ω
        (ODE.periodicConeSigma ω 0 (fun _ ↦ q₀ / transformExp ρ₁))
        (ODE.periodicConeDelta ω 0 (fun _ ↦ q₀ / transformExp ρ₁))) r R,
      IsTransformedSol ω 0 (fun _ ↦ q₀) b c e ρ₁ ρ₂ y ∧
        IsUndampedSol ω (fun _ ↦ q₀) b c e ρ₁ ρ₂ (fun t ↦ (y t) ^ transformExp ρ₁) := by
  obtain ⟨hξ, hq_eq, hq_div⟩ := const_q_eq_constUndampedCoeff (hρ₂.trans hρ) hq₀
  rw [hq_eq] at hH2 hH1
  obtain ⟨R, hrR, y, hy_ann, hy_t, hy_s⟩ := corollary_3_1 hω hρ₂ hρ hξ hξω hb_cont hb_per
    hc_cont hc_per hc_pos he_cont he_per he_pos hH2 hr hH1
  refine ⟨R, hrR, y, ?_, ?_, ?_⟩
  · rwa [← hq_div]
  · rwa [hq_eq]
  · rwa [hq_eq]

/-- **Corollary 3.2**: under `0 < ρ₁ < ρ₂`, `0 < ξ < π / ω`, `(H₂)`, and `(H₃)` at `r > 0`, the
undamped singular equation `(1.9)` with `q ≡ transformExp ρ₁ * ξ ^ 2` has a positive
`ω`-periodic solution `x = y ^ α` with `y ∈ coneAnnulus K r R`. -/
theorem corollary_3_2 (hω : 0 < ω) (hρ₁ : 0 < ρ₁) (hρ : ρ₁ < ρ₂) (hξ : 0 < ξ)
    (hξω : ξ < Real.pi / ω) (hb_cont : Continuous b) (hb_per : Function.Periodic b ω)
    (hc_cont : Continuous c) (hc_per : Function.Periodic c ω) (hc_pos : ∀ t, 0 < c t)
    (he_cont : Continuous e) (he_per : Function.Periodic e ω) (he_pos : ∀ t, 0 < e t)
    (hH2 : H2Condition ω 0 (constUndampedCoeff ρ₁ ξ) ρ₁) (hr : 0 < r)
    (hH3 : H3Condition ω 0 (constUndampedCoeff ρ₁ ξ) b c e ρ₁ ρ₂ r) :
    ∃ R > r, ∃ y ∈ coneAnnulus (posPeriodicCone ω
        (ODE.periodicConeSigma ω 0 (fun t ↦ constUndampedCoeff ρ₁ ξ t / transformExp ρ₁))
        (ODE.periodicConeDelta ω 0 (fun t ↦ constUndampedCoeff ρ₁ ξ t / transformExp ρ₁))) r R,
      IsTransformedSol ω 0 (constUndampedCoeff ρ₁ ξ) b c e ρ₁ ρ₂ y ∧
        IsUndampedSol ω (constUndampedCoeff ρ₁ ξ) b c e ρ₁ ρ₂
          (fun t ↦ (y t) ^ transformExp ρ₁) := by
  have hpos := constUndampedCoeff_isPositivePeriodicGreen hω hρ₁ hξ hξω
  obtain ⟨R, hrR, y, hy_ann, hy_t, hy_s⟩ := theorem_3_2 hω hρ₁ hρ continuous_const (fun _ ↦ rfl)
    continuous_const (fun _ ↦ rfl) hb_cont hb_per hc_cont hc_per hc_pos he_cont he_per he_pos
    hpos hH2 hr hH3
  exact ⟨R, hrR, y, hy_ann, hy_t, isUndampedSol_iff_isSol.mpr hy_s⟩

/-- Form of Corollary 3.2 parameterized directly by a positive constant `q₀` with
`√(q₀ / α) < π / ω`. -/
theorem corollary_3_2_of_const_q (hω : 0 < ω) (hρ₁ : 0 < ρ₁) (hρ : ρ₁ < ρ₂) (hq₀ : 0 < q₀)
    (hξω : Real.sqrt (q₀ / transformExp ρ₁) < Real.pi / ω)
    (hb_cont : Continuous b) (hb_per : Function.Periodic b ω)
    (hc_cont : Continuous c) (hc_per : Function.Periodic c ω) (hc_pos : ∀ t, 0 < c t)
    (he_cont : Continuous e) (he_per : Function.Periodic e ω) (he_pos : ∀ t, 0 < e t)
    (hH2 : H2Condition ω 0 (fun _ ↦ q₀) ρ₁) (hr : 0 < r)
    (hH3 : H3Condition ω 0 (fun _ ↦ q₀) b c e ρ₁ ρ₂ r) :
    ∃ R > r, ∃ y ∈ coneAnnulus (posPeriodicCone ω
        (ODE.periodicConeSigma ω 0 (fun _ ↦ q₀ / transformExp ρ₁))
        (ODE.periodicConeDelta ω 0 (fun _ ↦ q₀ / transformExp ρ₁))) r R,
      IsTransformedSol ω 0 (fun _ ↦ q₀) b c e ρ₁ ρ₂ y ∧
        IsUndampedSol ω (fun _ ↦ q₀) b c e ρ₁ ρ₂ (fun t ↦ (y t) ^ transformExp ρ₁) := by
  obtain ⟨hξ, hq_eq, hq_div⟩ := const_q_eq_constUndampedCoeff hρ₁ hq₀
  rw [hq_eq] at hH2 hH3
  obtain ⟨R, hrR, y, hy_ann, hy_t, hy_s⟩ := corollary_3_2 hω hρ₁ hρ hξ hξω hb_cont hb_per
    hc_cont hc_per hc_pos he_cont he_per he_pos hH2 hr hH3
  refine ⟨R, hrR, y, ?_, ?_, ?_⟩
  · rwa [← hq_div]
  · rwa [hq_eq]
  · rwa [hq_eq]

/-- **Corollary 3.3 (Case I, explicit inner radius)**: under `0 < ρ₁ = ρ₂`, `0 < ξ < π / ω`,
`(H₂)`, `0 ≤ b_* + c_*`, and `InnerBound33CaseI` at `r > 0`, the undamped equation `(1.9)`
has a positive `ω`-periodic solution `x = y ^ α` with `y ∈ coneAnnulus K r R`. -/
theorem corollary_3_3_case_one_of_innerBound (hω : 0 < ω) (hρ₁ : 0 < ρ₁) (hρ : ρ₁ = ρ₂)
    (hξ : 0 < ξ) (hξω : ξ < Real.pi / ω)
    (hb_cont : Continuous b) (hb_per : Function.Periodic b ω)
    (hc_cont : Continuous c) (hc_per : Function.Periodic c ω)
    (he_cont : Continuous e) (he_per : Function.Periodic e ω) (he_pos : ∀ t, 0 < e t)
    (hH2 : H2Condition ω 0 (constUndampedCoeff ρ₁ ξ) ρ₁)
    (hbc : 0 ≤ periodicFunMin ω b + periodicFunMin ω c)
    (hr : 0 < r) (h_inner : InnerBound33CaseI ω 0 (constUndampedCoeff ρ₁ ξ) e ρ₁ r) :
    ∃ R > r, ∃ y ∈ coneAnnulus (posPeriodicCone ω
        (ODE.periodicConeSigma ω 0 (fun t ↦ constUndampedCoeff ρ₁ ξ t / transformExp ρ₁))
        (ODE.periodicConeDelta ω 0 (fun t ↦ constUndampedCoeff ρ₁ ξ t / transformExp ρ₁))) r R,
      IsTransformedSol ω 0 (constUndampedCoeff ρ₁ ξ) b c e ρ₁ ρ₂ y ∧
        IsUndampedSol ω (constUndampedCoeff ρ₁ ξ) b c e ρ₁ ρ₂
          (fun t ↦ (y t) ^ transformExp ρ₁) := by
  have hpos := constUndampedCoeff_isPositivePeriodicGreen hω hρ₁ hξ hξω
  obtain ⟨R, hrR, y, hy_ann, hy_t, hy_s⟩ := theorem_3_3_case_one_of_innerBound hω hρ₁ hρ
    continuous_const (fun _ ↦ rfl) continuous_const (fun _ ↦ rfl) hb_cont hb_per hc_cont hc_per
    he_cont he_per he_pos hpos hH2 hbc hr h_inner
  exact ⟨R, hrR, y, hy_ann, hy_t, isUndampedSol_iff_isSol.mpr hy_s⟩

/-- **Corollary 3.3 (Case I)**: under `0 < ρ₁ = ρ₂`, `0 < ξ < π / ω`, `(H₂)`, and `0 ≤ b_* + c_*`,
there exist `0 < r < R` and a positive `ω`-periodic solution `x = y ^ α` of `(1.9)` with
`y ∈ coneAnnulus K r R`. -/
theorem corollary_3_3_case_one (hω : 0 < ω) (hρ₁ : 0 < ρ₁) (hρ : ρ₁ = ρ₂) (hξ : 0 < ξ)
    (hξω : ξ < Real.pi / ω) (hb_cont : Continuous b) (hb_per : Function.Periodic b ω)
    (hc_cont : Continuous c) (hc_per : Function.Periodic c ω)
    (he_cont : Continuous e) (he_per : Function.Periodic e ω) (he_pos : ∀ t, 0 < e t)
    (hH2 : H2Condition ω 0 (constUndampedCoeff ρ₁ ξ) ρ₁)
    (hbc : 0 ≤ periodicFunMin ω b + periodicFunMin ω c) :
    ∃ r > 0, ∃ R > r, ∃ y ∈ coneAnnulus (posPeriodicCone ω
        (ODE.periodicConeSigma ω 0 (fun t ↦ constUndampedCoeff ρ₁ ξ t / transformExp ρ₁))
        (ODE.periodicConeDelta ω 0 (fun t ↦ constUndampedCoeff ρ₁ ξ t / transformExp ρ₁))) r R,
      IsTransformedSol ω 0 (constUndampedCoeff ρ₁ ξ) b c e ρ₁ ρ₂ y ∧
        IsUndampedSol ω (constUndampedCoeff ρ₁ ξ) b c e ρ₁ ρ₂
          (fun t ↦ (y t) ^ transformExp ρ₁) := by
  have hpos := constUndampedCoeff_isPositivePeriodicGreen hω hρ₁ hξ hξω
  obtain ⟨r, hr, R, hrR, y, hy_ann, hy_t, hy_s⟩ := theorem_3_3_case_one hω hρ₁ hρ
    continuous_const (fun _ ↦ rfl) continuous_const (fun _ ↦ rfl) hb_cont hb_per hc_cont hc_per
    he_cont he_per he_pos hpos hH2 hbc
  exact ⟨r, hr, R, hrR, y, hy_ann, hy_t, isUndampedSol_iff_isSol.mpr hy_s⟩

/-- **Corollary 3.3 (Case II)**: under `0 < ρ₁ = ρ₂`, `0 < ξ < π / ω`, `0 ≤ c(t)`, `(H₂)`,
`b_* + c_* < 0`, and `(H₄)` at `r > 0`, the undamped equation `(1.9)` has a positive
`ω`-periodic solution `x = y ^ α` with `y ∈ coneAnnulus K r R`. -/
theorem corollary_3_3_case_two (hω : 0 < ω) (hρ₁ : 0 < ρ₁) (hρ : ρ₁ = ρ₂) (hξ : 0 < ξ)
    (hξω : ξ < Real.pi / ω) (hb_cont : Continuous b) (hb_per : Function.Periodic b ω)
    (hc_cont : Continuous c) (hc_per : Function.Periodic c ω) (hc_nonneg : ∀ t, 0 ≤ c t)
    (he_cont : Continuous e) (he_per : Function.Periodic e ω) (he_pos : ∀ t, 0 < e t)
    (hH2 : H2Condition ω 0 (constUndampedCoeff ρ₁ ξ) ρ₁)
    (hbc : periodicFunMin ω b + periodicFunMin ω c < 0)
    (hr : 0 < r) (hH4 : H4Condition ω 0 (constUndampedCoeff ρ₁ ξ) b c e ρ₁ r) :
    ∃ R > r, ∃ y ∈ coneAnnulus (posPeriodicCone ω
        (ODE.periodicConeSigma ω 0 (fun t ↦ constUndampedCoeff ρ₁ ξ t / transformExp ρ₁))
        (ODE.periodicConeDelta ω 0 (fun t ↦ constUndampedCoeff ρ₁ ξ t / transformExp ρ₁))) r R,
      IsTransformedSol ω 0 (constUndampedCoeff ρ₁ ξ) b c e ρ₁ ρ₂ y ∧
        IsUndampedSol ω (constUndampedCoeff ρ₁ ξ) b c e ρ₁ ρ₂
          (fun t ↦ (y t) ^ transformExp ρ₁) := by
  have hpos := constUndampedCoeff_isPositivePeriodicGreen hω hρ₁ hξ hξω
  obtain ⟨R, hrR, y, hy_ann, hy_t, hy_s⟩ := theorem_3_3_case_two hω hρ₁ hρ
    continuous_const (fun _ ↦ rfl) continuous_const (fun _ ↦ rfl) hb_cont hb_per hc_cont hc_per
    hc_nonneg he_cont he_per he_pos hpos hH2 hbc hr hH4
  exact ⟨R, hrR, y, hy_ann, hy_t, isUndampedSol_iff_isSol.mpr hy_s⟩

/-- **Corollary 3.3 (Combined)**: under `0 < ρ₁ = ρ₂`, `0 < ξ < π / ω`, `0 ≤ c(t)`, `(H₂)`, and
either Case I (`0 ≤ b_* + c_*`) or Case II (`b_* + c_* < 0` and `(H₄)` at some `r₀ > 0`),
`(1.9)` admits a positive `ω`-periodic solution `x = y ^ α` with
`y ∈ coneAnnulus K r₀ R`. -/
theorem corollary_3_3 (hω : 0 < ω) (hρ₁ : 0 < ρ₁) (hρ : ρ₁ = ρ₂) (hξ : 0 < ξ)
    (hξω : ξ < Real.pi / ω) (hb_cont : Continuous b) (hb_per : Function.Periodic b ω)
    (hc_cont : Continuous c) (hc_per : Function.Periodic c ω) (hc_nonneg : ∀ t, 0 ≤ c t)
    (he_cont : Continuous e) (he_per : Function.Periodic e ω) (he_pos : ∀ t, 0 < e t)
    (hH2 : H2Condition ω 0 (constUndampedCoeff ρ₁ ξ) ρ₁)
    (hcase : 0 ≤ periodicFunMin ω b + periodicFunMin ω c ∨
      (periodicFunMin ω b + periodicFunMin ω c < 0 ∧
        ∃ r₀ > 0, H4Condition ω 0 (constUndampedCoeff ρ₁ ξ) b c e ρ₁ r₀)) :
    ∃ r₀ > 0, ∃ R > r₀, ∃ y ∈ coneAnnulus (posPeriodicCone ω
        (ODE.periodicConeSigma ω 0 (fun t ↦ constUndampedCoeff ρ₁ ξ t / transformExp ρ₁))
        (ODE.periodicConeDelta ω 0 (fun t ↦ constUndampedCoeff ρ₁ ξ t / transformExp ρ₁))) r₀ R,
      IsTransformedSol ω 0 (constUndampedCoeff ρ₁ ξ) b c e ρ₁ ρ₂ y ∧
        IsUndampedSol ω (constUndampedCoeff ρ₁ ξ) b c e ρ₁ ρ₂
          (fun t ↦ (y t) ^ transformExp ρ₁) := by
  rcases hcase with hbc | ⟨hbc, r₀, hr₀, hH4⟩
  · exact corollary_3_3_case_one hω hρ₁ hρ hξ hξω hb_cont hb_per hc_cont hc_per he_cont he_per
      he_pos hH2 hbc
  · exact ⟨r₀, hr₀, corollary_3_3_case_two hω hρ₁ hρ hξ hξω hb_cont hb_per hc_cont hc_per hc_nonneg
      he_cont he_per he_pos hH2 hbc hr₀ hH4⟩

/-- Form of Corollary 3.3 parameterized directly by a positive constant `q₀` with
`√(q₀ / α) < π / ω` and `0 ≤ c(t)`. -/
theorem corollary_3_3_of_const_q (hω : 0 < ω) (hρ₁ : 0 < ρ₁) (hρ : ρ₁ = ρ₂) (hq₀ : 0 < q₀)
    (hξω : Real.sqrt (q₀ / transformExp ρ₁) < Real.pi / ω)
    (hb_cont : Continuous b) (hb_per : Function.Periodic b ω)
    (hc_cont : Continuous c) (hc_per : Function.Periodic c ω) (hc_nonneg : ∀ t, 0 ≤ c t)
    (he_cont : Continuous e) (he_per : Function.Periodic e ω) (he_pos : ∀ t, 0 < e t)
    (hH2 : H2Condition ω 0 (fun _ ↦ q₀) ρ₁)
    (hcase : 0 ≤ periodicFunMin ω b + periodicFunMin ω c ∨
      (periodicFunMin ω b + periodicFunMin ω c < 0 ∧
        ∃ r₀ > 0, H4Condition ω 0 (fun _ ↦ q₀) b c e ρ₁ r₀)) :
    ∃ r₀ > 0, ∃ R > r₀, ∃ y ∈ coneAnnulus (posPeriodicCone ω
        (ODE.periodicConeSigma ω 0 (fun _ ↦ q₀ / transformExp ρ₁))
        (ODE.periodicConeDelta ω 0 (fun _ ↦ q₀ / transformExp ρ₁))) r₀ R,
      IsTransformedSol ω 0 (fun _ ↦ q₀) b c e ρ₁ ρ₂ y ∧
        IsUndampedSol ω (fun _ ↦ q₀) b c e ρ₁ ρ₂ (fun t ↦ (y t) ^ transformExp ρ₁) := by
  obtain ⟨hξ, hq_eq, hq_div⟩ := const_q_eq_constUndampedCoeff hρ₁ hq₀
  rw [hq_eq] at hH2 hcase
  obtain ⟨r₀, hr₀, R, hrR, y, hy_ann, hy_t, hy_s⟩ := corollary_3_3 hω hρ₁ hρ hξ hξω hb_cont hb_per
    hc_cont hc_per hc_nonneg he_cont he_per he_pos hH2 hcase
  refine ⟨r₀, hr₀, R, hrR, y, ?_, ?_, ?_⟩
  · rwa [← hq_div]
  · rwa [hq_eq]
  · rwa [hq_eq]

/-- **Section 3 Remark (Cheng–Cui 2021 single-indefinite-singularity specialization)**: setting
`c ≡ 0` in Corollary 3.3 yields positive `ω`-periodic solutions of
`x'' + q x = b(t) / x ^ ρ₁ + e(t)` both in Case I (`0 ≤ b_*`) and in Case II (`b_* < 0` with an
inhabited `(H₄)` radius at `c ≡ 0`). -/
theorem remark_chengCui2021_special_case (hω : 0 < ω) (hρ₁ : 0 < ρ₁) (hξ : 0 < ξ)
    (hξω : ξ < Real.pi / ω) (hb_cont : Continuous b) (hb_per : Function.Periodic b ω)
    (he_cont : Continuous e) (he_per : Function.Periodic e ω) (he_pos : ∀ t, 0 < e t)
    (hH2 : H2Condition ω 0 (constUndampedCoeff ρ₁ ξ) ρ₁)
    (hb_case : 0 ≤ periodicFunMin ω b ∨
      (periodicFunMin ω b < 0 ∧
        ∃ r₀ > 0, H4Condition ω 0 (constUndampedCoeff ρ₁ ξ) b (fun _ ↦ 0) e ρ₁ r₀)) :
    ∃ x : ℝ → ℝ, Function.Periodic x ω ∧ ContDiff ℝ 2 x ∧ (∀ t, 0 < x t) ∧
      ∀ t, iteratedDeriv 2 x t + constUndampedCoeff ρ₁ ξ t * x t =
        b t / (x t) ^ ρ₁ + e t := by
  have hcase : 0 ≤ periodicFunMin ω b + periodicFunMin ω (fun _ : ℝ ↦ (0 : ℝ)) ∨
      (periodicFunMin ω b + periodicFunMin ω (fun _ : ℝ ↦ (0 : ℝ)) < 0 ∧
        ∃ r₀ > 0, H4Condition ω 0 (constUndampedCoeff ρ₁ ξ) b (fun _ ↦ 0) e ρ₁ r₀) := by
    rw [periodicFunMin_const hω.le, add_zero]
    exact hb_case
  obtain ⟨_, _, _, _, y, _, _, hy_und⟩ := corollary_3_3 hω hρ₁ rfl hξ hξω
    hb_cont hb_per continuous_const (fun _ ↦ rfl) (fun _ ↦ le_rfl) he_cont he_per he_pos hH2 hcase
  refine ⟨fun t ↦ (y t) ^ transformExp ρ₁, hy_und.1, hy_und.2.1, hy_und.2.2.1, fun t ↦ ?_⟩
  have ht := (isUndampedSol_iff.mp hy_und).2.2.2 t
  simp only [zero_div, add_zero] at ht
  exact ht

end Corollaries

/-! ### 3. Compiling Counterexamples for Source Discrepancies -/

/-- The weight expression printed in Section 2 (line 159), where the first integrand is `q(s)`
rather than `ς(q)(s) = exp(∫₀^s q)`. -/
def corruptedWeightWindow (ω : ℝ) (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  ODE.periodicWeightExp q ω * (∫ s in (0 : ℝ)..t, q s) +
    ∫ s in t..ω, ODE.periodicWeightExp q s

/-- Definitional equality expanding `Papers.arxiv_2204_03908.corruptedWeightWindow`. -/
theorem corruptedWeightWindow_def (ω : ℝ) (q : ℝ → ℝ) (t : ℝ) :
    corruptedWeightWindow ω q t =
      ODE.periodicWeightExp q ω * (∫ s in (0 : ℝ)..t, q s) +
        ∫ s in t..ω, ODE.periodicWeightExp q s := rfl

/-- Explicit counterexample for the corrupted `ς₁` formula in Section 2 (line 159): for `ω = 1`,
`p ≡ 2`, `l ≡ -1` (`l ≢ 0`), both printed integral inequalities hold (the weighted integral equals
`(1 + exp(-2)) / 4 > 0` and the Lyapunov product is `0 ≤ 4`), yet `ODE.IsPositivePeriodicGreen`
fails (`u ≡ -1` solves `u'' + 2 u' - u = 1`, forcing any nonnegative Green kernel to violate
`0 ≤ -1`). -/
theorem exists_counterexample_corruptedWeightWindow :
    let ω : ℝ := 1
    let p : ℝ → ℝ := fun _ ↦ 2
    let l : ℝ → ℝ := fun _ ↦ -1
    (∃ t, l t ≠ 0) ∧
      0 ≤ ∫ s in (0 : ℝ)..ω, l s * ODE.periodicWeightExp p s * corruptedWeightWindow ω (-p) s ∧
      (∀ t ∈ Icc (0 : ℝ) ω,
        (∫ s in t..(t + ω), ODE.periodicWeightExp (-p) s) *
          (∫ s in t..(t + ω), max (l s) 0 * ODE.periodicWeightExp p s) ≤ 4) ∧
      ¬ ODE.IsPositivePeriodicGreen ω p l := by
  refine ⟨⟨0, by norm_num⟩, ?_, ?_, ?_⟩
  · have hneg : -(fun _ : ℝ ↦ (2 : ℝ)) = fun _ ↦ (-2 : ℝ) := funext fun _ ↦ rfl
    have h_w : ∀ s : ℝ, (fun _ : ℝ ↦ (-1 : ℝ)) s * ODE.periodicWeightExp (fun _ ↦ 2) s *
        corruptedWeightWindow 1 (-(fun _ : ℝ ↦ 2)) s =
        2 * Real.exp (-2) * (s * Real.exp (2 * s)) + (Real.exp (2 * s - 2) - 1) / 2 := by
      intro s
      have h1 : ∫ _ in (0 : ℝ)..s, (2 : ℝ) = 2 * s := by
        simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      have h2 : ∫ _ in (0 : ℝ)..1, (-2 : ℝ) = -2 := by
        simp [intervalIntegral.integral_const, smul_eq_mul]
      have h3 : ∫ _ in (0 : ℝ)..s, (-2 : ℝ) = -2 * s := by
        simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      have h4 : ∫ r in s..1, Real.exp (∫ _ in (0 : ℝ)..r, (-2 : ℝ)) =
          (Real.exp (-2 * s) - Real.exp (-2)) / 2 := by
        have hfn : (fun r ↦ Real.exp (∫ _ in (0 : ℝ)..r, (-2 : ℝ))) =
            fun r ↦ Real.exp (-2 * r) := funext fun r ↦ by
          have hint_neg2 : ∫ _ in (0 : ℝ)..r, (-2 : ℝ) = -2 * r := by
            simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
          rw [hint_neg2]
        rw [hfn]
        have hderiv : ∀ r ∈ uIcc s (1 : ℝ),
            HasDerivAt (fun r ↦ -Real.exp (-2 * r) / 2) (Real.exp (-2 * r)) r := fun r _ ↦ by
          have h1 : HasDerivAt (fun x : ℝ ↦ -2 * x) (-2) r := by
            simpa using (hasDerivAt_id' r).const_mul (-2 : ℝ)
          exact ((h1.exp.neg).div_const 2).congr_deriv (by ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable
            s 1), mul_one]
        ring
      rw [hneg]
      dsimp only
      simp only [corruptedWeightWindow_def, ODE.periodicWeightExp_def]
      rw [h1, h2, h3, h4]
      have hexp : Real.exp (2 * s) * Real.exp (-2 * s) = 1 := by
        rw [← Real.exp_add, show 2 * s + -2 * s = 0 by ring, Real.exp_zero]
      have hexp2 : Real.exp (2 * s) * Real.exp (-2) = Real.exp (2 * s - 2) := by
        rw [← Real.exp_add, sub_eq_add_neg]
      calc (-1 : ℝ) * Real.exp (2 * s) *
            (Real.exp (-2) * (-2 * s) + (Real.exp (-2 * s) - Real.exp (-2)) / 2)
          = 2 * Real.exp (-2) * (s * Real.exp (2 * s)) -
              (Real.exp (2 * s) * Real.exp (-2 * s)) / 2 +
              (Real.exp (2 * s) * Real.exp (-2)) / 2 := by ring
        _ = 2 * Real.exp (-2) * (s * Real.exp (2 * s)) + (Real.exp (2 * s - 2) - 1) / 2 := by
            rw [hexp, hexp2]; ring
    have heq_int :
        ∫ s in (0 : ℝ)..1, (fun _ : ℝ ↦ (-1 : ℝ)) s * ODE.periodicWeightExp (fun _ ↦ 2) s *
          corruptedWeightWindow 1 (-(fun _ : ℝ ↦ 2)) s =
        (1 + Real.exp (-2)) / 4 := by
      rw [intervalIntegral.integral_congr fun s _ ↦ h_w s]
      let F : ℝ → ℝ := fun s ↦
        Real.exp (-2) * (s * Real.exp (2 * s) - Real.exp (2 * s) / 2) +
          Real.exp (2 * s - 2) / 4 - s / 2
      have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt F
          (2 * Real.exp (-2) * (s * Real.exp (2 * s)) + (Real.exp (2 * s - 2) - 1) / 2) s := by
        intro s _
        have he1 : HasDerivAt (fun x ↦ Real.exp (2 * x)) (2 * Real.exp (2 * s)) s := by
          have hm : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 s := by
            simpa using (hasDerivAt_id' s).const_mul (2 : ℝ)
          exact hm.exp.congr_deriv (by ring)
        have he2 : HasDerivAt (fun x ↦ Real.exp (2 * x - 2)) (2 * Real.exp (2 * s - 2)) s := by
          have hm : HasDerivAt (fun x : ℝ ↦ 2 * x - 2) 2 s := by
            simpa using ((hasDerivAt_id' s).const_mul (2 : ℝ)).sub_const 2
          exact hm.exp.congr_deriv (by ring)
        have hpart1 : HasDerivAt (fun x ↦ x * Real.exp (2 * x) - Real.exp (2 * x) / 2)
            (2 * (s * Real.exp (2 * s))) s :=
          (((hasDerivAt_id' s).mul he1).sub (he1.div_const 2)).congr_deriv (by ring)
        exact (((hpart1.const_mul (Real.exp (-2))).add (he2.div_const 4)).sub
          ((hasDerivAt_id' s).div_const 2)).congr_deriv (by ring)
      have hcont : Continuous fun s : ℝ ↦
          2 * Real.exp (-2) * (s * Real.exp (2 * s)) + (Real.exp (2 * s - 2) - 1) / 2 := by
        fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
      have h_e0 : Real.exp (2 * (1 : ℝ)) * Real.exp (-2) = 1 := by
        rw [← Real.exp_add]; norm_num
      have h_e1 : Real.exp (2 * (1 : ℝ) - 2) = 1 := by norm_num
      have h_e2 : Real.exp (2 * (0 : ℝ) - 2) = Real.exp (-2) := by norm_num
      have h_e3 : Real.exp (2 * (0 : ℝ)) = 1 := by norm_num
      dsimp [F]
      rw [h_e1, h_e2, h_e3]
      calc Real.exp (-2) * (1 * Real.exp (2 * 1) - Real.exp (2 * 1) / 2) + 1 / 4 - 1 / 2 -
            (Real.exp (-2) * (0 * 1 - 1 / 2) + Real.exp (-2) / 4 - 0 / 2)
          = (Real.exp (2 * 1) * Real.exp (-2)) / 2 + Real.exp (-2) / 4 - 1 / 4 := by ring
        _ = (1 + Real.exp (-2)) / 4 := by rw [h_e0]; ring
    dsimp only
    rw [heq_int]
    positivity
  · intro t _
    have hzero : intervalIntegral (fun s : ℝ ↦
        max ((fun _ : ℝ ↦ (-1 : ℝ)) s) 0 * ODE.periodicWeightExp (fun _ ↦ 2) s) t (t + 1)
        MeasureTheory.volume = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun _ _ ↦ by norm_num,
        intervalIntegral.integral_zero]
    dsimp only
    rw [hzero, mul_zero]
    norm_num
  · intro hpos
    have hu_sol : (fun _ : ℝ ↦ (-1 : ℝ)) =
        (ODE.periodicSol 1 (fun _ ↦ 2) (fun _ ↦ -1) (fun _ ↦ 1) : ℝ → ℝ) :=
      ODE.eq_periodicSol_of_periodic one_pos continuous_const (fun _ ↦ rfl) continuous_const
        (fun _ ↦ rfl) continuous_const (fun _ ↦ rfl) hpos.1 (u := fun _ ↦ -1) contDiff_const
        (fun _ ↦ rfl) fun t ↦ by rw [iteratedDeriv_const, deriv_const']; norm_num
    have hge := ODE.periodicSol_apply_ge_of_nonneg one_pos continuous_const (fun _ ↦ rfl)
      continuous_const (fun _ ↦ rfl) continuous_const (fun _ ↦ rfl) hpos
      (fun _ _ ↦ zero_le_one) 0
    have hm := ODE.periodicGreenMin_pos zero_le_one continuous_const continuous_const hpos
    have h0 : ODE.periodicSol 1 (fun _ ↦ 2) (fun _ ↦ -1) (fun _ ↦ 1) 0 = -1 := by
      have := congrFun hu_sol 0
      simpa using this.symm
    rw [h0, intervalIntegral.integral_const, smul_eq_mul] at hge
    linarith

/-- Counterexample showing that Case I (`0 ≤ b_* + c_*`) of Theorem 3.3 and Corollary 3.3 cannot
hold for an arbitrarily chosen `r > 0`: for `ω = 1`, `p ≡ 0`, `q ≡ 1 / 40`, `b ≡ 0`, `c ≡ 1`,
`e ≡ 1`, `ρ₁ = ρ₂ = 3 / 2`, we have `0 < ξ < π / ω` and `0 ≤ b_* + c_*`, yet for `r = 10 ^ 8`
and any `R > r`, no `y ∈ coneAnnulus K r R` produces an `IsUndampedSol` via `x = y ^ α`. -/
theorem no_undampedSol_in_coneAnnulus_large_radius :
    let ω : ℝ := 1
    let q : ℝ → ℝ := fun _ ↦ 1 / 40
    let b : ℝ → ℝ := 0
    let c : ℝ → ℝ := 1
    let e : ℝ → ℝ := 1
    let ρ₁ : ℝ := 3 / 2
    let ρ₂ : ℝ := 3 / 2
    let r : ℝ := 10 ^ 8
    let σ : ℝ := ODE.periodicConeSigma ω 0 (fun t ↦ q t / transformExp ρ₁)
    let δ : ℝ := ODE.periodicConeDelta ω 0 (fun t ↦ q t / transformExp ρ₁)
    Real.sqrt (1 / 40 / transformExp ρ₁) < Real.pi / ω ∧
      0 ≤ periodicFunMin ω b + periodicFunMin ω c ∧
      ∀ R > r, ∀ y ∈ coneAnnulus (posPeriodicCone ω σ δ) r R,
        ¬ IsUndampedSol ω q b c e ρ₁ ρ₂ (fun t ↦ (y t) ^ transformExp ρ₁) := by
  have hα : transformExp (3 / 2 : ℝ) = 2 / 5 := by rw [transformExp_def]; norm_num
  have hq_eq : (fun _ : ℝ ↦ (1 / 40 : ℝ) / transformExp (3 / 2)) = fun _ ↦ (1 / 4 : ℝ) ^ 2 := by
    ext _; rw [hα]; norm_num
  have hξ : (0 : ℝ) < 1 / 4 := by norm_num
  have hξω : (1 / 4 : ℝ) < Real.pi / 1 := by linarith [Real.pi_gt_d2]
  refine ⟨?_, ?_, fun R _ y hy hsol ↦ ?_⟩
  · rw [hα, show (1 / 40 : ℝ) / (2 / 5) = (1 / 4 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq hξ.le]
    exact hξω
  · rw [show (0 : ℝ → ℝ) = fun _ ↦ 0 from rfl, show (1 : ℝ → ℝ) = fun _ ↦ 1 from rfl,
      periodicFunMin_const zero_le_one, periodicFunMin_const zero_le_one]
    norm_num
  · have hσ_eq : ODE.periodicConeSigma 1 0 (fun _ ↦ (1 / 40 : ℝ) / transformExp (3 / 2)) =
        Real.cos ((1 / 4 : ℝ) * 1 / 2) / (1 + (1 / 4 : ℝ) * Real.sin ((1 / 4 : ℝ) * 1 / 2)) := by
      rw [hq_eq, ODE.periodicConeSigma_const_zero one_pos hξ hξω]
    have harg_le : (1 / 4 : ℝ) * 1 / 2 ≤ Real.pi / 6 := by linarith [Real.pi_gt_d2]
    have hcos_ge : 1 / 2 < Real.cos ((1 / 4 : ℝ) * 1 / 2) := by
      have h1 : Real.cos (Real.pi / 6) ≤ Real.cos ((1 / 4 : ℝ) * 1 / 2) :=
        Real.antitoneOn_cos ⟨by positivity, harg_le.trans (by linarith [Real.pi_pos])⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ harg_le
      rw [Real.cos_pi_div_six] at h1
      have hsqrt : (1 : ℝ) < Real.sqrt 3 := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
    have hden_le : 1 + (1 / 4 : ℝ) * Real.sin ((1 / 4 : ℝ) * 1 / 2) ≤ 5 / 4 := by
      linarith [Real.sin_le_one ((1 / 4 : ℝ) * 1 / 2)]
    have hden_pos : 0 < 1 + (1 / 4 : ℝ) * Real.sin ((1 / 4 : ℝ) * 1 / 2) := by
      have hs : 0 ≤ Real.sin ((1 / 4 : ℝ) * 1 / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_gt_d2])
      linarith
    have hσ_gt : 2 / 5 <
        ODE.periodicConeSigma 1 0 (fun _ ↦ (1 / 40 : ℝ) / transformExp (3 / 2)) := by
      rw [hσ_eq, lt_div_iff₀ hden_pos]
      nlinarith
    let x : ℝ → ℝ := fun t ↦ (y t) ^ transformExp (3 / 2)
    have hx_ge : ∀ t, (1024 : ℝ) ≤ x t := fun t ↦ by
      have hy_low : ODE.periodicConeSigma 1 0 (fun _ ↦ (1 / 40 : ℝ) / transformExp (3 / 2)) *
          (10 ^ 8 : ℝ) ≤ y t :=
        (mul_le_mul_of_nonneg_left hy.2.1 (by linarith)).trans
          (sigma_mul_norm_le_apply_of_mem_posPeriodicCone one_pos hy.1 t)
      have hy_big : (32 : ℝ) ^ 5 ≤ y t := by
        have : (32 : ℝ) ^ 5 ≤ (2 / 5 : ℝ) * 10 ^ 8 := by norm_num
        nlinarith [hy_low, hσ_gt]
      have hpow : ((32 : ℝ) ^ 5) ^ (2 / 5 : ℝ) ≤ (y t) ^ (2 / 5 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hy_big (by norm_num)
      have hbase : ((32 : ℝ) ^ 5) ^ (2 / 5 : ℝ) = 1024 := by
        rw [show (32 : ℝ) ^ 5 = (32 : ℝ) ^ ((5 : ℕ) : ℝ) from by norm_cast,
          ← Real.rpow_mul (by norm_num), show ((5 : ℕ) : ℝ) * (2 / 5) = 2 by norm_num]
        norm_num
      dsimp only [x]
      rw [hα]
      linarith
    have hode_int : ∫ t in (0 : ℝ)..1,
        (iteratedDeriv 2 x t + (1 / 40 : ℝ) * x t) =
        ∫ t in (0 : ℝ)..1, (1 / (x t) ^ (3 / 2 : ℝ) + 1) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have h := hsol.2.2.2 t
      simpa [x] using h
    have hx_c2 : ContDiff ℝ 2 x := hsol.2.1
    have hderiv_int : ∫ t in (0 : ℝ)..1, iteratedDeriv 2 x t = 0 := by
      have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (deriv x) (iteratedDeriv 2 x t) t := fun t _ ↦ by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact (hx_c2.differentiable_deriv_two t).hasDerivAt
      have hcont : Continuous (iteratedDeriv 2 x) := hx_c2.continuous_iteratedDeriv 2 le_rfl
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 1)]
      have hper_d : deriv x 1 = deriv x 0 := by
        simpa using Function.Periodic.deriv hsol.1 0
      rw [hper_d, sub_self]
    have h_lhs : (1024 / 40 : ℝ) ≤
        ∫ t in (0 : ℝ)..1, (iteratedDeriv 2 x t + (1 / 40 : ℝ) * x t) := by
      have hc2_int : IntervalIntegrable (iteratedDeriv 2 x) MeasureTheory.volume 0 1 :=
        (hx_c2.continuous_iteratedDeriv 2 le_rfl).intervalIntegrable 0 1
      have hqx_int : IntervalIntegrable (fun t ↦ (1 / 40 : ℝ) * x t) MeasureTheory.volume 0 1 :=
        (continuous_const.mul hx_c2.continuous).intervalIntegrable 0 1
      rw [intervalIntegral.integral_add hc2_int hqx_int, hderiv_int, zero_add]
      calc (1024 / 40 : ℝ) = ∫ _ in (0 : ℝ)..1, (1024 / 40 : ℝ) := by
            simp [intervalIntegral.integral_const]
        _ ≤ ∫ t in (0 : ℝ)..1, (1 / 40 : ℝ) * x t :=
            intervalIntegral.integral_mono_on zero_le_one
              (continuous_const.intervalIntegrable 0 1) hqx_int fun t _ ↦ by linarith [hx_ge t]
    have h_rhs : ∫ t in (0 : ℝ)..1, (1 / (x t) ^ (3 / 2 : ℝ) + 1) ≤ 2 := by
      have hrhs_cont : Continuous fun t ↦ (1 : ℝ) / (x t) ^ (3 / 2 : ℝ) + 1 := by
        refine Continuous.add (continuous_const.div ?_ fun t ↦ ?_) continuous_const
        · exact continuous_iff_continuousAt.mpr fun t ↦
            hx_c2.continuous.continuousAt.rpow_const (Or.inl (by linarith [hx_ge t]))
        · exact (Real.rpow_pos_of_pos (by linarith [hx_ge t]) _).ne'
      calc ∫ t in (0 : ℝ)..1, (1 / (x t) ^ (3 / 2 : ℝ) + 1)
          ≤ ∫ _ in (0 : ℝ)..1, (2 : ℝ) :=
            intervalIntegral.integral_mono_on zero_le_one (hrhs_cont.intervalIntegrable 0 1)
              (continuous_const.intervalIntegrable 0 1) fun t _ ↦ by
                have hx1 : 1 ≤ x t := by linarith [hx_ge t]
                have hpow1 : 1 ≤ (x t) ^ (3 / 2 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
                have hdiv : 1 / (x t) ^ (3 / 2 : ℝ) ≤ 1 := div_le_one_of_le₀ hpow1 (by positivity)
                linarith
        _ = 2 := by simp [intervalIntegral.integral_const]
    linarith

end Papers.arxiv_2204_03908

end
