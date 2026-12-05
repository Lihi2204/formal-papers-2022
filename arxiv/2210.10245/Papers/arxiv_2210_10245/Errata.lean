/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihua Wang, "A potential system with
   infinitely many critical periods", arXiv:2210.10245v2, https://arxiv.org/abs/2210.10245v2.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_10245.GlobalCenter
public import Papers.arxiv_2210_10245.GlobalParamThreshold
public import Papers.arxiv_2210_10245.NilpotentAsymptotics

import PaperLib.Analysis.RadonTransform.AbelBetaKernel
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Parameter-Range and Pole-Order Clarifications for `x' = -y, y' = x + λ sin x`

Formal counterexamples and boundary clarifications for the planar potential system
`x' = -y, y' = x + λ sin x` in `main.tex` (`arXiv:2210.10245v2`,
lines 114–130, 155–187, and 303–311):

1. **Isochronous boundary `λ = 0`**:
   Inside both `[-1, λ_m)` and `[-1, 4.603338849)` (`main.tex`, lines 120, 155–158, 165–166),
   the parameter `λ = 0` gives the linear harmonic oscillator `x' = -y, y' = x`, a global even
   center with constant period `T(h, 0) = 2π` for all `h > 0`. Consequently `T'(h, 0) = 0`
   identically on `(0, +∞)`, so no energy level is an isolated zero of `T'` or a strict local
   extremum of `T`, and `Theorem \ref{MRT}` requires `λ ≠ 0`.
2. **Upper-endpoint rounding overshoot `λ = 4.6033388489 ∈ [-1, 4.603338849)`**:
   In `main.tex` lines 115, 165–166, and 187, the printed upper bound `4.603338849` slightly
   exceeds the exact threshold `λ_m = -x_0 / sin x_0 < 4.6033388489` (where `tan x_0 = x_0` in
   `(π, 3π / 2)`). Consequently `λ = 4.6033388489 ∈ [-1, 4.603338849)` already satisfies
   `g_λ(x_0) < 0`, fails `IsGlobalPotentialParam` and `IsGlobalEvenCenter`, has maximal period
   annulus strictly smaller than `ℝ²`, and fails strict monotonicity of `G_λ` on `[0, +∞)`.
   The sharp global-center locus is `[-1, λ_m)` (lines 184–187), and `\eqref{GJTHK}`
   (lines 303–311) likewise requires `λ < λ_m` rather than `λ ∈ [0, +∞)`.
3. **Direct refutation of unguarded `Theorem \ref{MRT}`**:
   Refutes the unguarded universal claims of `Theorem \ref{MRT}` (`main.tex`, lines 155–158) over
   both `[-1, λ_m)` (missing `λ ≠ 0`, witnessed at `λ = 0`) and `[-1, 4.603338849)` (missing
   `λ ≠ 0` and rounding overshoot, witnessed at `λ = 0` and `λ = 4.6033388489`).
4. **Nilpotent pole order at `λ = -1`**:
   In `Lemma \ref{PHDPH}` (`main.tex`, lines 176–178), `T(0⁺) = +∞` and `T'(0⁺) = -∞` hold,
   while `T(h) = O(h^(-1/4))` gives `h * T(h) → 0` as `h → 0⁺`, so `h * T(h)` cannot tend to any
   nonzero limit `L ≠ 0` (the phrasing "pole of order one" reflects the nilpotent center order
   rather than a meromorphic simple pole in `h`).

## Main declarations

* `Papers.arxiv_2210_10245.erratum_zero_param_isochronous`
* `Papers.arxiv_2210_10245.erratum_literal_overshoot_not_global_center`
* `Papers.arxiv_2210_10245.erratum_main_theorem_unguarded_false`
* `Papers.arxiv_2210_10245.erratum_nilpotent_not_meromorphic_pole_order_one`

## Source correspondence

- Compiled source `main.tex` (`arXiv:2210.10245v2`):
  - Lines 114–130 (`\eqref{SP}`): printed parameter range `λ ∈ [-1, 4.603338849)` and center
    classification.
  - Lines 155–158 (`Theorem \ref{MRT}`): infinitely many critical periods without `λ ≠ 0`.
  - Lines 164–187 (`Lemma \ref{PHDPH}`): exact threshold `λ_m = -x_0 / sin x_0`, printed decimal
    `4.603338849`, and nilpotent singularity behavior at `λ = -1` (lines 176–178).
  - Lines 303–311 (`\eqref{GJTHK}`): period integral at `h_k = G(2kπ)`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2210_10245

private lemma turningPoint_potentialSystemEnergy_zero {h : ℝ} (hh : 0 < h) :
    turningPoint (potentialSystemEnergy 0) h = Real.sqrt (2 * h) := by
  have hparam : IsGlobalPotentialParam 0 :=
    isGlobalPotentialParam_of_mem_Icc ⟨by norm_num, by norm_num⟩
  have hc := isGlobalEvenCenter_potentialSystem hparam
  set r := Real.sqrt (2 * h)
  have hr : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hGr : potentialSystemEnergy 0 r = h := by
    rw [potentialSystemEnergy_apply]
    have hsq : r ^ 2 = 2 * h := Real.sq_sqrt (by linarith)
    linarith
  calc
    turningPoint (potentialSystemEnergy 0) h
        = turningPoint (potentialSystemEnergy 0) (potentialSystemEnergy 0 r) := by rw [hGr]
    _ = r := turningPoint_eq_of_eq hc hr

private lemma evenCenterPeriod_potentialSystemEnergy_zero {h : ℝ} (hh : 0 < h) :
    evenCenterPeriod (potentialSystemEnergy 0) h = 2 * Real.pi := by
  have hparam : IsGlobalPotentialParam 0 :=
    isGlobalPotentialParam_of_mem_Icc ⟨by norm_num, by norm_num⟩
  have hc := isGlobalEvenCenter_potentialSystem hparam
  set r := Real.sqrt (2 * h)
  have hr : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hsq : r ^ 2 = 2 * h := Real.sq_sqrt (by linarith)
  rw [evenCenterPeriod_eq_two_sqrt_two_mul_integral hc hh,
    turningPoint_potentialSystemEnergy_zero hh]
  have hcongr :
      (∫ x in (0 : ℝ)..r, (Real.sqrt (h - potentialSystemEnergy 0 x))⁻¹) =
        Real.sqrt 2 * ∫ x in (0 : ℝ)..r, (Real.sqrt (r ^ 2 - x ^ 2))⁻¹ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hr.le] at hx
    have hnonneg : 0 ≤ r ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2]
    rw [potentialSystemEnergy_apply]
    have hsub : h - (x ^ 2 / 2 + 0 * (1 - Real.cos x)) = (r ^ 2 - x ^ 2) / 2 := by linarith
    rw [hsub, Real.sqrt_div hnonneg, inv_div, div_eq_mul_inv]
  rw [hcongr, MeasureTheory.integral_inv_sqrt_sub_sq hr]
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
  calc
    2 * Real.sqrt 2 * (Real.sqrt 2 * (Real.pi / 2))
        = (Real.sqrt 2 * Real.sqrt 2) * Real.pi := by ring
    _ = 2 * Real.pi := by rw [hsq2]

private lemma deriv_evenCenterPeriod_potentialSystemEnergy_zero {h : ℝ} (hh : 0 < h) :
    deriv (evenCenterPeriod (potentialSystemEnergy 0)) h = 0 := by
  have hev : evenCenterPeriod (potentialSystemEnergy 0) =ᶠ[𝓝 h] fun _ : ℝ ↦ 2 * Real.pi :=
    Filter.Eventually.mono (Ioi_mem_nhds hh) fun E hE ↦
      evenCenterPeriod_potentialSystemEnergy_zero hE
  rw [hev.deriv_eq, deriv_const]

/-- Isochronous boundary clarification at `λ = 0` inside both `[-1, λ_m)` and
`[-1, 4.603338849)` (`arXiv:2210.10245v2`, `main.tex`, lines 114–130, 155–158, 165–166):
`x' = -y, y' = x` defines a global even center with constant period `2π` on `(0, +∞)`, so
`T'(h) = 0` everywhere and no energy `h > 0` is an isolated critical period or a strict local
extremum of `T`. -/
theorem erratum_zero_param_isochronous :
    (0 : ℝ) ∈ Set.Ico (-1 : ℝ) criticalGlobalParam ∧
    (0 : ℝ) ∈ Set.Ico (-1 : ℝ) (4.603338849 : ℝ) ∧
    IsGlobalPotentialParam 0 ∧
    IsGlobalEvenCenter (potentialSystemForce 0) (potentialSystemEnergy 0) ∧
    ∀ h : ℝ, 0 < h →
      turningPoint (potentialSystemEnergy 0) h = Real.sqrt (2 * h) ∧
      evenCenterPeriod (potentialSystemEnergy 0) h = 2 * Real.pi ∧
      deriv (evenCenterPeriod (potentialSystemEnergy 0)) h = 0 ∧
      ¬ IsCriticalPeriod (evenCenterPeriod (potentialSystemEnergy 0)) h ∧
      ¬ IsStrictLocalMinPeriod (evenCenterPeriod (potentialSystemEnergy 0)) h ∧
      ¬ IsStrictLocalMaxPeriod (evenCenterPeriod (potentialSystemEnergy 0)) h := by
  have hparam : IsGlobalPotentialParam 0 :=
    isGlobalPotentialParam_of_mem_Icc ⟨by norm_num, by norm_num⟩
  refine ⟨⟨by norm_num, zero_lt_one.trans one_lt_criticalGlobalParam⟩,
    ⟨by norm_num, by norm_num⟩, hparam, isGlobalEvenCenter_potentialSystem hparam, fun h hh ↦ ?_⟩
  have hT_eq : evenCenterPeriod (potentialSystemEnergy 0) h = 2 * Real.pi :=
    evenCenterPeriod_potentialSystemEnergy_zero hh
  have hev_nhds : ∀ᶠ E in 𝓝[≠] h, E ∈ Ioi (0 : ℝ) :=
    nhdsWithin_le_nhds (Ioi_mem_nhds hh)
  refine ⟨turningPoint_potentialSystemEnergy_zero hh, hT_eq,
    deriv_evenCenterPeriod_potentialSystemEnergy_zero hh, ?_, ?_, ?_⟩
  · rintro ⟨_, _, hne⟩
    have hzero : ∀ᶠ E in 𝓝[≠] h, deriv (evenCenterPeriod (potentialSystemEnergy 0)) E = 0 :=
      hev_nhds.mono fun E hE ↦ deriv_evenCenterPeriod_potentialSystemEnergy_zero hE
    obtain ⟨E, hE_ne, hE_zero⟩ := (hne.and hzero).exists
    exact hE_ne hE_zero
  · rintro ⟨_, hmin⟩
    have hconst : ∀ᶠ E in 𝓝[≠] h, evenCenterPeriod (potentialSystemEnergy 0) E = 2 * Real.pi :=
      hev_nhds.mono fun E hE ↦ evenCenterPeriod_potentialSystemEnergy_zero hE
    obtain ⟨E, hlt, heq⟩ := (hmin.and hconst).exists
    linarith
  · rintro ⟨_, hmax⟩
    have hconst : ∀ᶠ E in 𝓝[≠] h, evenCenterPeriod (potentialSystemEnergy 0) E = 2 * Real.pi :=
      hev_nhds.mono fun E hE ↦ evenCenterPeriod_potentialSystemEnergy_zero hE
    obtain ⟨E, hlt, heq⟩ := (hmax.and hconst).exists
    linarith

/-- Upper-endpoint rounding overshoot counterexample (`arXiv:2210.10245v2`, `main.tex`, lines 115,
120, 165–166, 187, and 303–311): the printed upper endpoint `4.603338849` slightly exceeds the
exact threshold `λ_m = -x_0 / sin x_0 < 4.6033388489`, so `λ = 4.6033388489 ∈ [-1, 4.603338849)`
satisfies `g_λ(x_0) < 0`, fails `IsGlobalPotentialParam` and `IsGlobalEvenCenter`, has maximal
period annulus strictly smaller than `ℝ²`, and fails `StrictMonoOn` for `G_λ` on `[0, +∞)`. -/
theorem erratum_literal_overshoot_not_global_center :
    (4.6033388489 : ℝ) ∈ Set.Ico (-1 : ℝ) (4.603338849 : ℝ) ∧
    potentialSystemForce (4.6033388489 : ℝ) criticalGlobalPoint < 0 ∧
    ¬ IsGlobalPotentialParam (4.6033388489 : ℝ) ∧
    ¬ IsGlobalEvenCenter (potentialSystemForce (4.6033388489 : ℝ))
      (potentialSystemEnergy (4.6033388489 : ℝ)) ∧
    Dynamics.periodAnnulus (potentialPlanarVec (potentialSystemForce (4.6033388489 : ℝ)))
      Set.univ (0, 0) ≠ Set.univ ∧
    ¬ StrictMonoOn (potentialSystemEnergy (4.6033388489 : ℝ)) (Set.Ici 0) := by
  have hmem : (4.6033388489 : ℝ) ∈ Set.Ico (-1 : ℝ) (4.603338849 : ℝ) :=
    ⟨by norm_num, by norm_num⟩
  have hforce : potentialSystemForce (4.6033388489 : ℝ) criticalGlobalPoint < 0 := by
    have h0 := potentialSystemForce_criticalGlobalParam_criticalGlobalPoint
    have hlt := criticalGlobalParam_bounds.2
    have hsin := sin_criticalGlobalPoint_neg
    rw [potentialSystemForce_apply] at h0 ⊢
    nlinarith
  have hnot_param : ¬ IsGlobalPotentialParam (4.6033388489 : ℝ) :=
    not_isGlobalPotentialParam_literal_overshoot
  have hnot_center :
      ¬ IsGlobalEvenCenter (potentialSystemForce (4.6033388489 : ℝ))
        (potentialSystemEnergy (4.6033388489 : ℝ)) := by
    intro hc
    exact hnot_param hc.force_pos
  have hpa_ne :
      Dynamics.periodAnnulus (potentialPlanarVec (potentialSystemForce (4.6033388489 : ℝ)))
        Set.univ (0, 0) ≠ Set.univ := by
    intro hpa
    have hc_local :
        Dynamics.IsPlanarCenter
          (potentialPlanarVec (potentialSystemForce (4.6033388489 : ℝ))) Set.univ (0, 0) :=
      (Dynamics.isNonDegeneratePlanarCenter_iff.mp
        (isNonDegeneratePlanarCenter_potentialSystem (by norm_num))).1
    exact hnot_param
      ((isPlanarCenter_potentialSystem_iff (4.6033388489 : ℝ)).mpr ⟨hc_local, hpa⟩)
  refine ⟨hmem, hforce, hnot_param, hnot_center, hpa_ne, fun hmono ↦ ?_⟩
  have hx₀_pos : 0 < criticalGlobalPoint := lt_trans Real.pi_pos criticalGlobalPoint_mem_Ioo.1
  have hderiv :
      HasDerivAt (potentialSystemEnergy (4.6033388489 : ℝ))
        (potentialSystemForce (4.6033388489 : ℝ) criticalGlobalPoint) criticalGlobalPoint :=
    hasDerivAt_potentialSystemEnergy (4.6033388489 : ℝ) criticalGlobalPoint
  have hev :
      ∀ᶠ y in 𝓝[≠] criticalGlobalPoint,
        slope (potentialSystemEnergy (4.6033388489 : ℝ)) criticalGlobalPoint y < 0 :=
    (tendsto_order.mp (hasDerivAt_iff_tendsto_slope.mp hderiv)).2 0 hforce
  have hev_gt :
      ∀ᶠ y in 𝓝[>] criticalGlobalPoint,
        slope (potentialSystemEnergy (4.6033388489 : ℝ)) criticalGlobalPoint y < 0 :=
    nhdsWithin_mono criticalGlobalPoint (fun _ hy ↦ ne_of_gt hy) hev
  have hmem_gt : ∀ᶠ y in 𝓝[>] criticalGlobalPoint, criticalGlobalPoint < y :=
    self_mem_nhdsWithin
  obtain ⟨y, hy_gt, hy_slope⟩ := (hmem_gt.and hev_gt).exists
  have hy_sub_pos : 0 < y - criticalGlobalPoint := sub_pos.mpr hy_gt
  rw [slope_def_field, div_lt_iff₀ hy_sub_pos, zero_mul, sub_lt_zero] at hy_slope
  have hlt := hmono (Set.mem_Ici.mpr hx₀_pos.le)
    (Set.mem_Ici.mpr (hx₀_pos.trans hy_gt).le) hy_gt
  linarith

/-- Direct refutation of the unguarded statement of `Theorem \ref{MRT}` (`arXiv:2210.10245v2`,
`main.tex`, lines 114–130 and 155–158) over both `[-1, λ_m)` (missing `λ ≠ 0`, witnessed at
`λ = 0`) and `[-1, 4.603338849)` (missing `λ ≠ 0` and rounding overshoot at
`λ = 4.6033388489`). -/
theorem erratum_main_theorem_unguarded_false :
    (¬ ∀ lam ∈ Set.Ico (-1 : ℝ) criticalGlobalParam,
      {h : ℝ | IsCriticalPeriod (evenCenterPeriod (potentialSystemEnergy lam)) h}.Infinite) ∧
    (¬ ∀ lam ∈ Set.Ico (-1 : ℝ) (4.603338849 : ℝ),
      {h : ℝ | IsCriticalPeriod (evenCenterPeriod (potentialSystemEnergy lam)) h}.Infinite) ∧
    (¬ ∀ lam ∈ Set.Ico (-1 : ℝ) (4.603338849 : ℝ),
      IsGlobalEvenCenter (potentialSystemForce lam) (potentialSystemEnergy lam)) ∧
    (¬ ∀ lam ∈ Set.Ico (-1 : ℝ) (4.603338849 : ℝ),
      Dynamics.periodAnnulus (potentialPlanarVec (potentialSystemForce lam)) Set.univ
        (0, 0) = Set.univ) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨h0, hh0⟩ := (h 0 erratum_zero_param_isochronous.1).nonempty
    exact (erratum_zero_param_isochronous.2.2.2.2 h0 hh0.1).2.2.2.1 hh0
  · obtain ⟨h0, hh0⟩ := (h 0 erratum_zero_param_isochronous.2.1).nonempty
    exact (erratum_zero_param_isochronous.2.2.2.2 h0 hh0.1).2.2.2.1 hh0
  · exact erratum_literal_overshoot_not_global_center.2.2.2.1
      (h 4.6033388489 erratum_literal_overshoot_not_global_center.1)
  · exact erratum_literal_overshoot_not_global_center.2.2.2.2.1
      (h 4.6033388489 erratum_literal_overshoot_not_global_center.1)

/-- Clarification of the pole-order-`1` wording in `Lemma \ref{PHDPH}` (`arXiv:2210.10245v2`,
`main.tex`, lines 176–178) at the nilpotent center `λ = -1`: although `T(0⁺) = +∞` and
`T'(0⁺) = -∞`, the `T(h) = O(h^(-1/4))` bound implies `h * T(h) → 0` as `h → 0⁺`, so `h * T(h)`
cannot converge to any nonzero limit `L ≠ 0`. -/
theorem erratum_nilpotent_not_meromorphic_pole_order_one :
    Tendsto (fun h : ℝ ↦ h * evenCenterPeriod (potentialSystemEnergy (-1)) h)
      (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    ¬ ∃ L : ℝ, L ≠ 0 ∧
      Tendsto (fun h : ℝ ↦ h * evenCenterPeriod (potentialSystemEnergy (-1)) h)
        (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  refine ⟨tendsto_mul_evenCenterPeriod_potentialSystem_neg_one_zero, ?_⟩
  rintro ⟨L, hL_ne, hL_lim⟩
  exact hL_ne (tendsto_nhds_unique hL_lim tendsto_mul_evenCenterPeriod_potentialSystem_neg_one_zero)

end Papers.arxiv_2210_10245
