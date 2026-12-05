/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weijie Zhang, Yulong Xing, Eirik Endeve,
   "Energy conserving and well-balanced discontinuous Galerkin methods for the Euler-Poisson
   equations in spherical symmetry", arXiv:2205.04448 (staged 2022-05-09 snapshot;
   arxiv_metadata.json absent), https://arxiv.org/abs/2205.04448, DOI:
   https://doi.org/10.1093/mnras/stac1257. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04448.DiscretePoisson

/-!
# HLLC Numerical Flux and Standard Semi-Discrete DG Scheme

This module formalizes §3.3 of Zhang, Xing, and Endeve, *Energy conserving and well-balanced
discontinuous Galerkin methods for the Euler–Poisson equations in spherical symmetry*,
`arXiv:2205.04448` (staged 2022-05-09 snapshot; `mnras_body.tex`), building on
`Papers.arxiv_2205_04448.DiscretePoisson`:
* **HLLC flux (`eq:hllc`) & standard semi-discrete DG scheme (§3.3, `eq:scheme0`,
  `eq:source-term-standard`)**: wave-speed ordering, Toro star states, branch consistency,
  hydrostatic evaluation, reflecting BC, HLLC star-state errata disproof, and standard DG scheme.

## Main declarations

All declarations reside in `Papers.arxiv_2205_04448`:
* `hllcLeftSpeed`, `hllcRightSpeed`, `hllcStarDenom`, `hllcStarSpeed`, `hllcStarDenom_neg`,
  `hllcLeftSpeed_lt_hllcStarSpeed`, `hllcStarSpeed_lt_hllcRightSpeed`, `hllcStarStateLeft`,
  `hllcStarStateRight`, `hllcFlux`, `hllcFlux_self`, `hllcFlux_hydrostaticState`,
  `reflectEulerState`, `hllcStarSpeed_reflectEulerState`, `hllcFlux_zero_of_starSpeed_zero`,
  `hllcStarStateLeftPaper`, `hllcStarStateRightPaper`, `hllc_paper_branch_mismatch_at_zero_star`,
  `dgFluxCell`, `standardInterfaceFlux`, `standardSourceCell`, `SatisfiesStandardSemiDiscreteDG`.

## Source correspondence

* §3.3 (`eq:scheme0`, `eq:source-term-standard`, `eq:hllc`): `hllcLeftSpeed`, `hllcRightSpeed`,
  `hllcStarSpeed`, `hllcStarStateLeft`, `hllcStarStateRight`, `hllcFlux`, `dgFluxCell`,
  `standardInterfaceFlux`, `standardSourceCell`, `SatisfiesStandardSemiDiscreteDG`.

## Formalization Notes

* In §3.3 (`eq:hllc`, `mnras_body.tex` l. 302), $\boldsymbol{u}_*^\pm$ prints
  $S^* - p_h^\pm / (\rho_h^\pm (S^\pm - u_h^\pm))$ instead of Toro's $+$, breaking
  Rankine–Hugoniot energy flux continuity across $S^* = 0$
  (`hllc_paper_branch_mismatch_at_zero_star`). Line 297 prints
  $\boldsymbol{u}_*^+, \boldsymbol{u}_*^+$ for $\boldsymbol{u}_*^-, \boldsymbol{u}_*^+$.
-/

@[expose] public section

namespace Papers.arxiv_2205_04448

open Filter MeasureTheory Set NumericalAnalysis.DiscontinuousGalerkin
open scoped Polynomial Matrix Topology Interval

private lemma fin3_ext {u v : Fin 3 → ℝ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) :
    u = v := by
  ext i; fin_cases i <;> assumption

/-! ### §3.3 HLLC numerical flux and standard semi-discrete DG scheme -/

section HLLCFluxAndStandardDG

/-- Left acoustic wave speed estimate `S⁻ = min(u⁻ - c⁻, u⁺ - c⁺)`. -/
noncomputable def hllcLeftSpeed (γ : ℝ) (U_L U_R : Fin 3 → ℝ) : ℝ :=
  min (stateVelocity U_L - soundSpeed γ U_L) (stateVelocity U_R - soundSpeed γ U_R)
lemma hllcLeftSpeed_def (γ : ℝ) (U_L U_R : Fin 3 → ℝ) : hllcLeftSpeed γ U_L U_R =
    min (stateVelocity U_L - soundSpeed γ U_L) (stateVelocity U_R - soundSpeed γ U_R) := rfl

/-- Right acoustic wave speed estimate `S⁺ = max(u⁻ + c⁻, u⁺ + c⁺)`. -/
noncomputable def hllcRightSpeed (γ : ℝ) (U_L U_R : Fin 3 → ℝ) : ℝ :=
  max (stateVelocity U_L + soundSpeed γ U_L) (stateVelocity U_R + soundSpeed γ U_R)
lemma hllcRightSpeed_def (γ : ℝ) (U_L U_R : Fin 3 → ℝ) : hllcRightSpeed γ U_L U_R =
    max (stateVelocity U_L + soundSpeed γ U_L) (stateVelocity U_R + soundSpeed γ U_R) := rfl

/-- Denominator `ρ⁻ (S⁻ - u⁻) - ρ⁺ (S⁺ - u⁺)` in the HLLC contact wave speed `S*`. -/
noncomputable def hllcStarDenom (γ : ℝ) (U_L U_R : Fin 3 → ℝ) : ℝ :=
  U_L 0 * (hllcLeftSpeed γ U_L U_R - stateVelocity U_L) -
    U_R 0 * (hllcRightSpeed γ U_L U_R - stateVelocity U_R)
lemma hllcStarDenom_def (γ : ℝ) (U_L U_R : Fin 3 → ℝ) : hllcStarDenom γ U_L U_R =
    U_L 0 * (hllcLeftSpeed γ U_L U_R - stateVelocity U_L) -
      U_R 0 * (hllcRightSpeed γ U_L U_R - stateVelocity U_R) := rfl

/-- Contact wave speed estimate `S*` for the HLLC Riemann solver. -/
noncomputable def hllcStarSpeed (γ : ℝ) (U_L U_R : Fin 3 → ℝ) : ℝ :=
  (statePressure γ U_R - statePressure γ U_L +
      U_L 0 * stateVelocity U_L * (hllcLeftSpeed γ U_L U_R - stateVelocity U_L) -
      U_R 0 * stateVelocity U_R * (hllcRightSpeed γ U_L U_R - stateVelocity U_R)) /
    hllcStarDenom γ U_L U_R
lemma hllcStarSpeed_def (γ : ℝ) (U_L U_R : Fin 3 → ℝ) : hllcStarSpeed γ U_L U_R =
    (statePressure γ U_R - statePressure γ U_L +
        U_L 0 * stateVelocity U_L * (hllcLeftSpeed γ U_L U_R - stateVelocity U_L) -
        U_R 0 * stateVelocity U_R * (hllcRightSpeed γ U_L U_R - stateVelocity U_R)) /
      hllcStarDenom γ U_L U_R := rfl

/-- For a physical left state, the left HLLC wave speed is strictly below `stateVelocity U_L`. -/
theorem hllcLeftSpeed_lt_velocity_left {γ : ℝ} {U_L U_R : Fin 3 → ℝ}
    (hL : IsPhysicalEulerState γ U_L) : hllcLeftSpeed γ U_L U_R < stateVelocity U_L :=
  (min_le_left _ _).trans_lt (by linarith [soundSpeed_pos hL])
/-- For a physical right state, the right HLLC wave speed strictly exceeds `stateVelocity U_R`. -/
theorem velocity_right_lt_hllcRightSpeed {γ : ℝ} {U_L U_R : Fin 3 → ℝ}
    (hR : IsPhysicalEulerState γ U_R) : stateVelocity U_R < hllcRightSpeed γ U_L U_R :=
  (le_max_right _ _).trans_lt' (by linarith [soundSpeed_pos hR])

/-- For physical left and right states, the HLLC contact-speed denominator is strictly negative. -/
theorem hllcStarDenom_neg {γ : ℝ} {U_L U_R : Fin 3 → ℝ}
    (hL : IsPhysicalEulerState γ U_L) (hR : IsPhysicalEulerState γ U_R) :
    hllcStarDenom γ U_L U_R < 0 := by
  have ht1 : U_L 0 * (hllcLeftSpeed γ U_L U_R - stateVelocity U_L) < 0 :=
    mul_neg_of_pos_of_neg hL.2.1 (sub_neg.mpr (hllcLeftSpeed_lt_velocity_left hL))
  have ht2 : 0 < U_R 0 * (hllcRightSpeed γ U_L U_R - stateVelocity U_R) :=
    mul_pos hR.2.1 (sub_pos.mpr (velocity_right_lt_hllcRightSpeed hR))
  rw [hllcStarDenom_def]; linarith

private lemma sq_soundSpeed_mul_density {γ : ℝ} {U : Fin 3 → ℝ} (hU : IsPhysicalEulerState γ U) :
    U 0 * (soundSpeed γ U) ^ 2 = γ * statePressure γ U := by
  rw [soundSpeed_def, Real.sq_sqrt (div_nonneg (mul_nonneg (by linarith [hU.1]) hU.2.2.le)
    hU.2.1.le)]; field_simp [hU.2.1.ne']

private lemma hllc_diff_pos {γ : ℝ} {U₁ U₂ : Fin 3 → ℝ} (h₁ : IsPhysicalEulerState γ U₁)
    (h₂ : IsPhysicalEulerState γ U₂) {a b c : ℝ}
    (ha : soundSpeed γ U₁ ≤ a) (hb : soundSpeed γ U₂ ≤ b) (hc : soundSpeed γ U₂ ≤ c) :
    0 < (statePressure γ U₁ + U₁ 0 * a ^ 2) - statePressure γ U₂ + U₂ 0 * b * c := by
  have hsq1 : γ * statePressure γ U₁ ≤ U₁ 0 * a ^ 2 := by
    calc γ * statePressure γ U₁ = U₁ 0 * (soundSpeed γ U₁) ^ 2 :=
          (sq_soundSpeed_mul_density h₁).symm
      _ ≤ U₁ 0 * a ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith [soundSpeed_pos h₁]) h₁.2.1.le
  have hsq2 : γ * statePressure γ U₂ ≤ U₂ 0 * b * c := by
    calc γ * statePressure γ U₂ = U₂ 0 * (soundSpeed γ U₂) ^ 2 :=
          (sq_soundSpeed_mul_density h₂).symm
      _ ≤ U₂ 0 * (b * c) := mul_le_mul_of_nonneg_left (by nlinarith [soundSpeed_pos h₂]) h₂.2.1.le
      _ = U₂ 0 * b * c := by ring
  have hpos1 : 0 < statePressure γ U₁ + γ * statePressure γ U₁ :=
    add_pos h₁.2.2 (mul_pos (by linarith [h₁.1]) h₁.2.2)
  have hpos2 : 0 < (γ - 1) * statePressure γ U₂ := mul_pos (by linarith [h₂.1]) h₂.2.2
  linarith

/-- For physical left and right states, `S⁻ < S*`. -/
theorem hllcLeftSpeed_lt_hllcStarSpeed {γ : ℝ} {U_L U_R : Fin 3 → ℝ}
    (hL : IsPhysicalEulerState γ U_L) (hR : IsPhysicalEulerState γ U_R) :
    hllcLeftSpeed γ U_L U_R < hllcStarSpeed γ U_L U_R := by
  have hdenom := hllcStarDenom_neg hL hR
  have hcL : soundSpeed γ U_L ≤ stateVelocity U_L - hllcLeftSpeed γ U_L U_R := by
    linarith [show hllcLeftSpeed γ U_L U_R ≤ _ from min_le_left _ _]
  have hcR1 : soundSpeed γ U_R ≤ stateVelocity U_R - hllcLeftSpeed γ U_L U_R := by
    linarith [show hllcLeftSpeed γ U_L U_R ≤ _ from min_le_right _ _]
  have hcR2 : soundSpeed γ U_R ≤ hllcRightSpeed γ U_L U_R - stateVelocity U_R := by
    linarith [show _ ≤ hllcRightSpeed γ U_L U_R from le_max_right _ _]
  have hpos := hllc_diff_pos hL hR hcL hcR1 hcR2
  have hdiff : hllcLeftSpeed γ U_L U_R * hllcStarDenom γ U_L U_R -
        (statePressure γ U_R - statePressure γ U_L +
          U_L 0 * stateVelocity U_L * (hllcLeftSpeed γ U_L U_R - stateVelocity U_L) -
          U_R 0 * stateVelocity U_R * (hllcRightSpeed γ U_L U_R - stateVelocity U_R)) =
      (statePressure γ U_L + U_L 0 * (stateVelocity U_L - hllcLeftSpeed γ U_L U_R) ^ 2) -
        statePressure γ U_R + U_R 0 * (stateVelocity U_R - hllcLeftSpeed γ U_L U_R) *
          (hllcRightSpeed γ U_L U_R - stateVelocity U_R) := by rw [hllcStarDenom_def]; ring
  rw [hllcStarSpeed_def, lt_div_iff_of_neg hdenom]; linarith

/-- For physical left and right states, `S* < S⁺`. -/
theorem hllcStarSpeed_lt_hllcRightSpeed {γ : ℝ} {U_L U_R : Fin 3 → ℝ}
    (hL : IsPhysicalEulerState γ U_L) (hR : IsPhysicalEulerState γ U_R) :
    hllcStarSpeed γ U_L U_R < hllcRightSpeed γ U_L U_R := by
  have hdenom := hllcStarDenom_neg hL hR
  have hcR : soundSpeed γ U_R ≤ hllcRightSpeed γ U_L U_R - stateVelocity U_R := by
    linarith [show _ ≤ hllcRightSpeed γ U_L U_R from le_max_right _ _]
  have hcL1 : soundSpeed γ U_L ≤ hllcRightSpeed γ U_L U_R - stateVelocity U_L := by
    linarith [show _ ≤ hllcRightSpeed γ U_L U_R from le_max_left _ _]
  have hcL2 : soundSpeed γ U_L ≤ stateVelocity U_L - hllcLeftSpeed γ U_L U_R := by
    linarith [show hllcLeftSpeed γ U_L U_R ≤ _ from min_le_left _ _]
  have hpos := hllc_diff_pos hR hL hcR hcL1 hcL2
  have hdiff : (statePressure γ U_R - statePressure γ U_L +
          U_L 0 * stateVelocity U_L * (hllcLeftSpeed γ U_L U_R - stateVelocity U_L) -
          U_R 0 * stateVelocity U_R * (hllcRightSpeed γ U_L U_R - stateVelocity U_R)) -
        hllcRightSpeed γ U_L U_R * hllcStarDenom γ U_L U_R =
      (statePressure γ U_R + U_R 0 * (hllcRightSpeed γ U_L U_R - stateVelocity U_R) ^ 2) -
        statePressure γ U_L + U_L 0 * (hllcRightSpeed γ U_L U_R - stateVelocity U_L) *
          (stateVelocity U_L - hllcLeftSpeed γ U_L U_R) := by rw [hllcStarDenom_def]; ring
  rw [hllcStarSpeed_def, div_lt_iff_of_neg hdenom]; linarith

/-- Toro's (2013) left HLLC intermediate state `u*⁻` (corrected `+` sign). -/
noncomputable def hllcStarStateLeft (γ : ℝ) (U_L U_R : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let S_L := hllcLeftSpeed γ U_L U_R; let S_star := hllcStarSpeed γ U_L U_R
  let u_L := stateVelocity U_L; let p_L := statePressure γ U_L
  let factor := U_L 0 * ((S_L - u_L) / (S_L - S_star))
  ![factor, factor * S_star,
    factor * (U_L 2 / U_L 0 + (S_star - u_L) * (S_star + p_L / (U_L 0 * (S_L - u_L))))]
lemma hllcStarStateLeft_def (γ : ℝ) (U_L U_R : Fin 3 → ℝ) : hllcStarStateLeft γ U_L U_R =
    let S_L := hllcLeftSpeed γ U_L U_R; let S_star := hllcStarSpeed γ U_L U_R
    let u_L := stateVelocity U_L; let p_L := statePressure γ U_L
    let factor := U_L 0 * ((S_L - u_L) / (S_L - S_star))
    ![factor, factor * S_star,
      factor * (U_L 2 / U_L 0 + (S_star - u_L) * (S_star + p_L / (U_L 0 * (S_L - u_L))))] := rfl

/-- Toro's (2013) right HLLC intermediate state `u*⁺` (corrected `+` sign). -/
noncomputable def hllcStarStateRight (γ : ℝ) (U_L U_R : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let S_R := hllcRightSpeed γ U_L U_R; let S_star := hllcStarSpeed γ U_L U_R
  let u_R := stateVelocity U_R; let p_R := statePressure γ U_R
  let factor := U_R 0 * ((S_R - u_R) / (S_R - S_star))
  ![factor, factor * S_star,
    factor * (U_R 2 / U_R 0 + (S_star - u_R) * (S_star + p_R / (U_R 0 * (S_R - u_R))))]
lemma hllcStarStateRight_def (γ : ℝ) (U_L U_R : Fin 3 → ℝ) : hllcStarStateRight γ U_L U_R =
    let S_R := hllcRightSpeed γ U_L U_R; let S_star := hllcStarSpeed γ U_L U_R
    let u_R := stateVelocity U_R; let p_R := statePressure γ U_R
    let factor := U_R 0 * ((S_R - u_R) / (S_R - S_star))
    ![factor, factor * S_star,
      factor * (U_R 2 / U_R 0 + (S_star - u_R) * (S_star + p_R / (U_R 0 * (S_R - u_R))))] := rfl

/-- HLLC numerical flux `f_hat(U_L, U_R)` for the ideal-gas Euler equations. -/
noncomputable def hllcFlux (γ : ℝ) (U_L U_R : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let S_L := hllcLeftSpeed γ U_L U_R; let S_R := hllcRightSpeed γ U_L U_R
  let S_star := hllcStarSpeed γ U_L U_R
  if 0 ≤ S_L then eulerFlux γ U_L
  else if 0 ≤ S_star then eulerFlux γ U_L + S_L • (hllcStarStateLeft γ U_L U_R - U_L)
  else if 0 ≤ S_R then eulerFlux γ U_R + S_R • (hllcStarStateRight γ U_L U_R - U_R)
  else eulerFlux γ U_R
lemma hllcFlux_def (γ : ℝ) (U_L U_R : Fin 3 → ℝ) : hllcFlux γ U_L U_R =
    let S_L := hllcLeftSpeed γ U_L U_R; let S_R := hllcRightSpeed γ U_L U_R
    let S_star := hllcStarSpeed γ U_L U_R
    if 0 ≤ S_L then eulerFlux γ U_L
    else if 0 ≤ S_star then eulerFlux γ U_L + S_L • (hllcStarStateLeft γ U_L U_R - U_L)
    else if 0 ≤ S_R then eulerFlux γ U_R + S_R • (hllcStarStateRight γ U_L U_R - U_R)
    else eulerFlux γ U_R := rfl

/-- Supersonic right-going branch (`0 ≤ S⁻`) of `hllcFlux`. -/
theorem hllcFlux_of_nonneg_left {γ : ℝ} {U_L U_R : Fin 3 → ℝ}
    (hS : 0 ≤ hllcLeftSpeed γ U_L U_R) : hllcFlux γ U_L U_R = eulerFlux γ U_L := by
  simp [hllcFlux_def, hS]
/-- Subsonic right-going contact branch (`S⁻ < 0 ≤ S*`) of `hllcFlux`. -/
theorem hllcFlux_of_nonneg_star {γ : ℝ} {U_L U_R : Fin 3 → ℝ}
    (hSL : hllcLeftSpeed γ U_L U_R < 0) (hStar : 0 ≤ hllcStarSpeed γ U_L U_R) :
    hllcFlux γ U_L U_R =
      eulerFlux γ U_L + hllcLeftSpeed γ U_L U_R • (hllcStarStateLeft γ U_L U_R - U_L) := by
  simp [hllcFlux_def, not_le.mpr hSL, hStar]
/-- Subsonic left-going contact branch (`S* < 0 ≤ S⁺`) of `hllcFlux` for physical states. -/
theorem hllcFlux_of_nonpos_star {γ : ℝ} {U_L U_R : Fin 3 → ℝ}
    (hStar : hllcStarSpeed γ U_L U_R < 0) (hSR : 0 ≤ hllcRightSpeed γ U_L U_R)
    (hL : IsPhysicalEulerState γ U_L) (hR : IsPhysicalEulerState γ U_R) :
    hllcFlux γ U_L U_R =
      eulerFlux γ U_R + hllcRightSpeed γ U_L U_R • (hllcStarStateRight γ U_L U_R - U_R) := by
  have hSL : hllcLeftSpeed γ U_L U_R < 0 := (hllcLeftSpeed_lt_hllcStarSpeed hL hR).trans hStar
  simp [hllcFlux_def, not_le.mpr hSL, not_le.mpr hStar, hSR]
/-- Supersonic left-going branch (`S⁺ < 0`) of `hllcFlux` for physical states. -/
theorem hllcFlux_of_nonpos_right {γ : ℝ} {U_L U_R : Fin 3 → ℝ}
    (hSR : hllcRightSpeed γ U_L U_R < 0)
    (hL : IsPhysicalEulerState γ U_L) (hR : IsPhysicalEulerState γ U_R) :
    hllcFlux γ U_L U_R = eulerFlux γ U_R := by
  have hStar : hllcStarSpeed γ U_L U_R < 0 := (hllcStarSpeed_lt_hllcRightSpeed hL hR).trans hSR
  have hSL : hllcLeftSpeed γ U_L U_R < 0 := (hllcLeftSpeed_lt_hllcStarSpeed hL hR).trans hStar
  simp [hllcFlux_def, not_le.mpr hSL, not_le.mpr hStar, not_le.mpr hSR]

private lemma hllc_star_flux_zero_star_left {γ : ℝ} {U U_R : Fin 3 → ℝ}
    (hU : IsPhysicalEulerState γ U) (hS : hllcLeftSpeed γ U U_R ≠ 0)
    (hSu : hllcLeftSpeed γ U U_R - stateVelocity U ≠ 0) (hstar : hllcStarSpeed γ U U_R = 0) :
    eulerFlux γ U + hllcLeftSpeed γ U U_R • (hllcStarStateLeft γ U U_R - U) =
      ![0, (U 1) ^ 2 / U 0 + statePressure γ U - hllcLeftSpeed γ U U_R * U 1, 0] := by
  have hρ : U 0 ≠ 0 := hU.2.1.ne'
  have hSu' : U 0 * hllcLeftSpeed γ U U_R - U 1 ≠ 0 := fun h0 ↦
    hSu (by simp [stateVelocity_def]; field_simp [hρ]; linarith)
  refine fin3_ext ?_ ?_ ?_ <;>
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, eulerFlux_apply_zero,
      eulerFlux_apply_one, eulerFlux_apply_two, hllcStarStateLeft_def, hstar, stateVelocity_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, sub_zero, zero_add, mul_zero, zero_sub]
  · field_simp [hS, hρ]; ring
  · ring
  · field_simp [hS, hρ, hSu']; ring

private lemma hllc_star_flux_zero_star_right {γ : ℝ} {U_L U : Fin 3 → ℝ}
    (hU : IsPhysicalEulerState γ U) (hS : hllcRightSpeed γ U_L U ≠ 0)
    (hSu : hllcRightSpeed γ U_L U - stateVelocity U ≠ 0) (hstar : hllcStarSpeed γ U_L U = 0) :
    eulerFlux γ U + hllcRightSpeed γ U_L U • (hllcStarStateRight γ U_L U - U) =
      ![0, (U 1) ^ 2 / U 0 + statePressure γ U - hllcRightSpeed γ U_L U * U 1, 0] := by
  have hρ : U 0 ≠ 0 := hU.2.1.ne'
  have hSu' : U 0 * hllcRightSpeed γ U_L U - U 1 ≠ 0 := fun h0 ↦
    hSu (by simp [stateVelocity_def]; field_simp [hρ]; linarith)
  refine fin3_ext ?_ ?_ ?_ <;>
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, eulerFlux_apply_zero,
      eulerFlux_apply_one, eulerFlux_apply_two, hllcStarStateRight_def, hstar, stateVelocity_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, sub_zero, zero_add, mul_zero, zero_sub]
  · field_simp [hS, hρ]; ring
  · ring
  · field_simp [hS, hρ, hSu']; ring

/-- Rankine–Hugoniot consistency of left and right HLLC star fluxes when `S* = 0`. -/
theorem hllcStarFlux_left_eq_right_of_starSpeed_zero {γ : ℝ} {U_L U_R : Fin 3 → ℝ}
    (hL : IsPhysicalEulerState γ U_L) (hR : IsPhysicalEulerState γ U_R)
    (hstar : hllcStarSpeed γ U_L U_R = 0) :
    eulerFlux γ U_L + hllcLeftSpeed γ U_L U_R • (hllcStarStateLeft γ U_L U_R - U_L) =
      eulerFlux γ U_R + hllcRightSpeed γ U_L U_R • (hllcStarStateRight γ U_L U_R - U_R) := by
  have hSL_ne : hllcLeftSpeed γ U_L U_R ≠ 0 := (hstar ▸ hllcLeftSpeed_lt_hllcStarSpeed hL hR).ne
  have hSR_ne : hllcRightSpeed γ U_L U_R ≠ 0 :=
    (hstar ▸ hllcStarSpeed_lt_hllcRightSpeed hL hR).ne'
  rw [hllc_star_flux_zero_star_left hL hSL_ne
      (sub_neg.mpr (hllcLeftSpeed_lt_velocity_left hL)).ne hstar,
    hllc_star_flux_zero_star_right hR hSR_ne
      (sub_pos.mpr (velocity_right_lt_hllcRightSpeed hR)).ne' hstar]
  have hnum0 : statePressure γ U_R - statePressure γ U_L +
      U_L 0 * stateVelocity U_L * (hllcLeftSpeed γ U_L U_R - stateVelocity U_L) -
      U_R 0 * stateVelocity U_R * (hllcRightSpeed γ U_L U_R - stateVelocity U_R) = 0 := by
    rw [hllcStarSpeed_def] at hstar
    exact (div_eq_zero_iff.mp hstar).resolve_right (hllcStarDenom_neg hL hR).ne
  simp only [stateVelocity_def] at hnum0
  refine fin3_ext rfl ?_ rfl
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  have hL_eq : (U_L 1) ^ 2 / U_L 0 + statePressure γ U_L - hllcLeftSpeed γ U_L U_R * U_L 1 =
      statePressure γ U_L - U_L 0 * (U_L 1 / U_L 0) *
        (hllcLeftSpeed γ U_L U_R - U_L 1 / U_L 0) := by field_simp [hL.2.1.ne']; ring
  have hR_eq : (U_R 1) ^ 2 / U_R 0 + statePressure γ U_R - hllcRightSpeed γ U_L U_R * U_R 1 =
      statePressure γ U_R - U_R 0 * (U_R 1 / U_R 0) *
        (hllcRightSpeed γ U_L U_R - U_R 1 / U_R 0) := by field_simp [hR.2.1.ne']; ring
  rw [hL_eq, hR_eq]; linarith

/-- Consistency of `hllcFlux` with `eulerFlux` on identical physical states. -/
theorem hllcFlux_self {γ : ℝ} {U : Fin 3 → ℝ} (hU : IsPhysicalEulerState γ U) :
    hllcFlux γ U U = eulerFlux γ U := by
  have hc := soundSpeed_pos hU
  have hSL : hllcLeftSpeed γ U U = stateVelocity U - soundSpeed γ U := min_self _
  have hSR : hllcRightSpeed γ U U = stateVelocity U + soundSpeed γ U := max_self _
  have hStar : hllcStarSpeed γ U U = stateVelocity U := by
    rw [hllcStarSpeed_def, div_eq_iff (hllcStarDenom_neg hU hU).ne, hllcStarDenom_def]; ring
  have hstar_L : hllcStarStateLeft γ U U = U := by
    have hSL_u : hllcLeftSpeed γ U U - stateVelocity U = -soundSpeed γ U := by linarith
    have hSL_S : hllcLeftSpeed γ U U - hllcStarSpeed γ U U = -soundSpeed γ U := by linarith
    have hc_ne : (-soundSpeed γ U) ≠ 0 := neg_ne_zero.mpr hc.ne'
    rw [hllcStarStateLeft_def]; dsimp only
    rw [hSL_u, hSL_S, div_self hc_ne, mul_one, hStar, sub_self, zero_mul, add_zero,
      stateVelocity_def]
    refine fin3_ext rfl ?_ ?_ <;> exact mul_div_cancel₀ _ hU.2.1.ne'
  have hstar_R : hllcStarStateRight γ U U = U := by
    have hSR_u : hllcRightSpeed γ U U - stateVelocity U = soundSpeed γ U := by linarith
    have hSR_S : hllcRightSpeed γ U U - hllcStarSpeed γ U U = soundSpeed γ U := by linarith
    rw [hllcStarStateRight_def]; dsimp only
    rw [hSR_u, hSR_S, div_self hc.ne', mul_one, hStar, sub_self, zero_mul, add_zero,
      stateVelocity_def]
    refine fin3_ext rfl ?_ ?_ <;> exact mul_div_cancel₀ _ hU.2.1.ne'
  dsimp only [hllcFlux]; split_ifs <;> simp [hstar_L, hstar_R]

/-- Exact hydrostatic evaluation of `hllcFlux` at `hydrostaticState` (`1 < γ`, `ρ > 0`, `p > 0`). -/
theorem hllcFlux_hydrostaticState {γ : ℝ} {ρd pd : ℝ → ℝ} {r : ℝ}
    (hγ : 1 < γ) (hρ : 0 < ρd r) (hp : 0 < pd r) :
    hllcFlux γ (hydrostaticState γ ρd pd r) (hydrostaticState γ ρd pd r) = ![0, pd r, 0] := by
  have hphys : IsPhysicalEulerState γ (hydrostaticState γ ρd pd r) := by
    refine ⟨hγ, hρ, ?_⟩
    rw [hydrostaticState_def, eulerState_def, statePressure_zero_momentum,
      mul_div_cancel₀ _ (sub_ne_zero.mpr hγ.ne')]; exact hp
  rw [hllcFlux_self hphys, eulerFlux_hydrostaticState hγ.ne']

/-- Reflecting ghost state operator `![U 0, -U 1, U 2]` used at `r = 0`. -/
def reflectEulerState (U : Fin 3 → ℝ) : Fin 3 → ℝ := ![U 0, -U 1, U 2]
lemma reflectEulerState_def (U : Fin 3 → ℝ) : reflectEulerState U = ![U 0, -U 1, U 2] := rfl
@[simp, grind =] lemma reflectEulerState_zero (U : Fin 3 → ℝ) : reflectEulerState U 0 = U 0 := rfl
@[simp, grind =] lemma reflectEulerState_one (U : Fin 3 → ℝ) : reflectEulerState U 1 = -U 1 := rfl
@[simp, grind =] lemma reflectEulerState_two (U : Fin 3 → ℝ) : reflectEulerState U 2 = U 2 := rfl

/-- Reflecting a physical Euler state preserves `IsPhysicalEulerState`. -/
theorem isPhysicalEulerState_reflectEulerState {γ : ℝ} {U : Fin 3 → ℝ}
    (hU : IsPhysicalEulerState γ U) : IsPhysicalEulerState γ (reflectEulerState U) := by
  refine ⟨hU.1, hU.2.1, ?_⟩
  have hp_eq : statePressure γ (reflectEulerState U) = statePressure γ U := by
    simp [statePressure_def, stateInternalEnergy_def, reflectEulerState_def]
  exact hp_eq ▸ hU.2.2

/-- Across a reflecting physical interface `(reflectEulerState U, U)`, the HLLC denominator is
negative and `S* = 0`. -/
theorem hllcStarSpeed_reflectEulerState {γ : ℝ} {U : Fin 3 → ℝ}
    (hU : IsPhysicalEulerState γ U) :
    hllcStarDenom γ (reflectEulerState U) U < 0 ∧ hllcStarSpeed γ (reflectEulerState U) U = 0 := by
  refine ⟨hllcStarDenom_neg (isPhysicalEulerState_reflectEulerState hU) hU, ?_⟩
  have hvel_refl : stateVelocity (reflectEulerState U) = -stateVelocity U := by
    simp [stateVelocity_def, reflectEulerState_def, neg_div]
  have hp_refl : statePressure γ (reflectEulerState U) = statePressure γ U := by
    simp [statePressure_def, stateInternalEnergy_def, reflectEulerState_def]
  have hc_refl : soundSpeed γ (reflectEulerState U) = soundSpeed γ U := by
    rw [soundSpeed_def, soundSpeed_def, hp_refl]; rfl
  have hSL : hllcLeftSpeed γ (reflectEulerState U) U =
      -hllcRightSpeed γ (reflectEulerState U) U := by
    rw [hllcLeftSpeed_def, hllcRightSpeed_def, hvel_refl, hc_refl, ← min_neg_neg, min_comm]
    congr 1 <;> ring
  rw [hllcStarSpeed_def, div_eq_zero_iff]; left
  rw [hp_refl, hvel_refl, hSL]; simp only [reflectEulerState_zero]; ring

/-- Whenever `S* = 0` for physical states, the HLLC mass and energy fluxes vanish. -/
theorem hllcFlux_zero_of_starSpeed_zero {γ : ℝ} {U_L U_R : Fin 3 → ℝ}
    (hL : IsPhysicalEulerState γ U_L) (hR : IsPhysicalEulerState γ U_R)
    (hstar : hllcStarSpeed γ U_L U_R = 0) :
    hllcFlux γ U_L U_R 0 = 0 ∧ hllcFlux γ U_L U_R 2 = 0 := by
  have hSL : hllcLeftSpeed γ U_L U_R < 0 := hstar ▸ hllcLeftSpeed_lt_hllcStarSpeed hL hR
  have hflux_eq :
      eulerFlux γ U_L + hllcLeftSpeed γ U_L U_R • (hllcStarStateLeft γ U_L U_R - U_L) =
        ![0, (U_L 1) ^ 2 / U_L 0 + statePressure γ U_L - hllcLeftSpeed γ U_L U_R * U_L 1, 0] :=
    hllc_star_flux_zero_star_left hL hSL.ne
      (sub_neg.mpr (hllcLeftSpeed_lt_velocity_left hL)).ne hstar
  rw [hllcFlux_of_nonneg_star hSL (le_of_eq hstar.symm), hflux_eq]
  exact ⟨rfl, rfl⟩

/-- Left HLLC intermediate state `u*⁻` with the literal minus sign before
`p⁻ / (ρ⁻ (S⁻ - u⁻))` in the energy component. -/
noncomputable def hllcStarStateLeftPaper (γ : ℝ) (U_L U_R : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let S_L := hllcLeftSpeed γ U_L U_R; let S_star := hllcStarSpeed γ U_L U_R
  let u_L := stateVelocity U_L; let p_L := statePressure γ U_L
  let factor := U_L 0 * ((S_L - u_L) / (S_L - S_star))
  ![factor, factor * S_star,
    factor * (U_L 2 / U_L 0 + (S_star - u_L) * (S_star - p_L / (U_L 0 * (S_L - u_L))))]
lemma hllcStarStateLeftPaper_def (γ : ℝ) (U_L U_R : Fin 3 → ℝ) : hllcStarStateLeftPaper γ U_L U_R =
    let S_L := hllcLeftSpeed γ U_L U_R; let S_star := hllcStarSpeed γ U_L U_R
    let u_L := stateVelocity U_L; let p_L := statePressure γ U_L
    let factor := U_L 0 * ((S_L - u_L) / (S_L - S_star))
    ![factor, factor * S_star,
      factor * (U_L 2 / U_L 0 + (S_star - u_L) * (S_star - p_L / (U_L 0 * (S_L - u_L))))] := rfl

/-- Right HLLC intermediate state `u*⁺` with the literal minus sign before
`p⁺ / (ρ⁺ (S⁺ - u⁺))` in the energy component. -/
noncomputable def hllcStarStateRightPaper (γ : ℝ) (U_L U_R : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let S_R := hllcRightSpeed γ U_L U_R; let S_star := hllcStarSpeed γ U_L U_R
  let u_R := stateVelocity U_R; let p_R := statePressure γ U_R
  let factor := U_R 0 * ((S_R - u_R) / (S_R - S_star))
  ![factor, factor * S_star,
    factor * (U_R 2 / U_R 0 + (S_star - u_R) * (S_star - p_R / (U_R 0 * (S_R - u_R))))]
lemma hllcStarStateRightPaper_def (γ : ℝ) (U_L U_R : Fin 3 → ℝ) :
    hllcStarStateRightPaper γ U_L U_R =
      let S_R := hllcRightSpeed γ U_L U_R; let S_star := hllcStarSpeed γ U_L U_R
      let u_R := stateVelocity U_R; let p_R := statePressure γ U_R
      let factor := U_R 0 * ((S_R - u_R) / (S_R - S_star))
      ![factor, factor * S_star,
        factor * (U_R 2 / U_R 0 + (S_star - u_R) * (S_star - p_R / (U_R 0 * (S_R - u_R))))] :=
  rfl

/-- **Errata disproof**: for any physically admissible state `U` with `U 1 ≠ 0`, the literal minus
sign in the HLLC intermediate energy formula breaks Rankine–Hugoniot energy flux continuity across
the reflecting contact wave `S* = 0`. -/
theorem hllc_paper_branch_mismatch_at_zero_star {γ : ℝ} {U : Fin 3 → ℝ}
    (hU : IsPhysicalEulerState γ U) (hu : U 1 ≠ 0) :
    let U_L := reflectEulerState U
    let S_L := hllcLeftSpeed γ U_L U; let S_R := hllcRightSpeed γ U_L U
    (eulerFlux γ U_L + S_L • (hllcStarStateLeftPaper γ U_L U - U_L)) 2 ≠
      (eulerFlux γ U + S_R • (hllcStarStateRightPaper γ U_L U - U)) 2 := by
  intro U_L S_L S_R
  have hstar : hllcStarSpeed γ U_L U = 0 := (hllcStarSpeed_reflectEulerState hU).2
  have hL := isPhysicalEulerState_reflectEulerState hU
  have hSL : hllcLeftSpeed γ U_L U < 0 := hstar ▸ hllcLeftSpeed_lt_hllcStarSpeed hL hU
  have hSR : 0 < hllcRightSpeed γ U_L U := hstar ▸ hllcStarSpeed_lt_hllcRightSpeed hL hU
  have hρ : U 0 ≠ 0 := hU.2.1.ne'; have hp : statePressure γ U ≠ 0 := hU.2.2.ne'
  have hpL : statePressure γ U_L = statePressure γ U := by
    simp [statePressure_def, stateInternalEnergy_def, U_L, reflectEulerState_def]
  have hvelL : stateVelocity U_L = -stateVelocity U := by
    simp [stateVelocity_def, U_L, reflectEulerState_def, neg_div]
  have hSL_uL : S_L - stateVelocity U_L ≠ 0 := (sub_neg.mpr (hllcLeftSpeed_lt_velocity_left hL)).ne
  have hSR_uR : S_R - stateVelocity U ≠ 0 := (sub_pos.mpr (velocity_right_lt_hllcRightSpeed hU)).ne'
  have hleft_val : (eulerFlux γ U_L + S_L • (hllcStarStateLeftPaper γ U_L U - U_L)) 2 =
      -2 * stateVelocity U * statePressure γ U := by
    dsimp only [S_L]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, eulerFlux_apply_two,
      hllcStarStateLeftPaper_def, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hstar,
      sub_zero, hpL, hvelL, show U_L 0 = U 0 from rfl, show U_L 1 = -U 1 from rfl,
      show U_L 2 = U 2 from rfl, stateVelocity_def]
    have hS_ne : U 0 * hllcLeftSpeed γ U_L U + U 1 ≠ 0 := fun h0 ↦
      hSL_uL (by rw [hvelL, stateVelocity_def]; field_simp [hρ]; linarith)
    field_simp [hSL.ne, hρ, hS_ne]; ring
  have hright_val : (eulerFlux γ U + S_R • (hllcStarStateRightPaper γ U_L U - U)) 2 =
      2 * stateVelocity U * statePressure γ U := by
    dsimp only [S_R]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, eulerFlux_apply_two,
      hllcStarStateRightPaper_def, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hstar,
      sub_zero, stateVelocity_def]
    have hS_ne : U 0 * hllcRightSpeed γ U_L U - U 1 ≠ 0 := fun h0 ↦
      hSR_uR (by rw [stateVelocity_def]; field_simp [hρ]; linarith)
    field_simp [hSR.ne', hρ, hS_ne]; ring
  rw [hleft_val, hright_val]; intro heq
  rcases mul_eq_zero.mp (by linarith : stateVelocity U * statePressure γ U = 0) with hvel0 | hp0
  · rw [stateVelocity_def, div_eq_zero_iff] at hvel0; exact hu (hvel0.resolve_right hρ)
  · exact hp hp0

/-- Volume plus boundary numerical-flux operator on cell `j` of the spherical DG scheme. -/
noncomputable def dgFluxCell {N : ℕ} (γ : ℝ) (x : Fin (N + 1) → ℝ)
    (uh : Fin 3 → Fin N → ℝ[X]) (fhat : Fin (N + 1) → Fin 3 → ℝ) (j : Fin N)
    (v : Fin 3 → Fin N → ℝ[X]) : ℝ :=
  -(x j.succ) ^ 2 * (fhat j.succ ⬝ᵥ vectorRightTrace x v j) +
    (x j.castSucc) ^ 2 * (fhat j.castSucc ⬝ᵥ vectorLeftTrace x v j) +
    ∫ r in x j.castSucc..x j.succ,
      (eulerFlux γ (evalVectorCell uh j r) ⬝ᵥ
        (fun i ↦ (Polynomial.derivative (v i j)).eval r)) * r ^ 2
lemma dgFluxCell_def {N : ℕ} (γ : ℝ) (x : Fin (N + 1) → ℝ) (uh : Fin 3 → Fin N → ℝ[X])
    (fhat : Fin (N + 1) → Fin 3 → ℝ) (j : Fin N) (v : Fin 3 → Fin N → ℝ[X]) :
    dgFluxCell γ x uh fhat j v = -(x j.succ) ^ 2 * (fhat j.succ ⬝ᵥ vectorRightTrace x v j) +
      (x j.castSucc) ^ 2 * (fhat j.castSucc ⬝ᵥ vectorLeftTrace x v j) +
      ∫ r in x j.castSucc..x j.succ,
        (eulerFlux γ (evalVectorCell uh j r) ⬝ᵥ
          (fun i ↦ (Polynomial.derivative (v i j)).eval r)) * r ^ 2 := rfl

/-- Standard interface numerical flux at all `N + 1` mesh faces `m : Fin (N + 1)`. -/
noncomputable def standardInterfaceFlux {N : ℕ} (γ : ℝ) (x : Fin (N + 1) → ℝ)
    (uh : Fin 3 → Fin N → ℝ[X]) (fhatLeft fhatRight : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (m : Fin (N + 1)) : Fin 3 → ℝ :=
  if hm0 : m.val = 0 then if hN : 0 < N then fhatLeft (vectorLeftTrace x uh ⟨0, hN⟩) else 0
  else if hmN : m.val = N then
    if hN : 0 < N then fhatRight (vectorRightTrace x uh ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩)
    else 0
  else hllcFlux γ (vectorRightTrace x uh ⟨m.val - 1, by omega⟩)
    (vectorLeftTrace x uh ⟨m.val, by omega⟩)
lemma standardInterfaceFlux_def {N : ℕ} (γ : ℝ) (x : Fin (N + 1) → ℝ)
    (uh : Fin 3 → Fin N → ℝ[X]) (fhatLeft fhatRight : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (m : Fin (N + 1)) : standardInterfaceFlux γ x uh fhatLeft fhatRight m =
    if hm0 : m.val = 0 then if hN : 0 < N then fhatLeft (vectorLeftTrace x uh ⟨0, hN⟩) else 0
    else if hmN : m.val = N then
      if hN : 0 < N then fhatRight (vectorRightTrace x uh ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩)
      else 0
    else hllcFlux γ (vectorRightTrace x uh ⟨m.val - 1, by omega⟩)
      (vectorLeftTrace x uh ⟨m.val, by omega⟩) := rfl

/-- Standard cellwise source term approximation `s_j(u_h, Φ_h, v)` on cell `j`. -/
noncomputable def standardSourceCell {N : ℕ} (γ G : ℝ) (x : Fin (N + 1) → ℝ) (g0 : ℝ)
    (uh : Fin 3 → Fin N → ℝ[X]) (j : Fin N) (v : Fin 3 → Fin N → ℝ[X]) : ℝ :=
  let Φ' := discretePotentialDeriv G x g0 (uh 0)
  ∫ r in x j.castSucc..x j.succ,
    (eulerSource γ (evalVectorCell uh j r) r (Φ' r) ⬝ᵥ evalVectorCell v j r) * r ^ 2
lemma standardSourceCell_def {N : ℕ} (γ G : ℝ) (x : Fin (N + 1) → ℝ) (g0 : ℝ)
    (uh : Fin 3 → Fin N → ℝ[X]) (j : Fin N) (v : Fin 3 → Fin N → ℝ[X]) :
    standardSourceCell γ G x g0 uh j v =
      ∫ r in x j.castSucc..x j.succ,
        (eulerSource γ (evalVectorCell uh j r) r (discretePotentialDeriv G x g0 (uh 0) r) ⬝ᵥ
          evalVectorCell v j r) * r ^ 2 := rfl

/-- Standard semi-discrete discontinuous Galerkin scheme for the spherical Euler–Poisson system. -/
def SatisfiesStandardSemiDiscreteDG {N : ℕ} (k : ℕ) (γ G : ℝ) (x : Fin (N + 1) → ℝ) (g0 : ℝ)
    (fhatLeft fhatRight : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (uh : ℝ → Fin 3 → Fin N → ℝ[X]) (t : ℝ) : Prop :=
  IsVectorBrokenPoly k (uh t) ∧
    ∀ (j : Fin N) (v : Fin 3 → Fin N → ℝ[X]), IsVectorBrokenPoly k v →
      deriv (fun τ ↦ ∫ r in x j.castSucc..x j.succ,
          (evalVectorCell (uh τ) j r ⬝ᵥ evalVectorCell v j r) * r ^ 2) t =
        dgFluxCell γ x (uh t) (standardInterfaceFlux γ x (uh t) fhatLeft fhatRight) j v +
          standardSourceCell γ G x g0 (uh t) j v
@[simp, grind =] lemma satisfiesStandardSemiDiscreteDG_iff {N : ℕ} (k : ℕ) (γ G : ℝ)
    (x : Fin (N + 1) → ℝ) (g0 : ℝ) (fhatLeft fhatRight : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (uh : ℝ → Fin 3 → Fin N → ℝ[X]) (t : ℝ) :
    SatisfiesStandardSemiDiscreteDG k γ G x g0 fhatLeft fhatRight uh t ↔
      IsVectorBrokenPoly k (uh t) ∧
        ∀ (j : Fin N) (v : Fin 3 → Fin N → ℝ[X]), IsVectorBrokenPoly k v →
          deriv (fun τ ↦ ∫ r in x j.castSucc..x j.succ,
              (evalVectorCell (uh τ) j r ⬝ᵥ evalVectorCell v j r) * r ^ 2) t =
            dgFluxCell γ x (uh t) (standardInterfaceFlux γ x (uh t) fhatLeft fhatRight) j v +
              standardSourceCell γ G x g0 (uh t) j v := Iff.rfl

end HLLCFluxAndStandardDG

end Papers.arxiv_2205_04448
