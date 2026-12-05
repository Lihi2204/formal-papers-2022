module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rémi Abgrall, Pratik Rai, Florent Renac, "A
   discontinuous Galerkin spectral element method for a nonconservative compressible
   multicomponent flow model", arXiv:2203.11184, https://arxiv.org/abs/2203.11184, DOI:
   https://doi.org/10.1016/j.jcp.2022.111693. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_11184.ECFluctuations

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.1, 5.3, 5.4.2 & 5.4.4: HLLC Approximate Riemann Solver

Formalization of the HLLC approximate Riemann solver for the multicomponent stiffened-gas gamma
model from Section 5 of Abgrall, Rai, Renac (`arXiv:2203.11184`, eqs. (53), (60)–(73), (81)) under
standard Lean axioms:
- Normal velocity `normalVel`, upper-bound sound speeds `hllcGammaMax`, `hllcSoundSpeedLeft`,
  `hllcSoundSpeedRight`, modified wave speeds `hllcTildeSpeeds`, and signal speeds
  `hllcWaveSpeedLeft`, `hllcWaveSpeedRight` (Section 5.4.4), together with positivity, sound-speed
  monotonicity, and strict discriminant-angle bounds (`hllcWaveSpeedLeft_lt_sub_soundSpeed_factor`,
  `add_soundSpeed_factor_lt_hllcWaveSpeedRight`).
- Mass fluxes `hllcMassFluxLeft`, `hllcMassFluxRight`, intermediate pressure `hllcStarPressure`,
  contact wave speed `hllcStarSpeed` (eq. (69)), and wave interlacing `s_L < s^\star < s_R` both in
  general (`hllcStarSpeed_interlacing_of_pos`) and unconditionally for the paper's wave speed
  estimates on `Ω_GM` (`hllcStarSpeed_interlacing`).
- Intermediate states `hllcStarStateLeft`, `hllcStarStateRight` (eqs. (65), (70)): half-consistency
  (eq. (63)), tangential velocity preservation, normal velocity consistency (eq. (67)), star
  pressure equality, specific internal energy identities, and approximate global consistency
  (eqs. (61)–(62)).
- Four-state self-similar HLLC solution `hllcApproxRiemann` (eq. (60)), intermediate fluxes
  `hllcFluxStarLeft`, `hllcFluxStarRight` (eq. (66)), numerical fluctuations `dHLLCMinus`,
  `dHLLCPlus` (eq. (72), correcting the `f^\star_R` vs. `f^\star_L` display typo in eq. (72b),
  witnessed by `not_path_conserv_dHLLCPlusPrinted`), consistency on `Ω_GM`, path-conservation-like
  sum identity (eq. (73)), and Section 5.4.2 preservation of material interfaces (eq. (81)) and
  pure phases.
-/

public section

namespace Papers.arxiv_2203_11184

noncomputable section

open scoped Matrix

/-! ### Section 5.4.4: Normal Velocity and Wave Speed Estimates -/

/-- Normal velocity `u = v · n` in direction `n` (`main.tex:1019, 1503`). -/
def normalVel {d : ℕ} (u : Fin (d + 4) → ℝ) (n : Fin d → ℝ) : ℝ :=
  velocity u ⬝ᵥ n

/-- Upper effective adiabatic index `γ = max(γ_L, γ_R)` (`main.tex:1518`). -/
def hllcGammaMax {d : ℕ} (uL uR : Fin (d + 4) → ℝ) : ℝ :=
  max (gamma uL) (gamma uR)

/-- Left upper-bound sound speed `c_L = √(γ (p_L + p_{∞,L}) / ρ_L)` (`main.tex:1518`). -/
def hllcSoundSpeedLeft {d : ℕ} (uL uR : Fin (d + 4) → ℝ) : ℝ :=
  Real.sqrt (hllcGammaMax uL uR * (pressure uL + pInf uL) / density uL)

/-- Right upper-bound sound speed `c_R = √(γ (p_R + p_{∞,R}) / ρ_R)` (`main.tex:1518`). -/
def hllcSoundSpeedRight {d : ℕ} (uL uR : Fin (d + 4) → ℝ) : ℝ :=
  Real.sqrt (hllcGammaMax uL uR * (pressure uR + pInf uR) / density uR)

/-- Modified acoustic wave speeds `(\tilde{c}_L, \tilde{c}_R)` from Section 5.4.4
(`main.tex:1506–1515`). -/
def hllcTildeSpeeds {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) : ℝ × ℝ :=
  let γ := hllcGammaMax uL uR
  let cLHat := hllcSoundSpeedLeft uL uR
  let cRHat := hllcSoundSpeedRight uL uR
  let uLNorm := normalVel uL n
  let uRNorm := normalVel uR n
  if pressure uL ≤ pressure uR then
    let cTildeL := cLHat + ((γ + 1) / 2) *
      max ((pressure uR - pressure uL) / (density uR * cRHat) + uLNorm - uRNorm) 0
    let cTildeR := cRHat + ((γ + 1) / 2) *
      max ((pressure uL - pressure uR) / (density uL * cTildeL) + uLNorm - uRNorm) 0
    (cTildeL, cTildeR)
  else
    let cTildeR := cRHat + ((γ + 1) / 2) *
      max ((pressure uL - pressure uR) / (density uL * cLHat) + uLNorm - uRNorm) 0
    let cTildeL := cLHat + ((γ + 1) / 2) *
      max ((pressure uR - pressure uL) / (density uR * cTildeR) + uLNorm - uRNorm) 0
    (cTildeL, cTildeR)

/-- Left HLLC signal speed estimate `s_L = u_L - \tilde{c}_L` (`main.tex:1500`). -/
def hllcWaveSpeedLeft {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) : ℝ :=
  normalVel uL n - (hllcTildeSpeeds uL uR n).1

/-- Right HLLC signal speed estimate `s_R = u_R + \tilde{c}_R` (`main.tex:1500`). -/
def hllcWaveSpeedRight {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) : ℝ :=
  normalVel uR n + (hllcTildeSpeeds uL uR n).2

lemma normalVel_def {d : ℕ} (u : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    normalVel u n = velocity u ⬝ᵥ n := by rfl

lemma hllcGammaMax_def {d : ℕ} (uL uR : Fin (d + 4) → ℝ) :
    hllcGammaMax uL uR = max (gamma uL) (gamma uR) := by rfl

lemma hllcSoundSpeedLeft_def {d : ℕ} (uL uR : Fin (d + 4) → ℝ) :
    hllcSoundSpeedLeft uL uR =
      Real.sqrt (hllcGammaMax uL uR * (pressure uL + pInf uL) / density uL) := by rfl

lemma hllcSoundSpeedRight_def {d : ℕ} (uL uR : Fin (d + 4) → ℝ) :
    hllcSoundSpeedRight uL uR =
      Real.sqrt (hllcGammaMax uL uR * (pressure uR + pInf uR) / density uR) := by rfl

lemma hllcTildeSpeeds_def {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    hllcTildeSpeeds uL uR n =
      let γ := hllcGammaMax uL uR
      let cLHat := hllcSoundSpeedLeft uL uR
      let cRHat := hllcSoundSpeedRight uL uR
      let uLNorm := normalVel uL n
      let uRNorm := normalVel uR n
      if pressure uL ≤ pressure uR then
        let cTildeL := cLHat + ((γ + 1) / 2) *
          max ((pressure uR - pressure uL) / (density uR * cRHat) + uLNorm - uRNorm) 0
        let cTildeR := cRHat + ((γ + 1) / 2) *
          max ((pressure uL - pressure uR) / (density uL * cTildeL) + uLNorm - uRNorm) 0
        (cTildeL, cTildeR)
      else
        let cTildeR := cRHat + ((γ + 1) / 2) *
          max ((pressure uL - pressure uR) / (density uL * cLHat) + uLNorm - uRNorm) 0
        let cTildeL := cLHat + ((γ + 1) / 2) *
          max ((pressure uR - pressure uL) / (density uR * cTildeR) + uLNorm - uRNorm) 0
        (cTildeL, cTildeR) := by rfl

lemma hllcWaveSpeedLeft_def {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    hllcWaveSpeedLeft uL uR n = normalVel uL n - (hllcTildeSpeeds uL uR n).1 := by rfl

lemma hllcWaveSpeedRight_def {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    hllcWaveSpeedRight uL uR n = normalVel uR n + (hllcTildeSpeeds uL uR n).2 := by rfl

lemma hllcGammaMax_gt_one {d : ℕ} {uL uR : Fin (d + 4) → ℝ}
    (huL : Admissible uL) (_huR : Admissible uR) :
    1 < hllcGammaMax uL uR :=
  lt_of_lt_of_le huL.gamma_gt_one (le_max_left _ _)

lemma hllcSoundSpeedLeft_pos {d : ℕ} {uL uR : Fin (d + 4) → ℝ}
    (huL : Admissible uL) (huR : Admissible uR) :
    0 < hllcSoundSpeedLeft uL uR := by
  rw [hllcSoundSpeedLeft_def]
  refine Real.sqrt_pos.mpr (div_pos (mul_pos ?_ huL.pressure_add_pInf_pos) huL.density_pos)
  linarith [hllcGammaMax_gt_one huL huR]

lemma hllcSoundSpeedRight_pos {d : ℕ} {uL uR : Fin (d + 4) → ℝ}
    (huL : Admissible uL) (huR : Admissible uR) :
    0 < hllcSoundSpeedRight uL uR := by
  rw [hllcSoundSpeedRight_def]
  refine Real.sqrt_pos.mpr (div_pos (mul_pos ?_ huR.pressure_add_pInf_pos) huR.density_pos)
  linarith [hllcGammaMax_gt_one huL huR]

lemma soundSpeed_le_hllcSoundSpeedLeft {d : ℕ} {uL uR : Fin (d + 4) → ℝ}
    (huL : Admissible uL) (_huR : Admissible uR) :
    soundSpeed uL ≤ hllcSoundSpeedLeft uL uR := by
  rw [soundSpeed_eq_sqrt_pressure huL.gammaParam_ne_zero huL.gammaParam_add_one_pos.ne',
    hllcSoundSpeedLeft_def]
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left _ _) huL.pressure_add_pInf_pos.le) huL.density_pos.le)

lemma soundSpeed_le_hllcSoundSpeedRight {d : ℕ} {uL uR : Fin (d + 4) → ℝ}
    (_huL : Admissible uL) (huR : Admissible uR) :
    soundSpeed uR ≤ hllcSoundSpeedRight uL uR := by
  rw [soundSpeed_eq_sqrt_pressure huR.gammaParam_ne_zero huR.gammaParam_add_one_pos.ne',
    hllcSoundSpeedRight_def]
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) huR.pressure_add_pInf_pos.le)
    huR.density_pos.le)

lemma hllcSoundSpeedLeft_le_tilde {d : ℕ} {uL uR : Fin (d + 4) → ℝ}
    (huL : Admissible uL) (huR : Admissible uR) (n : Fin d → ℝ) :
    hllcSoundSpeedLeft uL uR ≤ (hllcTildeSpeeds uL uR n).1 := by
  have hγ : 0 < (hllcGammaMax uL uR + 1) / 2 := by linarith [hllcGammaMax_gt_one huL huR]
  rw [hllcTildeSpeeds_def]
  split_ifs <;> exact le_add_of_nonneg_right (mul_nonneg hγ.le (le_max_right _ _))

lemma hllcSoundSpeedRight_le_tilde {d : ℕ} {uL uR : Fin (d + 4) → ℝ}
    (huL : Admissible uL) (huR : Admissible uR) (n : Fin d → ℝ) :
    hllcSoundSpeedRight uL uR ≤ (hllcTildeSpeeds uL uR n).2 := by
  have hγ : 0 < (hllcGammaMax uL uR + 1) / 2 := by linarith [hllcGammaMax_gt_one huL huR]
  rw [hllcTildeSpeeds_def]
  split_ifs <;> exact le_add_of_nonneg_right (mul_nonneg hγ.le (le_max_right _ _))

lemma soundSpeed_le_hllcTildeSpeedLeft {d : ℕ} {uL uR : Fin (d + 4) → ℝ}
    (huL : Admissible uL) (huR : Admissible uR) (n : Fin d → ℝ) :
    soundSpeed uL ≤ (hllcTildeSpeeds uL uR n).1 :=
  le_trans (soundSpeed_le_hllcSoundSpeedLeft huL huR) (hllcSoundSpeedLeft_le_tilde huL huR n)

lemma soundSpeed_le_hllcTildeSpeedRight {d : ℕ} {uL uR : Fin (d + 4) → ℝ}
    (huL : Admissible uL) (huR : Admissible uR) (n : Fin d → ℝ) :
    soundSpeed uR ≤ (hllcTildeSpeeds uL uR n).2 :=
  le_trans (soundSpeed_le_hllcSoundSpeedRight huL huR) (hllcSoundSpeedRight_le_tilde huL huR n)

lemma hllcTildeSpeedLeft_pos {d : ℕ} {uL uR : Fin (d + 4) → ℝ}
    (huL : Admissible uL) (huR : Admissible uR) (n : Fin d → ℝ) :
    0 < (hllcTildeSpeeds uL uR n).1 :=
  lt_of_lt_of_le (hllcSoundSpeedLeft_pos huL huR) (hllcSoundSpeedLeft_le_tilde huL huR n)

lemma hllcTildeSpeedRight_pos {d : ℕ} {uL uR : Fin (d + 4) → ℝ}
    (huL : Admissible uL) (huR : Admissible uR) (n : Fin d → ℝ) :
    0 < (hllcTildeSpeeds uL uR n).2 :=
  lt_of_lt_of_le (hllcSoundSpeedRight_pos huL huR) (hllcSoundSpeedRight_le_tilde huL huR n)

/-- Left HLLC wave speed bounds `u_L - c_L` (`main.tex:1469, 1500`). -/
theorem hllcWaveSpeedLeft_le_minWaveSpeed {d : ℕ} {uL uR : Fin (d + 4) → ℝ}
    (huL : Admissible uL) (huR : Admissible uR) (n : Fin d → ℝ) :
    hllcWaveSpeedLeft uL uR n ≤ normalVel uL n - soundSpeed uL := by
  rw [hllcWaveSpeedLeft_def]; linarith [soundSpeed_le_hllcTildeSpeedLeft huL huR n]

/-- Right HLLC wave speed bounds `u_R + c_R` (`main.tex:1469, 1500`). -/
theorem maxWaveSpeed_le_hllcWaveSpeedRight {d : ℕ} {uL uR : Fin (d + 4) → ℝ}
    (huL : Admissible uL) (huR : Admissible uR) (n : Fin d → ℝ) :
    normalVel uR n + soundSpeed uR ≤ hllcWaveSpeedRight uL uR n := by
  rw [hllcWaveSpeedRight_def]; linarith [soundSpeed_le_hllcTildeSpeedRight huL huR n]

private lemma sqrt_gamma_factor_lt_one {γ : ℝ} (hγ : 1 < γ) :
    Real.sqrt ((γ - 1) / (2 * γ)) < 1 := by
  rw [Real.sqrt_lt' zero_lt_one, one_pow, div_lt_one (by linarith)]
  linarith

/-- Strict left wave speed bound `s_L < u_L - √((γ_L - 1) / (2 γ_L)) c_L` ensuring negative
discriminant in eq. (83) (`main.tex:1485`). -/
theorem hllcWaveSpeedLeft_lt_sub_soundSpeed_factor {d : ℕ} {uL uR : Fin (d + 4) → ℝ}
    (huL : Admissible uL) (huR : Admissible uR) (n : Fin d → ℝ) :
    hllcWaveSpeedLeft uL uR n <
      normalVel uL n - Real.sqrt ((gamma uL - 1) / (2 * gamma uL)) * soundSpeed uL := by
  have hfac := mul_lt_mul_of_pos_right (sqrt_gamma_factor_lt_one huL.gamma_gt_one)
    huL.soundSpeed_pos
  rw [one_mul] at hfac
  linarith [hllcWaveSpeedLeft_le_minWaveSpeed huL huR n]

/-- Strict right wave speed bound `u_R + √((γ_R - 1) / (2 γ_R)) c_R < s_R` (`main.tex:1485`). -/
theorem add_soundSpeed_factor_lt_hllcWaveSpeedRight {d : ℕ} {uL uR : Fin (d + 4) → ℝ}
    (huL : Admissible uL) (huR : Admissible uR) (n : Fin d → ℝ) :
    normalVel uR n + Real.sqrt ((gamma uR - 1) / (2 * gamma uR)) * soundSpeed uR <
      hllcWaveSpeedRight uL uR n := by
  have hfac := mul_lt_mul_of_pos_right (sqrt_gamma_factor_lt_one huR.gamma_gt_one)
    huR.soundSpeed_pos
  rw [one_mul] at hfac
  linarith [maxWaveSpeed_le_hllcWaveSpeedRight huL huR n]

/-! ### Section 5.3: Mass Fluxes, Star Pressure/Speed, and Wave Interlacing -/

/-- Left HLLC mass flux `Q_L = ρ_L (u_L - s_L)` (eq. (63)). -/
def hllcMassFluxLeft {d : ℕ} (uL : Fin (d + 4) → ℝ) (n : Fin d → ℝ) (sL : ℝ) : ℝ :=
  density uL * (normalVel uL n - sL)

/-- Right HLLC mass flux `Q_R = ρ_R (s_R - u_R)` (eq. (63)). -/
def hllcMassFluxRight {d : ℕ} (uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) (sR : ℝ) : ℝ :=
  density uR * (sR - normalVel uR n)

/-- HLLC intermediate pressure `p^\star` (eq. (69)). -/
def hllcStarPressure {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) (sL sR : ℝ) : ℝ :=
  let qL := hllcMassFluxLeft uL n sL
  let qR := hllcMassFluxRight uR n sR
  (qL * pressure uR + qR * pressure uL + qR * qL * (normalVel uL n - normalVel uR n)) /
    (qL + qR)

/-- HLLC intermediate contact wave speed `s^\star` (eq. (69)). -/
def hllcStarSpeed {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) (sL sR : ℝ) : ℝ :=
  let qL := hllcMassFluxLeft uL n sL
  let qR := hllcMassFluxRight uR n sR
  (qL * normalVel uL n + qR * normalVel uR n + pressure uL - pressure uR) / (qL + qR)

lemma hllcMassFluxLeft_def {d : ℕ} (uL : Fin (d + 4) → ℝ) (n : Fin d → ℝ) (sL : ℝ) :
    hllcMassFluxLeft uL n sL = density uL * (normalVel uL n - sL) := by rfl

lemma hllcMassFluxRight_def {d : ℕ} (uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) (sR : ℝ) :
    hllcMassFluxRight uR n sR = density uR * (sR - normalVel uR n) := by rfl

lemma hllcStarPressure_def {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) (sL sR : ℝ) :
    hllcStarPressure uL uR n sL sR =
      (hllcMassFluxLeft uL n sL * pressure uR + hllcMassFluxRight uR n sR * pressure uL +
        hllcMassFluxRight uR n sR * hllcMassFluxLeft uL n sL *
          (normalVel uL n - normalVel uR n)) /
        (hllcMassFluxLeft uL n sL + hllcMassFluxRight uR n sR) := by rfl

lemma hllcStarSpeed_def {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) (sL sR : ℝ) :
    hllcStarSpeed uL uR n sL sR =
      (hllcMassFluxLeft uL n sL * normalVel uL n + hllcMassFluxRight uR n sR * normalVel uR n +
        pressure uL - pressure uR) /
        (hllcMassFluxLeft uL n sL + hllcMassFluxRight uR n sR) := by rfl

lemma hllcMassFluxLeft_pos {d : ℕ} {uL uR : Fin (d + 4) → ℝ}
    (huL : Admissible uL) (huR : Admissible uR) (n : Fin d → ℝ) :
    0 < hllcMassFluxLeft uL n (hllcWaveSpeedLeft uL uR n) := by
  rw [hllcMassFluxLeft_def, hllcWaveSpeedLeft_def, sub_sub_cancel]
  exact mul_pos huL.density_pos (hllcTildeSpeedLeft_pos huL huR n)

lemma hllcMassFluxRight_pos {d : ℕ} {uL uR : Fin (d + 4) → ℝ}
    (huL : Admissible uL) (huR : Admissible uR) (n : Fin d → ℝ) :
    0 < hllcMassFluxRight uR n (hllcWaveSpeedRight uL uR n) := by
  rw [hllcMassFluxRight_def, hllcWaveSpeedRight_def, add_sub_cancel_left]
  exact mul_pos huR.density_pos (hllcTildeSpeedRight_pos huL huR n)

/-- General wave interlacing criterion `s_L < s^\star < s_R` (Lemma 5.2(ii)) under positive mass
fluxes `0 < Q_L`, `0 < Q_R`. -/
theorem hllcStarSpeed_interlacing_of_pos {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ)
    {sL sR : ℝ}
    (hqL : 0 < hllcMassFluxLeft uL n sL) (hqR : 0 < hllcMassFluxRight uR n sR)
    (hL : 0 < hllcMassFluxLeft uL n sL * (normalVel uL n - sL) +
      hllcMassFluxRight uR n sR * (normalVel uR n - sL) + pressure uL - pressure uR)
    (hR : 0 < hllcMassFluxLeft uL n sL * (sR - normalVel uL n) +
      hllcMassFluxRight uR n sR * (sR - normalVel uR n) + pressure uR - pressure uL) :
    sL < hllcStarSpeed uL uR n sL sR ∧ hllcStarSpeed uL uR n sL sR < sR := by
  have hqSum : 0 < hllcMassFluxLeft uL n sL + hllcMassFluxRight uR n sR := add_pos hqL hqR
  rw [hllcStarSpeed_def]
  exact ⟨(lt_div_iff₀ hqSum).mpr (by linarith), (div_lt_iff₀ hqSum).mpr (by linarith)⟩

private lemma wave_gap_bound {γ ρ c0 c1 c2 c3 uL uR dp : ℝ}
    (hγ : 1 < γ) (hρ : 0 < ρ) (hc0 : 0 < c0) (hc1 : 0 < c1) (hc12 : c1 ≤ c2)
    (hdp : c1 = c2 ∨ 0 ≤ dp)
    (hc3 : c3 = c0 + ((γ + 1) / 2) * max (dp / (ρ * c1) + uL - uR) 0) :
    dp ≤ ρ * c2 * (uR - uL + c3) := by
  have hγ1 : 1 < (γ + 1) / 2 := by linarith
  have harg : dp / (ρ * c1) ≤ uR - uL + c3 := by
    by_cases hpos : 0 ≤ dp / (ρ * c1) + uL - uR
    · rw [hc3, max_eq_left hpos]; nlinarith
    · push Not at hpos; rw [hc3, max_eq_right hpos.le]; linarith
  have h1 : dp ≤ ρ * c1 * (uR - uL + c3) := by
    calc dp = ρ * c1 * (dp / (ρ * c1)) := by field_simp [hρ.ne', hc1.ne']
      _ ≤ ρ * c1 * (uR - uL + c3) := mul_le_mul_of_nonneg_left harg (mul_pos hρ hc1).le
  rcases hdp with rfl | hdp_nn
  · exact h1
  · exact le_trans h1 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc12 hρ.le)
      (le_trans (div_nonneg hdp_nn (mul_pos hρ hc1).le) harg))

/-- Unconditional wave interlacing `s_L < s^\star < s_R` for the paper's wave speed estimates on
admissible states `u_L, u_R ∈ Ω_GM` (Lemma 5.2(ii), `main.tex:1400, 1500–1518`). -/
theorem hllcStarSpeed_interlacing {d : ℕ} {uL uR : Fin (d + 4) → ℝ}
    (huL : Admissible uL) (huR : Admissible uR) (n : Fin d → ℝ) :
    hllcWaveSpeedLeft uL uR n <
        hllcStarSpeed uL uR n (hllcWaveSpeedLeft uL uR n) (hllcWaveSpeedRight uL uR n) ∧
      hllcStarSpeed uL uR n (hllcWaveSpeedLeft uL uR n) (hllcWaveSpeedRight uL uR n) <
        hllcWaveSpeedRight uL uR n := by
  set sL := hllcWaveSpeedLeft uL uR n
  set sR := hllcWaveSpeedRight uL uR n
  set cTL := (hllcTildeSpeeds uL uR n).1
  set cTR := (hllcTildeSpeeds uL uR n).2
  have hγ := hllcGammaMax_gt_one huL huR
  have hcLH := hllcSoundSpeedLeft_pos huL huR
  have hcRH := hllcSoundSpeedRight_pos huL huR
  have hcTL := hllcTildeSpeedLeft_pos huL huR n
  have hcTR := hllcTildeSpeedRight_pos huL huR n
  have hcLH_le := hllcSoundSpeedLeft_le_tilde huL huR n
  have hcRH_le := hllcSoundSpeedRight_le_tilde huL huR n
  have huL_sL : normalVel uL n - sL = cTL := by simp [sL, hllcWaveSpeedLeft_def, cTL]
  have hsR_uR : sR - normalVel uR n = cTR := by simp [sR, hllcWaveSpeedRight_def, cTR]
  refine hllcStarSpeed_interlacing_of_pos uL uR n (hllcMassFluxLeft_pos huL huR n)
    (hllcMassFluxRight_pos huL huR n) ?_ ?_
  · rw [hllcMassFluxLeft_def, hllcMassFluxRight_def, huL_sL, hsR_uR,
      show normalVel uR n - sL = normalVel uR n - normalVel uL n + cTL by linarith]
    have h1 : 0 < density uL * cTL * cTL := mul_pos (mul_pos huL.density_pos hcTL) hcTL
    by_cases hp : pressure uL ≤ pressure uR
    · have hcTL_eq : cTL = hllcSoundSpeedLeft uL uR + ((hllcGammaMax uL uR + 1) / 2) *
          max ((pressure uR - pressure uL) / (density uR * hllcSoundSpeedRight uL uR) +
            normalVel uL n - normalVel uR n) 0 := by
        dsimp only [cTL]; rw [hllcTildeSpeeds_def]; split_ifs; rfl
      have h2 := wave_gap_bound hγ huR.density_pos hcLH hcRH hcRH_le
        (Or.inr (sub_nonneg.mpr hp)) hcTL_eq
      linarith
    · push Not at hp
      have hcTL_eq : cTL = hllcSoundSpeedLeft uL uR + ((hllcGammaMax uL uR + 1) / 2) *
          max ((pressure uR - pressure uL) / (density uR * cTR) +
            normalVel uL n - normalVel uR n) 0 := by
        dsimp only [cTL, cTR]; rw [hllcTildeSpeeds_def]
        split_ifs with hcond
        · linarith
        · rfl
      have h2 := wave_gap_bound hγ huR.density_pos hcLH hcTR le_rfl (Or.inl rfl) hcTL_eq
      linarith
  · rw [hllcMassFluxLeft_def, hllcMassFluxRight_def, huL_sL, hsR_uR,
      show sR - normalVel uL n = normalVel uR n - normalVel uL n + cTR by linarith]
    have h1 : 0 < density uR * cTR * cTR := mul_pos (mul_pos huR.density_pos hcTR) hcTR
    by_cases hp : pressure uL ≤ pressure uR
    · have hcTR_eq : cTR = hllcSoundSpeedRight uL uR + ((hllcGammaMax uL uR + 1) / 2) *
          max ((pressure uL - pressure uR) / (density uL * cTL) +
            normalVel uL n - normalVel uR n) 0 := by
        dsimp only [cTL, cTR]; rw [hllcTildeSpeeds_def]; split_ifs; rfl
      have h2 := wave_gap_bound hγ huL.density_pos hcRH hcTL le_rfl (Or.inl rfl) hcTR_eq
      linarith
    · push Not at hp
      have hcTR_eq : cTR = hllcSoundSpeedRight uL uR + ((hllcGammaMax uL uR + 1) / 2) *
          max ((pressure uL - pressure uR) / (density uL * hllcSoundSpeedLeft uL uR) +
            normalVel uL n - normalVel uR n) 0 := by
        dsimp only [cTR]; rw [hllcTildeSpeeds_def]
        split_ifs with hcond
        · linarith
        · rfl
      have h2 := wave_gap_bound hγ huL.density_pos hcRH hcLH hcLH_le
        (Or.inr (sub_nonneg.mpr hp.le)) hcTR_eq
      linarith

lemma hllcWaveSpeedLeft_lt_hllcWaveSpeedRight {d : ℕ} {uL uR : Fin (d + 4) → ℝ}
    (huL : Admissible uL) (huR : Admissible uR) (n : Fin d → ℝ) :
    hllcWaveSpeedLeft uL uR n < hllcWaveSpeedRight uL uR n :=
  lt_trans (hllcStarSpeed_interlacing huL huR n).1 (hllcStarSpeed_interlacing huL huR n).2

/-! ### Section 5.3: HLLC Star States and Consistency Identities -/

/-- Left HLLC intermediate state `u^\star_L` (eqs. (65), (70a)). -/
def hllcStarStateLeft {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ)
    (sL sR : ℝ) : Fin (d + 4) → ℝ :=
  let sStar := hllcStarSpeed uL uR n sL sR
  let qL := hllcMassFluxLeft uL n sL
  let ρStarL := ((normalVel uL n - sL) / (sStar - sL)) * density uL
  let vStarL := velocity uL + (sStar - normalVel uL n) • n
  let eTotStarL := totalEnergy uL / density uL +
    (sStar - normalVel uL n) * (sStar - pressure uL / qL)
  mkState ρStarL (ρStarL • vStarL) (ρStarL * eTotStarL) (gammaParam uL) (piParam uL)

/-- Right HLLC intermediate state `u^\star_R` (eqs. (65), (70b)). -/
def hllcStarStateRight {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ)
    (sL sR : ℝ) : Fin (d + 4) → ℝ :=
  let sStar := hllcStarSpeed uL uR n sL sR
  let qR := hllcMassFluxRight uR n sR
  let ρStarR := ((sR - normalVel uR n) / (sR - sStar)) * density uR
  let vStarR := velocity uR + (sStar - normalVel uR n) • n
  let eTotStarR := totalEnergy uR / density uR +
    (sStar - normalVel uR n) * (sStar + pressure uR / qR)
  mkState ρStarR (ρStarR • vStarR) (ρStarR * eTotStarR) (gammaParam uR) (piParam uR)

lemma hllcStarStateLeft_def {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) (sL sR : ℝ) :
    hllcStarStateLeft uL uR n sL sR =
      let sStar := hllcStarSpeed uL uR n sL sR
      let qL := hllcMassFluxLeft uL n sL
      let ρStarL := ((normalVel uL n - sL) / (sStar - sL)) * density uL
      let vStarL := velocity uL + (sStar - normalVel uL n) • n
      let eTotStarL := totalEnergy uL / density uL +
        (sStar - normalVel uL n) * (sStar - pressure uL / qL)
      mkState ρStarL (ρStarL • vStarL) (ρStarL * eTotStarL) (gammaParam uL) (piParam uL) := by rfl

lemma hllcStarStateRight_def {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) (sL sR : ℝ) :
    hllcStarStateRight uL uR n sL sR =
      let sStar := hllcStarSpeed uL uR n sL sR
      let qR := hllcMassFluxRight uR n sR
      let ρStarR := ((sR - normalVel uR n) / (sR - sStar)) * density uR
      let vStarR := velocity uR + (sStar - normalVel uR n) • n
      let eTotStarR := totalEnergy uR / density uR +
        (sStar - normalVel uR n) * (sStar + pressure uR / qR)
      mkState ρStarR (ρStarR • vStarR) (ρStarR * eTotStarR) (gammaParam uR) (piParam uR) := by rfl

@[simp]
lemma density_hllcStarStateLeft {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) (sL sR : ℝ) :
    density (hllcStarStateLeft uL uR n sL sR) =
      ((normalVel uL n - sL) / (hllcStarSpeed uL uR n sL sR - sL)) * density uL := by
  rw [hllcStarStateLeft_def, density_mkState]

@[simp]
lemma momentum_hllcStarStateLeft {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ)
    (sL sR : ℝ) (i : Fin d) :
    momentum (hllcStarStateLeft uL uR n sL sR) i =
      density (hllcStarStateLeft uL uR n sL sR) *
        (velocity uL i + (hllcStarSpeed uL uR n sL sR - normalVel uL n) * n i) := by
  rw [hllcStarStateLeft_def, momentum_mkState, density_mkState]; simp

@[simp]
lemma totalEnergy_hllcStarStateLeft {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) (sL sR : ℝ) :
    totalEnergy (hllcStarStateLeft uL uR n sL sR) =
      density (hllcStarStateLeft uL uR n sL sR) *
        (totalEnergy uL / density uL +
          (hllcStarSpeed uL uR n sL sR - normalVel uL n) *
            (hllcStarSpeed uL uR n sL sR - pressure uL / hllcMassFluxLeft uL n sL)) := by
  rw [hllcStarStateLeft_def, totalEnergy_mkState, density_mkState]

@[simp]
lemma gammaParam_hllcStarStateLeft {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) (sL sR : ℝ) :
    gammaParam (hllcStarStateLeft uL uR n sL sR) = gammaParam uL := by
  rw [hllcStarStateLeft_def, gammaParam_mkState]

@[simp]
lemma piParam_hllcStarStateLeft {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) (sL sR : ℝ) :
    piParam (hllcStarStateLeft uL uR n sL sR) = piParam uL := by
  rw [hllcStarStateLeft_def, piParam_mkState]

@[simp]
lemma density_hllcStarStateRight {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) (sL sR : ℝ) :
    density (hllcStarStateRight uL uR n sL sR) =
      ((sR - normalVel uR n) / (sR - hllcStarSpeed uL uR n sL sR)) * density uR := by
  rw [hllcStarStateRight_def, density_mkState]

@[simp]
lemma momentum_hllcStarStateRight {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ)
    (sL sR : ℝ) (i : Fin d) :
    momentum (hllcStarStateRight uL uR n sL sR) i =
      density (hllcStarStateRight uL uR n sL sR) *
        (velocity uR i + (hllcStarSpeed uL uR n sL sR - normalVel uR n) * n i) := by
  rw [hllcStarStateRight_def, momentum_mkState, density_mkState]; simp

@[simp]
lemma totalEnergy_hllcStarStateRight {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ)
    (sL sR : ℝ) :
    totalEnergy (hllcStarStateRight uL uR n sL sR) =
      density (hllcStarStateRight uL uR n sL sR) *
        (totalEnergy uR / density uR +
          (hllcStarSpeed uL uR n sL sR - normalVel uR n) *
            (hllcStarSpeed uL uR n sL sR + pressure uR / hllcMassFluxRight uR n sR)) := by
  rw [hllcStarStateRight_def, totalEnergy_mkState, density_mkState]

@[simp]
lemma gammaParam_hllcStarStateRight {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) (sL sR : ℝ) :
    gammaParam (hllcStarStateRight uL uR n sL sR) = gammaParam uR := by
  rw [hllcStarStateRight_def, gammaParam_mkState]

@[simp]
lemma piParam_hllcStarStateRight {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) (sL sR : ℝ) :
    piParam (hllcStarStateRight uL uR n sL sR) = piParam uR := by
  rw [hllcStarStateRight_def, piParam_mkState]

/-- Left half-consistency condition `ρ^\star_L (s^\star - s_L) = Q_L` (eq. (63)). -/
theorem density_hllcStarStateLeft_mul {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ)
    {sL sR : ℝ} (hne : hllcStarSpeed uL uR n sL sR ≠ sL) :
    density (hllcStarStateLeft uL uR n sL sR) * (hllcStarSpeed uL uR n sL sR - sL) =
      hllcMassFluxLeft uL n sL := by
  have hsub : hllcStarSpeed uL uR n sL sR - sL ≠ 0 := sub_ne_zero.mpr hne
  rw [density_hllcStarStateLeft, hllcMassFluxLeft_def]; field_simp [hsub]

/-- Right half-consistency condition `ρ^\star_R (s_R - s^\star) = Q_R` (eq. (63)). -/
theorem density_hllcStarStateRight_mul {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ)
    {sL sR : ℝ} (hne : sR ≠ hllcStarSpeed uL uR n sL sR) :
    density (hllcStarStateRight uL uR n sL sR) * (sR - hllcStarSpeed uL uR n sL sR) =
      hllcMassFluxRight uR n sR := by
  have hsub : sR - hllcStarSpeed uL uR n sL sR ≠ 0 := sub_ne_zero.mpr hne
  rw [density_hllcStarStateRight, hllcMassFluxRight_def]; field_simp [hsub]

lemma density_hllcStarStateLeft_pos {d : ℕ} {uL uR : Fin (d + 4) → ℝ}
    (hρL : 0 < density uL) (n : Fin d → ℝ) {sL sR : ℝ}
    (hsLu : sL < normalVel uL n) (hsLs : sL < hllcStarSpeed uL uR n sL sR) :
    0 < density (hllcStarStateLeft uL uR n sL sR) := by
  rw [density_hllcStarStateLeft]
  exact mul_pos (div_pos (sub_pos.mpr hsLu) (sub_pos.mpr hsLs)) hρL

lemma density_hllcStarStateRight_pos {d : ℕ} {uL uR : Fin (d + 4) → ℝ}
    (hρR : 0 < density uR) (n : Fin d → ℝ) {sL sR : ℝ}
    (huRs : normalVel uR n < sR) (hssR : hllcStarSpeed uL uR n sL sR < sR) :
    0 < density (hllcStarStateRight uL uR n sL sR) := by
  rw [density_hllcStarStateRight]
  exact mul_pos (div_pos (sub_pos.mpr huRs) (sub_pos.mpr hssR)) hρR

lemma velocity_hllcStarStateLeft {d : ℕ} {uL uR : Fin (d + 4) → ℝ}
    (hρL : 0 < density uL) (n : Fin d → ℝ) {sL sR : ℝ}
    (hsLu : sL < normalVel uL n) (hsLs : sL < hllcStarSpeed uL uR n sL sR) :
    velocity (hllcStarStateLeft uL uR n sL sR) =
      velocity uL + (hllcStarSpeed uL uR n sL sR - normalVel uL n) • n := by
  have hρStar := (density_hllcStarStateLeft_pos hρL n hsLu hsLs).ne'
  ext i
  rw [velocity_def, momentum_hllcStarStateLeft, mul_div_cancel_left₀ _ hρStar,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]

lemma velocity_hllcStarStateRight {d : ℕ} {uL uR : Fin (d + 4) → ℝ}
    (hρR : 0 < density uR) (n : Fin d → ℝ) {sL sR : ℝ}
    (huRs : normalVel uR n < sR) (hssR : hllcStarSpeed uL uR n sL sR < sR) :
    velocity (hllcStarStateRight uL uR n sL sR) =
      velocity uR + (hllcStarSpeed uL uR n sL sR - normalVel uR n) • n := by
  have hρStar := (density_hllcStarStateRight_pos hρR n huRs hssR).ne'
  ext i
  rw [velocity_def, momentum_hllcStarStateRight, mul_div_cancel_left₀ _ hρStar,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- Normal velocity consistency `u^\star_L = s^\star` across the contact wave (eq. (67)). -/
theorem normalVel_hllcStarStateLeft {d : ℕ} {uL uR : Fin (d + 4) → ℝ}
    (hρL : 0 < density uL) {n : Fin d → ℝ} (hn : n ⬝ᵥ n = 1) {sL sR : ℝ}
    (hsLu : sL < normalVel uL n) (hsLs : sL < hllcStarSpeed uL uR n sL sR) :
    normalVel (hllcStarStateLeft uL uR n sL sR) n = hllcStarSpeed uL uR n sL sR := by
  rw [normalVel_def, velocity_hllcStarStateLeft hρL n hsLu hsLs, add_dotProduct, smul_dotProduct,
    smul_eq_mul, hn, mul_one, ← normalVel_def]
  ring

/-- Normal velocity consistency `u^\star_R = s^\star` across the contact wave (eq. (67)). -/
theorem normalVel_hllcStarStateRight {d : ℕ} {uL uR : Fin (d + 4) → ℝ}
    (hρR : 0 < density uR) {n : Fin d → ℝ} (hn : n ⬝ᵥ n = 1) {sL sR : ℝ}
    (huRs : normalVel uR n < sR) (hssR : hllcStarSpeed uL uR n sL sR < sR) :
    normalVel (hllcStarStateRight uL uR n sL sR) n = hllcStarSpeed uL uR n sL sR := by
  rw [normalVel_def, velocity_hllcStarStateRight hρR n huRs hssR, add_dotProduct, smul_dotProduct,
    smul_eq_mul, hn, mul_one, ← normalVel_def]
  ring

/-- Perpendicular velocity preservation `v^\star_L - u^\star_L n = v_L - u_L n` across `s_L`
(eq. (65)). -/
theorem perpVelocity_hllcStarStateLeft {d : ℕ} {uL uR : Fin (d + 4) → ℝ}
    (hρL : 0 < density uL) {n : Fin d → ℝ} (hn : n ⬝ᵥ n = 1) {sL sR : ℝ}
    (hsLu : sL < normalVel uL n) (hsLs : sL < hllcStarSpeed uL uR n sL sR) :
    velocity (hllcStarStateLeft uL uR n sL sR) -
        normalVel (hllcStarStateLeft uL uR n sL sR) n • n =
      velocity uL - normalVel uL n • n := by
  rw [normalVel_hllcStarStateLeft hρL hn hsLu hsLs, velocity_hllcStarStateLeft hρL n hsLu hsLs]
  ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Perpendicular velocity preservation `v^\star_R - u^\star_R n = v_R - u_R n` across `s_R`
(eq. (65)). -/
theorem perpVelocity_hllcStarStateRight {d : ℕ} {uL uR : Fin (d + 4) → ℝ}
    (hρR : 0 < density uR) {n : Fin d → ℝ} (hn : n ⬝ᵥ n = 1) {sL sR : ℝ}
    (huRs : normalVel uR n < sR) (hssR : hllcStarSpeed uL uR n sL sR < sR) :
    velocity (hllcStarStateRight uL uR n sL sR) -
        normalVel (hllcStarStateRight uL uR n sL sR) n • n =
      velocity uR - normalVel uR n • n := by
  rw [normalVel_hllcStarStateRight hρR hn huRs hssR, velocity_hllcStarStateRight hρR n huRs hssR]
  ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Left and right Rankine-Hugoniot star pressures coincide with `p^\star` (eqs. (68)–(69)). -/
theorem starPressure_eq_hllcStarPressure {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ)
    {sL sR : ℝ} (hqSum : hllcMassFluxLeft uL n sL + hllcMassFluxRight uR n sR ≠ 0) :
    let qL := hllcMassFluxLeft uL n sL
    let qR := hllcMassFluxRight uR n sR
    let sStar := hllcStarSpeed uL uR n sL sR
    pressure uL + qL * (normalVel uL n - sStar) = hllcStarPressure uL uR n sL sR ∧
      pressure uR + qR * (sStar - normalVel uR n) = hllcStarPressure uL uR n sL sR := by
  dsimp only
  rw [hllcStarSpeed_def, hllcStarPressure_def]
  constructor <;> · field_simp [hqSum]; ring

private lemma dotProduct_add_smul_unit {d : ℕ} (v n : Fin d → ℝ) (hn : n ⬝ᵥ n = 1) (α : ℝ) :
    (v + α • n) ⬝ᵥ (v + α • n) = v ⬝ᵥ v + 2 * α * (v ⬝ᵥ n) + α ^ 2 := by
  rw [add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    hn, dotProduct_comm n v]
  ring

/-- Specific internal energy in the left star region (eq. (70a)). -/
theorem specificInternalEnergy_hllcStarStateLeft {d : ℕ} {uL uR : Fin (d + 4) → ℝ}
    (hρL : 0 < density uL) {n : Fin d → ℝ} (hn : n ⬝ᵥ n = 1) {sL sR : ℝ}
    (hsLu : sL < normalVel uL n) (hsLs : sL < hllcStarSpeed uL uR n sL sR) :
    let sStar := hllcStarSpeed uL uR n sL sR
    let qL := hllcMassFluxLeft uL n sL
    specificInternalEnergy (hllcStarStateLeft uL uR n sL sR) =
      specificInternalEnergy uL +
        (sStar - normalVel uL n) * ((sStar - normalVel uL n) / 2 - pressure uL / qL) := by
  dsimp only
  have hρStar := (density_hllcStarStateLeft_pos hρL n hsLu hsLs).ne'
  rw [specificInternalEnergy_def, internalEnergyDensity_eq_sub_velocity hρStar, sub_div,
    totalEnergy_hllcStarStateLeft, mul_div_cancel_left₀ _ hρStar,
    velocity_hllcStarStateLeft hρL n hsLu hsLs, specificInternalEnergy_def,
    internalEnergyDensity_eq_sub_velocity hρL.ne', sub_div,
    dotProduct_add_smul_unit (velocity uL) n hn,
    show velocity uL ⬝ᵥ n = normalVel uL n from rfl]
  field_simp [hρStar, hρL.ne']
  ring

/-- Specific internal energy in the right star region (eq. (70b)). -/
theorem specificInternalEnergy_hllcStarStateRight {d : ℕ} {uL uR : Fin (d + 4) → ℝ}
    (hρR : 0 < density uR) {n : Fin d → ℝ} (hn : n ⬝ᵥ n = 1) {sL sR : ℝ}
    (huRs : normalVel uR n < sR) (hssR : hllcStarSpeed uL uR n sL sR < sR) :
    let sStar := hllcStarSpeed uL uR n sL sR
    let qR := hllcMassFluxRight uR n sR
    specificInternalEnergy (hllcStarStateRight uL uR n sL sR) =
      specificInternalEnergy uR +
        (sStar - normalVel uR n) * ((sStar - normalVel uR n) / 2 + pressure uR / qR) := by
  dsimp only
  have hρStar := (density_hllcStarStateRight_pos hρR n huRs hssR).ne'
  rw [specificInternalEnergy_def, internalEnergyDensity_eq_sub_velocity hρStar, sub_div,
    totalEnergy_hllcStarStateRight, mul_div_cancel_left₀ _ hρStar,
    velocity_hllcStarStateRight hρR n huRs hssR, specificInternalEnergy_def,
    internalEnergyDensity_eq_sub_velocity hρR.ne', sub_div,
    dotProduct_add_smul_unit (velocity uR) n hn,
    show velocity uR ⬝ᵥ n = normalVel uR n from rfl]
  field_simp [hρStar, hρR.ne']
  ring

/-- Approximate global consistency relation (eq. (62)) for general wave speeds `(s_L, s_R)`. -/
theorem hllc_global_consistency_of_speeds {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ)
    {sL sR : ℝ}
    (hρL : density uL ≠ 0) (hρR : density uR ≠ 0)
    (hsLs : hllcStarSpeed uL uR n sL sR ≠ sL) (hssR : sR ≠ hllcStarSpeed uL uR n sL sR)
    (hqL : hllcMassFluxLeft uL n sL ≠ 0) (hqR : hllcMassFluxRight uR n sR ≠ 0)
    (hqSum : hllcMassFluxLeft uL n sL + hllcMassFluxRight uR n sR ≠ 0) :
    let sStar := hllcStarSpeed uL uR n sL sR
    let uStarL := hllcStarStateLeft uL uR n sL sR
    let uStarR := hllcStarStateRight uL uR n sL sR
    sR • (uStarR - uR) + sStar • (uStarL - uStarR) + sL • (uL - uStarL) +
      physFluxDot uR n - physFluxDot uL n +
      sStar • ((gammaParam uR - gammaParam uL) • eGamma d +
        (piParam uR - piParam uL) • ePi d) = 0 := by
  dsimp only
  set sStar := hllcStarSpeed uL uR n sL sR
  have hqL_eq := density_hllcStarStateLeft_mul uL uR n hsLs
  have hqR_eq := density_hllcStarStateRight_mul uL uR n hssR
  have hsStar_rel :
      hllcMassFluxLeft uL n sL * normalVel uL n + hllcMassFluxRight uR n sR * normalVel uR n +
        pressure uL - pressure uR =
      (hllcMassFluxLeft uL n sL + hllcMassFluxRight uR n sR) * sStar := by
    simp only [sStar, hllcStarSpeed_def]; field_simp [hqSum]
  rw [physFluxDot_apply hρL, physFluxDot_apply hρR]
  apply state_ext
  · simp only [density_add, density_sub, density_smul, density_mkState, density_eGamma,
      density_ePi, density_zero, mul_zero, add_zero]
    rw [← normalVel_def uL n, ← normalVel_def uR n]
    have hL' : density (hllcStarStateLeft uL uR n sL sR) * (sStar - sL) =
        density uL * (normalVel uL n - sL) := hqL_eq
    have hR' : density (hllcStarStateRight uL uR n sL sR) * (sR - sStar) =
        density uR * (sR - normalVel uR n) := hqR_eq
    linarith
  · ext i
    simp only [momentum_add, momentum_sub, momentum_smul, momentum_mkState, momentum_eGamma,
      momentum_ePi, momentum_zero, mul_zero, add_zero,
      momentum_hllcStarStateLeft, momentum_hllcStarStateRight]
    have hmL := momentum_eq_density_mul_velocity hρL i
    have hmR := momentum_eq_density_mul_velocity hρR i
    have hsplit :
        sR * (density (hllcStarStateRight uL uR n sL sR) *
            (velocity uR i + (sStar - normalVel uR n) * n i) - momentum uR i) +
        sStar * (density (hllcStarStateLeft uL uR n sL sR) *
            (velocity uL i + (sStar - normalVel uL n) * n i) -
          density (hllcStarStateRight uL uR n sL sR) *
            (velocity uR i + (sStar - normalVel uR n) * n i)) +
        sL * (momentum uL i - density (hllcStarStateLeft uL uR n sL sR) *
            (velocity uL i + (sStar - normalVel uL n) * n i)) +
        (momentum uR i * (velocity uR ⬝ᵥ n) + pressure uR * n i) -
        (momentum uL i * (velocity uL ⬝ᵥ n) + pressure uL * n i) =
        (density (hllcStarStateRight uL uR n sL sR) * (sR - sStar)) *
          (velocity uR i + (sStar - normalVel uR n) * n i) +
        (density (hllcStarStateLeft uL uR n sL sR) * (sStar - sL)) *
          (velocity uL i + (sStar - normalVel uL n) * n i) +
        momentum uR i * (normalVel uR n - sR) + momentum uL i * (sL - normalVel uL n) +
        (pressure uR - pressure uL) * n i := by
      rw [← normalVel_def uL n, ← normalVel_def uR n]; ring
    rw [hsplit, hqR_eq, hqL_eq, hmL, hmR, hllcMassFluxLeft_def, hllcMassFluxRight_def]
    have hni :
        density uR * (sR - normalVel uR n) * (velocity uR i + (sStar - normalVel uR n) * n i) +
          density uL * (normalVel uL n - sL) * (velocity uL i + (sStar - normalVel uL n) * n i) +
          density uR * velocity uR i * (normalVel uR n - sR) +
          density uL * velocity uL i * (sL - normalVel uL n) +
          (pressure uR - pressure uL) * n i =
        ((density uL * (normalVel uL n - sL) + density uR * (sR - normalVel uR n)) * sStar -
          (density uL * (normalVel uL n - sL) * normalVel uL n +
            density uR * (sR - normalVel uR n) * normalVel uR n +
            pressure uL - pressure uR)) * n i := by ring
    rw [hni, ← hllcMassFluxLeft_def, ← hllcMassFluxRight_def, hsStar_rel]; ring
  · simp only [totalEnergy_add, totalEnergy_sub, totalEnergy_smul, totalEnergy_mkState,
      totalEnergy_eGamma, totalEnergy_ePi, totalEnergy_zero, mul_zero, add_zero,
      totalEnergy_hllcStarStateLeft, totalEnergy_hllcStarStateRight]
    have hsplit :
        sR * (density (hllcStarStateRight uL uR n sL sR) * (totalEnergy uR / density uR +
            (sStar - normalVel uR n) * (sStar + pressure uR / hllcMassFluxRight uR n sR)) -
          totalEnergy uR) +
        sStar * (density (hllcStarStateLeft uL uR n sL sR) * (totalEnergy uL / density uL +
            (sStar - normalVel uL n) * (sStar - pressure uL / hllcMassFluxLeft uL n sL)) -
          density (hllcStarStateRight uL uR n sL sR) * (totalEnergy uR / density uR +
            (sStar - normalVel uR n) * (sStar + pressure uR / hllcMassFluxRight uR n sR))) +
        sL * (totalEnergy uL - density (hllcStarStateLeft uL uR n sL sR) *
          (totalEnergy uL / density uL +
            (sStar - normalVel uL n) * (sStar - pressure uL / hllcMassFluxLeft uL n sL))) +
        (totalEnergy uR + pressure uR) * (velocity uR ⬝ᵥ n) -
        (totalEnergy uL + pressure uL) * (velocity uL ⬝ᵥ n) =
        (density (hllcStarStateRight uL uR n sL sR) * (sR - sStar)) *
          (totalEnergy uR / density uR +
            (sStar - normalVel uR n) * (sStar + pressure uR / hllcMassFluxRight uR n sR)) +
        (density (hllcStarStateLeft uL uR n sL sR) * (sStar - sL)) *
          (totalEnergy uL / density uL +
            (sStar - normalVel uL n) * (sStar - pressure uL / hllcMassFluxLeft uL n sL)) +
        totalEnergy uR * (normalVel uR n - sR) + totalEnergy uL * (sL - normalVel uL n) +
        pressure uR * normalVel uR n - pressure uL * normalVel uL n := by
      rw [← normalVel_def uL n, ← normalVel_def uR n]; ring
    rw [hsplit, hqR_eq, hqL_eq]
    have hcancel_q :
        hllcMassFluxRight uR n sR * (totalEnergy uR / density uR +
            (sStar - normalVel uR n) * (sStar + pressure uR / hllcMassFluxRight uR n sR)) +
          hllcMassFluxLeft uL n sL * (totalEnergy uL / density uL +
            (sStar - normalVel uL n) * (sStar - pressure uL / hllcMassFluxLeft uL n sL)) +
          totalEnergy uR * (normalVel uR n - sR) + totalEnergy uL * (sL - normalVel uL n) +
          pressure uR * normalVel uR n - pressure uL * normalVel uL n =
        sStar * ((hllcMassFluxLeft uL n sL + hllcMassFluxRight uR n sR) * sStar -
          (hllcMassFluxLeft uL n sL * normalVel uL n + hllcMassFluxRight uR n sR * normalVel uR n +
            pressure uL - pressure uR)) := by
      field_simp [hρL, hρR, hqL, hqR]
      rw [hllcMassFluxLeft_def, hllcMassFluxRight_def]; ring
    rw [hcancel_q, hsStar_rel]; ring
  · simp only [gammaParam_add, gammaParam_sub, gammaParam_smul, gammaParam_mkState,
      gammaParam_eGamma, gammaParam_ePi, gammaParam_zero, gammaParam_hllcStarStateLeft,
      gammaParam_hllcStarStateRight]
    ring
  · simp only [piParam_add, piParam_sub, piParam_smul, piParam_mkState, piParam_eGamma,
      piParam_ePi, piParam_zero, piParam_hllcStarStateLeft, piParam_hllcStarStateRight]
    ring

/-- Unconditional approximate global consistency (eq. (62)) for the HLLC solver on admissible
states `u_L, u_R ∈ Ω_GM`. -/
theorem hllc_global_consistency {d : ℕ} {uL uR : Fin (d + 4) → ℝ}
    (huL : Admissible uL) (huR : Admissible uR) (n : Fin d → ℝ) :
    let sL := hllcWaveSpeedLeft uL uR n
    let sR := hllcWaveSpeedRight uL uR n
    let sStar := hllcStarSpeed uL uR n sL sR
    let uStarL := hllcStarStateLeft uL uR n sL sR
    let uStarR := hllcStarStateRight uL uR n sL sR
    sR • (uStarR - uR) + sStar • (uStarL - uStarR) + sL • (uL - uStarL) +
      physFluxDot uR n - physFluxDot uL n +
      sStar • ((gammaParam uR - gammaParam uL) • eGamma d +
        (piParam uR - piParam uL) • ePi d) = 0 := by
  have hint := hllcStarSpeed_interlacing huL huR n
  have hqL := hllcMassFluxLeft_pos huL huR n
  have hqR := hllcMassFluxRight_pos huL huR n
  exact hllc_global_consistency_of_speeds uL uR n huL.density_ne_zero huR.density_ne_zero
    hint.1.ne' hint.2.ne' hqL.ne' hqR.ne' (add_pos hqL hqR).ne'

/-- Four-way control-volume average identity (eq. (61)) equivalent to global consistency
(eq. (62)). -/
theorem hllc_four_way_integral {d : ℕ} {uL uR : Fin (d + 4) → ℝ}
    (huL : Admissible uL) (huR : Admissible uR) (n : Fin d → ℝ) (h Δt : ℝ) :
    let sL := hllcWaveSpeedLeft uL uR n
    let sR := hllcWaveSpeedRight uL uR n
    let sStar := hllcStarSpeed uL uR n sL sR
    let uStarL := hllcStarStateLeft uL uR n sL sR
    let uStarR := hllcStarStateRight uL uR n sL sR
    (h / 2 - sR * Δt) • uR + (Δt * (sR - sStar)) • uStarR +
        (Δt * (sStar - sL)) • uStarL + (sL * Δt + h / 2) • uL =
      (h / 2) • (uL + uR) -
        Δt • (physFluxDot uR n - physFluxDot uL n +
          sStar • ((gammaParam uR - gammaParam uL) • eGamma d +
            (piParam uR - piParam uL) • ePi d)) := by
  dsimp only
  have hcons := hllc_global_consistency huL huR n
  dsimp only at hcons
  ext j
  have hj := congrFun hcons j
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hj ⊢
  linear_combination Δt * hj

/-! ### Section 5.3 & 5.4.2: Approximate Riemann Solution, Fluctuations,
  and Interface Preservation -/

/-- Four-state self-similar HLLC approximate Riemann solution `W^{HLLC}(ξ; u_L, u_R, n)` for
general wave speeds `(s_L, s_R)` (eq. (60)). -/
def hllcApproxRiemannOfSpeeds {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ)
    (sL sR ξ : ℝ) : Fin (d + 4) → ℝ :=
  if ξ < sL then uL
  else if ξ < hllcStarSpeed uL uR n sL sR then hllcStarStateLeft uL uR n sL sR
  else if ξ < sR then hllcStarStateRight uL uR n sL sR
  else uR

/-- Four-state self-similar HLLC approximate Riemann solution `W^{HLLC}(ξ; u_L, u_R, n)` (eq. (60))
evaluated with the paper's wave speed estimates `hllcWaveSpeedLeft` and `hllcWaveSpeedRight`. -/
def hllcApproxRiemann {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ)
    (ξ : ℝ) : Fin (d + 4) → ℝ :=
  hllcApproxRiemannOfSpeeds uL uR n
    (hllcWaveSpeedLeft uL uR n) (hllcWaveSpeedRight uL uR n) ξ

/-- Left intermediate Rankine-Hugoniot flux `f^\star_L = f(u_L)·n + s_L (u^\star_L - u_L)`
(eq. (66a)). -/
def hllcFluxStarLeft {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ)
    (sL sR : ℝ) : Fin (d + 4) → ℝ :=
  physFluxDot uL n + sL • (hllcStarStateLeft uL uR n sL sR - uL)

/-- Right intermediate Rankine-Hugoniot flux `f^\star_R = f(u_R)·n + s_R (u^\star_R - u_R)`
(eq. (66b)). -/
def hllcFluxStarRight {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ)
    (sL sR : ℝ) : Fin (d + 4) → ℝ :=
  physFluxDot uR n + sR • (hllcStarStateRight uL uR n sL sR - uR)

/-- Left HLLC numerical fluctuation `D^-(u_L, u_R, n)` for general wave speeds `(s_L, s_R)`
(eq. (72a)). -/
def dHLLCMinusOfSpeeds {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ)
    (sL sR : ℝ) : Fin (d + 4) → ℝ :=
  let sStar := hllcStarSpeed uL uR n sL sR
  let uStarL := hllcStarStateLeft uL uR n sL sR
  let fStarR := hllcFluxStarRight uL uR n sL sR
  let ncTerm := sStar • ((gammaParam uR - gammaParam uL) • eGamma d +
    (piParam uR - piParam uL) • ePi d)
  if 0 < sL then 0
  else if 0 < sStar then sL • (uStarL - uL)
  else if 0 < sR then fStarR - physFluxDot uL n + ncTerm
  else physFluxDot uR n - physFluxDot uL n + ncTerm

/-- Right HLLC numerical fluctuation `D^+(u_L, u_R, n)` for general wave speeds `(s_L, s_R)`
derived from the control-volume integral eq. (71b) (`f^\star_L` in the `s_L < 0 < s^\star`
regime so eq. (73) holds). -/
def dHLLCPlusOfSpeeds {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ)
    (sL sR : ℝ) : Fin (d + 4) → ℝ :=
  let sStar := hllcStarSpeed uL uR n sL sR
  let uStarR := hllcStarStateRight uL uR n sL sR
  let fStarL := hllcFluxStarLeft uL uR n sL sR
  let ncTerm := sStar • ((gammaParam uR - gammaParam uL) • eGamma d +
    (piParam uR - piParam uL) • ePi d)
  if 0 < sL then physFluxDot uR n - physFluxDot uL n + ncTerm
  else if 0 < sStar then physFluxDot uR n - fStarL + ncTerm
  else if 0 < sR then sR • (uR - uStarR)
  else 0

/-- Literal printed right HLLC fluctuation from `main.tex:1326`, which writes `f^\star_R` instead of
`f^\star_L` in the `s_L < 0 < s^\star` branch. -/
def dHLLCPlusPrinted {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) : Fin (d + 4) → ℝ :=
  let sL := hllcWaveSpeedLeft uL uR n
  let sR := hllcWaveSpeedRight uL uR n
  let sStar := hllcStarSpeed uL uR n sL sR
  let uStarR := hllcStarStateRight uL uR n sL sR
  let fStarR := hllcFluxStarRight uL uR n sL sR
  let ncTerm := sStar • ((gammaParam uR - gammaParam uL) • eGamma d +
    (piParam uR - piParam uL) • ePi d)
  if 0 < sL then physFluxDot uR n - physFluxDot uL n + ncTerm
  else if 0 < sStar then physFluxDot uR n - fStarR + ncTerm
  else if 0 < sR then sR • (uR - uStarR)
  else 0

/-- Left HLLC numerical fluctuation `D^-(u_L, u_R, n)` (eq. (72a)) with the wave speed estimates of
Section 5.4.4. -/
def dHLLCMinus {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) : Fin (d + 4) → ℝ :=
  dHLLCMinusOfSpeeds uL uR n (hllcWaveSpeedLeft uL uR n) (hllcWaveSpeedRight uL uR n)

/-- Right HLLC numerical fluctuation `D^+(u_L, u_R, n)` (eq. (72b), corrected via eq. (71b)) with
the wave speed estimates of Section 5.4.4. -/
def dHLLCPlus {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) : Fin (d + 4) → ℝ :=
  dHLLCPlusOfSpeeds uL uR n (hllcWaveSpeedLeft uL uR n) (hllcWaveSpeedRight uL uR n)

lemma hllcApproxRiemannOfSpeeds_def {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ)
    (sL sR ξ : ℝ) :
    hllcApproxRiemannOfSpeeds uL uR n sL sR ξ =
      if ξ < sL then uL
      else if ξ < hllcStarSpeed uL uR n sL sR then hllcStarStateLeft uL uR n sL sR
      else if ξ < sR then hllcStarStateRight uL uR n sL sR
      else uR := by rfl

lemma hllcApproxRiemann_def {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) (ξ : ℝ) :
    hllcApproxRiemann uL uR n ξ =
      hllcApproxRiemannOfSpeeds uL uR n
        (hllcWaveSpeedLeft uL uR n) (hllcWaveSpeedRight uL uR n) ξ := by rfl

lemma hllcFluxStarLeft_def {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) (sL sR : ℝ) :
    hllcFluxStarLeft uL uR n sL sR =
      physFluxDot uL n + sL • (hllcStarStateLeft uL uR n sL sR - uL) := by rfl

lemma hllcFluxStarRight_def {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) (sL sR : ℝ) :
    hllcFluxStarRight uL uR n sL sR =
      physFluxDot uR n + sR • (hllcStarStateRight uL uR n sL sR - uR) := by rfl

lemma dHLLCMinusOfSpeeds_def {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) (sL sR : ℝ) :
    dHLLCMinusOfSpeeds uL uR n sL sR =
      let sStar := hllcStarSpeed uL uR n sL sR
      let uStarL := hllcStarStateLeft uL uR n sL sR
      let fStarR := hllcFluxStarRight uL uR n sL sR
      let ncTerm := sStar • ((gammaParam uR - gammaParam uL) • eGamma d +
        (piParam uR - piParam uL) • ePi d)
      if 0 < sL then 0
      else if 0 < sStar then sL • (uStarL - uL)
      else if 0 < sR then fStarR - physFluxDot uL n + ncTerm
      else physFluxDot uR n - physFluxDot uL n + ncTerm := by rfl

lemma dHLLCPlusOfSpeeds_def {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) (sL sR : ℝ) :
    dHLLCPlusOfSpeeds uL uR n sL sR =
      let sStar := hllcStarSpeed uL uR n sL sR
      let uStarR := hllcStarStateRight uL uR n sL sR
      let fStarL := hllcFluxStarLeft uL uR n sL sR
      let ncTerm := sStar • ((gammaParam uR - gammaParam uL) • eGamma d +
        (piParam uR - piParam uL) • ePi d)
      if 0 < sL then physFluxDot uR n - physFluxDot uL n + ncTerm
      else if 0 < sStar then physFluxDot uR n - fStarL + ncTerm
      else if 0 < sR then sR • (uR - uStarR)
      else 0 := by rfl

lemma dHLLCMinus_def {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    dHLLCMinus uL uR n =
      dHLLCMinusOfSpeeds uL uR n (hllcWaveSpeedLeft uL uR n) (hllcWaveSpeedRight uL uR n) := by
  rfl

lemma dHLLCPlus_def {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    dHLLCPlus uL uR n =
      dHLLCPlusOfSpeeds uL uR n (hllcWaveSpeedLeft uL uR n) (hllcWaveSpeedRight uL uR n) := by
  rfl

/-- Path-conservation-like sum identity (eq. (73), `main.tex:1335`) for general wave speeds. -/
theorem dHLLCMinusOfSpeeds_add_dHLLCPlusOfSpeeds {d : ℕ} (uL uR : Fin (d + 4) → ℝ)
    (n : Fin d → ℝ) (sL sR : ℝ) :
    dHLLCMinusOfSpeeds uL uR n sL sR + dHLLCPlusOfSpeeds uL uR n sL sR =
      physFluxDot uR n - physFluxDot uL n +
        hllcStarSpeed uL uR n sL sR •
          ((gammaParam uR - gammaParam uL) • eGamma d +
            (piParam uR - piParam uL) • ePi d) := by
  rw [dHLLCMinusOfSpeeds_def, dHLLCPlusOfSpeeds_def]
  dsimp only
  rw [hllcFluxStarLeft_def, hllcFluxStarRight_def]
  split_ifs <;> simp only [smul_add, smul_sub] <;> abel

/-- Path-conservation-like sum identity (eq. (73), `main.tex:1335`) for the HLLC fluctuations. -/
theorem dHLLCMinus_add_dHLLCPlus {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    dHLLCMinus uL uR n + dHLLCPlus uL uR n =
      physFluxDot uR n - physFluxDot uL n +
        hllcStarSpeed uL uR n (hllcWaveSpeedLeft uL uR n) (hllcWaveSpeedRight uL uR n) •
          ((gammaParam uR - gammaParam uL) • eGamma d +
            (piParam uR - piParam uL) • ePi d) :=
  dHLLCMinusOfSpeeds_add_dHLLCPlusOfSpeeds uL uR n _ _

/-- Counterexample witnessing that the literal printed `dHLLCPlusPrinted` (`main.tex:1326`, using
`f^\star_R` instead of `f^\star_L` for `s_L < 0 < s^\star`) violates eq. (73) across a
right-moving 1D contact discontinuity (`ρ_L = 1, ρ_R = 2, v = ![1], p = 1, Γ = 1, Π = 0`). -/
theorem not_path_conserv_dHLLCPlusPrinted :
    let uL : Fin 5 → ℝ := mkState 1 ![1] (3 / 2 : ℝ) 1 0
    let uR : Fin 5 → ℝ := mkState 2 ![2] 2 1 0
    let n : Fin 1 → ℝ := ![1]
    Admissible uL ∧ Admissible uR ∧
      dHLLCMinus uL uR n + dHLLCPlusPrinted uL uR n ≠
        physFluxDot uR n - physFluxDot uL n +
          hllcStarSpeed uL uR n (hllcWaveSpeedLeft uL uR n) (hllcWaveSpeedRight uL uR n) •
            ((gammaParam uR - gammaParam uL) • eGamma 1 +
              (piParam uR - piParam uL) • ePi 1) := by
  intro uL uR n
  have huL : Admissible uL := by
    refine admissible_iff.2 ⟨by simp [uL], ?_, by simp [uL], by simp [uL]⟩
    simp [uL, internalEnergyDensity_def, pInf_def, pInfOfParams_def]; norm_num
  have huR : Admissible uR := by
    refine admissible_iff.2 ⟨by simp [uR], ?_, by simp [uR], by simp [uR]⟩
    simp [uR, internalEnergyDensity_def, pInf_def, pInfOfParams_def]; norm_num
  have hvL : velocity uL = ![1] := by
    ext i; fin_cases i; simp [uL, velocity_def]
  have hvR : velocity uR = ![1] := by
    ext i; fin_cases i; simp [uR, velocity_def]
  have hpL : pressure uL = 1 := by
    simp only [pressure_def, internalEnergyDensity_def, uL, density_mkState, momentum_mkState,
      totalEnergy_mkState, gammaParam_mkState, piParam_mkState, Fin.sum_univ_one, Fin.isValue,
      Matrix.cons_val_zero]
    norm_num
  have hpR : pressure uR = 1 := by
    simp only [pressure_def, internalEnergyDensity_def, uR, density_mkState, momentum_mkState,
      totalEnergy_mkState, gammaParam_mkState, piParam_mkState, Fin.sum_univ_one, Fin.isValue,
      Matrix.cons_val_zero]
    norm_num
  have hgL : gamma uL = 2 := by simp [gamma_def, gammaOfGamma_def, uL]; norm_num
  have hgR : gamma uR = 2 := by simp [gamma_def, gammaOfGamma_def, uR]; norm_num
  have hpInfL : pInf uL = 0 := by simp [pInf_def, pInfOfParams_def, uL]
  have hpInfR : pInf uR = 0 := by simp [pInf_def, pInfOfParams_def, uR]
  have huLn : normalVel uL n = 1 := by simp [normalVel_def, hvL, n]
  have huRn : normalVel uR n = 1 := by simp [normalVel_def, hvR, n]
  have hcLH : hllcSoundSpeedLeft uL uR = Real.sqrt 2 := by
    simp [hllcSoundSpeedLeft_def, hllcGammaMax_def, hgL, hgR, hpL, hpInfL, uL]
  have hcRH : hllcSoundSpeedRight uL uR = 1 := by
    simp [hllcSoundSpeedRight_def, hllcGammaMax_def, hgL, hgR, hpR, hpInfR, uR]
  have hsL : hllcWaveSpeedLeft uL uR n = 1 - Real.sqrt 2 := by
    simp [hllcWaveSpeedLeft_def, hllcTildeSpeeds_def, hpL, hpR, huLn, huRn, hcLH]
  have hsR : hllcWaveSpeedRight uL uR n = 2 := by
    simp [hllcWaveSpeedRight_def, hllcTildeSpeeds_def, hpL, hpR, huLn, huRn, hcRH]; norm_num
  have hsL_neg : hllcWaveSpeedLeft uL uR n < 0 := by
    rw [hsL]
    have h12 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    linarith
  have hsStar : hllcStarSpeed uL uR n (hllcWaveSpeedLeft uL uR n) (hllcWaveSpeedRight uL uR n) =
      1 := by
    have hqPos := add_pos (hllcMassFluxLeft_pos huL huR n) (hllcMassFluxRight_pos huL huR n)
    rw [hllcStarSpeed_def, huLn, huRn, hpL, hpR]; field_simp [hqPos.ne']; ring
  have huStarL :
      hllcStarStateLeft uL uR n (hllcWaveSpeedLeft uL uR n) (hllcWaveSpeedRight uL uR n) = uL := by
    rw [hllcStarStateLeft_def]; dsimp only
    rw [hsStar, huLn, hsL, hpL, hllcMassFluxLeft_def, huLn]
    apply state_ext
    · simp [uL]
    · ext i; fin_cases i; simp [uL, hvL]
    · simp [uL]
    · simp [uL]
    · simp [uL]
  have huStarR :
      hllcStarStateRight uL uR n (hllcWaveSpeedLeft uL uR n) (hllcWaveSpeedRight uL uR n) = uR := by
    rw [hllcStarStateRight_def]; dsimp only
    rw [hsStar, huRn, hsR, hpR, hllcMassFluxRight_def, huRn]
    apply state_ext
    · simp [uR]; norm_num
    · ext i; fin_cases i; simp [uR, hvR]; norm_num
    · simp [uR]; norm_num
    · simp [uR]
    · simp [uR]
  have hsum_zero : dHLLCMinus uL uR n + dHLLCPlusPrinted uL uR n = 0 := by
    rw [dHLLCMinus_def, dHLLCMinusOfSpeeds_def, dHLLCPlusPrinted]; dsimp only
    rw [hsStar, hllcFluxStarRight_def, huStarL, huStarR]
    split_ifs with h1 h2 h3
    · linarith
    · ext j
      simp only [uL, uR, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply,
        gammaParam_mkState, piParam_mkState, smul_eq_mul]
      ring
    · norm_num at h2
    · norm_num at h2
  refine ⟨huL, huR, ?_⟩
  intro heq
  rw [hsum_zero, hsStar] at heq
  have hd0 := congrFun heq ⟨0, by omega⟩
  rw [← density_def (physFluxDot uR n - physFluxDot uL n +
    (1 : ℝ) • ((gammaParam uR - gammaParam uL) • eGamma 1 +
      (piParam uR - piParam uL) • ePi 1))] at hd0
  rw [physFluxDot_apply huL.density_ne_zero, physFluxDot_apply huR.density_ne_zero] at hd0
  simp [uL, uR, n, hvL, hvR, hpL, hpR] at hd0
  norm_num at hd0

/-! ### Section 5.4.2: Uniform Velocity & Pressure (Material Interfaces) and Pure Phases -/

/-- Under uniform velocity `v_L = v_R` and uniform pressure `p_L = p_R`, the HLLC star pressure
equals `p_L` and the contact speed equals `u_L = v_L · n` (`main.tex:1457`). -/
theorem hllcStarPressure_and_speed_of_uniform_vel_press {d : ℕ} (uL uR : Fin (d + 4) → ℝ)
    (n : Fin d → ℝ) {sL sR : ℝ}
    (hv : velocity uL = velocity uR) (hp : pressure uL = pressure uR)
    (hqSum : hllcMassFluxLeft uL n sL + hllcMassFluxRight uR n sR ≠ 0) :
    hllcStarPressure uL uR n sL sR = pressure uL ∧
      hllcStarSpeed uL uR n sL sR = normalVel uL n := by
  have hun : normalVel uL n = normalVel uR n := by simp [normalVel_def, hv]
  rw [hllcStarPressure_def, hllcStarSpeed_def, hp, hun]
  constructor <;> · field_simp [hqSum]; ring

/-- Under uniform velocity `v_L = v_R` and uniform pressure `p_L = p_R`, the left and right HLLC
intermediate states coincide with `u_L` and `u_R`, respectively. -/
theorem hllcStarStates_of_uniform_vel_press {d : ℕ} {uL uR : Fin (d + 4) → ℝ}
    (hρL : density uL ≠ 0) (hρR : density uR ≠ 0) (n : Fin d → ℝ) {sL sR : ℝ}
    (hv : velocity uL = velocity uR) (hp : pressure uL = pressure uR)
    (hsLu : normalVel uL n ≠ sL) (hsRu : sR ≠ normalVel uR n)
    (hqSum : hllcMassFluxLeft uL n sL + hllcMassFluxRight uR n sR ≠ 0) :
    hllcStarStateLeft uL uR n sL sR = uL ∧ hllcStarStateRight uL uR n sL sR = uR := by
  have hps := hllcStarPressure_and_speed_of_uniform_vel_press uL uR n hv hp hqSum
  have hun : normalVel uL n = normalVel uR n := by simp [normalVel_def, hv]
  constructor
  · apply state_ext
    · rw [density_hllcStarStateLeft, hps.2]; field_simp [hsLu]
    · ext i; rw [momentum_hllcStarStateLeft, density_hllcStarStateLeft, hps.2]
      have hρ : ((normalVel uL n - sL) / (normalVel uL n - sL)) * density uL = density uL := by
        field_simp [hsLu]
      rw [hρ, sub_self, zero_mul, add_zero, momentum_eq_density_mul_velocity hρL]
    · rw [totalEnergy_hllcStarStateLeft, density_hllcStarStateLeft, hps.2]
      have hρ : ((normalVel uL n - sL) / (normalVel uL n - sL)) * density uL = density uL := by
        field_simp [hsLu]
      rw [hρ, sub_self, zero_mul, add_zero]; field_simp [hρL]
    · exact gammaParam_hllcStarStateLeft uL uR n sL sR
    · exact piParam_hllcStarStateLeft uL uR n sL sR
  · apply state_ext
    · rw [density_hllcStarStateRight, hps.2, hun]; field_simp [hsRu]
    · ext i; rw [momentum_hllcStarStateRight, density_hllcStarStateRight, hps.2, hun]
      have hρ : ((sR - normalVel uR n) / (sR - normalVel uR n)) * density uR = density uR := by
        field_simp [hsRu]
      rw [hρ, sub_self, zero_mul, add_zero, momentum_eq_density_mul_velocity hρR]
    · rw [totalEnergy_hllcStarStateRight, density_hllcStarStateRight, hps.2, hun]
      have hρ : ((sR - normalVel uR n) / (sR - normalVel uR n)) * density uR = density uR := by
        field_simp [hsRu]
      rw [hρ, sub_self, zero_mul, add_zero]; field_simp [hρR]
    · exact gammaParam_hllcStarStateRight uL uR n sL sR
    · exact piParam_hllcStarStateRight uL uR n sL sR

/-- Consistency of `dHLLCMinus` and `dHLLCPlus` on `Ω_GM` (eq. (22), `main.tex:502`). -/
theorem dHLLC_consistent {d : ℕ} {u : Fin (d + 4) → ℝ} (hu : Admissible u) (n : Fin d → ℝ) :
    dHLLCMinus u u n = 0 ∧ dHLLCPlus u u n = 0 := by
  have hqL := hllcMassFluxLeft_pos hu hu n
  have hqR := hllcMassFluxRight_pos hu hu n
  have hsLu : normalVel u n ≠ hllcWaveSpeedLeft u u n := by
    linarith [hllcWaveSpeedLeft_le_minWaveSpeed hu hu n, hu.soundSpeed_pos]
  have hsRu : hllcWaveSpeedRight u u n ≠ normalVel u n := by
    linarith [maxWaveSpeed_le_hllcWaveSpeedRight hu hu n, hu.soundSpeed_pos]
  have hstars := hllcStarStates_of_uniform_vel_press hu.density_ne_zero hu.density_ne_zero n
    rfl rfl hsLu hsRu (add_pos hqL hqR).ne'
  rw [dHLLCMinus_def, dHLLCPlus_def, dHLLCMinusOfSpeeds_def, dHLLCPlusOfSpeeds_def]
  dsimp only
  rw [hllcFluxStarLeft_def, hllcFluxStarRight_def, hstars.1, hstars.2]
  simp

/-- Material-interface preservation (Section 5.4.2, eq. (81), `main.tex:1459`): when
`v_L = v_R` and `p_L = p_R` on admissible states `u_L, u_R ∈ Ω_GM`, both `D^-(u_L, u_R, n)` and
`D^+(u_L, u_R, n)` preserve uniform velocity and pressure across the interface. -/
theorem dHLLC_material_interface {d : ℕ} {uL uR : Fin (d + 4) → ℝ}
    (huL : Admissible uL) (huR : Admissible uR)
    (hv : velocity uL = velocity uR) (hp : pressure uL = pressure uR) (n : Fin d → ℝ) :
    (momentum (dHLLCMinus uL uR n) = density (dHLLCMinus uL uR n) • velocity uL ∧
      totalEnergy (dHLLCMinus uL uR n) =
        ((velocity uL ⬝ᵥ velocity uL) / 2) * density (dHLLCMinus uL uR n) +
          pressure uL * gammaParam (dHLLCMinus uL uR n) + piParam (dHLLCMinus uL uR n)) ∧
    (momentum (dHLLCPlus uL uR n) = density (dHLLCPlus uL uR n) • velocity uL ∧
      totalEnergy (dHLLCPlus uL uR n) =
        ((velocity uL ⬝ᵥ velocity uL) / 2) * density (dHLLCPlus uL uR n) +
          pressure uL * gammaParam (dHLLCPlus uL uR n) + piParam (dHLLCPlus uL uR n)) := by
  have hun : normalVel uL n = normalVel uR n := by simp [normalVel_def, hv]
  have hqL := hllcMassFluxLeft_pos huL huR n
  have hqR := hllcMassFluxRight_pos huL huR n
  have hqSum := (add_pos hqL hqR).ne'
  have hsLu : normalVel uL n ≠ hllcWaveSpeedLeft uL uR n := by
    linarith [hllcWaveSpeedLeft_le_minWaveSpeed huL huR n, huL.soundSpeed_pos]
  have hsRu : hllcWaveSpeedRight uL uR n ≠ normalVel uR n := by
    linarith [maxWaveSpeed_le_hllcWaveSpeedRight huL huR n, huR.soundSpeed_pos]
  have hps := hllcStarPressure_and_speed_of_uniform_vel_press uL uR n hv hp hqSum
  have hstars := hllcStarStates_of_uniform_vel_press huL.density_ne_zero huR.density_ne_zero n
    hv hp hsLu hsRu hqSum
  set jumpFlux := physFluxDot uR n - physFluxDot uL n +
    normalVel uL n • ((gammaParam uR - gammaParam uL) • eGamma d +
      (piParam uR - piParam uL) • ePi d)
  have hEL : totalEnergy uL =
      pressure uL * gammaParam uL + piParam uL +
        (1 / 2 : ℝ) * density uL * (velocity uL ⬝ᵥ velocity uL) := by
    rw [totalEnergy_eq_internal_add_kinetic huL.density_ne_zero,
      internalEnergyDensity_eq_pressure_mul_gammaParam huL.gammaParam_ne_zero]
  have hER : totalEnergy uR =
      pressure uL * gammaParam uR + piParam uR +
        (1 / 2 : ℝ) * density uR * (velocity uL ⬝ᵥ velocity uL) := by
    rw [totalEnergy_eq_internal_add_kinetic huR.density_ne_zero,
      internalEnergyDensity_eq_pressure_mul_gammaParam huR.gammaParam_ne_zero, hv, hp]
  have hjump_props :
      momentum jumpFlux = density jumpFlux • velocity uL ∧
      totalEnergy jumpFlux =
        ((velocity uL ⬝ᵥ velocity uL) / 2) * density jumpFlux +
          pressure uL * gammaParam jumpFlux + piParam jumpFlux := by
    dsimp only [jumpFlux]
    rw [physFluxDot_apply huL.density_ne_zero, physFluxDot_apply huR.density_ne_zero]
    constructor
    · ext i
      simp only [momentum_add, momentum_sub, momentum_smul, momentum_mkState,
        momentum_eGamma, momentum_ePi, density_add, density_sub, density_smul, density_mkState,
        density_eGamma, density_ePi, Pi.smul_apply, smul_eq_mul, mul_zero, add_zero, hv, hp,
        momentum_eq_density_mul_velocity huL.density_ne_zero i,
        momentum_eq_density_mul_velocity huR.density_ne_zero i]
      ring
    · simp only [totalEnergy_add, totalEnergy_sub, totalEnergy_smul,
        totalEnergy_mkState, totalEnergy_eGamma, totalEnergy_ePi, density_add, density_sub,
        density_smul, density_mkState, density_eGamma, density_ePi, gammaParam_add, gammaParam_sub,
        gammaParam_smul, gammaParam_mkState, gammaParam_eGamma, gammaParam_ePi, piParam_add,
        piParam_sub, piParam_smul, piParam_mkState, piParam_eGamma, piParam_ePi,
        mul_zero, add_zero, mul_one,
        show velocity uR ⬝ᵥ n = normalVel uR n from rfl,
        show velocity uL ⬝ᵥ n = normalVel uL n from rfl]
      rw [hEL, hER, hv, hp, hun]; ring
  have hzero_props :
      momentum (0 : Fin (d + 4) → ℝ) = density (0 : Fin (d + 4) → ℝ) • velocity uL ∧
      totalEnergy (0 : Fin (d + 4) → ℝ) =
        ((velocity uL ⬝ᵥ velocity uL) / 2) * density (0 : Fin (d + 4) → ℝ) +
          pressure uL * gammaParam (0 : Fin (d + 4) → ℝ) + piParam (0 : Fin (d + 4) → ℝ) :=
    ⟨by ext i; simp, by simp⟩
  rw [dHLLCMinus_def, dHLLCPlus_def, dHLLCMinusOfSpeeds_def, dHLLCPlusOfSpeeds_def]
  dsimp only
  rw [hps.2, hstars.1, hstars.2, hllcFluxStarLeft_def, hllcFluxStarRight_def,
    hstars.1, hstars.2]
  simp only [sub_self, smul_zero, add_zero]
  split_ifs
  · exact ⟨hzero_props, hjump_props⟩
  · exact ⟨hzero_props, hjump_props⟩
  · exact ⟨hjump_props, hzero_props⟩
  · exact ⟨hjump_props, hzero_props⟩

/-- Pure-phase preservation (Section 5.4.2, `main.tex:1462`): when `Γ_L = Γ_R` and `Π_L = Π_R`,
the `Γ` and `Π` components of `D^-(u_L, u_R, n)` and `D^+(u_L, u_R, n)` vanish identically. -/
theorem dHLLC_purePhase {d : ℕ} {uL uR : Fin (d + 4) → ℝ}
    (hΓ : gammaParam uL = gammaParam uR) (hPi : piParam uL = piParam uR) (n : Fin d → ℝ) :
    gammaParam (dHLLCMinus uL uR n) = 0 ∧ piParam (dHLLCMinus uL uR n) = 0 ∧
      gammaParam (dHLLCPlus uL uR n) = 0 ∧ piParam (dHLLCPlus uL uR n) = 0 := by
  rw [dHLLCMinus_def, dHLLCPlus_def, dHLLCMinusOfSpeeds_def, dHLLCPlusOfSpeeds_def]
  dsimp only
  rw [hllcFluxStarLeft_def, hllcFluxStarRight_def]
  split_ifs <;> simp [hΓ, hPi, gammaParam_physFluxDot, piParam_physFluxDot]

end

end Papers.arxiv_2203_11184
