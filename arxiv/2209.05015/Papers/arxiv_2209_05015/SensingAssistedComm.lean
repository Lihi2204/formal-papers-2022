module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weijie Yuan, Zhiqiang Wei, Shuangyang Li,
   Robert Schober, Giuseppe Caire, "Orthogonal Time Frequency Space Modulation -- Part III: ISAC
   and Potential Applications", arXiv:2209.05015 (v1), https://arxiv.org/abs/2209.05015.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2209_05015.SteeringAndChannels
public import Papers.arxiv_2209_05015.Transforms

import Mathlib.Probability.Moments.Basic

/-!
# Sensing-Assisted OTFS Communications, Kinematic Prediction, and BPSK Performance

Formalization of Section III-B of Weijie Yuan, Zhiqiang Wei, Shuangyang Li, Robert Schober, and
Giuseppe Caire, *Orthogonal Time Frequency Space Modulation -- Part III: ISAC and Potential
Applications* (`arXiv:2209.05015v1`).

## Main declarations

* `oneWayDelay`, `oneWayDoppler`, `radialVelocity`, `radialVelocity_of_roundTrip`: conversion
  between round-trip sensing delay/Doppler parameters and one-way communication parameters.
* `estimatePosition`, `norm_estimatePosition`, `two_mul_norm_estimatePosition_div`,
  `estimateVelocity`, `norm_estimateVelocity`: 2D target localization and velocity recovery on
  `EuclideanSpace ℝ (Fin 2)`.
* `predictPosition`, `predictRange`, `predictDelay`, `predictChannelGain`, `predictAngle`,
  `predictAngle_predictPosition_zero`, `predictAngle_predictPosition_radial`: linear kinematic
  prediction, range/gain prediction, and exact angle recovery on `(-π / 2, π / 2)`.
* `paperEq17Angle`, `erratum_eq17_angle_mismatch_of_pos`, `erratum_eq17_angle_mismatch`:
  formalization of the inverted ratio in Eq. (17) and counterexamples showing mismatch against
  the Eq. (14)–(15) broadside angle convention.
* `ddPreEqualize`, `otfsDemod_commReceivedTimeSignal_ddPreEqualize`,
  `otfsDemod_commReceivedTimeSignal_preEqualize_exact`, `otfsDemod_commReceivedTimeSignal_eq18`,
  `otfsDemod_commReceivedTimeSignal_preEqualize_residualError`,
  `exists_sensingAssisted_preEqualize_rectPulse`: delay-Doppler pre-equalization, end-to-end
  channel compensation theorem, residual gain/phase error bound, and rectangular-pulse witness.
* `simM`, `simN`, `simCarrierFreq`, `simSubcarrierSpacing`, `simBandwidth`, `simRCS`,
  `simReflectionArea`, `dbmToWatt`, `sim_radar_params_eq`, `gaussianQ`, `bpskBer`,
  `bpsk_ml_detection_error_prob`, `bpskBer_strictAntiOn`, `bpskBer_le_exp_neg`: simulation
  parameter identities, Gaussian `Q`-function, exact BPSK maximum-likelihood sign-detection
  error probability in AWGN, strict monotonicity in SNR, and Chernoff upper bound.

## Source correspondence

`OTFS_tutorial.tex` (`arXiv:2209.05015v1`):
* Section III-B (lines 342–349): `oneWayDelay`, `oneWayDoppler`, `radialVelocity`,
  `radialVelocity_of_roundTrip`.
* Section III-B, Eq. (14)–(15): `estimatePosition`, `norm_estimatePosition`,
  `two_mul_norm_estimatePosition_div`, `estimateVelocity`, `norm_estimateVelocity`.
* Section III-B, Eq. (16)–(17) (lines 350–359): `predictPosition`, `predictRange`,
  `predictDelay`, `predictChannelGain`, `predictAngle`, `predictAngle_predictPosition_zero`,
  `predictAngle_predictPosition_radial`.
* Section III-B, Eq. (18) (lines 359–363): `ddPreEqualize`,
  `otfsDemod_commReceivedTimeSignal_ddPreEqualize`,
  `otfsDemod_commReceivedTimeSignal_preEqualize_exact`, `otfsDemod_commReceivedTimeSignal_eq18`,
  `otfsDemod_commReceivedTimeSignal_preEqualize_residualError`,
  `exists_sensingAssisted_preEqualize_rectPulse`.
* Section III-B (line 365) & Fig. 2: `simM`, `simN`, `simCarrierFreq`, `simSubcarrierSpacing`,
  `simBandwidth_eq`, `dbmToWatt_simTxPower`, `sim_radar_params_eq`, `gaussianQ`, `bpskBer`,
  `bpsk_ml_detection_error_prob`, `bpskBer_strictAntiOn`, `bpskBer_le_exp_neg`.

## Formalization Notes

* Section III-B, Eq. (17) (lines 354–356 of `OTFS_tutorial.tex` in `arXiv:2209.05015v1`): given
  the coordinate convention in Eq. (14)–(15) where $\hat{p}_{x,i} = \frac{1}{2} c\hat{\eta}_i
  \sin\hat{\theta}_i$ and $\hat{p}_{y,i} = \frac{1}{2} c\hat{\eta}_i \cos\hat{\theta}_i$ (with
  $\theta_i \in (-\pi/2, \pi/2)$ measured from the $y$-axis broadside), we have
  $\tan \theta_i = p_{x,i} / p_{y,i}$, so the predicted angle is
  $\tilde{\theta}_i = \arctan(\tilde{p}_{x,i} / \tilde{p}_{y,i})$ (`predictAngle`). Literal
  Eq. (17) instead writes $\tilde{\theta}_i = \arctan(\tilde{p}_{y,i} / \tilde{p}_{x,i})$
  (`paperEq17Angle`), which yields the complementary angle $\pi/2 - \theta_i$ on $(0, \pi/2)$
  (`erratum_eq17_angle_complement`). For $\theta = \pi/6 \in (-\pi/2, \pi/2)$ and any $c > 0$,
  $\eta > 0$ (including $c = 3 \times 10^8$, $\eta = 10^{-6}$), `paperEq17Angle` evaluates to
  $\pi / 3 \neq \pi / 6$ (`erratum_eq17_angle_mismatch_of_pos`, `erratum_eq17_angle_mismatch`).
-/

public section

open scoped BigOperators NNReal Real
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2209_05015

/-! ### Round-Trip vs One-Way Delay, Doppler, and Radial Velocity -/

section RoundTripOneWay

/-- One-way communication delay corresponding to a round-trip radar sensing delay `η`. -/
noncomputable def oneWayDelay (η : ℝ) : ℝ := η / 2

theorem oneWayDelay_def (η : ℝ) : oneWayDelay η = η / 2 := by
  rfl

@[simp, grind =]
theorem oneWayDelay_apply (η : ℝ) : oneWayDelay η = η / 2 := by
  rfl

/-- Round-trip sensing delay equals twice the one-way communication delay. -/
theorem oneWayDelay_mul_two (η : ℝ) : 2 * oneWayDelay η = η := by
  rw [oneWayDelay_apply]
  ring

/-- Nonnegativity of `oneWayDelay η` for `0 ≤ η`. -/
theorem oneWayDelay_nonneg {η : ℝ} (hη : 0 ≤ η) : 0 ≤ oneWayDelay η := by
  rw [oneWayDelay_apply]
  linarith

/-- Strict positivity of `oneWayDelay η` for `0 < η`. -/
theorem oneWayDelay_pos {η : ℝ} (hη : 0 < η) : 0 < oneWayDelay η := by
  rw [oneWayDelay_apply]
  linarith

/-- One-way communication Doppler shift corresponding to a round-trip sensing Doppler `υ`. -/
noncomputable def oneWayDoppler (υ : ℝ) : ℝ := υ / 2

theorem oneWayDoppler_def (υ : ℝ) : oneWayDoppler υ = υ / 2 := by
  rfl

@[simp, grind =]
theorem oneWayDoppler_apply (υ : ℝ) : oneWayDoppler υ = υ / 2 := by
  rfl

/-- Round-trip sensing Doppler equals twice the one-way communication Doppler. -/
theorem oneWayDoppler_mul_two (υ : ℝ) : 2 * oneWayDoppler υ = υ := by
  rw [oneWayDoppler_apply]
  ring

/-- Radial velocity $v_r = c \nu / f_c$ from propagation speed `c`, carrier frequency `f_c`,
and one-way Doppler shift `ν`. -/
noncomputable def radialVelocity (c f_c ν : ℝ) : ℝ := c * ν / f_c

theorem radialVelocity_def (c f_c ν : ℝ) : radialVelocity c f_c ν = c * ν / f_c := by
  rfl

@[simp, grind =]
theorem radialVelocity_apply (c f_c ν : ℝ) : radialVelocity c f_c ν = c * ν / f_c := by
  rfl

/-- Radial velocity expressed directly in terms of the round-trip sensing Doppler `ϕ`. -/
theorem radialVelocity_of_roundTrip (c f_c ϕ : ℝ) :
    c * oneWayDoppler ϕ / f_c = c * ϕ / (2 * f_c) := by
  rw [oneWayDoppler_apply]
  ring

/-- Equivalence of `radialVelocity` applied to `oneWayDoppler ϕ` with `c * ϕ / (2 * f_c)`. -/
theorem radialVelocity_oneWayDoppler (c f_c ϕ : ℝ) :
    radialVelocity c f_c (oneWayDoppler ϕ) = c * ϕ / (2 * f_c) := by
  rw [radialVelocity_apply, radialVelocity_of_roundTrip]

/-- Consistency of round-trip range delay `2 * d / c` with one-way delay `d / c`. -/
theorem oneWayDelay_two_mul_div (c d : ℝ) : oneWayDelay (2 * d / c) = d / c := by
  rw [oneWayDelay_apply]
  ring

/-- Consistency of round-trip Doppler `2 * v_r * f_c / c` with `radialVelocity`. -/
theorem radialVelocity_of_roundTrip_vel {c f_c : ℝ} (hc : c ≠ 0) (hf : f_c ≠ 0) (v_r : ℝ) :
    radialVelocity c f_c (oneWayDoppler (2 * v_r * f_c / c)) = v_r := by
  rw [radialVelocity_oneWayDoppler]
  field_simp [hc, hf]

end RoundTripOneWay

/-! ### 2D Target Localization and Velocity Recovery -/

section Localization

/-- Estimated 2D target position `[p_x, p_y]ᵀ` in `EuclideanSpace ℝ (Fin 2)` from propagation
speed `c`, round-trip delay `η`, and angle `θ` measured from the `y`-axis broadside. -/
noncomputable def estimatePosition (c η θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[c * η * Real.sin θ / 2, c * η * Real.cos θ / 2]

theorem estimatePosition_def (c η θ : ℝ) :
    estimatePosition c η θ = !₂[c * η * Real.sin θ / 2, c * η * Real.cos θ / 2] := by
  rfl

@[simp, grind =]
theorem estimatePosition_apply_zero (c η θ : ℝ) :
    estimatePosition c η θ 0 = c * η * Real.sin θ / 2 := by
  rfl

@[simp, grind =]
theorem estimatePosition_apply_one (c η θ : ℝ) :
    estimatePosition c η θ 1 = c * η * Real.cos θ / 2 := by
  rfl

/-- Scalar-multiple representation of `estimatePosition`. -/
theorem estimatePosition_eq_smul (c η θ : ℝ) :
    estimatePosition c η θ = (c * η / 2) • !₂[Real.sin θ, Real.cos θ] := by
  ext i
  fin_cases i <;> simp <;> ring

/-- Exact Euclidean range norm of `estimatePosition`: `‖estimatePosition c η θ‖ = c * η / 2`
for `0 ≤ c` and `0 ≤ η`. -/
theorem norm_estimatePosition {c η : ℝ} (hc : 0 ≤ c) (hη : 0 ≤ η) (θ : ℝ) :
    ‖estimatePosition c η θ‖ = c * η / 2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [estimatePosition_apply_zero, estimatePosition_apply_one, Real.norm_eq_abs, sq_abs]
  have hsq : (c * η * Real.sin θ / 2) ^ 2 + (c * η * Real.cos θ / 2) ^ 2 = (c * η / 2) ^ 2 := by
    calc (c * η * Real.sin θ / 2) ^ 2 + (c * η * Real.cos θ / 2) ^ 2
        = (c * η / 2) ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      _ = (c * η / 2) ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
  rw [hsq, Real.sqrt_sq (by positivity)]

/-- Round-trip delay consistency of `estimatePosition`: `2 * ‖estimatePosition c η θ‖ / c = η`
whenever `0 < c` and `0 ≤ η`. -/
theorem two_mul_norm_estimatePosition_div {c η : ℝ} (hc : 0 < c) (hη : 0 ≤ η) (θ : ℝ) :
    2 * ‖estimatePosition c η θ‖ / c = η := by
  rw [norm_estimatePosition hc.le hη θ]
  field_simp [hc.ne']

/-- One-way propagation delay recovered from the Euclidean range of `estimatePosition`. -/
theorem norm_estimatePosition_div_eq_oneWayDelay {c η : ℝ} (hc : 0 < c) (hη : 0 ≤ η) (θ : ℝ) :
    ‖estimatePosition c η θ‖ / c = oneWayDelay η := by
  rw [norm_estimatePosition hc.le hη θ, oneWayDelay_apply]
  field_simp [hc.ne']

/-- Estimated 2D target velocity `[v_x, v_y]ᵀ` in `EuclideanSpace ℝ (Fin 2)` from radial speed
`v_r` and angle `θ` measured from the `y`-axis broadside. -/
noncomputable def estimateVelocity (v_r θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[v_r * Real.sin θ, v_r * Real.cos θ]

theorem estimateVelocity_def (v_r θ : ℝ) :
    estimateVelocity v_r θ = !₂[v_r * Real.sin θ, v_r * Real.cos θ] := by
  rfl

@[simp, grind =]
theorem estimateVelocity_apply_zero (v_r θ : ℝ) :
    estimateVelocity v_r θ 0 = v_r * Real.sin θ := by
  rfl

@[simp, grind =]
theorem estimateVelocity_apply_one (v_r θ : ℝ) :
    estimateVelocity v_r θ 1 = v_r * Real.cos θ := by
  rfl

/-- Scalar-multiple representation of `estimateVelocity`. -/
theorem estimateVelocity_eq_smul (v_r θ : ℝ) :
    estimateVelocity v_r θ = v_r • !₂[Real.sin θ, Real.cos θ] := by
  ext i
  fin_cases i <;> simp

/-- Exact Euclidean speed norm of `estimateVelocity`: `‖estimateVelocity v_r θ‖ = |v_r|`. -/
theorem norm_estimateVelocity (v_r θ : ℝ) : ‖estimateVelocity v_r θ‖ = |v_r| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [estimateVelocity_apply_zero, estimateVelocity_apply_one, Real.norm_eq_abs, sq_abs]
  have hsq : (v_r * Real.sin θ) ^ 2 + (v_r * Real.cos θ) ^ 2 = v_r ^ 2 := by
    calc (v_r * Real.sin θ) ^ 2 + (v_r * Real.cos θ) ^ 2
        = v_r ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      _ = v_r ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
  rw [hsq, Real.sqrt_sq_eq_abs]

/-- Velocity vector recovered directly from round-trip sensing Doppler `ϕ` and angle `θ`. -/
theorem estimateVelocity_of_roundTrip (c f_c ϕ θ : ℝ) :
    estimateVelocity (radialVelocity c f_c (oneWayDoppler ϕ)) θ =
      !₂[c * ϕ * Real.sin θ / (2 * f_c), c * ϕ * Real.cos θ / (2 * f_c)] := by
  rw [radialVelocity_oneWayDoppler]
  ext i
  fin_cases i <;> simp <;> ring

end Localization

/-! ### Kinematic Prediction, Repaired Angle Formula, and Erratum -/

section KinematicPrediction

/-- Linear kinematic position prediction $\tilde{\mathbf{p}} = \hat{\mathbf{p}} + \Delta T \,
\hat{\mathbf{v}}$ over one transmission block of duration `ΔT`. -/
def predictPosition (p v : EuclideanSpace ℝ (Fin 2)) (ΔT : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  p + ΔT • v

theorem predictPosition_def (p v : EuclideanSpace ℝ (Fin 2)) (ΔT : ℝ) :
    predictPosition p v ΔT = p + ΔT • v := by
  rfl

@[simp, grind =]
theorem predictPosition_apply (p v : EuclideanSpace ℝ (Fin 2)) (ΔT : ℝ) (i : Fin 2) :
    predictPosition p v ΔT i = p i + ΔT * v i := by
  rfl

@[simp]
theorem predictPosition_zero (p v : EuclideanSpace ℝ (Fin 2)) :
    predictPosition p v 0 = p := by
  simp [predictPosition_def]

/-- Sequential additive composition of linear kinematic predictions over durations
`ΔT₁` and `ΔT₂`. -/
theorem predictPosition_add (p v : EuclideanSpace ℝ (Fin 2)) (ΔT₁ ΔT₂ : ℝ) :
    predictPosition (predictPosition p v ΔT₁) v ΔT₂ = predictPosition p v (ΔT₁ + ΔT₂) := by
  simp only [predictPosition_def, add_smul]
  abel

/-- Radial kinematic trajectory when `p = estimatePosition c η θ` and
`v = estimateVelocity v_r θ`. -/
theorem predictPosition_estimatePosition_radial (c η v_r θ ΔT : ℝ) :
    predictPosition (estimatePosition c η θ) (estimateVelocity v_r θ) ΔT =
      (v_r * ΔT + c * η / 2) • !₂[Real.sin θ, Real.cos θ] := by
  ext i
  fin_cases i <;> simp <;> ring

/-- Predicted target range $\tilde{d} = \|\tilde{\mathbf{p}}\|$. -/
noncomputable def predictRange (p_tilde : EuclideanSpace ℝ (Fin 2)) : ℝ := ‖p_tilde‖

theorem predictRange_def (p_tilde : EuclideanSpace ℝ (Fin 2)) :
    predictRange p_tilde = ‖p_tilde‖ := by
  rfl

@[simp, grind =]
theorem predictRange_apply (p_tilde : EuclideanSpace ℝ (Fin 2)) :
    predictRange p_tilde = ‖p_tilde‖ := by
  rfl

/-- Nonnegativity of the predicted target range `predictRange p_tilde`. -/
theorem predictRange_nonneg (p_tilde : EuclideanSpace ℝ (Fin 2)) : 0 ≤ predictRange p_tilde :=
  norm_nonneg p_tilde

/-- Predicted range for a purely radial trajectory with nonnegative updated range. -/
theorem predictRange_predictPosition_radial {c η v_r ΔT : ℝ}
    (hpos : 0 ≤ v_r * ΔT + c * η / 2) (θ : ℝ) :
    predictRange (predictPosition (estimatePosition c η θ) (estimateVelocity v_r θ) ΔT) =
      v_r * ΔT + c * η / 2 := by
  rw [predictRange_apply, predictPosition_estimatePosition_radial, norm_smul,
    Real.norm_of_nonneg hpos]
  have hunit : ‖(!₂[Real.sin θ, Real.cos θ] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs, Real.sin_sq_add_cos_sq]
  rw [hunit, mul_one]

/-- Predicted one-way propagation delay `predictRange p_tilde / c`. -/
noncomputable def predictDelay (c : ℝ) (p_tilde : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  predictRange p_tilde / c

theorem predictDelay_def (c : ℝ) (p_tilde : EuclideanSpace ℝ (Fin 2)) :
    predictDelay c p_tilde = predictRange p_tilde / c := by
  rfl

@[simp, grind =]
theorem predictDelay_apply (c : ℝ) (p_tilde : EuclideanSpace ℝ (Fin 2)) :
    predictDelay c p_tilde = predictRange p_tilde / c := by
  rfl

/-- Predicted one-way delay evaluated at `estimatePosition c η θ` recovers `oneWayDelay η`. -/
theorem predictDelay_estimatePosition {c η : ℝ} (hc : 0 < c) (hη : 0 ≤ η) (θ : ℝ) :
    predictDelay c (estimatePosition c η θ) = oneWayDelay η := by
  rw [predictDelay_apply, predictRange_apply, norm_estimatePosition_div_eq_oneWayDelay hc hη θ]

/-- Predicted free-space LoS communication channel gain from predicted 2D target position. -/
noncomputable def predictChannelGain (c f_c : ℝ) (p_tilde : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  losChannelGain c f_c (predictRange p_tilde)

theorem predictChannelGain_def (c f_c : ℝ) (p_tilde : EuclideanSpace ℝ (Fin 2)) :
    predictChannelGain c f_c p_tilde = losChannelGain c f_c (predictRange p_tilde) := by
  rfl

@[simp, grind =]
theorem predictChannelGain_apply (c f_c : ℝ) (p_tilde : EuclideanSpace ℝ (Fin 2)) :
    predictChannelGain c f_c p_tilde = losChannelGain c f_c (predictRange p_tilde) := by
  rfl

/-- Strict positivity of `predictChannelGain` for `c, f_c > 0` and nonzero `p_tilde`. -/
theorem predictChannelGain_pos {c f_c : ℝ} (hc : 0 < c) (hf : 0 < f_c)
    {p_tilde : EuclideanSpace ℝ (Fin 2)} (hp : p_tilde ≠ 0) :
    0 < predictChannelGain c f_c p_tilde := by
  rw [predictChannelGain_apply, predictRange_apply]
  exact losChannelGain_pos hc hf (norm_pos_iff.mpr hp)

/-- Range-scaling formula for `predictChannelGain` on nonzero predicted positions. -/
theorem predictChannelGain_eq_div {c f_c : ℝ} (hc : 0 < c) (hf : 0 < f_c)
    {p_tilde : EuclideanSpace ℝ (Fin 2)} (hp : p_tilde ≠ 0) :
    predictChannelGain c f_c p_tilde =
      Real.sqrt (c / (4 * Real.pi * f_c)) / predictRange p_tilde := by
  rw [predictChannelGain_apply, predictRange_apply]
  exact losChannelGain_eq_div hc hf (norm_pos_iff.mpr hp)

/-- Predicted channel gain at zero prediction horizon `ΔT = 0` equals the current LoS gain at
range `c * η / 2`. -/
theorem predictChannelGain_predictPosition_zero {c η f_c : ℝ} (hc : 0 ≤ c) (hη : 0 ≤ η) (θ : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    predictChannelGain c f_c (predictPosition (estimatePosition c η θ) v 0) =
      losChannelGain c f_c (c * η / 2) := by
  rw [predictChannelGain_apply, predictPosition_zero, predictRange_apply,
    norm_estimatePosition hc hη θ]

/-- Repaired angle prediction $\tilde{\theta} = \arctan(\tilde{p}_x / \tilde{p}_y)$ consistent
with the broadside convention where `θ = 0` points along the positive `y`-axis. -/
noncomputable def predictAngle (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.arctan (p 0 / p 1)

theorem predictAngle_def (p : EuclideanSpace ℝ (Fin 2)) :
    predictAngle p = Real.arctan (p 0 / p 1) := by
  rfl

@[simp, grind =]
theorem predictAngle_apply (p : EuclideanSpace ℝ (Fin 2)) :
    predictAngle p = Real.arctan (p 0 / p 1) := by
  rfl

/-- Exact recovery of broadside angle `θ ∈ (-π / 2, π / 2)` for any strictly positive radial
multiple of `(sin θ, cos θ)`. -/
theorem predictAngle_smul_dir {r : ℝ} (hr : 0 < r) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    predictAngle (r • !₂[Real.sin θ, Real.cos θ]) = θ := by
  have hcos : Real.cos θ ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩).ne'
  rw [predictAngle_apply]
  simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [mul_div_mul_left _ _ hr.ne', ← Real.tan_eq_sin_div_cos]
  exact Real.arctan_tan (by linarith [hθ.1]) hθ.2

/-- Exact angle recovery from `estimatePosition c η θ` for `c > 0`, `η > 0`, and
`θ ∈ (-π / 2, π / 2)`. -/
theorem predictAngle_estimatePosition {c η : ℝ} (hc : 0 < c) (hη : 0 < η) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    predictAngle (estimatePosition c η θ) = θ := by
  rw [estimatePosition_eq_smul]
  exact predictAngle_smul_dir (by positivity) hθ

/-- Exact angle recovery at `ΔT = 0` after kinematic prediction. -/
theorem predictAngle_predictPosition_zero {c η : ℝ} (hc : 0 < c) (hη : 0 < η) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) (v : EuclideanSpace ℝ (Fin 2)) :
    predictAngle (predictPosition (estimatePosition c η θ) v 0) = θ := by
  rw [predictPosition_zero]
  exact predictAngle_estimatePosition hc hη hθ

/-- Exact angle recovery under radial velocity motion whenever the updated range
`v_r * ΔT + c * η / 2` stays strictly positive. -/
theorem predictAngle_predictPosition_radial {c η v_r ΔT : ℝ}
    (hpos : 0 < v_r * ΔT + c * η / 2) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    predictAngle (predictPosition (estimatePosition c η θ) (estimateVelocity v_r θ) ΔT) = θ := by
  rw [predictPosition_estimatePosition_radial]
  exact predictAngle_smul_dir hpos hθ

/-- Exact angle recovery under outward/stationary radial velocity motion (`0 ≤ v_r`, `0 ≤ ΔT`)
for `0 < c`, `0 < η`, and `θ ∈ (-π / 2, π / 2)`. -/
theorem predictAngle_predictPosition_radial_of_nonneg {c η v_r ΔT : ℝ} (hc : 0 < c) (hη : 0 < η)
    (hv : 0 ≤ v_r) (hΔT : 0 ≤ ΔT) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    predictAngle (predictPosition (estimatePosition c η θ) (estimateVelocity v_r θ) ΔT) = θ :=
  predictAngle_predictPosition_radial (by positivity) hθ

/-- Literal inverted ratio `arctan (p 1 / p 0)` appearing in the source preprint. -/
noncomputable def paperEq17Angle (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.arctan (p 1 / p 0)

theorem paperEq17Angle_def (p : EuclideanSpace ℝ (Fin 2)) :
    paperEq17Angle p = Real.arctan (p 1 / p 0) := by
  rfl

@[simp, grind =]
theorem paperEq17Angle_apply (p : EuclideanSpace ℝ (Fin 2)) :
    paperEq17Angle p = Real.arctan (p 1 / p 0) := by
  rfl

/-- For any angle `θ ∈ (0, π / 2)`, `paperEq17Angle (estimatePosition c η θ)` returns the
complementary angle `π / 2 - θ`. -/
theorem erratum_eq17_angle_complement {c η : ℝ} (hc : 0 < c) (hη : 0 < η) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    paperEq17Angle (estimatePosition c η θ) = Real.pi / 2 - θ := by
  have hθ_full : θ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ_full.1], hθ_full.2⟩
  have htan_pos : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ.2
  have hratio : estimatePosition c η θ 1 / estimatePosition c η θ 0 = (Real.tan θ)⁻¹ := by
    simp only [estimatePosition_apply_zero, estimatePosition_apply_one, Real.tan_eq_sin_div_cos,
      inv_div]
    have hcη : c * η ≠ 0 := (mul_pos hc hη).ne'
    field_simp [hcη, hsin_pos.ne', hcos_pos.ne']
  rw [paperEq17Angle_apply, hratio, Real.arctan_inv_of_pos htan_pos,
    Real.arctan_tan (by linarith [hθ_full.1]) hθ_full.2]

/-- General erratum counterexample: for any `c > 0`, `η > 0`, and `θ = π / 6 ∈ (-π / 2, π / 2)`,
`paperEq17Angle (estimatePosition c η (π / 6))` returns `π / 3 ≠ π / 6`. -/
theorem erratum_eq17_angle_mismatch_of_pos {c η : ℝ} (hc : 0 < c) (hη : 0 < η) :
    let p := estimatePosition c η (Real.pi / 6)
    (Real.pi / 6) ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) ∧
      paperEq17Angle p = Real.pi / 3 ∧ paperEq17Angle p ≠ Real.pi / 6 := by
  intro p
  have hmem : Real.pi / 6 ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcomp := erratum_eq17_angle_complement hc hη
    (show Real.pi / 6 ∈ Set.Ioo 0 (Real.pi / 2) from
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
  have heq : paperEq17Angle p = Real.pi / 3 := by
    dsimp [p]
    rw [hcomp]
    ring
  refine ⟨hmem, heq, ?_⟩
  rw [heq]
  intro hcontra
  linarith [Real.pi_pos]

/-- Concrete physical erratum counterexample with `c = 3e8` m/s, `η = 1e-6` s, and
`θ = π / 6`: `paperEq17Angle` evaluates to `π / 3 ≠ π / 6`. -/
theorem erratum_eq17_angle_mismatch :
    let p := estimatePosition 3e8 1e-6 (Real.pi / 6)
    (Real.pi / 6) ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) ∧
      paperEq17Angle p = Real.pi / 3 ∧ paperEq17Angle p ≠ Real.pi / 6 :=
  erratum_eq17_angle_mismatch_of_pos (by norm_num) (by norm_num)

end KinematicPrediction

/-! ### Downlink Delay-Doppler Pre-Equalization and Channel Compensation -/

section DownlinkPreEqualization

variable {M N : ℕ}

/-- Base-station delay-Doppler pre-equalizer scaling by `α_tilde⁻¹` and pre-shifting forward by
`(+l_tilde, +k_tilde)` to cancel a predicted channel shift `(-l_tilde, -k_tilde)`. -/
noncomputable def ddPreEqualize (α_tilde : ℂ) (l_tilde : Fin M) (k_tilde : Fin N)
    (X_DD : Fin M × Fin N → ℂ) : Fin M × Fin N → ℂ :=
  fun p ↦ α_tilde⁻¹ * X_DD (p.1 + l_tilde, p.2 + k_tilde)

theorem ddPreEqualize_def (α_tilde : ℂ) (l_tilde : Fin M) (k_tilde : Fin N)
    (X_DD : Fin M × Fin N → ℂ) :
    ddPreEqualize α_tilde l_tilde k_tilde X_DD =
      fun p ↦ α_tilde⁻¹ * X_DD (p.1 + l_tilde, p.2 + k_tilde) := by
  rfl

@[simp, grind =]
theorem ddPreEqualize_apply (α_tilde : ℂ) (l_tilde : Fin M) (k_tilde : Fin N)
    (X_DD : Fin M × Fin N → ℂ) (p : Fin M × Fin N) :
    ddPreEqualize α_tilde l_tilde k_tilde X_DD p =
      α_tilde⁻¹ * X_DD (p.1 + l_tilde, p.2 + k_tilde) := by
  rfl

/-- Representation of `ddPreEqualize` via `Matrix.circShift2D (-l_tilde, -k_tilde)`. -/
theorem ddPreEqualize_eq_smul_circShift2D [NeZero M] [NeZero N] (α_tilde : ℂ)
    (l_tilde : Fin M) (k_tilde : Fin N) (X_DD : Fin M × Fin N → ℂ) :
    ddPreEqualize α_tilde l_tilde k_tilde X_DD =
      α_tilde⁻¹ • Matrix.circShift2D (-l_tilde, -k_tilde) X_DD := by
  ext p
  simp only [ddPreEqualize_apply, Pi.smul_apply, smul_eq_mul, Matrix.circShift2D_apply,
    sub_neg_eq_add]

/-- General delay-Doppler input-output relation for a pre-equalized OTFS transmission over a
single-path LoS communication channel. -/
theorem otfsDemod_commReceivedTimeSignal_ddPreEqualize [NeZero M] [NeZero N] {N_u N_t : ℕ}
    (T Δf : ℝ) (hT : 0 < T) (hΔf : 0 < Δf) (hTΔf : T * Δf = 1)
    (l₀ l_tilde : Fin M) (k₀ k_tilde : Fin N) (τ ν : ℝ)
    (hτ : τ = (l₀.val : ℝ) / ((M : ℝ) * Δf)) (hν : ν = (k₀.val : ℝ) / ((N : ℝ) * T))
    (h : ℂ) (u : Fin N_u → ℂ) (f : Fin N_t → ℂ) (θ : ℝ) (α_tilde : ℂ)
    (gtx grx : ℝ → ℂ) (X_DD : Fin M × Fin N → ℂ) (z : ℝ → ℂ)
    (hint : ∀ n n' : Fin N, ∀ m m' : Fin M,
      Integrable (fun u' : ℝ ↦ gtx u' * star (grx (u' - (((n.val : ℝ) - (n'.val : ℝ)) * T - τ))) *
        Complex.exp (-2 * ↑Real.pi * Complex.I *
          (((m.val : ℂ) - (m'.val : ℂ)) * (Δf : ℂ) - (ν : ℂ)) * (u' : ℂ))))
    (hbi : ∀ n n' : Fin N, ∀ m m' : Fin M,
      crossAmbiguity grx gtx (((n.val : ℝ) - (n'.val : ℝ)) * T - τ)
        (((m.val : ℝ) - (m'.val : ℝ)) * Δf - ν) = if n = n' ∧ m = m' then 1 else 0)
    (hz : ∀ p : Fin M × Fin N, Integrable (fun t : ℝ ↦ z t *
      star (grx (t - (p.2.val : ℝ) * T)) *
      Complex.exp (-2 * ↑Real.pi * Complex.I * (p.1.val : ℂ) * (Δf : ℂ) *
        ((t : ℂ) - (p.2.val : ℂ) * (T : ℂ)))))
    (l : Fin M) (k : Fin N) :
    let α : ℂ := h * (star u ⬝ᵥ ulaSteering N_u θ) * (star (ulaSteering N_t θ) ⬝ᵥ f)
    otfsDemod T Δf grx (commReceivedTimeSignal h u f θ τ ν
      (otfsMod T Δf gtx (ddPreEqualize α_tilde l_tilde k_tilde X_DD)) z) (l, k) =
      (α / α_tilde) * X_DD (l - l₀ + l_tilde, k - k₀ + k_tilde) +
        otfsDemod T Δf grx z (l, k) := by
  intro α
  let X_pre := ddPreEqualize α_tilde l_tilde k_tilde X_DD
  have hsig : commReceivedTimeSignal h u f θ τ ν (otfsMod T Δf gtx X_pre) z =
      fun t ↦ α * otfsMod T Δf gtx X_pre (t - τ) *
        Complex.exp (2 * ↑Real.pi * Complex.I * (ν : ℂ) * ((t : ℂ) - (τ : ℂ))) + z t := by
    ext t
    rw [commReceivedTimeSignal_apply]
  rw [hsig, otfsDemod_singlePath_noisy T Δf hT hΔf hTΔf l₀ k₀ τ ν hτ hν α gtx grx X_pre
    z hint hbi hz l k]
  simp only [X_pre, ddPreEqualize_apply]
  ring

/-- Exact pre-equalization cancellation when predicted `(α_tilde, l_tilde, k_tilde)` equals the
true channel `(α, l₀, k₀)` with `α ≠ 0`, plus post-scaling by composite array gain `G_t`. -/
theorem otfsDemod_commReceivedTimeSignal_preEqualize_exact [NeZero M] [NeZero N] {N_u N_t : ℕ}
    (T Δf : ℝ) (hT : 0 < T) (hΔf : 0 < Δf) (hTΔf : T * Δf = 1)
    (l₀ : Fin M) (k₀ : Fin N) (τ ν : ℝ)
    (hτ : τ = (l₀.val : ℝ) / ((M : ℝ) * Δf)) (hν : ν = (k₀.val : ℝ) / ((N : ℝ) * T))
    (h : ℂ) (u : Fin N_u → ℂ) (f : Fin N_t → ℂ) (θ : ℝ)
    (hα : h * (star u ⬝ᵥ ulaSteering N_u θ) * (star (ulaSteering N_t θ) ⬝ᵥ f) ≠ 0)
    (G_t : ℂ) (gtx grx : ℝ → ℂ) (X_DD : Fin M × Fin N → ℂ) (z : ℝ → ℂ)
    (hint : ∀ n n' : Fin N, ∀ m m' : Fin M,
      Integrable (fun u' : ℝ ↦ gtx u' * star (grx (u' - (((n.val : ℝ) - (n'.val : ℝ)) * T - τ))) *
        Complex.exp (-2 * ↑Real.pi * Complex.I *
          (((m.val : ℂ) - (m'.val : ℂ)) * (Δf : ℂ) - (ν : ℂ)) * (u' : ℂ))))
    (hbi : ∀ n n' : Fin N, ∀ m m' : Fin M,
      crossAmbiguity grx gtx (((n.val : ℝ) - (n'.val : ℝ)) * T - τ)
        (((m.val : ℝ) - (m'.val : ℝ)) * Δf - ν) = if n = n' ∧ m = m' then 1 else 0)
    (hz : ∀ p : Fin M × Fin N, Integrable (fun t : ℝ ↦ z t *
      star (grx (t - (p.2.val : ℝ) * T)) *
      Complex.exp (-2 * ↑Real.pi * Complex.I * (p.1.val : ℂ) * (Δf : ℂ) *
        ((t : ℂ) - (p.2.val : ℂ) * (T : ℂ)))))
    (l : Fin M) (k : Fin N) :
    let α : ℂ := h * (star u ⬝ᵥ ulaSteering N_u θ) * (star (ulaSteering N_t θ) ⬝ᵥ f)
    let Z_DD : Fin M × Fin N → ℂ := G_t • otfsDemod T Δf grx z
    G_t • otfsDemod T Δf grx (commReceivedTimeSignal h u f θ τ ν
      (otfsMod T Δf gtx (ddPreEqualize α l₀ k₀ X_DD)) z) (l, k) =
      G_t • X_DD (l, k) + Z_DD (l, k) := by
  intro α Z_DD
  have hio := otfsDemod_commReceivedTimeSignal_ddPreEqualize T Δf hT hΔf hTΔf l₀ l₀ k₀ k₀ τ ν
    hτ hν h u f θ α gtx grx X_DD z hint hbi hz l k
  simp only [smul_eq_mul] at hio ⊢
  rw [hio, div_self hα, one_mul, sub_add_cancel, sub_add_cancel]
  simp only [Z_DD, Pi.smul_apply, smul_eq_mul]
  ring

/-- **End-to-end sensing-assisted downlink pre-equalization theorem**: when kinematic prediction
`p_tilde` accurately predicts the target range `d` and angle `θ` (`predictRange p_tilde = d` and
`predictAngle p_tilde = θ`), BS-side pre-equalization of the predicted LoS path gain and DD shift
simplifies the demodulated received OTFS signal to `G_t • X_DD (l, k) + Z_DD (l, k)`, where `G_t`
is the composite aligned array gain `(N_u : ℂ) * ((Real.sqrt (p_pow * N_t) : ℝ) : ℂ)`. -/
theorem otfsDemod_commReceivedTimeSignal_eq18 [NeZero M] [NeZero N] {N_u N_t : ℕ}
    (hNt : 1 ≤ N_t) {c f_c d p_pow : ℝ} (hc : 0 < c) (hf : 0 < f_c) (hd : 0 < d) (hp : 0 ≤ p_pow)
    (p_tilde : EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
    (h_range : predictRange p_tilde = d) (h_angle : predictAngle p_tilde = θ)
    (T Δf : ℝ) (hT : 0 < T) (hΔf : 0 < Δf) (hTΔf : T * Δf = 1)
    (l₀ : Fin M) (k₀ : Fin N) (τ ν : ℝ)
    (hτ : τ = (l₀.val : ℝ) / ((M : ℝ) * Δf)) (hν : ν = (k₀.val : ℝ) / ((N : ℝ) * T))
    (gtx grx : ℝ → ℂ) (X_DD : Fin M × Fin N → ℂ) (z : ℝ → ℂ)
    (hint : ∀ n n' : Fin N, ∀ m m' : Fin M,
      Integrable (fun u' : ℝ ↦ gtx u' * star (grx (u' - (((n.val : ℝ) - (n'.val : ℝ)) * T - τ))) *
        Complex.exp (-2 * ↑Real.pi * Complex.I *
          (((m.val : ℂ) - (m'.val : ℂ)) * (Δf : ℂ) - (ν : ℂ)) * (u' : ℂ))))
    (hbi : ∀ n n' : Fin N, ∀ m m' : Fin M,
      crossAmbiguity grx gtx (((n.val : ℝ) - (n'.val : ℝ)) * T - τ)
        (((m.val : ℝ) - (m'.val : ℝ)) * Δf - ν) = if n = n' ∧ m = m' then 1 else 0)
    (hz : ∀ p : Fin M × Fin N, Integrable (fun t : ℝ ↦ z t *
      star (grx (t - (p.2.val : ℝ) * T)) *
      Complex.exp (-2 * ↑Real.pi * Complex.I * (p.1.val : ℂ) * (Δf : ℂ) *
        ((t : ℂ) - (p.2.val : ℂ) * (T : ℂ)))))
    (l : Fin M) (k : Fin N) :
    let h : ℂ := (losChannelGain c f_c d : ℂ)
    let h_tilde : ℂ := (predictChannelGain c f_c p_tilde : ℂ)
    let u : Fin N_u → ℂ := ulaSteering N_u (predictAngle p_tilde)
    let f : Fin N_t → ℂ := txBeamVector N_t p_pow (predictAngle p_tilde)
    let G_t : ℂ := (N_u : ℂ) * ((Real.sqrt (p_pow * N_t) : ℝ) : ℂ)
    let Z_DD : Fin M × Fin N → ℂ := otfsDemod T Δf grx z
    otfsDemod T Δf grx (commReceivedTimeSignal h u f θ τ ν
      (otfsMod T Δf gtx (ddPreEqualize h_tilde l₀ k₀ X_DD)) z) (l, k) =
      G_t • X_DD (l, k) + Z_DD (l, k) := by
  intro h h_tilde u f G_t Z_DD
  have hh_eq : h_tilde = h := by
    simp only [h_tilde, h, predictChannelGain_apply, h_range]
  have hh_ne : h ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (losChannelGain_pos hc hf hd).ne'
  have hu_dot : star u ⬝ᵥ ulaSteering N_u θ = (N_u : ℂ) := by
    simp only [u, h_angle, dotProduct_star_ulaSteering_self]
  have hf_dot : star (ulaSteering N_t θ) ⬝ᵥ f = ((Real.sqrt (p_pow * N_t) : ℝ) : ℂ) := by
    simp only [f, h_angle, dotProduct_star_ulaSteering_txBeamVector hNt hp θ]
  have hio := otfsDemod_commReceivedTimeSignal_ddPreEqualize T Δf hT hΔf hTΔf l₀ l₀ k₀ k₀ τ ν
    hτ hν h u f θ h_tilde gtx grx X_DD z hint hbi hz l k
  dsimp only at hio
  rw [hio, hh_eq, hu_dot, hf_dot, sub_add_cancel, sub_add_cancel]
  have hdiv : h * (N_u : ℂ) * ((Real.sqrt (p_pow * N_t) : ℝ) : ℂ) / h = G_t := by
    dsimp only [G_t]
    field_simp [hh_ne]
  rw [hdiv]
  rfl

/-- Residual signal error bound under exact delay-Doppler shift alignment `(l_tilde, k_tilde) =
(l₀, k₀)` and imperfect scalar gain/phase prediction `α_tilde ≈ α`. -/
theorem otfsDemod_commReceivedTimeSignal_preEqualize_residualError [NeZero M] [NeZero N]
    {N_u N_t : ℕ} (T Δf : ℝ) (hT : 0 < T) (hΔf : 0 < Δf) (hTΔf : T * Δf = 1)
    (l₀ : Fin M) (k₀ : Fin N) (τ ν : ℝ)
    (hτ : τ = (l₀.val : ℝ) / ((M : ℝ) * Δf)) (hν : ν = (k₀.val : ℝ) / ((N : ℝ) * T))
    (h : ℂ) (u : Fin N_u → ℂ) (f : Fin N_t → ℂ) (θ : ℝ) (α_tilde : ℂ)
    (gtx grx : ℝ → ℂ) (X_DD : Fin M × Fin N → ℂ) (z : ℝ → ℂ)
    (hint : ∀ n n' : Fin N, ∀ m m' : Fin M,
      Integrable (fun u' : ℝ ↦ gtx u' * star (grx (u' - (((n.val : ℝ) - (n'.val : ℝ)) * T - τ))) *
        Complex.exp (-2 * ↑Real.pi * Complex.I *
          (((m.val : ℂ) - (m'.val : ℂ)) * (Δf : ℂ) - (ν : ℂ)) * (u' : ℂ))))
    (hbi : ∀ n n' : Fin N, ∀ m m' : Fin M,
      crossAmbiguity grx gtx (((n.val : ℝ) - (n'.val : ℝ)) * T - τ)
        (((m.val : ℝ) - (m'.val : ℝ)) * Δf - ν) = if n = n' ∧ m = m' then 1 else 0)
    (hz : ∀ p : Fin M × Fin N, Integrable (fun t : ℝ ↦ z t *
      star (grx (t - (p.2.val : ℝ) * T)) *
      Complex.exp (-2 * ↑Real.pi * Complex.I * (p.1.val : ℂ) * (Δf : ℂ) *
        ((t : ℂ) - (p.2.val : ℂ) * (T : ℂ)))))
    (l : Fin M) (k : Fin N) :
    let α : ℂ := h * (star u ⬝ᵥ ulaSteering N_u θ) * (star (ulaSteering N_t θ) ⬝ᵥ f)
    let Z_DD : Fin M × Fin N → ℂ := otfsDemod T Δf grx z
    ‖otfsDemod T Δf grx (commReceivedTimeSignal h u f θ τ ν
        (otfsMod T Δf gtx (ddPreEqualize α_tilde l₀ k₀ X_DD)) z) (l, k) -
      (X_DD (l, k) + Z_DD (l, k))‖ = ‖(α / α_tilde - 1) * X_DD (l, k)‖ := by
  intro α Z_DD
  have hio := otfsDemod_commReceivedTimeSignal_ddPreEqualize T Δf hT hΔf hTΔf l₀ l₀ k₀ k₀ τ ν
    hτ hν h u f θ α_tilde gtx grx X_DD z hint hbi hz l k
  dsimp only at hio
  rw [hio, sub_add_cancel, sub_add_cancel]
  have hdiff : (α / α_tilde) * X_DD (l, k) + Z_DD (l, k) - (X_DD (l, k) + Z_DD (l, k)) =
      (α / α_tilde - 1) * X_DD (l, k) := by
    ring
  rw [hdiff]

/-- Rectangular-pulse non-vacuity witness for `otfsDemod_commReceivedTimeSignal_eq18` on
nontrivial grid dimensions `M ≥ 2`, `N ≥ 2` and broadside angle `θ ∈ (-π / 2, π / 2)`. -/
theorem exists_sensingAssisted_preEqualize_rectPulse (M N N_u N_t : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hNt : 1 ≤ N_t) {c f_c η p_pow T Δf : ℝ} (hc : 0 < c) (hf : 0 < f_c) (hη : 0 < η)
    (hp : 0 ≤ p_pow) (hT : 0 < T) (hTΔf : T * Δf = 1) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) (X_DD : Fin M × Fin N → ℂ)
    (l : Fin M) (k : Fin N) :
    let p_tilde := estimatePosition c η θ
    let d := c * η / 2
    let h : ℂ := (losChannelGain c f_c d : ℂ)
    let h_tilde : ℂ := (predictChannelGain c f_c p_tilde : ℂ)
    let u : Fin N_u → ℂ := ulaSteering N_u (predictAngle p_tilde)
    let f : Fin N_t → ℂ := txBeamVector N_t p_pow (predictAngle p_tilde)
    let G_t : ℂ := (N_u : ℂ) * ((Real.sqrt (p_pow * N_t) : ℝ) : ℂ)
    otfsDemod T Δf (rectPulse T) (commReceivedTimeSignal h u f θ 0 0
      (otfsMod T Δf (rectPulse T) (ddPreEqualize h_tilde ⟨0, by omega⟩ ⟨0, by omega⟩ X_DD)) 0)
      (l, k) = G_t • X_DD (l, k) := by
  have : NeZero M := ⟨by omega⟩
  have : NeZero N := ⟨by omega⟩
  have hΔf : 0 < Δf := by nlinarith
  have hd : 0 < c * η / 2 := by positivity
  have h_range : predictRange (estimatePosition c η θ) = c * η / 2 := by
    rw [predictRange_apply, norm_estimatePosition hc.le hη.le θ]
  have h_angle : predictAngle (estimatePosition c η θ) = θ :=
    predictAngle_estimatePosition hc hη hθ
  have hint : ∀ n n' : Fin N, ∀ m m' : Fin M,
      Integrable (fun u' : ℝ ↦ rectPulse T u' *
        star (rectPulse T (u' - (((n.val : ℝ) - (n'.val : ℝ)) * T - 0))) *
        Complex.exp (-2 * ↑Real.pi * Complex.I *
          (((m.val : ℂ) - (m'.val : ℂ)) * (Δf : ℂ) - (0 : ℂ)) * (u' : ℂ))) :=
    fun n n' m m' ↦ integrable_crossAmbiguity_rectPulse hT Δf n n' m m'
  have hbi : ∀ n n' : Fin N, ∀ m m' : Fin M,
      crossAmbiguity (rectPulse T) (rectPulse T) (((n.val : ℝ) - (n'.val : ℝ)) * T - 0)
        (((m.val : ℝ) - (m'.val : ℝ)) * Δf - 0) = if n = n' ∧ m = m' then 1 else 0 := by
    intro n n' m m'
    simp only [sub_zero]
    exact rectPulse_crossAmbiguity hT hTΔf n n' m m'
  have hz : ∀ p : Fin M × Fin N, Integrable (fun t : ℝ ↦ (0 : ℂ) *
      star (rectPulse T (t - (p.2.val : ℝ) * T)) *
      Complex.exp (-2 * ↑Real.pi * Complex.I * (p.1.val : ℂ) * (Δf : ℂ) *
        ((t : ℂ) - (p.2.val : ℂ) * (T : ℂ)))) := by
    intro p
    simp only [zero_mul]
    exact integrable_zero _ _ _
  have heq := otfsDemod_commReceivedTimeSignal_eq18 (M := M) (N := N) (N_u := N_u) (N_t := N_t)
    hNt hc hf hd hp (estimatePosition c η θ) θ h_range h_angle T Δf hT hΔf hTΔf
    ⟨0, by omega⟩ ⟨0, by omega⟩ 0 0
    (by simp) (by simp) (rectPulse T) (rectPulse T) X_DD 0 hint hbi hz l k
  dsimp only at heq ⊢
  rw [heq, otfsDemod_zero, Pi.zero_apply, add_zero]

end DownlinkPreEqualization

/-! ### Simulation Parameters and BPSK BER Performance in AWGN -/

section SimulationAndBPSK

/-- Delay-grid size `M = 128` used in the OTFS-ISAC simulation. -/
def simM : ℕ := 128

theorem simM_def : simM = 128 := by rfl

/-- Doppler-grid size `N = 20` used in the OTFS-ISAC simulation. -/
def simN : ℕ := 20

theorem simN_def : simN = 20 := by rfl

/-- Carrier frequency `3` GHz (`3e9` Hz) used in the OTFS-ISAC simulation. -/
def simCarrierFreq : ℝ := 3e9

theorem simCarrierFreq_def : simCarrierFreq = 3e9 := by rfl

/-- Subcarrier spacing `6` kHz (`6e3` Hz) used in the OTFS-ISAC simulation. -/
def simSubcarrierSpacing : ℝ := 6e3

theorem simSubcarrierSpacing_def : simSubcarrierSpacing = 6e3 := by rfl

/-- Occupied OTFS bandwidth `M * Δf` (Hz). -/
def simBandwidth : ℝ := (simM : ℝ) * simSubcarrierSpacing

theorem simBandwidth_def : simBandwidth = (simM : ℝ) * simSubcarrierSpacing := by rfl

/-- OTFS symbol duration `T = Δf⁻¹` (seconds) satisfying `T * Δf = 1`. -/
noncomputable def simSymbolDuration : ℝ := simSubcarrierSpacing⁻¹

theorem simSymbolDuration_def : simSymbolDuration = simSubcarrierSpacing⁻¹ := by rfl

/-- Target radar cross section (`25`) used in the simulation. -/
def simRCS : ℝ := 25

theorem simRCS_def : simRCS = 25 := by rfl

/-- Target reflection area (`1` m²) used in the simulation. -/
def simReflectionArea : ℝ := 1

theorem simReflectionArea_def : simReflectionArea = 1 := by rfl

/-- Base station transmit power in dBm (`40` dBm). -/
def simTxPowerDBm : ℝ := 40

theorem simTxPowerDBm_def : simTxPowerDBm = 40 := by rfl

/-- Conversion from power in dBm to Watts: $10^{(P_{\mathrm{dBm}} - 30) / 10}$. -/
noncomputable def dbmToWatt (pDBm : ℝ) : ℝ := (10 : ℝ) ^ ((pDBm - 30) / 10)

theorem dbmToWatt_def (pDBm : ℝ) : dbmToWatt pDBm = (10 : ℝ) ^ ((pDBm - 30) / 10) := by rfl

@[simp, grind =]
theorem dbmToWatt_apply (pDBm : ℝ) : dbmToWatt pDBm = (10 : ℝ) ^ ((pDBm - 30) / 10) := by rfl

/-- Lower endpoint of the uniform target speed range `[10, 15]` m/s. -/
def simSpeedMin : ℝ := 10

theorem simSpeedMin_def : simSpeedMin = 10 := by rfl

/-- Upper endpoint of the uniform target speed range `[10, 15]` m/s. -/
def simSpeedMax : ℝ := 15

theorem simSpeedMax_def : simSpeedMax = 15 := by rfl

/-- Occupied bandwidth equals `768` kHz (`768e3` Hz) for `M = 128` and `Δf = 6` kHz. -/
theorem simBandwidth_eq : simBandwidth = 768e3 := by
  simp only [simBandwidth_def, simM_def, simSubcarrierSpacing_def]
  norm_num

/-- Symbol duration and subcarrier spacing satisfy the OTFS orthogonality condition `T * Δf = 1`. -/
theorem simSymbolDuration_mul_subcarrierSpacing : simSymbolDuration * simSubcarrierSpacing = 1 := by
  simp only [simSymbolDuration_def, simSubcarrierSpacing_def]
  norm_num

/-- Transmit power `40` dBm equals `10` Watts. -/
theorem dbmToWatt_simTxPower : dbmToWatt simTxPowerDBm = 10 := by
  simp only [dbmToWatt_apply, simTxPowerDBm_def]
  norm_num

/-- Positivity and ratio consistency of the simulation radar cross section (`simRCS = 25`),
reflection area (`simReflectionArea = 1`), carrier frequency, and transmit power (`10` W). -/
theorem sim_radar_params_eq :
    0 < simRCS ∧ 0 < simReflectionArea ∧ simRCS / simReflectionArea = 25 ∧
      0 < simCarrierFreq ∧ dbmToWatt simTxPowerDBm = 10 := by
  simp only [simRCS_def, simReflectionArea_def, simCarrierFreq_def, dbmToWatt_simTxPower]
  norm_num

/-- The lower endpoint of the target speed interval is strictly below the upper endpoint. -/
theorem simSpeedMin_lt_simSpeedMax : simSpeedMin < simSpeedMax := by
  simp only [simSpeedMin_def, simSpeedMax_def]
  norm_num

/-- Gaussian tail `Q`-function $Q(x) = \mathbb{P}(Z \ge x)$ for $Z \sim \mathcal{N}(0, 1)$. -/
noncomputable def gaussianQ (x : ℝ) : ℝ :=
  (ProbabilityTheory.gaussianReal 0 1).real (Set.Ici x)

theorem gaussianQ_def (x : ℝ) :
    gaussianQ x = (ProbabilityTheory.gaussianReal 0 1).real (Set.Ici x) := by
  rfl

/-- Set-integral representation of `gaussianQ` against the standard normal density. -/
theorem gaussianQ_eq_setIntegral (x : ℝ) :
    gaussianQ x = ∫ t in Set.Ici x, ProbabilityTheory.gaussianPDFReal 0 1 t := by
  rw [gaussianQ_def, Measure.real,
    ProbabilityTheory.gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Ici x),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ici fun t _ ↦
      ProbabilityTheory.gaussianPDFReal_nonneg 0 1 t)]

/-- Strict tail probability `(gaussianReal 0 1).real (Set.Ioi x)` equals `gaussianQ x`. -/
theorem gaussianQ_eq_measureReal_Ioi (x : ℝ) :
    gaussianQ x = (ProbabilityTheory.gaussianReal 0 1).real (Set.Ioi x) := by
  have : NullSingletonClass (ProbabilityTheory.gaussianReal 0 1) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
  rw [gaussianQ_def]
  refine (MeasureTheory.measureReal_eq_measureReal_of_null_sdiff Set.Ioi_subset_Ici_self ?_).symm
  rw [Set.Ici_sdiff_Ioi, Set.Icc_self, Measure.real, measure_singleton, ENNReal.toReal_zero]

/-- Tail symmetry of the standard normal distribution: `Q(-x) = 1 - Q(x)`. -/
theorem gaussianQ_neg (x : ℝ) : gaussianQ (-x) = 1 - gaussianQ x := by
  have hneg : (ProbabilityTheory.gaussianReal 0 1).map (fun t : ℝ ↦ -t) =
      ProbabilityTheory.gaussianReal 0 1 := by
    simpa using (ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := 1))
  have hIic : (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic x) = gaussianQ (-x) := by
    have hpre : (fun t : ℝ ↦ -t) ⁻¹' Set.Iic x = Set.Ici (-x) := by
      ext t
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ici]
      exact neg_le
    conv_lhs => rw [← hneg]
    rw [gaussianQ_def, Measure.real, Measure.real,
      Measure.map_apply measurable_neg measurableSet_Iic, hpre]
  have hcompl : (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic x) +
      (ProbabilityTheory.gaussianReal 0 1).real (Set.Ioi x) = 1 := by
    have hcomp := MeasureTheory.measureReal_compl (μ := ProbabilityTheory.gaussianReal 0 1)
      (s := Set.Ioi x) measurableSet_Ioi
    rw [Set.compl_Ioi] at hcomp
    have huniv : (ProbabilityTheory.gaussianReal 0 1).real Set.univ = 1 := by simp [Measure.real]
    linarith
  rw [← gaussianQ_eq_measureReal_Ioi x, hIic] at hcompl
  linarith

/-- Half-tail value `Q(0) = 1 / 2`. -/
@[simp]
theorem gaussianQ_zero : gaussianQ 0 = 1 / 2 := by
  have h := gaussianQ_neg 0
  rw [neg_zero] at h
  linarith

/-- Strict positivity of the Gaussian tail `Q(x) > 0` for all `x : ℝ`. -/
theorem gaussianQ_pos (x : ℝ) : 0 < gaussianQ x := by
  rw [gaussianQ_eq_setIntegral, setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsupp : Function.support (ProbabilityTheory.gaussianPDFReal 0 1) = Set.univ := by
      ext t
      simp only [Function.mem_support, Set.mem_univ, iff_true]
      exact (ProbabilityTheory.gaussianPDFReal_pos 0 1 t one_ne_zero).ne'
    rw [hsupp, Set.univ_inter]
    refine lt_of_lt_of_le ?_ (measure_mono (fun _ ht ↦ ht.1.le : Set.Ioo x (x + 1) ⊆ Set.Ici x))
    rw [Real.volume_Ioo]
    norm_num
  · exact ae_of_all _ (ProbabilityTheory.gaussianPDFReal_nonneg 0 1)
  · exact (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn

/-- Strict antitonicity of the Gaussian `Q`-function on `ℝ`. -/
theorem gaussianQ_strictAnti : StrictAnti gaussianQ := by
  intro x y hxy
  have hsub : Set.Ici y ⊆ Set.Ici x := Set.Ici_subset_Ici.mpr hxy.le
  have hsdiff : Set.Ici x \ Set.Ici y = Set.Ico x y := by
    ext t
    simp only [Set.mem_sdiff, Set.mem_Ici, not_le, Set.mem_Ico]
  have hdiff : gaussianQ x - gaussianQ y =
      (ProbabilityTheory.gaussianReal 0 1).real (Set.Ico x y) := by
    rw [gaussianQ_def, gaussianQ_def, ← hsdiff,
      MeasureTheory.measureReal_sdiff hsub measurableSet_Ici]
  have hpos : 0 < (ProbabilityTheory.gaussianReal 0 1).real (Set.Ico x y) := by
    rw [Measure.real, ProbabilityTheory.gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Ico x y),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ico fun t _ ↦
        ProbabilityTheory.gaussianPDFReal_nonneg 0 1 t),
      setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsupp : Function.support (ProbabilityTheory.gaussianPDFReal 0 1) = Set.univ := by
        ext t
        simp only [Function.mem_support, Set.mem_univ, iff_true]
        exact (ProbabilityTheory.gaussianPDFReal_pos 0 1 t one_ne_zero).ne'
      rw [hsupp, Set.univ_inter, Real.volume_Ico]
      simpa [ENNReal.ofReal_pos] using sub_pos.mpr hxy
    · exact ae_of_all _ (ProbabilityTheory.gaussianPDFReal_nonneg 0 1)
    · exact (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn
  linarith

/-- Upper bound `Q(x) ≤ 1 / 2` for `0 ≤ x`. -/
theorem gaussianQ_le_half {x : ℝ} (hx : 0 ≤ x) : gaussianQ x ≤ 1 / 2 := by
  simpa only [gaussianQ_zero] using gaussianQ_strictAnti.antitone hx

/-- Strict upper bound `Q(x) < 1 / 2` for `0 < x`. -/
theorem gaussianQ_lt_half {x : ℝ} (hx : 0 < x) : gaussianQ x < 1 / 2 := by
  simpa only [gaussianQ_zero] using gaussianQ_strictAnti hx

/-- Chernoff tail bound `Q(x) ≤ exp(-x ^ 2 / 2)` for `0 ≤ x`. -/
theorem gaussianQ_le_exp_neg_sq_div_two {x : ℝ} (hx : 0 ≤ x) :
    gaussianQ x ≤ Real.exp (-x ^ 2 / 2) := by
  have hch := ProbabilityTheory.measure_ge_le_exp_mul_mgf (μ := ProbabilityTheory.gaussianReal 0 1)
    (X := id) x hx (ProbabilityTheory.integrable_exp_mul_gaussianReal x)
  have hmgf : ProbabilityTheory.mgf id (ProbabilityTheory.gaussianReal 0 1) x =
      Real.exp (x ^ 2 / 2) := by
    rw [ProbabilityTheory.mgf_id_gaussianReal]
    simp
  have hset : {ω : ℝ | x ≤ id ω} = Set.Ici x := rfl
  rw [hset, ← gaussianQ_def, hmgf, ← Real.exp_add] at hch
  have hexp : -x * x + x ^ 2 / 2 = -x ^ 2 / 2 := by ring
  rwa [hexp] at hch

/-- Theoretical uncoded BPSK bit-error rate in AWGN at linear SNR `snr`:
$Q(\sqrt{2\,\mathrm{SNR}})$. -/
noncomputable def bpskBer (snr : ℝ) : ℝ :=
  gaussianQ (Real.sqrt (2 * snr))

theorem bpskBer_def (snr : ℝ) : bpskBer snr = gaussianQ (Real.sqrt (2 * snr)) := by
  rfl

@[simp, grind =]
theorem bpskBer_apply (snr : ℝ) : bpskBer snr = gaussianQ (Real.sqrt (2 * snr)) := by
  rfl

/-- Zero-SNR BPSK error rate equals `1 / 2`. -/
theorem bpskBer_zero : bpskBer 0 = 1 / 2 := by
  simp [bpskBer_apply]

/-- Strict positivity of `bpskBer snr` for all `snr : ℝ`. -/
theorem bpskBer_pos (snr : ℝ) : 0 < bpskBer snr :=
  gaussianQ_pos _

/-- Upper bound `bpskBer snr ≤ 1 / 2` for all `snr : ℝ`. -/
theorem bpskBer_le_half (snr : ℝ) : bpskBer snr ≤ 1 / 2 :=
  gaussianQ_le_half (Real.sqrt_nonneg _)

/-- Strict upper bound `bpskBer snr < 1 / 2` for strictly positive SNR `0 < snr`. -/
theorem bpskBer_lt_half {snr : ℝ} (hsnr : 0 < snr) : bpskBer snr < 1 / 2 :=
  gaussianQ_lt_half (Real.sqrt_pos.mpr (by positivity))

/-- Strict antitonicity of BPSK BER in linear SNR on `[0, ∞)`. -/
theorem bpskBer_strictAntiOn : StrictAntiOn bpskBer (Set.Ici 0) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := hx
  rw [bpskBer_apply, bpskBer_apply]
  apply gaussianQ_strictAnti
  rw [Real.sqrt_lt_sqrt_iff (by positivity)]
  linarith

/-- Chernoff upper bound `bpskBer snr ≤ exp(-snr)` for `snr ≥ 0`. -/
theorem bpskBer_le_exp_neg {snr : ℝ} (hsnr : 0 ≤ snr) : bpskBer snr ≤ Real.exp (-snr) := by
  have hq := gaussianQ_le_exp_neg_sq_div_two (Real.sqrt_nonneg (2 * snr))
  rw [Real.sq_sqrt (by positivity), ← bpskBer_apply] at hq
  have heq : -(2 * snr) / 2 = -snr := by ring
  rwa [heq] at hq

/-- Vanishing BPSK BER as `snr → ∞`. -/
theorem tendsto_bpskBer_atTop : Filter.Tendsto bpskBer Filter.atTop (nhds 0) := by
  have hexp : Filter.Tendsto (fun snr : ℝ ↦ Real.exp (-snr)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
    (Filter.Eventually.of_forall fun snr ↦ (bpskBer_pos snr).le)
    (Filter.eventually_atTop.mpr ⟨0, fun snr hsnr ↦ bpskBer_le_exp_neg hsnr⟩)

/-- Error probability of a standard Gaussian observation with mean `+√(2 * snr)` and unit variance
falling below `0`. -/
theorem gaussianReal_bpsk_error_prob (snr : ℝ) :
    (ProbabilityTheory.gaussianReal (Real.sqrt (2 * snr)) 1).real (Set.Iio 0) = bpskBer snr := by
  set μ : ℝ := Real.sqrt (2 * snr)
  have hmap : (ProbabilityTheory.gaussianReal μ 1).map (fun x : ℝ ↦ μ - x) =
      ProbabilityTheory.gaussianReal 0 1 := by
    simpa [sub_self] using (ProbabilityTheory.gaussianReal_map_const_sub (μ := μ) (v := 1) μ)
  have hpre : (fun x : ℝ ↦ μ - x) ⁻¹' (Set.Ioi μ) = Set.Iio 0 := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
    constructor <;> intro hx <;> linarith
  have hm : Measurable (fun x : ℝ ↦ μ - x) := by fun_prop
  rw [bpskBer_apply, gaussianQ_eq_measureReal_Ioi, ← hmap, Measure.real, Measure.real,
    Measure.map_apply hm measurableSet_Ioi, hpre]

/-- Exact maximum-likelihood sign-detection error probability for `+√(2 * snr)` transmitted over an
AWGN channel with standard normal noise `Z ~ N(0, 1)`. -/
theorem bpsk_ml_detection_error_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : ProbabilityTheory.HasLaw Z (ProbabilityTheory.gaussianReal 0 1) P)
    (snr : ℝ) :
    P.real {ω | Real.sqrt (2 * snr) + Z ω < 0} = bpskBer snr := by
  have hY := ProbabilityTheory.gaussianReal_const_add hZ (Real.sqrt (2 * snr))
  rw [zero_add] at hY
  have hev : {ω | Real.sqrt (2 * snr) + Z ω < 0} =
      (fun ω ↦ Real.sqrt (2 * snr) + Z ω) ⁻¹' Set.Iio 0 := rfl
  rw [hev, Measure.real, ← Measure.map_apply₀ hY.aemeasurable measurableSet_Iio.nullMeasurableSet,
    hY.map_eq]
  exact gaussianReal_bpsk_error_prob snr

/-- Symmetric maximum-likelihood sign-detection error probability when `-√(2 * snr)` is transmitted
over an AWGN channel with `Z ~ N(0, 1)`. -/
theorem bpsk_ml_detection_error_prob_neg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : ProbabilityTheory.HasLaw Z (ProbabilityTheory.gaussianReal 0 1) P)
    (snr : ℝ) :
    P.real {ω | 0 < -Real.sqrt (2 * snr) + Z ω} = bpskBer snr := by
  have hZneg : ProbabilityTheory.HasLaw (-Z) (ProbabilityTheory.gaussianReal 0 1) P := by
    simpa using ProbabilityTheory.gaussianReal_neg hZ
  have heq : {ω | 0 < -Real.sqrt (2 * snr) + Z ω} =
      {ω | Real.sqrt (2 * snr) + (-Z) ω < 0} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Pi.neg_apply]
    constructor <;> intro h <;> linarith
  rw [heq]
  exact bpsk_ml_detection_error_prob hZneg snr

/-- Unnormalized unit-amplitude BPSK sign-detection error probability with noise variance
`(2 * snr)⁻¹` for `snr > 0`. -/
theorem bpsk_ml_detection_error_prob_scaled {snr : ℝ} (hsnr : 0 < snr) :
    (ProbabilityTheory.gaussianReal 1 (Real.toNNReal (2 * snr)⁻¹)).real (Set.Iio 0) =
      bpskBer snr := by
  set c : ℝ := Real.sqrt (2 * snr)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hmap : (ProbabilityTheory.gaussianReal 1 (Real.toNNReal (2 * snr)⁻¹)).map (c * ·) =
      ProbabilityTheory.gaussianReal c 1 := by
    rw [ProbabilityTheory.gaussianReal_map_const_mul]
    congr 1
    · ring
    · ext
      simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one,
        Real.coe_toNNReal _ (by positivity : 0 ≤ (2 * snr)⁻¹), c,
        Real.sq_sqrt (by positivity : 0 ≤ 2 * snr)]
      field_simp [hsnr.ne']
  have hpre : (c * ·) ⁻¹' Set.Iio 0 = Set.Iio 0 := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iio]
    exact ⟨fun h ↦ neg_of_mul_neg_right h hc_pos.le, fun h ↦ mul_neg_of_pos_of_neg hc_pos h⟩
  rw [← gaussianReal_bpsk_error_prob snr, ← hmap, Measure.real, Measure.real,
    Measure.map_apply (measurable_const_mul c) measurableSet_Iio, hpre]

end SimulationAndBPSK

end Papers.arxiv_2209_05015
