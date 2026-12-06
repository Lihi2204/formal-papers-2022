module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Aghazadeh Ayoubi, Umberto Spagnolini,
   "Performance of dense wireless networks in 5G and beyond using stochastic geometry",
   arXiv:2202.10363 (v1), https://arxiv.org/abs/2202.10363. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.RadonTransform.BesselZero
public import PaperLib.Probability.StochasticGeometry.MarkedThinning
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Tricomi

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Definitions for Dense Wireless Network Stochastic Geometry (`arXiv:2202.10363v1`)

This module defines the canonical array gain patterns, planar Poisson point process (PPP)
shot-noise aggregate interference power, conditional and area-averaged service probabilities, and
special-function helpers for Reza Aghazadeh Ayoubi and Umberto Spagnolini, *Performance of dense
wireless networks in 5G and beyond using stochastic geometry* (`arXiv:2202.10363v1`).

## Main declarations

- `Papers.arxiv_2202_10363.ucaGain`, `Papers.arxiv_2202_10363.ulaGain`,
  `Papers.arxiv_2202_10363.ucylaGain`: azimuth UCA Bessel gain, elevation ULA Dirichlet-kernel
  gain, and separable UcylA gain, together with normalization, reduction, measurability, and
  uniform bound `|·| ≤ 1`.
- `Papers.arxiv_2202_10363.planarUcylAGain`, `Papers.arxiv_2202_10363.pathLossKernel`,
  `Papers.arxiv_2202_10363.losInterferenceENNReal`,
  `Papers.arxiv_2202_10363.losInterference`: planar 2.5D path-loss interference kernel and
  shot-noise interference functional on `ℂ × ℝ`.
- `Papers.arxiv_2202_10363.serviceProb`, `Papers.arxiv_2202_10363.avgServiceProb`:
  conditional and disk-averaged service probabilities and their expected-user ratio identity.
- `Papers.arxiv_2202_10363.cAlpha`, `Papers.arxiv_2202_10363.regularizedLowerGamma`,
  `Papers.arxiv_2202_10363.sectorMeanPowerGain`,
  `Papers.arxiv_2202_10363.angularMeanPowerGain`, `Papers.arxiv_2202_10363.ucaDispersion`:
  characteristic-function normalization constant, analytic regularized lower incomplete gamma
  function `z^a * tricomiIncompleteGamma a z`, mean angular power gains, and `α`-stable
  dispersion parameter.

## Source correspondence (`arXiv:2202.10363v1`)

- `Content/SystemModel.tex`, `subsec:Array-gain-model` (`eq:directivity-patternUCA`,
  `eq:directivity-patternULA`), `eq:LOSInterfAmplitude`, `eq:Service-Probability-equation`.
- `Content/CF.tex`, `eq:Sum_interf_UcylA`, `eq:CFUcylA` (`C_α`), `eq:PgUcylA` (`P(x, z)`),
  `eq:dispersionStable` (`γ_c`).
- `Content/NumericalResults.tex`, `eq:averaged_Ps`.

## Formalization Notes

- `Content/CF.tex:11` defines `\tilde{G}(R_i, \phi_i) = G_c^2 G_v^2` while `eq:Sum_interf_UcylA`
  writes `\tilde{G}^2` instead of `G^2 = G_c^2 G_v^2`; the path-loss power kernel here uses
  `(G p.1) ^ 2` matching the squared amplitude model `eq:LOSInterfAmplitude`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2202_10363

/-! ### Array gain patterns -/

/-- Azimuthal uniform circular array (UCA) gain approximation
`J_0((N_c / 2) * √((cos φ - cos φ₀)² + (sin φ - sin φ₀)²))` for `N_c` elements with pointing
azimuth `φ₀`. -/
def ucaGain (Nc : ℕ) (φ₀ φ : ℝ) : ℝ :=
  Real.besselJ 0 ((Nc / 2 : ℝ) * Real.sqrt ((Real.cos φ - Real.cos φ₀) ^ 2 +
    (Real.sin φ - Real.sin φ₀) ^ 2))

theorem ucaGain_def (Nc : ℕ) (φ₀ φ : ℝ) :
    ucaGain Nc φ₀ φ = Real.besselJ 0 ((Nc / 2 : ℝ) *
      Real.sqrt ((Real.cos φ - Real.cos φ₀) ^ 2 + (Real.sin φ - Real.sin φ₀) ^ 2)) := by
  rfl

/-- At the pointing azimuth `φ = φ₀`, the UCA gain is normalized to `1`. -/
@[simp]
theorem ucaGain_self (Nc : ℕ) (φ₀ : ℝ) : ucaGain Nc φ₀ φ₀ = 1 := by
  simp [ucaGain_def]

/-- An isotropic single-element array (`N_c = 1`) has unit gain in every direction. -/
def pointGain (_ : ℝ) : ℝ := 1

@[simp]
theorem pointGain_apply (φ : ℝ) : pointGain φ = 1 := by
  rfl

/-- Uniform bound `|ucaGain Nc φ₀ φ| ≤ 1` for all array sizes and angles. -/
theorem abs_ucaGain_le_one (Nc : ℕ) (φ₀ φ : ℝ) : |ucaGain Nc φ₀ φ| ≤ 1 := by
  rw [ucaGain_def]
  simpa using Real.abs_besselJ_natCast_le_one 0
    ((Nc / 2 : ℝ) * Real.sqrt ((Real.cos φ - Real.cos φ₀) ^ 2 + (Real.sin φ - Real.sin φ₀) ^ 2))

/-- Continuity of the UCA azimuth gain pattern in the incoming azimuth `φ`. -/
@[fun_prop]
theorem continuous_ucaGain (Nc : ℕ) (φ₀ : ℝ) : Continuous (ucaGain Nc φ₀) := by
  have heq : ucaGain Nc φ₀ = fun φ ↦ Real.besselJ ((0 : ℕ) : ℝ) ((Nc / 2 : ℝ) *
      Real.sqrt ((Real.cos φ - Real.cos φ₀) ^ 2 + (Real.sin φ - Real.sin φ₀) ^ 2)) := by
    ext φ
    simp [ucaGain_def]
  rw [heq]
  exact (Real.continuous_besselJ_natCast 0).comp
    (continuous_const.mul (Continuous.sqrt
      (((Real.continuous_cos.sub continuous_const).pow 2).add
        ((Real.continuous_sin.sub continuous_const).pow 2))))

/-- Measurability of the UCA azimuth gain pattern. -/
@[fun_prop]
theorem measurable_ucaGain (Nc : ℕ) (φ₀ : ℝ) : Measurable (ucaGain Nc φ₀) :=
  (continuous_ucaGain Nc φ₀).measurable

/-- Vertical uniform linear array (ULA) Dirichlet-kernel gain
`sin(π (sin θ - sin θ₀) N_v / 2) / (N_v sin(π (sin θ - sin θ₀) / 2))`, extending removable
singularities `sin(π (sin θ - sin θ₀) / 2) = 0` continuously via `cos(N_v u) / cos(u)` (with
fallback `1` at `N_v = 0`). -/
def ulaGain (Nv : ℕ) (θ₀ θ : ℝ) : ℝ :=
  if Nv = 0 then 1
  else if Real.sin (Real.pi * (Real.sin θ - Real.sin θ₀) / 2) = 0 then
    Real.cos (Real.pi * (Real.sin θ - Real.sin θ₀) * Nv / 2) /
      Real.cos (Real.pi * (Real.sin θ - Real.sin θ₀) / 2)
  else Real.sin (Real.pi * (Real.sin θ - Real.sin θ₀) * Nv / 2) /
    (Nv * Real.sin (Real.pi * (Real.sin θ - Real.sin θ₀) / 2))

theorem ulaGain_def (Nv : ℕ) (θ₀ θ : ℝ) :
    ulaGain Nv θ₀ θ =
      if Nv = 0 then 1
      else if Real.sin (Real.pi * (Real.sin θ - Real.sin θ₀) / 2) = 0 then
        Real.cos (Real.pi * (Real.sin θ - Real.sin θ₀) * Nv / 2) /
          Real.cos (Real.pi * (Real.sin θ - Real.sin θ₀) / 2)
      else Real.sin (Real.pi * (Real.sin θ - Real.sin θ₀) * Nv / 2) /
        (Nv * Real.sin (Real.pi * (Real.sin θ - Real.sin θ₀) / 2)) := by
  rfl

/-- At the pointing elevation `θ = θ₀`, the ULA gain is normalized to `1`. -/
@[simp]
theorem ulaGain_self (Nv : ℕ) (θ₀ : ℝ) : ulaGain Nv θ₀ θ₀ = 1 := by
  simp [ulaGain_def]

/-- A single horizontal ring (`N_v = 1`) has unit elevation gain `G_v(θ) = 1`. -/
@[simp]
theorem ulaGain_one (θ₀ θ : ℝ) : ulaGain 1 θ₀ θ = 1 := by
  rw [ulaGain_def]
  simp only [one_ne_zero, ↓reduceIte, Nat.cast_one, mul_one, one_mul]
  split_ifs with hs
  · have hcos : Real.cos (Real.pi * (Real.sin θ - Real.sin θ₀) / 2) ≠ 0 := by
      intro hc
      have h1 := Real.sin_sq_add_cos_sq (Real.pi * (Real.sin θ - Real.sin θ₀) / 2)
      rw [hs, hc] at h1
      norm_num at h1
    exact div_self hcos
  · exact div_self hs

private lemma abs_sin_nat_mul_le (n : ℕ) (x : ℝ) :
    |Real.sin ((n : ℝ) * x)| ≤ (n : ℝ) * |Real.sin x| := by
  induction n with
  | zero => simp
  | succ k ih =>
    push_cast
    have hadd : ((k : ℝ) + 1) * x = (k : ℝ) * x + x := by ring
    rw [hadd, Real.sin_add]
    calc
      |Real.sin ((k : ℝ) * x) * Real.cos x + Real.cos ((k : ℝ) * x) * Real.sin x|
          ≤ |Real.sin ((k : ℝ) * x) * Real.cos x| + |Real.cos ((k : ℝ) * x) * Real.sin x| :=
        abs_add_le _ _
      _ = |Real.sin ((k : ℝ) * x)| * |Real.cos x| + |Real.cos ((k : ℝ) * x)| * |Real.sin x| := by
        rw [abs_mul, abs_mul]
      _ ≤ |Real.sin ((k : ℝ) * x)| * 1 + 1 * |Real.sin x| := by
        gcongr
        · exact Real.abs_cos_le_one _
        · exact Real.abs_cos_le_one _
      _ ≤ (k : ℝ) * |Real.sin x| + |Real.sin x| := by linarith
      _ = ((k : ℝ) + 1) * |Real.sin x| := by ring

/-- Uniform bound `|ulaGain Nv θ₀ θ| ≤ 1` for all element counts and elevation angles. -/
theorem abs_ulaGain_le_one (Nv : ℕ) (θ₀ θ : ℝ) : |ulaGain Nv θ₀ θ| ≤ 1 := by
  rw [ulaGain_def]
  split_ifs with hN hs
  · norm_num
  · have hcos_abs : |Real.cos (Real.pi * (Real.sin θ - Real.sin θ₀) / 2)| = 1 := by
      have h1 := Real.sin_sq_add_cos_sq (Real.pi * (Real.sin θ - Real.sin θ₀) / 2)
      rw [hs, zero_pow two_ne_zero, zero_add] at h1
      rcases sq_eq_one_iff.mp h1 with hc | hc <;> simp [hc]
    rw [abs_div, hcos_abs, div_one]
    exact Real.abs_cos_le_one _
  · have hNpos : (0 : ℝ) < Nv := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have hspos : 0 < |Real.sin (Real.pi * (Real.sin θ - Real.sin θ₀) / 2)| := abs_pos.mpr hs
    have harg : Real.pi * (Real.sin θ - Real.sin θ₀) * Nv / 2 =
        (Nv : ℝ) * (Real.pi * (Real.sin θ - Real.sin θ₀) / 2) := by ring
    rw [abs_div, abs_mul, abs_of_pos hNpos, harg, div_le_one (mul_pos hNpos hspos)]
    exact abs_sin_nat_mul_le Nv _

/-- At the extreme `|sin θ - sin θ₀| = 2` (with `N_v > 0`), `ulaGain` equals `(-1)^(N_v + 1)`
(specifically `-1` when `N_v` is even and `1` when `N_v` is odd), matching the Dirichlet-kernel
limit. -/
theorem ulaGain_of_abs_sin_sub_eq_two {Nv : ℕ} (hN : Nv ≠ 0) {θ₀ θ : ℝ}
    (hdiff : |Real.sin θ - Real.sin θ₀| = 2) :
    ulaGain Nv θ₀ θ = (-1 : ℝ) ^ (Nv + 1) := by
  rw [ulaGain_def]
  simp only [hN, ↓reduceIte]
  rcases abs_eq (by positivity : (0 : ℝ) ≤ 2) |>.mp hdiff with h2 | h2
  · have hu : Real.pi * (Real.sin θ - Real.sin θ₀) / 2 = Real.pi := by rw [h2]; ring
    have hNu : Real.pi * (Real.sin θ - Real.sin θ₀) * Nv / 2 = (Nv : ℝ) * Real.pi := by
      rw [h2]; ring
    rw [hu, hNu, Real.sin_pi]
    simp only [↓reduceIte, Real.cos_pi, Real.cos_nat_mul_pi]
    rw [pow_succ]; ring
  · have hu : Real.pi * (Real.sin θ - Real.sin θ₀) / 2 = -Real.pi := by rw [h2]; ring
    have hNu : Real.pi * (Real.sin θ - Real.sin θ₀) * Nv / 2 = -((Nv : ℝ) * Real.pi) := by
      rw [h2]; ring
    rw [hu, hNu, Real.sin_neg, Real.sin_pi, neg_zero]
    simp only [↓reduceIte, Real.cos_neg, Real.cos_pi, Real.cos_nat_mul_pi]
    rw [pow_succ]; ring

/-- For all angles with `|sin θ - sin θ₀| < 2` (in particular all physical elevations
`θ, θ₀ ∈ [0, π / 2)`), every zero of `sin(π (sin θ - sin θ₀) / 2)` satisfies
`sin θ = sin θ₀` and `ulaGain Nv θ₀ θ = 1`. -/
theorem ulaGain_eq_one_of_abs_sin_sub_lt_two (Nv : ℕ) {θ₀ θ : ℝ}
    (hlt : |Real.sin θ - Real.sin θ₀| < 2)
    (hs : Real.sin (Real.pi * (Real.sin θ - Real.sin θ₀) / 2) = 0) :
    ulaGain Nv θ₀ θ = 1 := by
  have habs : |Real.pi * (Real.sin θ - Real.sin θ₀) / 2| < Real.pi := by
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by positivity : (0 : ℝ) < 2)]
    nlinarith [Real.pi_pos]
  have hmem : Real.pi * (Real.sin θ - Real.sin θ₀) / 2 ∈ Set.Ioo (-Real.pi) Real.pi :=
    abs_lt.mp habs
  have hzero : Real.pi * (Real.sin θ - Real.sin θ₀) / 2 = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hsin_neg : Real.sin (Real.pi * (Real.sin θ - Real.sin θ₀) / 2) < 0 := by
        rw [← neg_pos, ← Real.sin_neg]
        exact Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hneg) (by linarith [hmem.1])
      linarith
    · have hsin_pos : 0 < Real.sin (Real.pi * (Real.sin θ - Real.sin θ₀) / 2) :=
        Real.sin_pos_of_pos_of_lt_pi hpos hmem.2
      linarith
  have hdiff0 : Real.sin θ - Real.sin θ₀ = 0 :=
    (mul_eq_zero.mp (by linarith : Real.pi * (Real.sin θ - Real.sin θ₀) = 0)).resolve_left
      Real.pi_ne_zero
  rw [ulaGain_def]
  split_ifs <;> simp [hdiff0]

/-- At any removable singularity `sin(π (sin θ - sin θ₀) / 2) = 0`, the squared power gain
`(ulaGain Nv θ₀ θ) ^ 2` equals `1`. -/
theorem ulaGain_sq_of_sin_eq_zero (Nv : ℕ) {θ₀ θ : ℝ}
    (hs : Real.sin (Real.pi * (Real.sin θ - Real.sin θ₀) / 2) = 0) :
    (ulaGain Nv θ₀ θ) ^ 2 = 1 := by
  rw [ulaGain_def]
  split_ifs with hN
  · norm_num
  · have hcos_sq : Real.cos (Real.pi * (Real.sin θ - Real.sin θ₀) / 2) ^ 2 = 1 := by
      have h1 := Real.sin_sq_add_cos_sq (Real.pi * (Real.sin θ - Real.sin θ₀) / 2)
      rw [hs, zero_pow two_ne_zero, zero_add] at h1
      exact h1
    have hsin_Nu : Real.sin (Real.pi * (Real.sin θ - Real.sin θ₀) * Nv / 2) = 0 := by
      have harg : Real.pi * (Real.sin θ - Real.sin θ₀) * Nv / 2 =
          (Nv : ℝ) * (Real.pi * (Real.sin θ - Real.sin θ₀) / 2) := by ring
      rw [harg]
      have hle := abs_sin_nat_mul_le Nv (Real.pi * (Real.sin θ - Real.sin θ₀) / 2)
      rw [hs, abs_zero, mul_zero] at hle
      exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
    have hcos_Nu_sq : Real.cos (Real.pi * (Real.sin θ - Real.sin θ₀) * Nv / 2) ^ 2 = 1 := by
      have h1 := Real.sin_sq_add_cos_sq (Real.pi * (Real.sin θ - Real.sin θ₀) * Nv / 2)
      rw [hsin_Nu, zero_pow two_ne_zero, zero_add] at h1
      exact h1
    rw [div_pow, hcos_Nu_sq, hcos_sq, div_one]

/-- Measurability of the ULA elevation gain pattern. -/
@[fun_prop]
theorem measurable_ulaGain (Nv : ℕ) (θ₀ : ℝ) : Measurable (ulaGain Nv θ₀) := by
  by_cases hN : Nv = 0
  · have heq : ulaGain Nv θ₀ = fun _ ↦ (1 : ℝ) := by
      ext θ
      simp [ulaGain_def, hN]
    rw [heq]
    exact measurable_const
  · have heq : ulaGain Nv θ₀ = fun θ ↦
        if Real.sin (Real.pi * (Real.sin θ - Real.sin θ₀) / 2) = 0 then
          Real.cos (Real.pi * (Real.sin θ - Real.sin θ₀) * Nv / 2) /
            Real.cos (Real.pi * (Real.sin θ - Real.sin θ₀) / 2)
        else Real.sin (Real.pi * (Real.sin θ - Real.sin θ₀) * Nv / 2) /
          (Nv * Real.sin (Real.pi * (Real.sin θ - Real.sin θ₀) / 2)) := by
      ext θ
      simp [ulaGain_def, hN]
    rw [heq]
    have hcont1 : Continuous fun θ : ℝ ↦ Real.sin (Real.pi * (Real.sin θ - Real.sin θ₀) / 2) :=
      Real.continuous_sin.comp
        ((continuous_const.mul (Real.continuous_sin.sub continuous_const)).div_const 2)
    have hcont2 :
        Continuous fun θ : ℝ ↦ Real.sin (Real.pi * (Real.sin θ - Real.sin θ₀) * Nv / 2) :=
      Real.continuous_sin.comp
        (((continuous_const.mul (Real.continuous_sin.sub continuous_const)).mul
          continuous_const).div_const 2)
    have hcont3 : Continuous fun θ : ℝ ↦ Real.cos (Real.pi * (Real.sin θ - Real.sin θ₀) / 2) :=
      Real.continuous_cos.comp
        ((continuous_const.mul (Real.continuous_sin.sub continuous_const)).div_const 2)
    have hcont4 :
        Continuous fun θ : ℝ ↦ Real.cos (Real.pi * (Real.sin θ - Real.sin θ₀) * Nv / 2) :=
      Real.continuous_cos.comp
        (((continuous_const.mul (Real.continuous_sin.sub continuous_const)).mul
          continuous_const).div_const 2)
    refine Measurable.ite ((measurableSet_singleton 0).preimage hcont1.measurable)
      (hcont4.measurable.div hcont3.measurable) ?_
    exact hcont2.measurable.div (measurable_const.mul hcont1.measurable)

/-- Separable uniform cylindrical array (UcylA) gain `G(φ, θ) = G_c(φ) * G_v(θ)` for `N_c × N_v`
elements pointing at `(φ₀, θ₀)`. -/
def ucylaGain (Nc Nv : ℕ) (φ₀ θ₀ φ θ : ℝ) : ℝ :=
  ucaGain Nc φ₀ φ * ulaGain Nv θ₀ θ

theorem ucylaGain_def (Nc Nv : ℕ) (φ₀ θ₀ φ θ : ℝ) :
    ucylaGain Nc Nv φ₀ θ₀ φ θ = ucaGain Nc φ₀ φ * ulaGain Nv θ₀ θ := by
  rfl

/-- At the target angles `(φ₀, θ₀)`, the UcylA gain is normalized to `1`. -/
@[simp]
theorem ucylaGain_self (Nc Nv : ℕ) (φ₀ θ₀ : ℝ) :
    ucylaGain Nc Nv φ₀ θ₀ φ₀ θ₀ = 1 := by
  simp [ucylaGain_def]

/-- When `N_v = 1`, the UcylA gain reduces to the UCA azimuth gain `G_c(φ)`. -/
@[simp]
theorem ucylaGain_one_right (Nc : ℕ) (φ₀ θ₀ φ θ : ℝ) :
    ucylaGain Nc 1 φ₀ θ₀ φ θ = ucaGain Nc φ₀ φ := by
  simp [ucylaGain_def]

/-- Uniform bound `|ucylaGain Nc Nv φ₀ θ₀ φ θ| ≤ 1`. -/
theorem abs_ucylaGain_le_one (Nc Nv : ℕ) (φ₀ θ₀ φ θ : ℝ) :
    |ucylaGain Nc Nv φ₀ θ₀ φ θ| ≤ 1 := by
  rw [ucylaGain_def, abs_mul]
  calc
    |ucaGain Nc φ₀ φ| * |ulaGain Nv θ₀ θ| ≤ 1 * 1 :=
      mul_le_mul (abs_ucaGain_le_one Nc φ₀ φ) (abs_ulaGain_le_one Nv θ₀ θ) (abs_nonneg _)
        zero_le_one
    _ = 1 := one_mul 1

/-! ### Planar 2.5D coordinates, shot-noise interference, and service probability -/

/-- Elevation angle `θ = arctan(h / ‖z‖)` from a ground user `z ∈ ℂ` to an AP at height `h`,
guarding `‖z‖ = 0` by `π / 2` for `h ≠ 0` and `0` for `h = 0`. -/
def elevationAngle (h : ℝ) (z : ℂ) : ℝ :=
  if ‖z‖ = 0 then (if h = 0 then 0 else Real.pi / 2) else Real.arctan (h / ‖z‖)

theorem elevationAngle_def (h : ℝ) (z : ℂ) :
    elevationAngle h z =
      if ‖z‖ = 0 then (if h = 0 then 0 else Real.pi / 2) else Real.arctan (h / ‖z‖) := by
  rfl

theorem elevationAngle_of_ne_zero (h : ℝ) {z : ℂ} (hz : z ≠ 0) :
    elevationAngle h z = Real.arctan (h / ‖z‖) := by
  simp [elevationAngle_def, norm_ne_zero_iff.mpr hz]

@[fun_prop]
theorem measurable_elevationAngle (h : ℝ) : Measurable (elevationAngle h) := by
  have heq : elevationAngle h =
      fun z ↦ if ‖z‖ = 0 then (if h = 0 then 0 else Real.pi / 2)
        else Real.arctan (h / ‖z‖) := by
    ext z
    exact elevationAngle_def h z
  rw [heq]
  refine Measurable.ite ((measurableSet_singleton 0).preimage continuous_norm.measurable)
    measurable_const ?_
  exact Real.continuous_arctan.measurable.comp
    (measurable_const.div continuous_norm.measurable)

/-- Planar UcylA directional gain evaluated at ground coordinates `z ∈ ℂ` for AP height `h`. -/
def planarUcylAGain (Nc Nv : ℕ) (φ₀ θ₀ h : ℝ) (z : ℂ) : ℝ :=
  ucylaGain Nc Nv φ₀ θ₀ (Complex.arg z) (elevationAngle h z)

theorem planarUcylAGain_def (Nc Nv : ℕ) (φ₀ θ₀ h : ℝ) (z : ℂ) :
    planarUcylAGain Nc Nv φ₀ θ₀ h z =
      ucylaGain Nc Nv φ₀ θ₀ (Complex.arg z) (elevationAngle h z) := by
  rfl

@[fun_prop]
theorem measurable_planarUcylAGain (Nc Nv : ℕ) (φ₀ θ₀ h : ℝ) :
    Measurable (planarUcylAGain Nc Nv φ₀ θ₀ h) := by
  have heq : planarUcylAGain Nc Nv φ₀ θ₀ h =
      fun z ↦ ucaGain Nc φ₀ (Complex.arg z) * ulaGain Nv θ₀ (elevationAngle h z) := by
    ext z
    rw [planarUcylAGain_def, ucylaGain_def]
  rw [heq]
  exact ((measurable_ucaGain Nc φ₀).comp Complex.measurable_arg).mul
    ((measurable_ulaGain Nv θ₀).comp (measurable_elevationAngle h))

/-- Path-loss interference power kernel `(max βSq 0) * (G z)² / (‖z‖² + h²)^b` truncated to
ground disk `‖z‖ ≤ Rmax` (`Rmax : ℝ≥0∞` allows both finite disks and `∞`). -/
def pathLossKernel (b h : ℝ) (G : ℂ → ℝ) (Rmax : ℝ≥0∞) (p : ℂ × ℝ) : ℝ :=
  if (ENNReal.ofReal ‖p.1‖) ≤ Rmax then
    max p.2 0 * (G p.1) ^ 2 / (‖p.1‖ ^ 2 + h ^ 2) ^ b
  else 0

theorem pathLossKernel_def (b h : ℝ) (G : ℂ → ℝ) (Rmax : ℝ≥0∞) (p : ℂ × ℝ) :
    pathLossKernel b h G Rmax p =
      if (ENNReal.ofReal ‖p.1‖) ≤ Rmax then
        max p.2 0 * (G p.1) ^ 2 / (‖p.1‖ ^ 2 + h ^ 2) ^ b
      else 0 := by
  rfl

/-- Nonnegativity of the path-loss interference power kernel. -/
theorem pathLossKernel_nonneg (b h : ℝ) (G : ℂ → ℝ) (Rmax : ℝ≥0∞) (p : ℂ × ℝ) :
    0 ≤ pathLossKernel b h G Rmax p := by
  rw [pathLossKernel_def]
  split_ifs
  · positivity
  · rfl

/-- Monotonicity of the path-loss kernel in the truncation radius `Rmax`. -/
theorem pathLossKernel_mono_Rmax {b h : ℝ} {G : ℂ → ℝ} {R₁ R₂ : ℝ≥0∞} (hR : R₁ ≤ R₂)
    (p : ℂ × ℝ) :
    pathLossKernel b h G R₁ p ≤ pathLossKernel b h G R₂ p := by
  rw [pathLossKernel_def, pathLossKernel_def]
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact absurd (h₁.trans hR) h₂
  · positivity
  · rfl

/-- Measurability of the path-loss kernel whenever `G` is measurable. -/
@[fun_prop]
theorem measurable_pathLossKernel {b h : ℝ} {G : ℂ → ℝ} (hG : Measurable G) (Rmax : ℝ≥0∞) :
    Measurable (pathLossKernel b h G Rmax) := by
  have heq : pathLossKernel b h G Rmax =
      fun p : ℂ × ℝ ↦ if (ENNReal.ofReal ‖p.1‖) ≤ Rmax then
        max p.2 0 * (G p.1) ^ 2 / (‖p.1‖ ^ 2 + h ^ 2) ^ b
      else 0 := by
    ext p
    exact pathLossKernel_def b h G Rmax p
  rw [heq]
  have hmeas_norm : Measurable (fun p : ℂ × ℝ ↦ ENNReal.ofReal ‖p.1‖) :=
    ENNReal.measurable_ofReal.comp (continuous_norm.measurable.comp measurable_fst)
  have hmeas_set : MeasurableSet {p : ℂ × ℝ | ENNReal.ofReal ‖p.1‖ ≤ Rmax} :=
    measurableSet_le hmeas_norm measurable_const
  refine Measurable.ite hmeas_set ?_ measurable_const
  have hm_fading : Measurable (fun p : ℂ × ℝ ↦ max p.2 0) :=
    measurable_snd.max measurable_const
  have hm_gain : Measurable (fun p : ℂ × ℝ ↦ (G p.1) ^ 2) :=
    (hG.comp measurable_fst).pow_const 2
  have hm_den : Measurable (fun p : ℂ × ℝ ↦ (‖p.1‖ ^ 2 + h ^ 2) ^ b) :=
    (((continuous_norm.measurable.comp measurable_fst).pow_const 2).add
      measurable_const).pow_const b
  exact (hm_fading.mul hm_gain).div hm_den

/-- Extended nonnegative LOS aggregate interference power shot noise for a marked point process
`M : Ω → Measure (ℂ × ℝ)`. -/
def losInterferenceENNReal {Ω : Type*} (M : Ω → Measure (ℂ × ℝ)) (b h : ℝ) (G : ℂ → ℝ)
    (Rmax : ℝ≥0∞) (ω : Ω) : ℝ≥0∞ :=
  ProbabilityTheory.ennrealShotNoise M
    (fun p _ ↦ ENNReal.ofReal (pathLossKernel b h G Rmax p)) ω ()

theorem losInterferenceENNReal_def {Ω : Type*} (M : Ω → Measure (ℂ × ℝ)) (b h : ℝ)
    (G : ℂ → ℝ) (Rmax : ℝ≥0∞) (ω : Ω) :
    losInterferenceENNReal M b h G Rmax ω =
      ProbabilityTheory.ennrealShotNoise M
        (fun p _ ↦ ENNReal.ofReal (pathLossKernel b h G Rmax p)) ω () := by
  rfl

/-- Real-valued LOS aggregate interference power shot noise for a marked point process
`M : Ω → Measure (ℂ × ℝ)`. -/
def losInterference {Ω : Type*} (M : Ω → Measure (ℂ × ℝ)) (b h : ℝ) (G : ℂ → ℝ)
    (Rmax : ℝ≥0∞) (ω : Ω) : ℝ :=
  ProbabilityTheory.shotNoise M (fun p _ ↦ pathLossKernel b h G Rmax p) ω ()

theorem losInterference_def {Ω : Type*} (M : Ω → Measure (ℂ × ℝ)) (b h : ℝ) (G : ℂ → ℝ)
    (Rmax : ℝ≥0∞) (ω : Ω) :
    losInterference M b h G Rmax ω =
      ProbabilityTheory.shotNoise M (fun p _ ↦ pathLossKernel b h G Rmax p) ω () := by
  rfl

@[fun_prop]
theorem measurable_losInterferenceENNReal {Ω : Type*} [MeasurableSpace Ω]
    {M : Ω → Measure (ℂ × ℝ)} (hM : Measurable M) (b h : ℝ) {G : ℂ → ℝ} (hG : Measurable G)
    (Rmax : ℝ≥0∞) :
    Measurable (losInterferenceENNReal M b h G Rmax) := by
  have heq : losInterferenceENNReal M b h G Rmax =
      fun ω ↦ ProbabilityTheory.ennrealShotNoise M
        (fun p _ ↦ ENNReal.ofReal (pathLossKernel b h G Rmax p)) ω () := by
    ext ω
    exact losInterferenceENNReal_def M b h G Rmax ω
  rw [heq]
  exact ProbabilityTheory.measurable_ennrealShotNoise hM
    (ENNReal.measurable_ofReal.comp (measurable_pathLossKernel hG Rmax))

/-- Conditional service probability `P_s(R₀ | R_max) = P{I < |β₀|² G₀² / (T (R₀² + h²)^b)}`. -/
def serviceProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (I : Ω → ℝ)
    (β₀Sq G₀Sq T R₀ h b : ℝ) : ℝ :=
  P.real {ω | I ω < β₀Sq * G₀Sq / (T * (R₀ ^ 2 + h ^ 2) ^ b)}

theorem serviceProb_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (I : Ω → ℝ)
    (β₀Sq G₀Sq T R₀ h b : ℝ) :
    serviceProb P I β₀Sq G₀Sq T R₀ h b =
      P.real {ω | I ω < β₀Sq * G₀Sq / (T * (R₀ ^ 2 + h ^ 2) ^ b)} := by
  rfl

/-- Area-averaged service probability `P̄_s = (2 / R̄²) ∫₀^{R̄} P_s(r) r dr` over a disk of radius
`R̄`. -/
def avgServiceProb (Ps : ℝ → ℝ) (Rbar : ℝ) : ℝ :=
  (2 / Rbar ^ 2) * ∫ r in (0 : ℝ)..Rbar, Ps r * r

theorem avgServiceProb_def (Ps : ℝ → ℝ) (Rbar : ℝ) :
    avgServiceProb Ps Rbar = (2 / Rbar ^ 2) * ∫ r in (0 : ℝ)..Rbar, Ps r * r := by
  rfl

/-- The expected-users ratio `(2 π λ ∫₀^{R̄} P_s(r) r dr) / (π R̄² λ)` equals `avgServiceProb`
for positive radius `R̄` and positive user density `λ`. -/
theorem avgServiceProb_eq_served_ratio (Ps : ℝ → ℝ) {Rbar lam : ℝ} (hR : Rbar ≠ 0)
    (hlam : lam ≠ 0) :
    (2 * Real.pi * lam * ∫ r in (0 : ℝ)..Rbar, Ps r * r) / (Real.pi * Rbar ^ 2 * lam) =
      avgServiceProb Ps Rbar := by
  rw [avgServiceProb_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-! ### Constants, incomplete gamma ratio, angular averages, and dispersion -/

/-- The stable-law normalization constant `C_α = (Γ(1 - α) cos(π α / 2))⁻¹` from `eq:CFUcylA`. -/
def cAlpha (α : ℝ) : ℝ :=
  (Real.Gamma (1 - α) * Real.cos (Real.pi * α / 2))⁻¹

theorem cAlpha_def (α : ℝ) :
    cAlpha α = (Real.Gamma (1 - α) * Real.cos (Real.pi * α / 2))⁻¹ := by
  rfl

/-- Positivity of `C_α` for `α ∈ (0, 1)`. -/
theorem cAlpha_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) : 0 < cAlpha α := by
  rw [cAlpha_def, inv_pos]
  refine mul_pos (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)) ?_
  refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
  · nlinarith [Real.pi_pos]
  · nlinarith [Real.pi_pos]

/-- Nonvanishing of `C_α` for `α ∈ (0, 1)`. -/
theorem cAlpha_ne_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) : cAlpha α ≠ 0 :=
  (cAlpha_pos hα0 hα1).ne'

/-- Relation `C_α⁻¹ = -α Γ(-α) cos(π α / 2)` for `α ≠ 0`. -/
theorem inv_cAlpha_eq_neg_mul_gamma_neg {α : ℝ} (hα0 : 0 < α) :
    (cAlpha α)⁻¹ = -α * Real.Gamma (-α) * Real.cos (Real.pi * α / 2) := by
  rw [cAlpha_def, inv_inv]
  have hrec : Real.Gamma (1 - α) = (-α) * Real.Gamma (-α) := by
    have h := Real.Gamma_add_one (s := -α) (neg_ne_zero.mpr hα0.ne')
    have hsub : -α + 1 = 1 - α := by ring
    rwa [hsub] at h
  rw [hrec]

/-- Analytic continuation of the normalized lower incomplete gamma function
`P(a, z) = z^a * tricomiIncompleteGamma a z` matching `γ(a, z) / Γ(a)` on `Re(a) > 0` and
the entire series `(z^a / Γ(a)) ∑_{k ≥ 0} (-z)^k / ((a + k) k!)` away from nonpositive integers. -/
def regularizedLowerGamma (a z : ℂ) : ℂ :=
  z ^ a * Complex.tricomiIncompleteGamma a z

theorem regularizedLowerGamma_def (a z : ℂ) :
    regularizedLowerGamma a z = z ^ a * Complex.tricomiIncompleteGamma a z := by
  rfl

/-- Discrete sector-averaged `2p`-th power gain `G_avg^(p) = (1 / K) ∑_k |G_c(Φ_k)|^(2p)`. -/
def sectorMeanPowerGain {K : ℕ} (Gc : ℝ → ℝ) (Φ : Fin K → ℝ) (p : ℝ) : ℝ :=
  (∑ k : Fin K, |Gc (Φ k)| ^ (2 * p)) / K

theorem sectorMeanPowerGain_def {K : ℕ} (Gc : ℝ → ℝ) (Φ : Fin K → ℝ) (p : ℝ) :
    sectorMeanPowerGain Gc Φ p = (∑ k : Fin K, |Gc (Φ k)| ^ (2 * p)) / K := by
  rfl

theorem sectorMeanPowerGain_nonneg {K : ℕ} (Gc : ℝ → ℝ) (Φ : Fin K → ℝ) (p : ℝ) :
    0 ≤ sectorMeanPowerGain Gc Φ p := by
  rw [sectorMeanPowerGain_def]
  exact div_nonneg (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (Nat.cast_nonneg _)

/-- Continuous azimuth-averaged `2p`-th power gain `(1 / 2π) ∫₀^{2π} |G_c(φ)|^(2p) dφ`. -/
def angularMeanPowerGain (Gc : ℝ → ℝ) (p : ℝ) : ℝ :=
  (∫ φ in (0 : ℝ)..(2 * Real.pi), |Gc φ| ^ (2 * p)) / (2 * Real.pi)

theorem angularMeanPowerGain_def (Gc : ℝ → ℝ) (p : ℝ) :
    angularMeanPowerGain Gc p =
      (∫ φ in (0 : ℝ)..(2 * Real.pi), |Gc φ| ^ (2 * p)) / (2 * Real.pi) := by
  rfl

/-- Skewed `α`-stable dispersion parameter `γ_c = π λ (E[|β|^{2α}] / C_α) G_avg^{(α)}` from
`eq:dispersionStable`. -/
def ucaDispersion (lam α βMoment GavgAlpha : ℝ) : ℝ :=
  Real.pi * lam * (βMoment / cAlpha α) * GavgAlpha

theorem ucaDispersion_def (lam α βMoment GavgAlpha : ℝ) :
    ucaDispersion lam α βMoment GavgAlpha =
      Real.pi * lam * (βMoment / cAlpha α) * GavgAlpha := by
  rfl

theorem ucaDispersion_nonneg {lam α βMoment GavgAlpha : ℝ} (hlam : 0 ≤ lam)
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 ≤ βMoment) (hG : 0 ≤ GavgAlpha) :
    0 ≤ ucaDispersion lam α βMoment GavgAlpha := by
  rw [ucaDispersion_def]
  have hc := (cAlpha_pos hα0 hα1).le
  positivity

end Papers.arxiv_2202_10363
