module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fruzsina J. Agocs, Alex H. Barnett, "An
   Adaptive Spectral Method for Oscillatory Second-Order Linear ODEs with Frequency-Independent
   Cost", arXiv:2212.06924, https://arxiv.org/abs/2212.06924, DOI:
   https://doi.org/10.1137/23m1546609. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Airy
public import PaperLib.Analysis.OrthogonalPolynomials.Legendre
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2212_06924.AnalyticBounds
public import Papers.arxiv_2212_06924.Basic
public import Papers.arxiv_2212_06924.SpectralMethod

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Benchmark ODEs, Analytic Witnesses, and Numerical Examples (`arXiv:2212.06924`)

This module formalizes the concrete benchmark differential equations from Sections 2.3 and 4 of
Agocs and Barnett (`arXiv:2212.06924`), together with joint intended-domain non-vacuity
instantiations of the analytic Riccati residual bounds, superasymptotic approximation, adaptive
step-type selection, and condition number estimates.

## Main declarations

* `burstOmegaMax`, `burstOmegaReal`, `burstOmega`: frequency profile
  $\omega(t) = \sqrt{m^2 - 1} / (1 + t^2)$ of the oscillatory burst ODE, together with analyticity
  and coefficient bounds on `Metric.closedBall (0 : ℂ) (1 / 2)` for `100 ≤ m`, joint
  instantiations of `riccatiResidual_riccatiIter_one_bound`,
  `riccatiResidualReal_riccatiIter_bound_of_eq`, `riccatiResidual_superasymptotic_one`, and
  `odeResidualReal_uFrom_zero_div_eq`, and adaptive stepsize/switching verification.
* `airySol`, `airySol_ode_global`, `odeResidualReal_sqrt_airySol`,
  `isSecondOrderODESolOn_airySol`, `airySol_ic_val`, `airySol_ic_deriv`, `airySol_ne_zero`,
  `hOscIni_sqrt`, `chooseStepType_sqrt_one`, `chooseStepType_sqrt_of_five_le`,
  `airyLeadingPhase`, `conditionNumber_airyLeadingPhase`: exact complex Airy solution
  $\mathrm{Ai}(-t) + i\,\mathrm{Bi}(-t)$ solving $u'' + tu = 0$ with the prescribed Cauchy data at
  $t_0 = 1$, linear stepsize scaling $h_{\mathrm{osc}}^{(0)} = 2t$, spectral-to-oscillatory
  switching, and condition-number scaling $\kappa(t) = t^{3/2}$.
* `bremer237FreqSq`, `bremer237Omega`, `bremer237IVP`, `bremer237_factor_bounds`,
  `bremer237Omega_sq`, `bremer237IVP_iff`, `chooseStepType_bremer237Omega_one`: Bremer's test ODE
  $u'' + \lambda^2 (1 - t^2 \cos(3t)) u = 0$ on $[-1, 1]$, strict positivity of the frequency
  factor throughout $[-1, 1]$, IVP characterization, and oscillatory step selection for
  `100 ≤ λ`.
* `legendrePolyReal`, `legendreOmega`, `legendreGamma`, `legendreOmegaC`, `legendreGammaC`,
  `legendrePolyReal_ode_global`, `odeResidualReal_legendrePolyReal`,
  `isSecondOrderODESolOn_legendrePolyReal`: Legendre's differential equation
  $(1 - t^2) P_\nu''(t) - 2 t P_\nu'(t) + \nu(\nu + 1) P_\nu(t) = 0$ on $(-1, 1)$ and `[0, 0.9]`,
  together with a genuinely nonzero-damping (`γ ≠ 0`) intended-domain instantiation of the
  analytic residual bound and superasymptotic approximation at `t = 1 / 4` for `100 ≤ ν`.

## Source correspondence

Formalizes material from `main-expanded.tex` (`arXiv:2212.06924`):

- Section 2.3, `\eqref{bursteq}` and , :
  `burstOmegaMax`, `burstOmegaReal`, `burstOmega`, `burstOmega_riccatiResidual_bound`,
  `burstOmega_riccatiResidualReal_bound`, `burstOmega_superasymptotic`, `burstOmega_100_witness`.
- Section 4.1, `\eqref{airy}`–`\eqref{airyic}` and adaptive scaling:
  `airySol`, `odeResidualReal_sqrt_airySol`, `isSecondOrderODESolOn_airySol`, `airySol_ic_val`,
  `airySol_ic_deriv`, `airySol_ne_zero`, `hOscIni_sqrt`, `chooseStepType_sqrt_one`,
  `chooseStepType_sqrt_of_five_le`, `conditionNumber_airyLeadingPhase`.
- Section 4.2, `\eqref{bremer237eq}`–`\eqref{bremer237ic}`:
  `bremer237FreqSq`, `bremer237Omega`, `bremer237IVP`, `bremer237_factor_bounds`,
  `bremer237Omega_sq`, `bremer237IVP_iff`, `chooseStepType_bremer237Omega_one`.
- Section 4.3, `\eqref{legendreode}`:
  `legendrePolyReal`, `legendreOmega`, `legendreGamma`, `legendrePolyReal_ode_global`,
  `odeResidualReal_legendrePolyReal`, `isSecondOrderODESolOn_legendrePolyReal`,
  `legendre_riccatiResidual_bound`, `legendre_superasymptotic`, `legendre_100_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_06924

open Filter Metric Set
open scoped Topology

/-! ### 1. Oscillatory Burst ODE and Joint Analytic Bound Witnesses -/

section BurstODE

/-- Maximum frequency parameter `sqrt (m ^ 2 - 1)` for the oscillatory burst ODE. -/
noncomputable def burstOmegaMax (m : ℝ) : ℝ :=
  Real.sqrt (m ^ 2 - 1)

/-- Definitional unfolding of `burstOmegaMax`. -/
theorem burstOmegaMax_def (m : ℝ) : burstOmegaMax m = Real.sqrt (m ^ 2 - 1) := rfl

/-- Real-valued frequency function `sqrt (m ^ 2 - 1) / (1 + t ^ 2)` for the burst ODE. -/
noncomputable def burstOmegaReal (m t : ℝ) : ℝ :=
  burstOmegaMax m / (1 + t ^ 2)

/-- Definitional unfolding of `burstOmegaReal`. -/
theorem burstOmegaReal_def (m t : ℝ) :
    burstOmegaReal m t = Real.sqrt (m ^ 2 - 1) / (1 + t ^ 2) := rfl

/-- Evaluation lemma for `burstOmegaReal`. -/
@[simp, grind =]
theorem burstOmegaReal_apply (m t : ℝ) :
    burstOmegaReal m t = Real.sqrt (m ^ 2 - 1) / (1 + t ^ 2) := rfl

/-- Complex-analytic frequency extension `sqrt (m ^ 2 - 1) / (1 + z ^ 2)` for the burst ODE. -/
noncomputable def burstOmega (m : ℝ) (z : ℂ) : ℂ :=
  ((burstOmegaMax m : ℝ) : ℂ) / (1 + z ^ 2)

/-- Definitional unfolding of `burstOmega`. -/
theorem burstOmega_def (m : ℝ) (z : ℂ) :
    burstOmega m z = ((Real.sqrt (m ^ 2 - 1) : ℝ) : ℂ) / (1 + z ^ 2) := rfl

/-- Evaluation lemma for `burstOmega`. -/
@[simp, grind =]
theorem burstOmega_apply (m : ℝ) (z : ℂ) :
    burstOmega m z = ((Real.sqrt (m ^ 2 - 1) : ℝ) : ℂ) / (1 + z ^ 2) := rfl

/-- Coincidence of `burstOmega` with `burstOmegaReal` along the real axis. -/
theorem burstOmega_ofReal (m t : ℝ) :
    burstOmega m (t : ℂ) = (burstOmegaReal m t : ℂ) := by
  rw [burstOmega_apply, burstOmegaReal_apply]
  push_cast
  rfl

/-- At `t = 0`, `burstOmegaReal m` attains its maximum value `burstOmegaMax m`. -/
theorem burstOmegaReal_zero (m : ℝ) : burstOmegaReal m 0 = burstOmegaMax m := by
  rw [burstOmegaReal_def, burstOmegaMax_def]
  simp

/-- Positivity of `burstOmegaMax m` whenever `1 < m`. -/
theorem burstOmegaMax_pos {m : ℝ} (hm : 1 < m) : 0 < burstOmegaMax m := by
  rw [burstOmegaMax_def]
  exact Real.sqrt_pos.mpr (by nlinarith)

/-- Lower bound `99 ≤ burstOmegaMax m` whenever `100 ≤ m`. -/
theorem burstOmegaMax_ge_99 {m : ℝ} (hm : 100 ≤ m) : 99 ≤ burstOmegaMax m := by
  rw [burstOmegaMax_def]
  exact Real.le_sqrt_of_sq_le (by nlinarith)

private theorem burst_denom_bounds {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) (1 / 2)) :
    (3 / 4 : ℝ) ≤ ‖1 + z ^ 2‖ ∧ ‖1 + z ^ 2‖ ≤ 5 / 4 ∧ 1 + z ^ 2 ≠ 0 := by
  have hz_norm : ‖z‖ ≤ 1 / 2 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hz2 : ‖z ^ 2‖ ≤ 1 / 4 := by
    rw [norm_pow]
    nlinarith [norm_nonneg z]
  have hlow : (3 / 4 : ℝ) ≤ ‖1 + z ^ 2‖ := by
    have htri : ‖(1 : ℂ)‖ ≤ ‖1 + z ^ 2‖ + ‖z ^ 2‖ := by
      calc
        ‖(1 : ℂ)‖ = ‖(1 + z ^ 2) - z ^ 2‖ := by ring_nf
        _ ≤ ‖1 + z ^ 2‖ + ‖z ^ 2‖ := norm_sub_le _ _
    rw [norm_one] at htri
    linarith
  have hup : ‖1 + z ^ 2‖ ≤ 5 / 4 := by
    calc
      ‖1 + z ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ 2‖ := norm_add_le _ _
      _ = 1 + ‖z ^ 2‖ := by rw [norm_one]
      _ ≤ 5 / 4 := by linarith
  have hne : 1 + z ^ 2 ≠ 0 := norm_pos_iff.mp (by linarith)
  exact ⟨hlow, hup, hne⟩

/-- Complex analyticity of `burstOmega m` on `closedBall (0 : ℂ) (1 / 2)`. -/
theorem analyticOnNhd_burstOmega (m : ℝ) :
    AnalyticOnNhd ℂ (burstOmega m) (Metric.closedBall (0 : ℂ) (1 / 2)) := by
  intro z hz
  have hne : 1 + z ^ 2 ≠ 0 := (burst_denom_bounds hz).2.2
  have hnum : AnalyticAt ℂ (fun _ : ℂ ↦ ((burstOmegaMax m : ℝ) : ℂ)) z := analyticAt_const
  have hden : AnalyticAt ℂ (fun w : ℂ ↦ 1 + w ^ 2) z :=
    analyticAt_const.add (analyticAt_id.pow 2)
  change AnalyticAt ℂ (fun w : ℂ ↦ ((burstOmegaMax m : ℝ) : ℂ) / (1 + w ^ 2)) z
  exact hnum.div hden hne

/-- Upper and lower norm bounds on `burstOmega m` across `closedBall (0 : ℂ) (1 / 2)`. -/
theorem norm_burstOmega_bounds {m : ℝ} {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) (1 / 2)) :
    (4 / 5 : ℝ) * burstOmegaMax m ≤ ‖burstOmega m z‖ ∧
      ‖burstOmega m z‖ ≤ (4 / 3 : ℝ) * burstOmegaMax m := by
  obtain ⟨hlow, hup, _⟩ := burst_denom_bounds hz
  have hC : 0 ≤ burstOmegaMax m := Real.sqrt_nonneg _
  have hnorm : ‖burstOmega m z‖ = burstOmegaMax m / ‖1 + z ^ 2‖ := by
    rw [burstOmega, norm_div, Complex.norm_real, Real.norm_of_nonneg hC]
  rw [hnorm]
  refine ⟨?_, ?_⟩
  · calc
      (4 / 5 : ℝ) * burstOmegaMax m = burstOmegaMax m / (5 / 4) := by ring
      _ ≤ burstOmegaMax m / ‖1 + z ^ 2‖ :=
        div_le_div_of_nonneg_left hC (by linarith) hup
  · calc
      burstOmegaMax m / ‖1 + z ^ 2‖ ≤ burstOmegaMax m / (3 / 4) :=
        div_le_div_of_nonneg_left hC (by norm_num) hlow
      _ = (4 / 3 : ℝ) * burstOmegaMax m := by ring

/-- Derivative formula for `burstOmega m` away from the poles `±i`. -/
theorem hasDerivAt_burstOmega (m : ℝ) {z : ℂ} (hne : 1 + z ^ 2 ≠ 0) :
    HasDerivAt (burstOmega m) (-2 * ((burstOmegaMax m : ℝ) : ℂ) * z / (1 + z ^ 2) ^ 2) z := by
  have hden : HasDerivAt (fun w : ℂ ↦ 1 + w ^ 2) (2 * z) z := by
    refine ((hasDerivAt_pow 2 z).const_add (1 : ℂ)).congr_deriv ?_
    ring
  have hq : HasDerivAt (burstOmega m)
      ((0 * (1 + z ^ 2) - ((burstOmegaMax m : ℝ) : ℂ) * (2 * z)) / (1 + z ^ 2) ^ 2) z :=
    (hasDerivAt_const z ((burstOmegaMax m : ℝ) : ℂ)).div hden hne
  refine hq.congr_deriv ?_
  ring

/-- Explicit value of `deriv (burstOmega m) z` away from `±i`. -/
theorem deriv_burstOmega (m : ℝ) {z : ℂ} (hne : 1 + z ^ 2 ≠ 0) :
    deriv (burstOmega m) z = -2 * ((burstOmegaMax m : ℝ) : ℂ) * z / (1 + z ^ 2) ^ 2 :=
  (hasDerivAt_burstOmega m hne).deriv

/-- Derivative norm bound `‖(burstOmega m)'(z)‖ ≤ (16 / 9) * burstOmegaMax m` on
`closedBall (0 : ℂ) (1 / 2)`. -/
theorem norm_deriv_burstOmega_le (m : ℝ) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) (1 / 2)) :
    ‖deriv (burstOmega m) z‖ ≤ (16 / 9 : ℝ) * burstOmegaMax m := by
  obtain ⟨hlow, _, hne⟩ := burst_denom_bounds hz
  have hz_norm : ‖z‖ ≤ 1 / 2 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hC : 0 ≤ burstOmegaMax m := Real.sqrt_nonneg _
  rw [deriv_burstOmega m hne, norm_div, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg hC, norm_pow]
  have hnum : 2 * burstOmegaMax m * ‖z‖ ≤ burstOmegaMax m := by nlinarith
  have hden : (9 / 16 : ℝ) ≤ ‖1 + z ^ 2‖ ^ 2 := by nlinarith
  calc
    2 * burstOmegaMax m * ‖z‖ / ‖1 + z ^ 2‖ ^ 2
        ≤ burstOmegaMax m / ‖1 + z ^ 2‖ ^ 2 :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ burstOmegaMax m / (9 / 16) :=
      div_le_div_of_nonneg_left hC (by norm_num) hden
    _ = (16 / 9 : ℝ) * burstOmegaMax m := by ring

private theorem burst_eta3_le {m : ℝ} (hm : 100 ≤ m) :
    (16 / 9 : ℝ) * burstOmegaMax m ≤ ((4 / 5 : ℝ) * burstOmegaMax m) ^ 2 / 17 := by
  have hC : 99 ≤ burstOmegaMax m := burstOmegaMax_ge_99 hm
  nlinarith

private theorem burst_rate_le {m : ℝ} (hm : 100 ≤ m) {k : ℕ} (hk : k ≤ 4) :
    riccatiRate ((4 / 5 : ℝ) * burstOmegaMax m) ((4 / 3 : ℝ) * burstOmegaMax m)
      ((16 / 9 : ℝ) * burstOmegaMax m) 0 (1 / 2) k ≤ 3 / 4 := by
  set C := burstOmegaMax m
  have hC : 99 ≤ C := burstOmegaMax_ge_99 hm
  have hη₁ : 0 < (4 / 5 : ℝ) * C := by positivity
  have hη₁₂ : (4 / 5 : ℝ) * C ≤ (4 / 3 : ℝ) * C := by linarith
  have hη₃ : (16 / 9 : ℝ) * C ≤ ((4 / 5 : ℝ) * C) ^ 2 / 17 := burst_eta3_le hm
  have hη₄ : (0 : ℝ) ≤ ((4 / 5 : ℝ) * C) ^ 2 / (34 * ((4 / 3 : ℝ) * C)) := by positivity
  have ht₁ : (32 / 85 : ℝ) * C ≤
      etaTilde₁ ((4 / 5 : ℝ) * C) ((4 / 3 : ℝ) * C) ((16 / 9 : ℝ) * C) 0 := by
    have hge := etaTilde₁_ge hη₁ hη₁₂ hη₃ hη₄
    linarith
  have ht₁_pos : 0 < etaTilde₁ ((4 / 5 : ℝ) * C) ((4 / 3 : ℝ) * C) ((16 / 9 : ℝ) * C) 0 := by
    linarith
  have ht₂ : etaTilde₂ ((4 / 5 : ℝ) * C) ((4 / 3 : ℝ) * C) ((16 / 9 : ℝ) * C) 0 ≤
      (448 / 255 : ℝ) * C := by
    have hle := etaTilde₂_le hη₁ hη₁₂ hη₃ hη₄
    linarith
  have hratio : etaTilde₂ ((4 / 5 : ℝ) * C) ((4 / 3 : ℝ) * C) ((16 / 9 : ℝ) * C) 0 /
      etaTilde₁ ((4 / 5 : ℝ) * C) ((4 / 3 : ℝ) * C) ((16 / 9 : ℝ) * C) 0 ≤ 14 / 3 := by
    calc
      etaTilde₂ ((4 / 5 : ℝ) * C) ((4 / 3 : ℝ) * C) ((16 / 9 : ℝ) * C) 0 /
          etaTilde₁ ((4 / 5 : ℝ) * C) ((4 / 3 : ℝ) * C) ((16 / 9 : ℝ) * C) 0
          ≤ ((448 / 255 : ℝ) * C) /
            etaTilde₁ ((4 / 5 : ℝ) * C) ((4 / 3 : ℝ) * C) ((16 / 9 : ℝ) * C) 0 :=
        div_le_div_of_nonneg_right ht₂ ht₁_pos.le
      _ ≤ ((448 / 255 : ℝ) * C) / ((32 / 85 : ℝ) * C) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) ht₁
      _ = 14 / 3 := by
        field_simp [show C ≠ 0 by linarith]
        norm_num
  have hα : riccatiAlpha ((4 / 5 : ℝ) * C) ((4 / 3 : ℝ) * C) ((16 / 9 : ℝ) * C) 0 (1 / 2) ≤
      1445 / (96 * 99) := by
    rw [riccatiAlpha_def]
    have hnum : 1 + etaTilde₂ ((4 / 5 : ℝ) * C) ((4 / 3 : ℝ) * C) ((16 / 9 : ℝ) * C) 0 /
        etaTilde₁ ((4 / 5 : ℝ) * C) ((4 / 3 : ℝ) * C) ((16 / 9 : ℝ) * C) 0 ≤ 17 / 3 := by
      linarith
    have hden : (32 / 85 : ℝ) * 99 ≤
        2 * etaTilde₁ ((4 / 5 : ℝ) * C) ((4 / 3 : ℝ) * C) ((16 / 9 : ℝ) * C) 0 * (1 / 2) := by
      linarith
    calc
      (1 + etaTilde₂ ((4 / 5 : ℝ) * C) ((4 / 3 : ℝ) * C) ((16 / 9 : ℝ) * C) 0 /
          etaTilde₁ ((4 / 5 : ℝ) * C) ((4 / 3 : ℝ) * C) ((16 / 9 : ℝ) * C) 0) /
          (2 * etaTilde₁ ((4 / 5 : ℝ) * C) ((4 / 3 : ℝ) * C) ((16 / 9 : ℝ) * C) 0 * (1 / 2))
          ≤ (17 / 3) /
            (2 * etaTilde₁ ((4 / 5 : ℝ) * C) ((4 / 3 : ℝ) * C) ((16 / 9 : ℝ) * C) 0 *
              (1 / 2)) :=
        div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ (17 / 3) / ((32 / 85 : ℝ) * 99) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
      _ = 1445 / (96 * 99) := by norm_num
  have hquad := etaTilde₃_div_sq_le hη₁ hη₁₂ hη₃ hη₄
  have hk_real : (k : ℝ) ≤ 4 := by exact_mod_cast hk
  have hα_pos : 0 <
      riccatiAlpha ((4 / 5 : ℝ) * C) ((4 / 3 : ℝ) * C) ((16 / 9 : ℝ) * C) 0 (1 / 2) :=
    riccatiAlpha_pos (by norm_num) hη₁ hη₁₂ (by positivity) hη₃ (by positivity) hη₄
  rw [riccatiRate_def]
  have hprod : riccatiAlpha ((4 / 5 : ℝ) * C) ((4 / 3 : ℝ) * C)
      ((16 / 9 : ℝ) * C) 0 (1 / 2) * (k : ℝ) ≤ 1445 / (96 * 99) * 4 :=
    mul_le_mul hα hk_real (Nat.cast_nonneg k) (by norm_num)
  linarith

private theorem burst_eta_setup {m : ℝ} (hm : 100 ≤ m) :
    0 < (4 / 5 : ℝ) * burstOmegaMax m ∧
      (16 / 9 : ℝ) * burstOmegaMax m ≤ ((4 / 5 : ℝ) * burstOmegaMax m) ^ 2 / 17 ∧
      (0 : ℝ) ≤
        ((4 / 5 : ℝ) * burstOmegaMax m) ^ 2 / (34 * ((4 / 3 : ℝ) * burstOmegaMax m)) := by
  have hC : 0 < burstOmegaMax m := burstOmegaMax_pos (by linarith)
  exact ⟨by positivity, burst_eta3_le hm, by positivity⟩

private theorem burst_analyticOn_zero (m : ℝ) :
    AnalyticOnNhd ℂ (burstOmega m) (Metric.closedBall ((0 : ℝ) : ℂ) (1 / 2)) := by
  rw [Complex.ofReal_zero]
  exact analyticOnNhd_burstOmega m

private theorem burst_norm_zero {m : ℝ} {z : ℂ}
    (hz : z ∈ Metric.closedBall ((0 : ℝ) : ℂ) (1 / 2)) :
    (4 / 5 : ℝ) * burstOmegaMax m ≤ ‖burstOmega m z‖ ∧
      ‖burstOmega m z‖ ≤ (4 / 3 : ℝ) * burstOmegaMax m :=
  norm_burstOmega_bounds (by rwa [Complex.ofReal_zero] at hz)

private theorem burst_deriv_zero (m : ℝ) {z : ℂ}
    (hz : z ∈ Metric.closedBall ((0 : ℝ) : ℂ) (1 / 2)) :
    ‖deriv (burstOmega m) z‖ ≤ (16 / 9 : ℝ) * burstOmegaMax m :=
  norm_deriv_burstOmega_le m (by rwa [Complex.ofReal_zero] at hz)

/-- Joint intended-domain instantiation of the analytic Riccati residual bound on the burst ODE
frequency `burstOmega m` for `100 ≤ m`, `t = 0`, `ρ = 1 / 2`, and `γ = 0` (`j ≤ k ≤ 4`). -/
theorem burstOmega_riccatiResidual_bound {m : ℝ} (hm : 100 ≤ m) {k j : ℕ} (hk : k ≤ 4)
    (hj : j ≤ k) :
    ‖riccatiResidual (burstOmega m) 0 (riccatiIter (burstOmega m) 0 1 j) 0‖ ≤
      ((16 / 9 : ℝ) * burstOmegaMax m) *
        (riccatiRate ((4 / 5 : ℝ) * burstOmegaMax m) ((4 / 3 : ℝ) * burstOmegaMax m)
          ((16 / 9 : ℝ) * burstOmegaMax m) 0 (1 / 2) k) ^ j := by
  obtain ⟨hη₁, hη₃, hη₄⟩ := burst_eta_setup hm
  have hres := riccatiResidual_riccatiIter_one_bound 0 (1 / 2) (by norm_num) (burstOmega m) 0
    (burst_analyticOn_zero m) analyticOnNhd_const _ _ _ 0 hη₁
    (fun _ hz ↦ burst_norm_zero hz) (fun _ hz ↦ burst_deriv_zero m hz)
    hη₃ (fun _ _ ↦ by simp) hη₄ (burst_rate_le hm hk) hj
  rw [Complex.ofReal_zero, etaTilde₃_def] at hres
  simpa only [mul_zero, add_zero] using hres

/-- Real-axis specialization of the burst ODE Riccati residual bound at `t = 0`. -/
theorem burstOmega_riccatiResidualReal_bound {m : ℝ} (hm : 100 ≤ m) {k j : ℕ} (hk : k ≤ 4)
    (hj : j ≤ k) :
    ‖riccatiResidualReal (burstOmegaReal m) 0
        (fun s : ℝ ↦ riccatiIter (burstOmega m) 0 1 j s) 0‖ ≤
      ((16 / 9 : ℝ) * burstOmegaMax m) *
        (riccatiRate ((4 / 5 : ℝ) * burstOmegaMax m) ((4 / 3 : ℝ) * burstOmegaMax m)
          ((16 / 9 : ℝ) * burstOmegaMax m) 0 (1 / 2) k) ^ j := by
  obtain ⟨hη₁, hη₃, hη₄⟩ := burst_eta_setup hm
  have hres := riccatiResidualReal_riccatiIter_bound_of_eq 0 (1 / 2) (by norm_num)
    (burstOmegaReal m) 0 (burstOmega m) 0 (burst_analyticOn_zero m) analyticOnNhd_const
    (burstOmega_ofReal m 0) (by simp) _ _ _ 0 hη₁
    (fun _ hz ↦ burst_norm_zero hz) (fun _ hz ↦ burst_deriv_zero m hz)
    hη₃ (fun _ _ ↦ by simp) hη₄ (sign := (1 : ℂ)) (by norm_num) (burst_rate_le hm hk) hj
  rw [etaTilde₃_def] at hres
  simpa only [mul_zero, add_zero] using hres

/-- Exact relative second-order ODE residual bound at `t = 0` for the phase-integral
approximation `uFrom` generated by `riccatiIter (burstOmega m) 0 1 j`. -/
theorem burstOmega_odeResidualReal_uFrom_bound {m : ℝ} (hm : 100 ≤ m) {k j : ℕ} (hk : k ≤ 4)
    (hj : j ≤ k) :
    ‖odeResidualReal (burstOmegaReal m) 0
        (uFrom (fun s : ℝ ↦ riccatiIter (burstOmega m) 0 1 j s) 0) 0‖ ≤
      ((16 / 9 : ℝ) * burstOmegaMax m) *
        (riccatiRate ((4 / 5 : ℝ) * burstOmegaMax m) ((4 / 3 : ℝ) * burstOmegaMax m)
          ((16 / 9 : ℝ) * burstOmegaMax m) 0 (1 / 2) k) ^ j := by
  obtain ⟨hη₁, hη₃, hη₄⟩ := burst_eta_setup hm
  have hana : AnalyticAt ℂ (riccatiIter (burstOmega m) 0 1 j) (0 : ℂ) := by
    have h := riccatiIter_analyticAt_real 0 (1 / 2) (by norm_num) (burstOmega m) 0
      (burst_analyticOn_zero m) analyticOnNhd_const _ _ _ 0 hη₁
      (fun _ hz ↦ burst_norm_zero hz) (fun _ hz ↦ burst_deriv_zero m hz)
      hη₃ (fun _ _ ↦ by simp) hη₄ (sign := (1 : ℂ)) (by norm_num) (burst_rate_le hm hk) hj
    rwa [Complex.ofReal_zero] at h
  have hdiff_c : ∀ᶠ w in 𝓝 (0 : ℂ), DifferentiableAt ℂ (riccatiIter (burstOmega m) 0 1 j) w :=
    hana.eventually_analyticAt.mono fun _ hw ↦ hw.differentiableAt
  have hdiff_r : ∀ᶠ s in 𝓝 (0 : ℝ),
      DifferentiableAt ℝ (fun r : ℝ ↦ riccatiIter (burstOmega m) 0 1 j r) s := by
    filter_upwards [Complex.continuous_ofReal.continuousAt.eventually hdiff_c] with s hs
    exact (DifferentiableAt.hasDerivAt hs).comp_ofReal.differentiableAt
  have hcont_nhds : ∀ᶠ s in 𝓝 (0 : ℝ),
      ContinuousAt (fun r : ℝ ↦ riccatiIter (burstOmega m) 0 1 j r) s :=
    hdiff_r.mono fun _ hs ↦ hs.continuousAt
  have hcont_uIcc :
      ContinuousOn (fun r : ℝ ↦ riccatiIter (burstOmega m) 0 1 j r) (Set.uIcc 0 0) := by
    rw [Set.uIcc_self]
    intro r hr
    rw [Set.mem_singleton_iff.mp hr]
    exact hcont_nhds.self_of_nhds.continuousWithinAt
  have hrel := odeResidualReal_uFrom_zero_div_eq (burstOmegaReal m) 0
    (fun r : ℝ ↦ riccatiIter (burstOmega m) 0 1 j r) hcont_uIcc hcont_nhds hdiff_r.self_of_nhds
  rw [uFrom_self, div_one] at hrel
  rw [hrel]
  exact burstOmega_riccatiResidualReal_bound hm hk hj

/-- Joint intended-domain instantiation of the superasymptotic approximation theorem on the burst
ODE frequency `burstOmega m` (`100 ≤ m`, `t = 0`, `ρ = 1 / 2`, `γ = 0`). -/
theorem burstOmega_superasymptotic {m : ℝ} (hm : 100 ≤ m) :
    ∃ k : ℕ, ‖riccatiResidual (burstOmega m) 0 (riccatiIter (burstOmega m) 0 1 k) 0‖ ≤
      Real.exp 1 * ((16 / 9 : ℝ) * burstOmegaMax m) *
        Real.exp (-1 / (5 * riccatiAlpha ((4 / 5 : ℝ) * burstOmegaMax m)
          ((4 / 3 : ℝ) * burstOmegaMax m) ((16 / 9 : ℝ) * burstOmegaMax m) 0 (1 / 2))) := by
  obtain ⟨hη₁, hη₃, hη₄⟩ := burst_eta_setup hm
  have hres := riccatiResidual_superasymptotic_one 0 (1 / 2) (by norm_num) (burstOmega m) 0
    (burst_analyticOn_zero m) analyticOnNhd_const _ _ _ 0 hη₁
    (fun _ hz ↦ burst_norm_zero hz) (fun _ hz ↦ burst_deriv_zero m hz)
    hη₃ (fun _ _ ↦ by simp) hη₄
  rw [Complex.ofReal_zero, etaTilde₃_def] at hres
  simpa only [mul_zero, add_zero] using hres

/-- Concrete parameter-free witness for the burst ODE at `m = 100`, `t = 0`, `ρ = 1 / 2`,
exhibiting both the geometric bound at `k = 2` and the superasymptotic optimal stopping bound. -/
theorem burstOmega_100_witness :
    (∀ j ≤ 2,
      ‖riccatiResidual (burstOmega 100) 0 (riccatiIter (burstOmega 100) 0 1 j) 0‖ ≤
        ((16 / 9 : ℝ) * burstOmegaMax 100) *
          (riccatiRate ((4 / 5 : ℝ) * burstOmegaMax 100) ((4 / 3 : ℝ) * burstOmegaMax 100)
            ((16 / 9 : ℝ) * burstOmegaMax 100) 0 (1 / 2) 2) ^ j) ∧
    (∃ k : ℕ, ‖riccatiResidual (burstOmega 100) 0 (riccatiIter (burstOmega 100) 0 1 k) 0‖ ≤
      Real.exp 1 * ((16 / 9 : ℝ) * burstOmegaMax 100) *
        Real.exp (-1 / (5 * riccatiAlpha ((4 / 5 : ℝ) * burstOmegaMax 100)
          ((4 / 3 : ℝ) * burstOmegaMax 100) ((16 / 9 : ℝ) * burstOmegaMax 100) 0 (1 / 2)))) :=
  ⟨fun _ hj ↦ burstOmega_riccatiResidual_bound (by norm_num) (by norm_num) hj,
    burstOmega_superasymptotic (by norm_num)⟩

/-- Exact real derivative of `burstOmegaReal m` at every `t : ℝ`. -/
theorem deriv_burstOmegaReal (m t : ℝ) :
    deriv (burstOmegaReal m) t = -2 * burstOmegaMax m * t / (1 + t ^ 2) ^ 2 := by
  have hden : 1 + t ^ 2 ≠ 0 := by positivity
  have hd : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
    refine ((hasDerivAt_pow 2 t).const_add (1 : ℝ)).congr_deriv ?_
    ring
  have hq : HasDerivAt (burstOmegaReal m)
      ((0 * (1 + t ^ 2) - burstOmegaMax m * (2 * t)) / (1 + t ^ 2) ^ 2) t :=
    (hasDerivAt_const t (burstOmegaMax m)).div hd hden
  rw [hq.deriv]
  ring

/-- At `t = 1 / 4`, `deriv (burstOmegaReal m)` is nonzero for `1 < m`, and
`hOscIni (burstOmegaReal m) (1 / 4) = -17 / 8`. -/
theorem hOscIni_burstOmegaReal_quarter {m : ℝ} (hm : 1 < m) :
    deriv (burstOmegaReal m) (1 / 4) ≠ 0 ∧ hOscIni (burstOmegaReal m) (1 / 4) = -17 / 8 := by
  have hC : burstOmegaMax m ≠ 0 := (burstOmegaMax_pos hm).ne'
  have hd : deriv (burstOmegaReal m) (1 / 4) = -(128 / 289 : ℝ) * burstOmegaMax m := by
    rw [deriv_burstOmegaReal]
    ring
  refine ⟨?_, ?_⟩
  · rw [hd]
    exact mul_ne_zero (by norm_num) hC
  · rw [hOscIni_def, hd, burstOmegaReal_def, ← burstOmegaMax_def]
    field_simp [hC]
    ring

/-- At `t = -1 / 4` (where `ω` increases), `hOscIni (burstOmegaReal m) (-1 / 4) = 17 / 8` and
`chooseStepType` selects an oscillatory step whenever `100 ≤ m`. -/
theorem chooseStepType_burstOmegaReal_neg_quarter {m : ℝ} (hm : 100 ≤ m) :
    hOscIni (burstOmegaReal m) (-1 / 4) = 17 / 8 ∧
      chooseStepType (burstOmegaReal m) (-1 / 4)
        (hOscIni (burstOmegaReal m) (-1 / 4)) (hSloIni (burstOmegaReal m) (-1 / 4)) =
        StepType.oscillatory := by
  have hC_ge : 99 ≤ burstOmegaMax m := burstOmegaMax_ge_99 hm
  have hC : burstOmegaMax m ≠ 0 := by linarith
  have hd : deriv (burstOmegaReal m) (-1 / 4) = (128 / 289 : ℝ) * burstOmegaMax m := by
    rw [deriv_burstOmegaReal]
    ring
  have hω : burstOmegaReal m (-1 / 4) = (16 / 17 : ℝ) * burstOmegaMax m := by
    rw [burstOmegaReal_def, ← burstOmegaMax_def]
    ring
  have hosc : hOscIni (burstOmegaReal m) (-1 / 4) = 17 / 8 := by
    rw [hOscIni_def, hd, hω]
    field_simp [hC]
    ring
  have hslo : hSloIni (burstOmegaReal m) (-1 / 4) = 17 / (16 * burstOmegaMax m) := by
    rw [hSloIni_def, hω]
    field_simp [hC]
  refine ⟨hosc, ?_⟩
  rw [chooseStepType_eq_oscillatory_iff, hosc, hslo, hω]
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have h1 : 5 * (17 / (16 * burstOmegaMax m)) < 17 / 8 := by
    have hinv : 1 / burstOmegaMax m ≤ 1 / 99 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) hC_ge
    calc
      5 * (17 / (16 * burstOmegaMax m)) = (85 / 16 : ℝ) * (1 / burstOmegaMax m) := by ring
      _ ≤ (85 / 16 : ℝ) * (1 / 99) := by gcongr
      _ < 17 / 8 := by norm_num
  have h2 : 2 * Real.pi < (16 / 17 : ℝ) * burstOmegaMax m * (17 / 8) := by nlinarith
  exact ⟨h1, h2⟩

end BurstODE

/-! ### 2. Airy Initial Value Problem and Stepsize Scaling -/

section AiryExample

/-- Exact complex-valued solution `Ai(-t) + i * Bi(-t)` to the Airy ODE `u'' + t * u = 0`. -/
noncomputable def airySol (t : ℝ) : ℂ :=
  (Real.airyAi (-t) : ℂ) + Complex.I * (Real.airyBi (-t) : ℂ)

/-- Definitional unfolding of `airySol`. -/
theorem airySol_def (t : ℝ) :
    airySol t = (Real.airyAi (-t) : ℂ) + Complex.I * (Real.airyBi (-t) : ℂ) := rfl

/-- Evaluation lemma for `airySol`. -/
@[simp, grind =]
theorem airySol_apply (t : ℝ) :
    airySol t = (Real.airyAi (-t) : ℂ) + Complex.I * (Real.airyBi (-t) : ℂ) := rfl

private theorem differentiable_deriv_real_airyAi : Differentiable ℝ (deriv Real.airyAi) := by
  have hcd : ContDiffOn ℝ 2 Real.airyAi Set.univ :=
    (Real.contDiff_airyAi.of_le (by simp)).contDiffOn
  have hcd1 : ContDiffOn ℝ 1 (deriv Real.airyAi) Set.univ := by
    simpa only [derivWithin_univ] using hcd.deriv_of_isOpen isOpen_univ (by norm_num)
  exact differentiableOn_univ.mp (hcd1.differentiableOn one_ne_zero)

private theorem differentiable_deriv_real_airyBi : Differentiable ℝ (deriv Real.airyBi) := by
  have hcd : ContDiffOn ℝ 2 Real.airyBi Set.univ :=
    (Real.contDiff_airyBi.of_le (by simp)).contDiffOn
  have hcd1 : ContDiffOn ℝ 1 (deriv Real.airyBi) Set.univ := by
    simpa only [derivWithin_univ] using hcd.deriv_of_isOpen isOpen_univ (by norm_num)
  exact differentiableOn_univ.mp (hcd1.differentiableOn one_ne_zero)

/-- First derivative identity for `airySol` on `ℝ`. -/
theorem hasDerivAt_airySol (t : ℝ) :
    HasDerivAt airySol
      (-((deriv Real.airyAi (-t) : ℝ) : ℂ) -
        Complex.I * ((deriv Real.airyBi (-t) : ℝ) : ℂ)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.airyAi (-s)) (-deriv Real.airyAi (-t)) t := by
    refine ((Real.differentiable_airyAi (-t)).hasDerivAt.comp t
      (hasDerivAt_neg t)).congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.airyBi (-s)) (-deriv Real.airyBi (-t)) t := by
    refine ((Real.differentiable_airyBi (-t)).hasDerivAt.comp t
      (hasDerivAt_neg t)).congr_deriv ?_
    ring
  have htot := h1.ofReal_comp.add (h2.ofReal_comp.const_mul Complex.I)
  refine htot.congr_deriv ?_
  push_cast
  ring

/-- Explicit first derivative of `airySol` at `t : ℝ`. -/
theorem deriv_airySol (t : ℝ) :
    deriv airySol t =
      -((deriv Real.airyAi (-t) : ℝ) : ℂ) -
        Complex.I * ((deriv Real.airyBi (-t) : ℝ) : ℂ) :=
  (hasDerivAt_airySol t).deriv

/-- Second derivative identity for `airySol` on `ℝ`: `(airySol)''(t) = -t * airySol(t)`. -/
theorem hasDerivAt_deriv_airySol (t : ℝ) :
    HasDerivAt (deriv airySol) (-(t : ℂ) * airySol t) t := by
  have hfun : deriv airySol =
      fun s : ℝ ↦
        -((deriv Real.airyAi (-s) : ℝ) : ℂ) -
          Complex.I * ((deriv Real.airyBi (-s) : ℝ) : ℂ) :=
    funext deriv_airySol
  have h1 : HasDerivAt (fun s : ℝ ↦ deriv Real.airyAi (-s))
      (-deriv (deriv Real.airyAi) (-t)) t := by
    refine ((differentiable_deriv_real_airyAi (-t)).hasDerivAt.comp t
      (hasDerivAt_neg t)).congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun s : ℝ ↦ deriv Real.airyBi (-s))
      (-deriv (deriv Real.airyBi) (-t)) t := by
    refine ((differentiable_deriv_real_airyBi (-t)).hasDerivAt.comp t
      (hasDerivAt_neg t)).congr_deriv ?_
    ring
  have htot := (h1.ofReal_comp.neg).sub (h2.ofReal_comp.const_mul Complex.I)
  rw [hfun]
  refine htot.congr_deriv ?_
  rw [Real.deriv_deriv_airyAi (-t), Real.deriv_deriv_airyBi (-t), airySol_apply]
  push_cast
  ring

/-- Explicit second derivative of `airySol`: `(airySol)''(t) = -t * airySol(t)`. -/
theorem deriv_deriv_airySol (t : ℝ) :
    deriv (deriv airySol) t = -(t : ℂ) * airySol t :=
  (hasDerivAt_deriv_airySol t).deriv

/-- Global Airy differential equation: `u''(t) + t * u(t) = 0` for every `t : ℝ`. -/
theorem airySol_ode_global (t : ℝ) :
    deriv (deriv airySol) t + (t : ℂ) * airySol t = 0 := by
  rw [deriv_deriv_airySol]
  ring

/-- Zero ODE residual `odeResidualReal Real.sqrt 0 airySol t = 0` for all `0 ≤ t`. -/
theorem odeResidualReal_sqrt_airySol {t : ℝ} (ht : 0 ≤ t) :
    odeResidualReal Real.sqrt 0 airySol t = 0 := by
  rw [odeResidualReal_apply]
  simp only [Pi.zero_apply, Complex.ofReal_zero, mul_zero, zero_mul, add_zero]
  rw [← Complex.ofReal_pow, Real.sq_sqrt ht]
  exact airySol_ode_global t

/-- `airySol` solves `u'' + (sqrt t)^2 * u = 0` on `[0, ∞)`. -/
theorem isSecondOrderODESolOn_airySol :
    IsSecondOrderODESolOn Real.sqrt 0 airySol (Set.Ici 0) := fun t ht ↦
  ⟨(hasDerivAt_airySol t).differentiableAt, (hasDerivAt_deriv_airySol t).differentiableAt,
    odeResidualReal_sqrt_airySol ht⟩

/-- In particular, `airySol` solves the Airy ODE on `[1, 10^8]`. -/
theorem isSecondOrderODESolOn_airySol_Icc :
    IsSecondOrderODESolOn Real.sqrt 0 airySol (Set.Icc 1 (10 ^ 8 : ℝ)) := fun t ht ↦
  isSecondOrderODESolOn_airySol t (le_trans zero_le_one ht.1)

/-- Initial value of `airySol` at `t₀ = 1`. -/
theorem airySol_ic_val :
    airySol 1 = (Real.airyAi (-1) : ℂ) + Complex.I * (Real.airyBi (-1) : ℂ) := rfl

/-- Initial derivative of `airySol` at `t₀ = 1`. -/
theorem airySol_ic_deriv :
    deriv airySol 1 =
      -((deriv Real.airyAi (-1) : ℝ) : ℂ) -
        Complex.I * ((deriv Real.airyBi (-1) : ℝ) : ℂ) :=
  deriv_airySol 1

/-- `airySol t` never vanishes for any `t : ℝ`. -/
theorem airySol_ne_zero (t : ℝ) : airySol t ≠ 0 := by
  intro h0
  have hre : Real.airyAi (-t) = 0 := by
    have h := congrArg Complex.re h0
    simpa [airySol_apply] using h
  have him : Real.airyBi (-t) = 0 := by
    have h := congrArg Complex.im h0
    simpa [airySol_apply] using h
  rcases Real.airyAi_ne_zero_or_airyBi_ne_zero (-t) with h | h
  · exact h hre
  · exact h him

/-- Linear stepsize scaling `hOscIni Real.sqrt t = 2 * t` for `0 < t`. -/
theorem hOscIni_sqrt {t : ℝ} (ht : 0 < t) : hOscIni Real.sqrt t = 2 * t := by
  have hd : deriv Real.sqrt t = 1 / (2 * Real.sqrt t) := (Real.hasDerivAt_sqrt ht.ne').deriv
  rw [hOscIni_def, hd, one_div, div_inv_eq_mul, ← mul_assoc, mul_comm (Real.sqrt t) 2, mul_assoc,
    Real.mul_self_sqrt ht.le]

/-- Number of oscillations per step `ω(t) * hOscIni ω t = 2 * t ^ (3 / 2)` for `0 < t`. -/
theorem oscillations_per_step_sqrt {t : ℝ} (ht : 0 < t) :
    Real.sqrt t * hOscIni Real.sqrt t = 2 * t ^ (3 / 2 : ℝ) := by
  rw [hOscIni_sqrt ht, Real.sqrt_eq_rpow]
  have hrpow : t ^ (3 / 2 : ℝ) = t * t ^ (1 / 2 : ℝ) := by
    conv_lhs => rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ht, Real.rpow_one]
  rw [hrpow]
  ring

/-- At the left endpoint `t = 1` of the Airy interval `[1, 10^8]`, the adaptive selector chooses
a spectral step. -/
theorem chooseStepType_sqrt_one :
    chooseStepType Real.sqrt 1 (hOscIni Real.sqrt 1) (hSloIni Real.sqrt 1) =
      StepType.spectral := by
  rw [chooseStepType_eq_spectral_iff, hOscIni_sqrt zero_lt_one, hSloIni_def, Real.sqrt_one,
    inv_one]
  norm_num

/-- For `5 ≤ t`, the adaptive selector switches to oscillatory Riccati steps on `ω(t) = √t`. -/
theorem chooseStepType_sqrt_of_five_le {t : ℝ} (ht : 5 ≤ t) :
    chooseStepType Real.sqrt t (hOscIni Real.sqrt t) (hSloIni Real.sqrt t) =
      StepType.oscillatory := by
  have ht_pos : 0 < t := by linarith
  have hsq2 : 2 ≤ Real.sqrt t := Real.le_sqrt_of_sq_le (by linarith)
  rw [chooseStepType_eq_oscillatory_iff, hOscIni_sqrt ht_pos, hSloIni_def]
  have h1 : 5 * (Real.sqrt t)⁻¹ < 2 * t := by
    have hinv : (Real.sqrt t)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hsq2
    linarith
  have h2 : 2 * Real.pi < Real.sqrt t * (2 * t) := by
    have hpi : Real.pi < 4 := Real.pi_lt_four
    nlinarith
  exact ⟨h1, h2⟩

/-- Leading-order Airy WKB phase function `z(t) = (2 / 3) * i * t ^ (3 / 2)`. -/
noncomputable def airyLeadingPhase (t : ℝ) : ℂ :=
  Complex.I * (((2 / 3 : ℝ) * t ^ (3 / 2 : ℝ) : ℝ) : ℂ)

/-- Definitional unfolding of `airyLeadingPhase`. -/
theorem airyLeadingPhase_def (t : ℝ) :
    airyLeadingPhase t = Complex.I * (((2 / 3 : ℝ) * t ^ (3 / 2 : ℝ) : ℝ) : ℂ) := rfl

/-- Condition number `κ(t) = t ^ (3 / 2)` for the leading Airy WKB phase on `[1, ∞)`. -/
theorem conditionNumber_airyLeadingPhase {t : ℝ} (ht : 1 ≤ t) :
    conditionNumber airyLeadingPhase 1 t = t ^ (3 / 2 : ℝ) := by
  have ht_pos : 0 < t := by linarith
  have hderiv_r : HasDerivAt (fun s : ℝ ↦ (2 / 3 : ℝ) * s ^ (3 / 2 : ℝ))
      (Real.sqrt t) t := by
    have hr := Real.hasDerivAt_rpow_const (p := (3 / 2 : ℝ)) (Or.inl ht_pos.ne')
    have hd := hr.const_mul (2 / 3 : ℝ)
    refine hd.congr_deriv ?_
    rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
    ring
  have hderiv_c : HasDerivAt airyLeadingPhase (Complex.I * (Real.sqrt t : ℂ)) t := by
    have hm := (hasDerivAt_const t Complex.I).mul hderiv_r.ofReal_comp
    refine hm.congr_deriv ?_
    simp
  have hnorm : ‖(t : ℂ) * deriv airyLeadingPhase t‖ = t ^ (3 / 2 : ℝ) := by
    rw [hderiv_c.deriv, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg ht_pos.le, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ht_pos,
      Real.rpow_one]
  have him : (airyLeadingPhase t - airyLeadingPhase 1).im =
      (2 / 3 : ℝ) * (t ^ (3 / 2 : ℝ) - 1) := by
    simp only [airyLeadingPhase, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, Real.one_rpow, mul_one]
    ring
  have hle : (2 / 3 : ℝ) * (t ^ (3 / 2 : ℝ) - 1) ≤ t ^ (3 / 2 : ℝ) := by
    have hpow : 1 ≤ t ^ (3 / 2 : ℝ) := Real.one_le_rpow ht (by norm_num)
    linarith
  rw [conditionNumber_def, hnorm, him, max_eq_left hle]

/-- At `t = 10^8` with machine epsilon `10^(-16)`, the Airy accuracy floor is `10^(-4)`. -/
theorem minAchievableError_airyLeadingPhase_end :
    minAchievableError airyLeadingPhase 1 (10 ^ 8 : ℝ) (1 / 10 ^ 16 : ℝ) = 1 / 10 ^ 4 := by
  rw [minAchievableError_def, conditionNumber_airyLeadingPhase (by norm_num)]
  have hpow : ((10 ^ 8 : ℝ)) ^ (3 / 2 : ℝ) = 10 ^ 12 := by
    rw [show (10 ^ 8 : ℝ) = (10 ^ 4 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (10 ^ 4) 2,
      ← Real.rpow_mul (by positivity)]
    norm_num
  rw [hpow]
  norm_num

end AiryExample

/-! ### 3. Bremer's Highly Oscillatory Test Problem -/

section Bremer237

/-- Squared frequency function `λ^2 * (1 - t^2 * cos(3 * t))` for Bremer's test ODE. -/
noncomputable def bremer237FreqSq (lam t : ℝ) : ℝ :=
  lam ^ 2 * (1 - t ^ 2 * Real.cos (3 * t))

/-- Definitional unfolding of `bremer237FreqSq`. -/
theorem bremer237FreqSq_def (lam t : ℝ) :
    bremer237FreqSq lam t = lam ^ 2 * (1 - t ^ 2 * Real.cos (3 * t)) := rfl

/-- Evaluation lemma for `bremer237FreqSq`. -/
@[simp, grind =]
theorem bremer237FreqSq_apply (lam t : ℝ) :
    bremer237FreqSq lam t = lam ^ 2 * (1 - t ^ 2 * Real.cos (3 * t)) := rfl

/-- Real frequency function `ω(t) = sqrt (λ^2 * (1 - t^2 * cos(3 * t)))` for Bremer's ODE. -/
noncomputable def bremer237Omega (lam t : ℝ) : ℝ :=
  Real.sqrt (bremer237FreqSq lam t)

/-- Definitional unfolding of `bremer237Omega`. -/
theorem bremer237Omega_def (lam t : ℝ) :
    bremer237Omega lam t = Real.sqrt (bremer237FreqSq lam t) := rfl

/-- Evaluation lemma for `bremer237Omega`. -/
@[simp, grind =]
theorem bremer237Omega_apply (lam t : ℝ) :
    bremer237Omega lam t = Real.sqrt (bremer237FreqSq lam t) := rfl

/-- Initial value problem predicate for Bremer's ODE on `[-1, 1]` with `u(-1) = 0` and
`u'(-1) = λ`. -/
def bremer237IVP (lam : ℝ) (u : ℝ → ℂ) : Prop :=
  IsSecondOrderODESolOn (bremer237Omega lam) 0 u (Set.Icc (-1) 1) ∧
    u (-1) = 0 ∧ deriv u (-1) = (lam : ℂ)

/-- Definitional unfolding of `bremer237IVP`. -/
theorem bremer237IVP_def (lam : ℝ) (u : ℝ → ℂ) :
    bremer237IVP lam u =
      (IsSecondOrderODESolOn (bremer237Omega lam) 0 u (Set.Icc (-1) 1) ∧
        u (-1) = 0 ∧ deriv u (-1) = (lam : ℂ)) := rfl

/-- Equivalence characterization of `bremer237IVP`. -/
theorem bremer237IVP_iff_sol (lam : ℝ) (u : ℝ → ℂ) :
    bremer237IVP lam u ↔
      IsSecondOrderODESolOn (bremer237Omega lam) 0 u (Set.Icc (-1) 1) ∧
        u (-1) = 0 ∧ deriv u (-1) = (lam : ℂ) := Iff.rfl

/-- Uniform bounds `5 / 9 ≤ 1 - t^2 * cos(3 * t) ≤ 2` on `[-1, 1]`. -/
theorem bremer237_factor_bounds {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    (5 / 9 : ℝ) ≤ 1 - t ^ 2 * Real.cos (3 * t) ∧ 1 - t ^ 2 * Real.cos (3 * t) ≤ 2 := by
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  have hcos : |Real.cos (3 * t)| ≤ 1 := Real.abs_cos_le_one (3 * t)
  have hcos_ge : -1 ≤ Real.cos (3 * t) := (abs_le.mp hcos).1
  have hcos_le : Real.cos (3 * t) ≤ 1 := (abs_le.mp hcos).2
  have hup : 1 - t ^ 2 * Real.cos (3 * t) ≤ 2 := by nlinarith [sq_nonneg t]
  refine ⟨?_, hup⟩
  by_cases hsmall : |t| ≤ Real.pi / 6
  · have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hsq : t ^ 2 ≤ 4 / 9 := by
      have h1 : |t| ≤ 2 / 3 := hsmall.trans (by linarith)
      have h2 : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
      nlinarith [abs_nonneg t]
    nlinarith [sq_nonneg t]
  · have hbig : Real.pi / 6 < |t| := lt_of_not_ge hsmall
    have htabs : |t| ≤ 1 := abs_le.mpr ⟨ht.1, ht.2⟩
    have hpi_low : Real.pi / 2 ≤ 3 * |t| := by linarith
    have hpi_high : 3 * |t| ≤ Real.pi + Real.pi / 2 := by
      have hpi3 : 3 < Real.pi := Real.pi_gt_three
      linarith
    have hcos_abs_nonpos : Real.cos (3 * |t|) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hpi_low hpi_high
    have hcos_nonpos : Real.cos (3 * t) ≤ 0 := by
      rcases le_or_gt 0 t with ht0 | ht0
      · rwa [abs_of_nonneg ht0] at hcos_abs_nonpos
      · rw [abs_of_neg ht0, mul_neg, Real.cos_neg] at hcos_abs_nonpos
        exact hcos_abs_nonpos
    nlinarith [sq_nonneg t]

private theorem bremer237_factor_pos {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    0 < 1 - t ^ 2 * Real.cos (3 * t) := by
  linarith [(bremer237_factor_bounds ht).1]

/-- Strict positivity of `bremer237FreqSq lam t` on `[-1, 1]` whenever `lam ≠ 0`. -/
theorem bremer237FreqSq_pos {lam t : ℝ} (hlam : lam ≠ 0) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    0 < bremer237FreqSq lam t := by
  rw [bremer237FreqSq_apply]
  exact mul_pos (sq_pos_of_ne_zero hlam) (bremer237_factor_pos ht)

/-- Exact square identity `(bremer237Omega lam t)^2 = bremer237FreqSq lam t` on `[-1, 1]`. -/
theorem bremer237Omega_sq (lam : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    (bremer237Omega lam t) ^ 2 = bremer237FreqSq lam t := by
  rw [bremer237Omega_apply, bremer237FreqSq_apply]
  exact Real.sq_sqrt (mul_nonneg (sq_nonneg lam) (bremer237_factor_pos ht).le)

/-- Uniform frequency bounds on `[-1, 1]` for `0 ≤ lam`. -/
theorem bremer237Omega_bounds {lam t : ℝ} (hlam : 0 ≤ lam) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    lam * Real.sqrt (5 / 9) ≤ bremer237Omega lam t ∧
      bremer237Omega lam t ≤ lam * Real.sqrt 2 := by
  obtain ⟨hlow, hup⟩ := bremer237_factor_bounds ht
  have h1 : Real.sqrt (lam ^ 2 * (5 / 9 : ℝ)) = lam * Real.sqrt (5 / 9) := by
    rw [Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq hlam]
  have h2 : Real.sqrt (lam ^ 2 * 2) = lam * Real.sqrt 2 := by
    rw [Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq hlam]
  rw [bremer237Omega_apply, bremer237FreqSq_apply]
  refine ⟨?_, ?_⟩
  · rw [← h1]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlow (sq_nonneg lam))
  · rw [← h2]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hup (sq_nonneg lam))

/-- On `[-1, 1]`, `odeResidualReal (bremer237Omega lam) 0 u t` reduces directly to
`u''(t) + λ^2 (1 - t^2 cos(3t)) u(t)`. -/
theorem odeResidualReal_bremer237 (lam : ℝ) (u : ℝ → ℂ) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    odeResidualReal (bremer237Omega lam) 0 u t =
      deriv (deriv u) t + (bremer237FreqSq lam t : ℂ) * u t := by
  rw [odeResidualReal_apply]
  simp only [Pi.zero_apply, Complex.ofReal_zero, mul_zero, zero_mul, add_zero]
  rw [← Complex.ofReal_pow, bremer237Omega_sq lam ht]

/-- Equivalent form of Bremer's IVP using the unrooted frequency-squared coefficient. -/
theorem bremer237IVP_iff (lam : ℝ) (u : ℝ → ℂ) :
    bremer237IVP lam u ↔
      (∀ t ∈ Set.Icc (-1 : ℝ) 1,
        DifferentiableAt ℝ u t ∧ DifferentiableAt ℝ (deriv u) t ∧
          deriv (deriv u) t + (bremer237FreqSq lam t : ℂ) * u t = 0) ∧
        u (-1) = 0 ∧ deriv u (-1) = (lam : ℂ) := by
  rw [bremer237IVP_iff_sol, isSecondOrderODESolOn_iff]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h t ht
    obtain ⟨h1, h2, h3⟩ := h t ht
    exact ⟨h1, h2, by rwa [← odeResidualReal_bremer237 lam u ht]⟩
  · intro h t ht
    obtain ⟨h1, h2, h3⟩ := h t ht
    exact ⟨h1, h2, by rwa [odeResidualReal_bremer237 lam u ht]⟩

/-- At `t = 1` and `100 ≤ lam`, `bremer237Omega lam` has positive derivative and the adaptive
step-type selector chooses an oscillatory step. -/
theorem chooseStepType_bremer237Omega_one {lam : ℝ} (hlam : 100 ≤ lam) :
    0 < deriv (bremer237Omega lam) 1 ∧
      chooseStepType (bremer237Omega lam) 1
        (hOscIni (bremer237Omega lam) 1) (hSloIni (bremer237Omega lam) 1) =
        StepType.oscillatory := by
  have hlam_pos : 0 < lam := by linarith
  have hcos_neg : Real.cos 3 < 0 := by
    have hlt : Real.pi / 2 < 3 := by linarith [Real.pi_lt_four]
    have hle : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
    have hanti := Real.strictAntiOn_cos ⟨by positivity, (div_lt_self Real.pi_pos one_lt_two).le⟩
      ⟨by positivity, hle⟩ hlt
    simpa [Real.cos_pi_div_two] using hanti
  have hsin_pos : 0 < Real.sin 3 :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) Real.pi_gt_three
  have hfactor1 : 1 < 1 - 1 ^ 2 * Real.cos (3 * 1) := by
    simp only [one_pow, one_mul, mul_one]
    linarith
  have hfreq_pos : 0 < bremer237FreqSq lam 1 :=
    bremer237FreqSq_pos hlam_pos.ne' ⟨by norm_num, by norm_num⟩
  have hd_inner : HasDerivAt (fun t : ℝ ↦ lam ^ 2 * (1 - t ^ 2 * Real.cos (3 * t)))
      (lam ^ 2 * (-2 * Real.cos 3 + 3 * Real.sin 3)) 1 := by
    have hcos_d : HasDerivAt (fun t : ℝ ↦ Real.cos (3 * t)) (-Real.sin 3 * 3) 1 := by
      have h3 : HasDerivAt (fun t : ℝ ↦ (3 : ℝ) * t) 3 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).const_mul (3 : ℝ)
      refine ((Real.hasDerivAt_cos (3 * 1)).comp 1 h3).congr_deriv ?_
      simp
    have hprod := (hasDerivAt_pow 2 (1 : ℝ)).mul hcos_d
    have hsub := hprod.const_sub (1 : ℝ)
    have hmul := hsub.const_mul (lam ^ 2)
    refine hmul.congr_deriv ?_
    simp only [one_pow, one_mul, mul_one, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have hd_omega : HasDerivAt (bremer237Omega lam)
      ((lam ^ 2 * (-2 * Real.cos 3 + 3 * Real.sin 3)) / (2 * bremer237Omega lam 1)) 1 :=
    hd_inner.sqrt hfreq_pos.ne'
  have hω_ge : lam < bremer237Omega lam 1 := by
    rw [bremer237Omega_apply, bremer237FreqSq_apply]
    have hlt : lam ^ 2 < lam ^ 2 * (1 - 1 ^ 2 * Real.cos (3 * 1)) := by
      nlinarith [sq_pos_of_pos hlam_pos]
    calc
      lam = Real.sqrt (lam ^ 2) := (Real.sqrt_sq hlam_pos.le).symm
      _ < Real.sqrt (lam ^ 2 * (1 - 1 ^ 2 * Real.cos (3 * 1))) :=
        Real.sqrt_lt_sqrt (by positivity) hlt
  have hω_pos : 0 < bremer237Omega lam 1 := lt_trans hlam_pos hω_ge
  have hderiv_val : deriv (bremer237Omega lam) 1 =
      (lam ^ 2 * (-2 * Real.cos 3 + 3 * Real.sin 3)) / (2 * bremer237Omega lam 1) :=
    hd_omega.deriv
  have hderiv_pos : 0 < deriv (bremer237Omega lam) 1 := by
    rw [hderiv_val]
    have hlin : 0 < -2 * Real.cos 3 + 3 * Real.sin 3 := by linarith
    positivity
  have hcos_abs : |Real.cos 3| ≤ 1 := Real.abs_cos_le_one 3
  have hsin_abs : |Real.sin 3| ≤ 1 := Real.abs_sin_le_one 3
  have hlin_le : -2 * Real.cos 3 + 3 * Real.sin 3 ≤ 5 := by
    linarith [(abs_le.mp hcos_abs).1, (abs_le.mp hsin_abs).2]
  have hderiv_le : deriv (bremer237Omega lam) 1 ≤ (5 / 2 : ℝ) * lam := by
    rw [hderiv_val]
    calc
      (lam ^ 2 * (-2 * Real.cos 3 + 3 * Real.sin 3)) / (2 * bremer237Omega lam 1)
          ≤ (lam ^ 2 * 5) / (2 * bremer237Omega lam 1) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlin_le (sq_nonneg lam))
          (by positivity)
      _ ≤ (lam ^ 2 * 5) / (2 * lam) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ = (5 / 2 : ℝ) * lam := by
        field_simp [hlam_pos.ne']
  have hosc_ge : (2 / 5 : ℝ) ≤ hOscIni (bremer237Omega lam) 1 := by
    rw [hOscIni_def]
    calc
      (2 / 5 : ℝ) = lam / ((5 / 2 : ℝ) * lam) := by
        field_simp [hlam_pos.ne']
      _ ≤ bremer237Omega lam 1 / ((5 / 2 : ℝ) * lam) :=
        div_le_div_of_nonneg_right hω_ge.le (by positivity)
      _ ≤ bremer237Omega lam 1 / deriv (bremer237Omega lam) 1 :=
        div_le_div_of_nonneg_left hω_pos.le hderiv_pos hderiv_le
  have hslo_le : hSloIni (bremer237Omega lam) 1 ≤ 1 / 100 := by
    rw [hSloIni_def, inv_eq_one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  refine ⟨hderiv_pos, ?_⟩
  rw [chooseStepType_eq_oscillatory_iff]
  refine ⟨by linarith, ?_⟩
  have hpi : 2 * Real.pi < 8 := by linarith [Real.pi_lt_four]
  have hprod : 40 ≤ bremer237Omega lam 1 * hOscIni (bremer237Omega lam) 1 := by nlinarith
  linarith

end Bremer237

/-! ### 4. Legendre Differential Equation and Damped Analytic Witness -/

section LegendreExample

/-- Real evaluation `P_ν(t)` of the `ν`-th Legendre polynomial `Polynomial.legendre ν`. -/
noncomputable def legendrePolyReal (ν : ℕ) (t : ℝ) : ℝ :=
  Polynomial.aeval t (PaperLib.Polynomial.legendre ν)

/-- Definitional unfolding of `legendrePolyReal`. -/
theorem legendrePolyReal_def (ν : ℕ) (t : ℝ) :
    legendrePolyReal ν t = Polynomial.aeval t (PaperLib.Polynomial.legendre ν) := rfl

/-- Expression for `legendrePolyReal` via mapping `PaperLib.Polynomial.legendre ν` into `ℝ[X]`. -/
theorem legendrePolyReal_eq_eval_map (ν : ℕ) (t : ℝ) :
    legendrePolyReal ν t = ((PaperLib.Polynomial.legendre ν).map (algebraMap ℚ ℝ)).eval t := by
  rw [legendrePolyReal_def, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]

/-- Frequency function `ω(t) = sqrt (ν * (ν + 1) / (1 - t^2))` for Legendre's ODE on `(-1, 1)`. -/
noncomputable def legendreOmega (ν : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt (((ν : ℝ) * ((ν : ℝ) + 1)) / (1 - t ^ 2))

/-- Definitional unfolding of `legendreOmega`. -/
theorem legendreOmega_def (ν : ℕ) (t : ℝ) :
    legendreOmega ν t = Real.sqrt (((ν : ℝ) * ((ν : ℝ) + 1)) / (1 - t ^ 2)) := rfl

/-- Evaluation lemma for `legendreOmega`. -/
@[simp, grind =]
theorem legendreOmega_apply (ν : ℕ) (t : ℝ) :
    legendreOmega ν t = Real.sqrt (((ν : ℝ) * ((ν : ℝ) + 1)) / (1 - t ^ 2)) := rfl

/-- Damping function `γ(t) = -t / (1 - t^2)` for Legendre's ODE in normal form. -/
noncomputable def legendreGamma (t : ℝ) : ℝ :=
  -t / (1 - t ^ 2)

/-- Definitional unfolding of `legendreGamma`. -/
theorem legendreGamma_def (t : ℝ) : legendreGamma t = -t / (1 - t ^ 2) := rfl

/-- Evaluation lemma for `legendreGamma`. -/
@[simp, grind =]
theorem legendreGamma_apply (t : ℝ) : legendreGamma t = -t / (1 - t ^ 2) := rfl

/-- Complex-analytic extension of `legendreOmega` on the slit domain away from `±1`. -/
noncomputable def legendreOmegaC (ν : ℕ) (z : ℂ) : ℂ :=
  ((Real.sqrt ((ν : ℝ) * ((ν : ℝ) + 1)) : ℝ) : ℂ) * (1 - z ^ 2) ^ (-1 / 2 : ℂ)

/-- Definitional unfolding of `legendreOmegaC`. -/
theorem legendreOmegaC_def (ν : ℕ) (z : ℂ) :
    legendreOmegaC ν z =
      ((Real.sqrt ((ν : ℝ) * ((ν : ℝ) + 1)) : ℝ) : ℂ) * (1 - z ^ 2) ^ (-1 / 2 : ℂ) := rfl

/-- Evaluation lemma for `legendreOmegaC`. -/
@[simp, grind =]
theorem legendreOmegaC_apply (ν : ℕ) (z : ℂ) :
    legendreOmegaC ν z =
      ((Real.sqrt ((ν : ℝ) * ((ν : ℝ) + 1)) : ℝ) : ℂ) * (1 - z ^ 2) ^ (-1 / 2 : ℂ) := rfl

/-- Complex-analytic extension `γ(z) = -z / (1 - z^2)` of the Legendre damping term. -/
noncomputable def legendreGammaC (z : ℂ) : ℂ :=
  -z / (1 - z ^ 2)

/-- Definitional unfolding of `legendreGammaC`. -/
theorem legendreGammaC_def (z : ℂ) : legendreGammaC z = -z / (1 - z ^ 2) := rfl

/-- Evaluation lemma for `legendreGammaC`. -/
@[simp, grind =]
theorem legendreGammaC_apply (z : ℂ) : legendreGammaC z = -z / (1 - z ^ 2) := rfl

/-- Real-axis agreement of `legendreGammaC` with `legendreGamma`. -/
theorem legendreGammaC_ofReal (t : ℝ) : legendreGammaC (t : ℂ) = (legendreGamma t : ℂ) := by
  rw [legendreGammaC_apply, legendreGamma_apply]
  push_cast
  rfl

/-- Real-axis agreement of `legendreOmegaC` with `legendreOmega` for `t ∈ (-1, 1)`. -/
theorem legendreOmegaC_ofReal (ν : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    legendreOmegaC ν (t : ℂ) = (legendreOmega ν t : ℂ) := by
  have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hcpow : ((1 - (t : ℂ) ^ 2) ^ (-1 / 2 : ℂ)) = (((1 - t ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [show (1 - (t : ℂ) ^ 2) = ((1 - t ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      show (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow h1t.le]
  rw [legendreOmegaC_apply, hcpow, legendreOmega_apply]
  have hrpow : (1 - t ^ 2) ^ (-1 / 2 : ℝ) = (Real.sqrt (1 - t ^ 2))⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg h1t.le, ← Real.sqrt_eq_rpow]
  rw [hrpow, ← Complex.ofReal_mul, Real.sqrt_div (by positivity), div_eq_mul_inv]

/-- Global second-order Legendre ODE satisfied by `legendrePolyReal ν` on `ℝ`:
`(1 - t^2) P_ν''(t) - 2 t P_ν'(t) + ν(ν + 1) P_ν(t) = 0`. -/
theorem legendrePolyReal_ode_global (ν : ℕ) (t : ℝ) :
    (1 - t ^ 2) * deriv (deriv (legendrePolyReal ν)) t -
        2 * t * deriv (legendrePolyReal ν) t +
        (ν : ℝ) * ((ν : ℝ) + 1) * legendrePolyReal ν t = 0 := by
  have hd1 : deriv (legendrePolyReal ν) = fun s : ℝ ↦
      Polynomial.aeval s (Polynomial.derivative (PaperLib.Polynomial.legendre ν)) := by
    ext s
    exact (PaperLib.Polynomial.legendre ν).hasDerivAt_aeval s |>.deriv
  have hd2 : deriv (deriv (legendrePolyReal ν)) t =
      Polynomial.aeval t (Polynomial.derivative^[2] (PaperLib.Polynomial.legendre ν)) := by
    rw [hd1, Function.iterate_succ_apply', Function.iterate_one]
    exact (Polynomial.derivative (PaperLib.Polynomial.legendre ν)).hasDerivAt_aeval t |>.deriv
  have h1 : deriv (legendrePolyReal ν) t =
      Polynomial.aeval t (Polynomial.derivative (PaperLib.Polynomial.legendre ν)) :=
    congrFun hd1 t
  have hode := congrArg (Polynomial.aeval t)
    (PaperLib.Polynomial.one_sub_X_sq_mul_iterate_derivative_legendre ν)
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_zero,
    Polynomial.aeval_X, map_natCast, map_ofNat] at hode
  rw [hd2, h1, legendrePolyReal_def]
  exact hode

/-- Normalized second-order ODE residual of `legendrePolyReal ν` vanishes on `(-1, 1)`. -/
theorem odeResidualReal_legendrePolyReal (ν : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    odeResidualReal (legendreOmega ν) legendreGamma
      (fun s : ℝ ↦ (legendrePolyReal ν s : ℂ)) t = 0 := by
  have h1t : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
  have h1t_pos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hd1_fun : deriv (fun s : ℝ ↦ (legendrePolyReal ν s : ℂ)) =
      fun s : ℝ ↦ ((deriv (legendrePolyReal ν) s : ℝ) : ℂ) := by
    ext s
    have hs : HasDerivAt (legendrePolyReal ν) (deriv (legendrePolyReal ν) s) s :=
      (PaperLib.Polynomial.legendre ν).differentiableAt_aeval.hasDerivAt
    exact hs.ofReal_comp.deriv
  have hd1_diff : DifferentiableAt ℝ (deriv (legendrePolyReal ν)) t := by
    have hfun : deriv (legendrePolyReal ν) = fun s : ℝ ↦
        Polynomial.aeval s (Polynomial.derivative (PaperLib.Polynomial.legendre ν)) := by
      ext s
      exact (PaperLib.Polynomial.legendre ν).hasDerivAt_aeval s |>.deriv
    rw [hfun]
    exact (Polynomial.derivative (PaperLib.Polynomial.legendre ν)).differentiableAt_aeval
  have hd2_val : deriv (deriv (fun s : ℝ ↦ (legendrePolyReal ν s : ℂ))) t =
      ((deriv (deriv (legendrePolyReal ν)) t : ℝ) : ℂ) := by
    rw [hd1_fun]
    exact hd1_diff.hasDerivAt.ofReal_comp.deriv
  have hsq : (legendreOmega ν t) ^ 2 = ((ν : ℝ) * ((ν : ℝ) + 1)) / (1 - t ^ 2) := by
    rw [legendreOmega_apply]
    exact Real.sq_sqrt (div_nonneg (by positivity) h1t_pos.le)
  rw [odeResidualReal_apply, hd2_val, congrFun hd1_fun t, legendreGamma_apply, ← Complex.ofReal_pow,
    hsq]
  have hreal :
      deriv (deriv (legendrePolyReal ν)) t + 2 * (-t / (1 - t ^ 2)) * deriv (legendrePolyReal ν) t +
        ((ν : ℝ) * ((ν : ℝ) + 1) / (1 - t ^ 2)) * legendrePolyReal ν t = 0 := by
    have hode := legendrePolyReal_ode_global ν t
    apply mul_left_cancel₀ h1t
    calc
      (1 - t ^ 2) *
          (deriv (deriv (legendrePolyReal ν)) t +
            2 * (-t / (1 - t ^ 2)) * deriv (legendrePolyReal ν) t +
            ((ν : ℝ) * ((ν : ℝ) + 1) / (1 - t ^ 2)) * legendrePolyReal ν t)
          = (1 - t ^ 2) * deriv (deriv (legendrePolyReal ν)) t -
              2 * t * deriv (legendrePolyReal ν) t +
              (ν : ℝ) * ((ν : ℝ) + 1) * legendrePolyReal ν t := by
            field_simp [h1t]
            ring
      _ = 0 := hode
      _ = (1 - t ^ 2) * 0 := (mul_zero _).symm
  have hcast := congrArg Complex.ofReal hreal
  rw [Complex.ofReal_zero] at hcast
  push_cast at hcast ⊢
  exact hcast

/-- `legendrePolyReal ν` solves the normalized Legendre ODE on `(-1, 1)`. -/
theorem isSecondOrderODESolOn_legendrePolyReal (ν : ℕ) :
    IsSecondOrderODESolOn (legendreOmega ν) legendreGamma
      (fun s : ℝ ↦ (legendrePolyReal ν s : ℂ)) (Set.Ioo (-1) 1) := by
  intro t ht
  have hd1 : Differentiable ℝ (fun s : ℝ ↦ (legendrePolyReal ν s : ℂ)) := by
    intro s
    exact ((PaperLib.Polynomial.legendre
      ν).differentiableAt_aeval.hasDerivAt.ofReal_comp).differentiableAt
  have hd1_fun : deriv (fun s : ℝ ↦ (legendrePolyReal ν s : ℂ)) =
      fun s : ℝ ↦ ((deriv (legendrePolyReal ν) s : ℝ) : ℂ) := by
    ext s
    have hs : HasDerivAt (legendrePolyReal ν) (deriv (legendrePolyReal ν) s) s :=
      (PaperLib.Polynomial.legendre ν).differentiableAt_aeval.hasDerivAt
    exact hs.ofReal_comp.deriv
  have hd2 : DifferentiableAt ℝ (deriv (fun s : ℝ ↦ (legendrePolyReal ν s : ℂ))) t := by
    rw [hd1_fun]
    have hfun : deriv (legendrePolyReal ν) = fun s : ℝ ↦
        Polynomial.aeval s (Polynomial.derivative (PaperLib.Polynomial.legendre ν)) := by
      ext s
      exact (PaperLib.Polynomial.legendre ν).hasDerivAt_aeval s |>.deriv
    have hdiff : DifferentiableAt ℝ (deriv (legendrePolyReal ν)) t := by
      rw [hfun]
      exact (Polynomial.derivative (PaperLib.Polynomial.legendre ν)).differentiableAt_aeval
    exact hdiff.hasDerivAt.ofReal_comp.differentiableAt
  exact ⟨hd1 t, hd2, odeResidualReal_legendrePolyReal ν ht⟩

/-- On `[0, 0.9]`, `legendrePolyReal ν` solves the normalized Legendre ODE. -/
theorem isSecondOrderODESolOn_legendrePolyReal_Icc (ν : ℕ) :
    IsSecondOrderODESolOn (legendreOmega ν) legendreGamma
      (fun s : ℝ ↦ (legendrePolyReal ν s : ℂ)) (Set.Icc (0 : ℝ) (9 / 10)) := fun t ht ↦
  isSecondOrderODESolOn_legendrePolyReal ν t ⟨by linarith [ht.1], by linarith [ht.2]⟩

private theorem legendre_ball_bounds {z : ℂ}
    (hz : z ∈ Metric.closedBall ((1 / 4 : ℝ) : ℂ) (1 / 4)) :
    ‖z‖ ≤ 1 / 2 ∧ (1 - z ^ 2) ∈ Complex.slitPlane ∧ (1 - z ^ 2) ≠ 0 ∧
      (3 / 4 : ℝ) ≤ ‖1 - z ^ 2‖ ∧ ‖1 - z ^ 2‖ ≤ 5 / 4 := by
  have hz_dist : ‖z - ((1 / 4 : ℝ) : ℂ)‖ ≤ 1 / 4 := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  have hz_norm : ‖z‖ ≤ 1 / 2 := by
    calc
      ‖z‖ = ‖(z - ((1 / 4 : ℝ) : ℂ)) + ((1 / 4 : ℝ) : ℂ)‖ := by ring_nf
      _ ≤ ‖z - ((1 / 4 : ℝ) : ℂ)‖ + ‖((1 / 4 : ℝ) : ℂ)‖ := norm_add_le _ _
      _ = ‖z - ((1 / 4 : ℝ) : ℂ)‖ + 1 / 4 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      _ ≤ 1 / 2 := by linarith
  have hz2 : ‖z ^ 2‖ ≤ 1 / 4 := by
    rw [norm_pow]
    nlinarith [norm_nonneg z]
  have hre : (3 / 4 : ℝ) ≤ (1 - z ^ 2).re := by
    have hre_le : (z ^ 2).re ≤ ‖z ^ 2‖ := Complex.re_le_norm (z ^ 2)
    rw [Complex.sub_re, Complex.one_re]
    linarith
  have hslit : (1 - z ^ 2) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith))
  have hlow : (3 / 4 : ℝ) ≤ ‖1 - z ^ 2‖ := hre.trans (Complex.re_le_norm (1 - z ^ 2))
  have hup : ‖1 - z ^ 2‖ ≤ 5 / 4 := by
    calc
      ‖1 - z ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ 2‖ := norm_sub_le _ _
      _ = 1 + ‖z ^ 2‖ := by rw [norm_one]
      _ ≤ 5 / 4 := by linarith
  have hne : 1 - z ^ 2 ≠ 0 := Complex.slitPlane_ne_zero hslit
  exact ⟨hz_norm, hslit, hne, hlow, hup⟩

/-- Complex analyticity of `legendreOmegaC ν` on `closedBall ((1 / 4 : ℝ) : ℂ) (1 / 4)`. -/
theorem analyticOnNhd_legendreOmegaC (ν : ℕ) :
    AnalyticOnNhd ℂ (legendreOmegaC ν) (Metric.closedBall ((1 / 4 : ℝ) : ℂ) (1 / 4)) := by
  intro z hz
  have hbase : AnalyticAt ℂ (fun w : ℂ ↦ 1 - w ^ 2) z :=
    analyticAt_const.sub (analyticAt_id.pow 2)
  have hpow : AnalyticAt ℂ (fun w : ℂ ↦ (1 - w ^ 2) ^ (-1 / 2 : ℂ)) z :=
    hbase.cpow analyticAt_const (legendre_ball_bounds hz).2.1
  change AnalyticAt ℂ
    (fun w : ℂ ↦ ((Real.sqrt ((ν : ℝ) * ((ν : ℝ) + 1)) : ℝ) : ℂ) * (1 - w ^ 2) ^ (-1 / 2 : ℂ)) z
  exact analyticAt_const.mul hpow

/-- Complex analyticity of `legendreGammaC` on `closedBall ((1 / 4 : ℝ) : ℂ) (1 / 4)`. -/
theorem analyticOnNhd_legendreGammaC :
    AnalyticOnNhd ℂ legendreGammaC (Metric.closedBall ((1 / 4 : ℝ) : ℂ) (1 / 4)) := by
  intro z hz
  have hbase : AnalyticAt ℂ (fun w : ℂ ↦ 1 - w ^ 2) z :=
    analyticAt_const.sub (analyticAt_id.pow 2)
  change AnalyticAt ℂ (fun w : ℂ ↦ -w / (1 - w ^ 2)) z
  exact analyticAt_id.neg.div hbase (legendre_ball_bounds hz).2.2.1

/-- Norm bounds on `legendreOmegaC ν` across `closedBall ((1 / 4 : ℝ) : ℂ) (1 / 4)`. -/
theorem norm_legendreOmegaC_bounds (ν : ℕ) {z : ℂ}
    (hz : z ∈ Metric.closedBall ((1 / 4 : ℝ) : ℂ) (1 / 4)) :
    (4 / 5 : ℝ) * Real.sqrt ((ν : ℝ) * ((ν : ℝ) + 1)) ≤ ‖legendreOmegaC ν z‖ ∧
      ‖legendreOmegaC ν z‖ ≤ (5 / 4 : ℝ) * Real.sqrt ((ν : ℝ) * ((ν : ℝ) + 1)) := by
  obtain ⟨_, _, _, hlow, hup⟩ := legendre_ball_bounds hz
  set N := Real.sqrt ((ν : ℝ) * ((ν : ℝ) + 1))
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have hnorm : ‖legendreOmegaC ν z‖ = N * (Real.sqrt ‖1 - z ^ 2‖)⁻¹ := by
    rw [legendreOmegaC_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg hN,
      show (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_cpow_real,
      show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
      Real.rpow_neg (norm_nonneg _), ← Real.sqrt_eq_rpow]
  have hsq_low : (4 / 5 : ℝ) ≤ Real.sqrt ‖1 - z ^ 2‖ :=
    Real.le_sqrt_of_sq_le (by linarith)
  have hsq_up : Real.sqrt ‖1 - z ^ 2‖ ≤ 5 / 4 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  rw [hnorm]
  refine ⟨?_, ?_⟩
  · have hinv : (4 / 5 : ℝ) ≤ (Real.sqrt ‖1 - z ^ 2‖)⁻¹ := by
      rw [inv_eq_one_div]
      exact (div_le_div_of_nonneg_left zero_le_one (by positivity) hsq_up).trans_eq' (by norm_num)
    exact (mul_le_mul_of_nonneg_left hinv hN).trans_eq' (mul_comm _ _)
  · have hinv : (Real.sqrt ‖1 - z ^ 2‖)⁻¹ ≤ 5 / 4 := by
      rw [inv_eq_one_div]
      exact (div_le_div_of_nonneg_left zero_le_one (by norm_num) hsq_low).trans_eq (by norm_num)
    exact (mul_le_mul_of_nonneg_left hinv hN).trans_eq (mul_comm _ _)

/-- Complex derivative norm bound `‖(legendreOmegaC ν)'(z)‖ ≤ sqrt (ν * (ν + 1))` on
`closedBall ((1 / 4 : ℝ) : ℂ) (1 / 4)`. -/
theorem norm_deriv_legendreOmegaC_le (ν : ℕ) {z : ℂ}
    (hz : z ∈ Metric.closedBall ((1 / 4 : ℝ) : ℂ) (1 / 4)) :
    ‖deriv (legendreOmegaC ν) z‖ ≤ Real.sqrt ((ν : ℝ) * ((ν : ℝ) + 1)) := by
  obtain ⟨hz_norm, hslit, _, hlow, _⟩ := legendre_ball_bounds hz
  set N := Real.sqrt ((ν : ℝ) * ((ν : ℝ) + 1))
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have hbase : HasDerivAt (fun w : ℂ ↦ 1 - w ^ 2) (-2 * z) z := by
    refine ((hasDerivAt_pow 2 z).const_sub (1 : ℂ)).congr_deriv ?_
    ring
  have hpow := hbase.cpow_const (c := (-1 / 2 : ℂ)) hslit
  have htot : HasDerivAt (legendreOmegaC ν)
      ((N : ℂ) * z * (1 - z ^ 2) ^ (-3 / 2 : ℂ)) z := by
    have hmul := hpow.const_mul (N : ℂ)
    refine hmul.congr_deriv ?_
    rw [show (-1 / 2 : ℂ) - 1 = (-3 / 2 : ℂ) by norm_num]
    ring
  rw [htot.deriv, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hN,
    show (-3 / 2 : ℂ) = ((-3 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_cpow_real]
  have hrpow : ‖1 - z ^ 2‖ ^ (-3 / 2 : ℝ) ≤ 125 / 64 := by
    have hle : (16 / 25 : ℝ) ≤ ‖1 - z ^ 2‖ := by linarith
    have hmon : ‖1 - z ^ 2‖ ^ (-3 / 2 : ℝ) ≤ (16 / 25 : ℝ) ^ (-3 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hle (by norm_num)
    have hval : (16 / 25 : ℝ) ^ (-3 / 2 : ℝ) = 125 / 64 := by
      rw [show (16 / 25 : ℝ) = (4 / 5 : ℝ) ^ (2 : ℕ) by norm_num,
        ← Real.rpow_natCast (4 / 5) 2, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact hmon.trans_eq hval
  have hmul : ‖z‖ * ‖1 - z ^ 2‖ ^ (-3 / 2 : ℝ) ≤ 1 := by
    calc
      ‖z‖ * ‖1 - z ^ 2‖ ^ (-3 / 2 : ℝ) ≤ (1 / 2) * (125 / 64) :=
        mul_le_mul hz_norm hrpow (by positivity) (by norm_num)
      _ ≤ 1 := by norm_num
  calc
    N * ‖z‖ * ‖1 - z ^ 2‖ ^ (-3 / 2 : ℝ) = N * (‖z‖ * ‖1 - z ^ 2‖ ^ (-3 / 2 : ℝ)) := by ring
    _ ≤ N * 1 := mul_le_mul_of_nonneg_left hmul hN
    _ = N := mul_one N

/-- Damping norm bound `‖legendreGammaC z‖ ≤ 2 / 3` on `closedBall ((1 / 4 : ℝ) : ℂ) (1 / 4)`
(with `legendreGamma (1 / 4) = -4 / 15 ≠ 0`). -/
theorem norm_legendreGammaC_le {z : ℂ}
    (hz : z ∈ Metric.closedBall ((1 / 4 : ℝ) : ℂ) (1 / 4)) :
    ‖legendreGammaC z‖ ≤ 2 / 3 := by
  obtain ⟨hz_norm, _, _, hlow, _⟩ := legendre_ball_bounds hz
  rw [legendreGammaC_apply, norm_div, norm_neg]
  calc
    ‖z‖ / ‖1 - z ^ 2‖ ≤ (1 / 2) / ‖1 - z ^ 2‖ :=
      div_le_div_of_nonneg_right hz_norm (norm_nonneg _)
    _ ≤ (1 / 2) / (3 / 4) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlow
    _ = 2 / 3 := by norm_num

/-- Nonzero damping value at the expansion center `t = 1 / 4`: `legendreGamma (1 / 4) = -4 / 15`.
-/
theorem legendreGamma_quarter : legendreGamma (1 / 4) = -4 / 15 := by
  rw [legendreGamma_apply]
  norm_num

private theorem legendre_N_ge_100 {ν : ℕ} (hν : 100 ≤ ν) :
    100 ≤ Real.sqrt ((ν : ℝ) * ((ν : ℝ) + 1)) := by
  have hνr : (100 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν
  exact Real.le_sqrt_of_sq_le (by nlinarith)

private theorem legendre_smallness {ν : ℕ} (hν : 100 ≤ ν) :
    let N := Real.sqrt ((ν : ℝ) * ((ν : ℝ) + 1))
    N ≤ ((4 / 5 : ℝ) * N) ^ 2 / 17 ∧
      (2 / 3 : ℝ) ≤ ((4 / 5 : ℝ) * N) ^ 2 / (34 * ((5 / 4 : ℝ) * N)) := by
  set N := Real.sqrt ((ν : ℝ) * ((ν : ℝ) + 1))
  have hN : 100 ≤ N := legendre_N_ge_100 hν
  refine ⟨by nlinarith, ?_⟩
  rw [le_div_iff₀ (by positivity)]
  nlinarith

private theorem legendre_rate_le {ν : ℕ} (hν : 100 ≤ ν) {k : ℕ} (hk : k ≤ 2) :
    riccatiRate ((4 / 5 : ℝ) * Real.sqrt ((ν : ℝ) * ((ν : ℝ) + 1)))
      ((5 / 4 : ℝ) * Real.sqrt ((ν : ℝ) * ((ν : ℝ) + 1)))
      (Real.sqrt ((ν : ℝ) * ((ν : ℝ) + 1))) (2 / 3) (1 / 4) k ≤ 3 / 4 := by
  set N := Real.sqrt ((ν : ℝ) * ((ν : ℝ) + 1))
  have hN : 100 ≤ N := legendre_N_ge_100 hν
  obtain ⟨hη₃, hη₄⟩ := legendre_smallness hν
  have hη₁ : 0 < (4 / 5 : ℝ) * N := by positivity
  have hη₁₂ : (4 / 5 : ℝ) * N ≤ (5 / 4 : ℝ) * N := by linarith
  have ht₁ : (32 / 85 : ℝ) * N ≤ etaTilde₁ ((4 / 5 : ℝ) * N) ((5 / 4 : ℝ) * N) N (2 / 3) := by
    have hge := etaTilde₁_ge hη₁ hη₁₂ hη₃ hη₄
    linarith
  have ht₁_pos : 0 < etaTilde₁ ((4 / 5 : ℝ) * N) ((5 / 4 : ℝ) * N) N (2 / 3) := by linarith
  have ht₂ : etaTilde₂ ((4 / 5 : ℝ) * N) ((5 / 4 : ℝ) * N) N (2 / 3) ≤ (569 / 340 : ℝ) * N := by
    have hle := etaTilde₂_le hη₁ hη₁₂ hη₃ hη₄
    linarith
  have hratio : etaTilde₂ ((4 / 5 : ℝ) * N) ((5 / 4 : ℝ) * N) N (2 / 3) /
      etaTilde₁ ((4 / 5 : ℝ) * N) ((5 / 4 : ℝ) * N) N (2 / 3) ≤ 569 / 128 := by
    calc
      etaTilde₂ ((4 / 5 : ℝ) * N) ((5 / 4 : ℝ) * N) N (2 / 3) /
          etaTilde₁ ((4 / 5 : ℝ) * N) ((5 / 4 : ℝ) * N) N (2 / 3)
          ≤ ((569 / 340 : ℝ) * N) / etaTilde₁ ((4 / 5 : ℝ) * N) ((5 / 4 : ℝ) * N) N (2 / 3) :=
        div_le_div_of_nonneg_right ht₂ ht₁_pos.le
      _ ≤ ((569 / 340 : ℝ) * N) / ((32 / 85 : ℝ) * N) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) ht₁
      _ = 569 / 128 := by
        field_simp [show N ≠ 0 by linarith]
        norm_num
  have hα : riccatiAlpha ((4 / 5 : ℝ) * N) ((5 / 4 : ℝ) * N) N (2 / 3) (1 / 4) ≤
      59245 / (2048 * 100) := by
    rw [riccatiAlpha_def]
    have hnum : 1 + etaTilde₂ ((4 / 5 : ℝ) * N) ((5 / 4 : ℝ) * N) N (2 / 3) /
        etaTilde₁ ((4 / 5 : ℝ) * N) ((5 / 4 : ℝ) * N) N (2 / 3) ≤ 697 / 128 := by
      linarith
    have hden : (16 / 85 : ℝ) * 100 ≤
        2 * etaTilde₁ ((4 / 5 : ℝ) * N) ((5 / 4 : ℝ) * N) N (2 / 3) * (1 / 4) := by
      linarith
    calc
      (1 + etaTilde₂ ((4 / 5 : ℝ) * N) ((5 / 4 : ℝ) * N) N (2 / 3) /
          etaTilde₁ ((4 / 5 : ℝ) * N) ((5 / 4 : ℝ) * N) N (2 / 3)) /
          (2 * etaTilde₁ ((4 / 5 : ℝ) * N) ((5 / 4 : ℝ) * N) N (2 / 3) * (1 / 4))
          ≤ (697 / 128) /
            (2 * etaTilde₁ ((4 / 5 : ℝ) * N) ((5 / 4 : ℝ) * N) N (2 / 3) * (1 / 4)) :=
        div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ (697 / 128) / ((16 / 85 : ℝ) * 100) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
      _ = 59245 / (2048 * 100) := by norm_num
  have hquad := etaTilde₃_div_sq_le hη₁ hη₁₂ hη₃ hη₄
  have hk_real : (k : ℝ) ≤ 2 := by exact_mod_cast hk
  have hα_pos : 0 < riccatiAlpha ((4 / 5 : ℝ) * N) ((5 / 4 : ℝ) * N) N (2 / 3) (1 / 4) :=
    riccatiAlpha_pos (by norm_num) hη₁ hη₁₂ (by positivity) hη₃ (by norm_num) hη₄
  rw [riccatiRate_def]
  have hprod : riccatiAlpha ((4 / 5 : ℝ) * N) ((5 / 4 : ℝ) * N) N (2 / 3) (1 / 4) * (k : ℝ) ≤
      59245 / (2048 * 100) * 2 :=
    mul_le_mul hα hk_real (Nat.cast_nonneg k) (by norm_num)
  linarith

/-- Nonzero-damping (`γ ≠ 0`) intended-domain instantiation of the analytic Riccati residual
bound for Legendre's equation at `t = 1 / 4`, `ρ = 1 / 4`, `100 ≤ ν`, and `j ≤ k ≤ 2`. -/
theorem legendre_riccatiResidual_bound {ν : ℕ} (hν : 100 ≤ ν) {k j : ℕ} (hk : k ≤ 2)
    (hj : j ≤ k) :
    ‖riccatiResidual (legendreOmegaC ν) legendreGammaC
        (riccatiIter (legendreOmegaC ν) legendreGammaC 1 j) ((1 / 4 : ℝ) : ℂ)‖ ≤
      etaTilde₃ ((5 / 4 : ℝ) * Real.sqrt ((ν : ℝ) * ((ν : ℝ) + 1)))
          (Real.sqrt ((ν : ℝ) * ((ν : ℝ) + 1))) (2 / 3) *
        (riccatiRate ((4 / 5 : ℝ) * Real.sqrt ((ν : ℝ) * ((ν : ℝ) + 1)))
          ((5 / 4 : ℝ) * Real.sqrt ((ν : ℝ) * ((ν : ℝ) + 1)))
          (Real.sqrt ((ν : ℝ) * ((ν : ℝ) + 1))) (2 / 3) (1 / 4) k) ^ j := by
  set N := Real.sqrt ((ν : ℝ) * ((ν : ℝ) + 1))
  have hN : 100 ≤ N := legendre_N_ge_100 hν
  obtain ⟨hη₃, hη₄⟩ := legendre_smallness hν
  exact riccatiResidual_riccatiIter_one_bound (1 / 4) (1 / 4) (by norm_num)
    (legendreOmegaC ν) legendreGammaC (analyticOnNhd_legendreOmegaC ν)
    analyticOnNhd_legendreGammaC ((4 / 5 : ℝ) * N) ((5 / 4 : ℝ) * N) N (2 / 3) (by positivity)
    (fun _ hz ↦ norm_legendreOmegaC_bounds ν hz)
    (fun _ hz ↦ norm_deriv_legendreOmegaC_le ν hz)
    hη₃ (fun _ hz ↦ norm_legendreGammaC_le hz) hη₄ (legendre_rate_le hν hk) hj

/-- Real-axis residual bound for Legendre's ODE with `legendreOmega ν` and nonzero damping
`legendreGamma` at `t = 1 / 4` (`100 ≤ ν`, `j ≤ k ≤ 2`). -/
theorem legendre_riccatiResidualReal_bound {ν : ℕ} (hν : 100 ≤ ν) {k j : ℕ} (hk : k ≤ 2)
    (hj : j ≤ k) :
    ‖riccatiResidualReal (legendreOmega ν) legendreGamma
        (fun s : ℝ ↦ riccatiIter (legendreOmegaC ν) legendreGammaC 1 j s) (1 / 4)‖ ≤
      etaTilde₃ ((5 / 4 : ℝ) * Real.sqrt ((ν : ℝ) * ((ν : ℝ) + 1)))
          (Real.sqrt ((ν : ℝ) * ((ν : ℝ) + 1))) (2 / 3) *
        (riccatiRate ((4 / 5 : ℝ) * Real.sqrt ((ν : ℝ) * ((ν : ℝ) + 1)))
          ((5 / 4 : ℝ) * Real.sqrt ((ν : ℝ) * ((ν : ℝ) + 1)))
          (Real.sqrt ((ν : ℝ) * ((ν : ℝ) + 1))) (2 / 3) (1 / 4) k) ^ j := by
  set N := Real.sqrt ((ν : ℝ) * ((ν : ℝ) + 1))
  have hN : 100 ≤ N := legendre_N_ge_100 hν
  obtain ⟨hη₃, hη₄⟩ := legendre_smallness hν
  exact riccatiResidualReal_riccatiIter_bound_of_eq (1 / 4) (1 / 4) (by norm_num)
    (legendreOmega ν) legendreGamma (legendreOmegaC ν) legendreGammaC
    (analyticOnNhd_legendreOmegaC ν) analyticOnNhd_legendreGammaC
    (legendreOmegaC_ofReal ν ⟨by norm_num, by norm_num⟩) (legendreGammaC_ofReal (1 / 4))
    ((4 / 5 : ℝ) * N) ((5 / 4 : ℝ) * N) N (2 / 3) (by positivity)
    (fun _ hz ↦ norm_legendreOmegaC_bounds ν hz)
    (fun _ hz ↦ norm_deriv_legendreOmegaC_le ν hz)
    hη₃ (fun _ hz ↦ norm_legendreGammaC_le hz) hη₄ (by norm_num) (legendre_rate_le hν hk) hj

/-- Superasymptotic approximation instantiated on the damped Legendre equation at `t = 1 / 4`,
`ρ = 1 / 4`, `100 ≤ ν`. -/
theorem legendre_superasymptotic {ν : ℕ} (hν : 100 ≤ ν) :
    ∃ k : ℕ, ‖riccatiResidual (legendreOmegaC ν) legendreGammaC
        (riccatiIter (legendreOmegaC ν) legendreGammaC 1 k) ((1 / 4 : ℝ) : ℂ)‖ ≤
      Real.exp 1 *
        etaTilde₃ ((5 / 4 : ℝ) * Real.sqrt ((ν : ℝ) * ((ν : ℝ) + 1)))
          (Real.sqrt ((ν : ℝ) * ((ν : ℝ) + 1))) (2 / 3) *
        Real.exp (-1 / (5 * riccatiAlpha ((4 / 5 : ℝ) * Real.sqrt ((ν : ℝ) * ((ν : ℝ) + 1)))
          ((5 / 4 : ℝ) * Real.sqrt ((ν : ℝ) * ((ν : ℝ) + 1)))
          (Real.sqrt ((ν : ℝ) * ((ν : ℝ) + 1))) (2 / 3) (1 / 4))) := by
  set N := Real.sqrt ((ν : ℝ) * ((ν : ℝ) + 1))
  have hN : 100 ≤ N := legendre_N_ge_100 hν
  obtain ⟨hη₃, hη₄⟩ := legendre_smallness hν
  exact riccatiResidual_superasymptotic_one (1 / 4) (1 / 4) (by norm_num)
    (legendreOmegaC ν) legendreGammaC (analyticOnNhd_legendreOmegaC ν)
    analyticOnNhd_legendreGammaC ((4 / 5 : ℝ) * N) ((5 / 4 : ℝ) * N) N (2 / 3) (by positivity)
    (fun _ hz ↦ norm_legendreOmegaC_bounds ν hz)
    (fun _ hz ↦ norm_deriv_legendreOmegaC_le ν hz)
    hη₃ (fun _ hz ↦ norm_legendreGammaC_le hz) hη₄

/-- Concrete parameter-free damped witness (`ν = 100`, `γ(1/4) = -4/15 ≠ 0`) establishing joint
non-vacuity of the analytic residual bound and superasymptotic approximation. -/
theorem legendre_100_witness :
    legendreGamma (1 / 4) ≠ 0 ∧
    (∀ j ≤ 2,
      ‖riccatiResidualReal (legendreOmega 100) legendreGamma
          (fun s : ℝ ↦ riccatiIter (legendreOmegaC 100) legendreGammaC 1 j s) (1 / 4)‖ ≤
        etaTilde₃ ((5 / 4 : ℝ) * Real.sqrt ((100 : ℝ) * ((100 : ℝ) + 1)))
            (Real.sqrt ((100 : ℝ) * ((100 : ℝ) + 1))) (2 / 3) *
          (riccatiRate ((4 / 5 : ℝ) * Real.sqrt ((100 : ℝ) * ((100 : ℝ) + 1)))
            ((5 / 4 : ℝ) * Real.sqrt ((100 : ℝ) * ((100 : ℝ) + 1)))
            (Real.sqrt ((100 : ℝ) * ((100 : ℝ) + 1))) (2 / 3) (1 / 4) 2) ^ j) ∧
    (∃ k : ℕ, ‖riccatiResidual (legendreOmegaC 100) legendreGammaC
        (riccatiIter (legendreOmegaC 100) legendreGammaC 1 k) ((1 / 4 : ℝ) : ℂ)‖ ≤
      Real.exp 1 *
        etaTilde₃ ((5 / 4 : ℝ) * Real.sqrt ((100 : ℝ) * ((100 : ℝ) + 1)))
          (Real.sqrt ((100 : ℝ) * ((100 : ℝ) + 1))) (2 / 3) *
        Real.exp (-1 / (5 * riccatiAlpha
          ((4 / 5 : ℝ) * Real.sqrt ((100 : ℝ) * ((100 : ℝ) + 1)))
          ((5 / 4 : ℝ) * Real.sqrt ((100 : ℝ) * ((100 : ℝ) + 1)))
          (Real.sqrt ((100 : ℝ) * ((100 : ℝ) + 1))) (2 / 3) (1 / 4)))) :=
  ⟨by rw [legendreGamma_quarter]; norm_num,
    fun _ hj ↦ legendre_riccatiResidualReal_bound (by norm_num) (by norm_num) hj,
    legendre_superasymptotic (by norm_num)⟩

end LegendreExample

end Papers.arxiv_2212_06924

end
