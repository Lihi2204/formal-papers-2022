module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gustaaf B. Jacobs, Hareshram Natarajan,
Pavel Popov, and David A. Kopriva, "Analysis of an Explicit, High-Order Semi-Lagrangian Nodal
Method", arXiv:2212.11407 (v2), https://arxiv.org/abs/2212.11407. Original paper copyright (c)
2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11407.FirstOrderScheme

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Explicit High-Order Semi-Lagrangian Nodal Method: First-Order ($P = 1$) Modified Equations

This module formalizes under standard Lean axioms the first-order ($P = 1$) Modified Equation
consistency theory, critical zero-diffusion Lax–Friedrichs weight $\omega_{\mathrm{critical}}$,
order enhancement, fourth-derivative dissipation, and benchmark Fourier dissipation analysis
from Sections 3.2.1, 3.2.2, and 4 of Gustaaf B. Jacobs, Hareshram Natarajan, Pavel Popov, and
David A. Kopriva, *Analysis of an Explicit, High-Order Semi-Lagrangian Nodal Method*
(`arXiv:2212.11407v2`).

## Main declarations

- **Divided truncation residuals & exact polynomial waves**: `slFirstUpwindTruncError`,
  `slFirstLFTruncError`, `slFirstLFTruncError_upwindWeight`,
  `slFirstLFTruncError_affine_travelingWave`, `slFirstUpwindTruncError_affine_travelingWave`,
  `slFirstUpwindDiffCoeff`, `slFirstUpwindDispCoeff`, `slFirstLFDiffCoeff`, `slFirstLFDispCoeff`,
  `slFirstLFFourthCoeff`, `slFirstLFDiffCoeff_upwindWeight`, `slFirstLFDispCoeff_upwindWeight`,
  `slFirstLFTruncError_quadratic_travelingWave`, `slFirstLFTruncError_cubic_travelingWave`,
  `slFirstLFTruncError_quartic_travelingWave`, `slFirstUpwindTruncError_quadratic_travelingWave`,
  `slFirstUpwindTruncError_cubic_travelingWave`.
- **Quantitative Modified Equations, CFL consistency & Erratum #4**:
  `abs_slFirstLFTruncError_sub_modifiedEq_le`,
  `abs_slFirstLFTruncError_sub_modifiedEq_le_of_isConservationLawOn`,
  `abs_slFirstUpwindTruncError_sub_modifiedEq_le`,
  `abs_slFirstLFTruncError_sub_fifthOrderModifiedEq_le`, `abs_slFirstLFTruncError_cfl_le`,
  `abs_slFirstUpwindTruncError_cfl_le`, `slFirstLFDiffCoeff_cfl`, `slFirstLFDispCoeff_cfl`,
  `slFirstUpwindDiffCoeff_cfl`, `slFirstUpwindDispCoeff_cfl`, `slFirstLFPrintedDispCoeff`,
  `slFirstUpwindPrintedCflDiffFactor`, `slFirstUpwindPrintedCflDispCoeff`,
  `slFirstPrintedZeroDiffLHS`, `slFirstLFTruncError_cubic_erratum`,
  `slFirstUpwindTruncError_quadratic_cfl_erratum`, `slFirstUpwindTruncError_cubic_cfl_erratum`.
- **Critical weight $\omega_{\mathrm{critical}}$, order enhancement & Section 4 analysis**:
  `slFirstCriticalOmega`, `slFirstLFDiffCoeff_cfl_eq_zero_iff`, `slFirstLFDiffCoeff_cfl_pos_iff`,
  `abs_slFirstLFTruncError_criticalOmega_cfl_le`, `slFirstCriticalOmega_quarter`,
  `slFirstCriticalOmega_chebyshev`, `slFirstCriticalOmega_chebyshev_one_tenth_mem_Ioo`,
  `slFirstLFDiffCoeff_printedZeroDiffRoot_pos`, `tendsto_slFirstCriticalOmega_cfl_zero`,
  `tendsto_upwind_sub_criticalOmega_alpha_half`, `slFirstCriticalOmega_chebyshev_lt_equidistant`,
  `isConservationLawOn_benchmark_sineWave`, `tendsto_slFirstLF_disp_div_diff_cfl_zero`,
  `slFirstCriticalOmega_quarter_one_tenth`, `slFirstLFFourthCoeff_critical_quarter_neg`,
  `slFirstLFFourthCoeff_critical_chebyshev_neg`,
  `one_sub_norm_sq_slFirstAmplification_critical_quarter`,
  `norm_slFirstAmplification_critical_quarter_pi_div_two`,
  `exists_one_lt_norm_slFirstAmplification_critical_quarter`.

## Source correspondence

- `upwind_generalspacing_2order.tex` (`arXiv:2212.11407v2`,
  Section 3.2.1, lines 38–82): Eq. (46),
  and CFL-substituted upwind Modified Equation (lines 55–63).
- `lf_generalspacing_2order.tex` (`arXiv:2212.11407v2`,
  Section 3.2.2, lines 102–205): Eq. (52), parameter-trend
  asymptotics (lines 179–182), and Figure 3 caption.
- `numericaltests.tex` (`arXiv:2212.11407v2`, Section 4,
  lines 1–111): periodic sine-wave advection benchmark (lines 8–24), coarse-vs-asymptotic
  dispersive/diffusive ratio (lines 30–37), and enhanced-$P$ critical-$\omega$ fourth-derivative
  dissipation ($a_3 < 0$) with alternating-sign higher-order Von Neumann instability
  (lines 76–106).

## Formalization Notes

- In `arXiv:2212.11407v2`, Eq. (47) (`upwind_generalspacing_2order.tex`
  line 52) and Eq. (52) (`lf_generalspacing_2order.tex` line 107 and
  Eq. (53), line 117) print $-\frac{1}{6} a^3 \Delta t^2$
  instead of $+\frac{1}{6} a^3 \Delta t^2$ in the dispersion coefficient: since $Q_i^{n+1}$ sits on
  the left-hand side of the time step with $q_{ttt} = -a^3 q_{xxx}$, moving
  $\frac{\Delta t^2}{6} q_{ttt}$ to the right-hand side contributes $+\frac{1}{6} a^3 \Delta t^2$
  (`slFirstLFTruncError_cubic_erratum`).
- In `upwind_generalspacing_2order.tex` line 57, the CFL-substituted upwind diffusion factor prints
  $-2\,\mathrm{cfl}^2(\alpha - 1/2)^2 - \mathrm{cfl}(\alpha - 1/2)$ in the numerator instead of
  $+2\,\mathrm{cfl}^2(\alpha - 1/2)^2 + \mathrm{cfl}(\alpha - 1/2)$ (compare line 60), refuted on
  $(x - \tau)^2$ (`slFirstUpwindTruncError_quadratic_cfl_erratum`); line 58 prints
  $-\mathrm{cfl}^2(1 - 2\alpha)^2 / 24$ instead of $+\mathrm{cfl}^2(1 - 2\alpha)^2 / 24$ and omits
  $\mathrm{cfl}$ in the denominator of $-\alpha^2 / (6\,\mathrm{cfl}\,(1 - 2\alpha))$, refuted on
  $(x - \tau)^3$ (`slFirstUpwindTruncError_cubic_cfl_erratum`).
- In Eq. (54) (`lf_generalspacing_2order.tex` line 167), the denominator
  prints $\alpha^2 - 1/2$ instead of $(\alpha - 1/2)^2$: at $\alpha = 1 / (2\sqrt{2})$ and
  $\mathrm{cfl} = 1/10$, `slFirstCriticalOmega` equals $-598 - 400\sqrt{2} \approx -1163.685$
  (matching $\omega_{\mathrm{critical}} = -1163.68$ in Section 4.4, line 88), whereas the printed
  root $\omega = 206/3$ leaves `slFirstLFDiffCoeff > 0`
  (`slFirstCriticalOmega_chebyshev_one_tenth_mem_Ioo`,
  `slFirstLFDiffCoeff_printedZeroDiffRoot_pos`).
- In `numericaltests.tex` (Section 4.4, line 89), $a_3 < 0$ (`slFirstLFFourthCoeff < 0`) at
  $\omega = \omega_{\mathrm{critical}}$ is described as "mildly anti-diffusive" and blamed for the
  instability. Since $(i\kappa)^4 = +\kappa^4$ (cf. `slEffectiveWavenumber_even_im_and_odd_re` at
  $m = 4$), $q_t + a q_x = c_4 q_{xxxx}$ with $c_4 < 0$ yields $r = c_4 \kappa^4 < 0$, which is
  fourth-order dissipative (matching the positive $\sin^4\phi$ term in
  `one_sub_norm_sq_slFirstAmplification_critical_quarter`), whereas instability comes from the
  alternating higher-order negative terms ($\sin^6\phi$, $\sin^{10}\phi$) witnessed at
  $\phi = \pi / 2$ (`exists_one_lt_norm_slFirstAmplification_critical_quarter`).
-/

public section
noncomputable section
namespace Papers.arxiv_2212_11407
open NumericalAnalysis

section FirstOrderTruncationAndCoefficients

/-- Divided one-step truncation residual of the $P = 1$ pure-upwind center-node update. -/
def slFirstUpwindTruncError (alpha a dt dx : ℝ) (q : ℝ → ℝ → ℝ) (t xCenter : ℝ) : ℝ :=
  (slFirstUpwindSampledStep alpha a dt dx (fun x ↦ q x t) xCenter - q xCenter (t + dt)) / dt
lemma slFirstUpwindTruncError_def (alpha a dt dx : ℝ) (q : ℝ → ℝ → ℝ) (t xCenter : ℝ) :
    slFirstUpwindTruncError alpha a dt dx q t xCenter =
      (slFirstUpwindSampledStep alpha a dt dx (fun x ↦ q x t) xCenter - q xCenter (t + dt)) /
        dt := by rfl
@[simp, grind =] lemma slFirstUpwindTruncError_apply (alpha a dt dx : ℝ) (q : ℝ → ℝ → ℝ)
    (t xCenter : ℝ) : slFirstUpwindTruncError alpha a dt dx q t xCenter =
      (slFirstUpwindSampledStep alpha a dt dx (fun x ↦ q x t) xCenter - q xCenter (t + dt)) /
        dt := by rfl

/-- Divided one-step truncation residual of the $P = 1$ weighted Lax–Friedrichs center update. -/
def slFirstLFTruncError (omega alpha a dt dx : ℝ) (q : ℝ → ℝ → ℝ) (t xCenter : ℝ) : ℝ :=
  (slFirstLFSampledStep omega alpha a dt dx (fun x ↦ q x t) xCenter - q xCenter (t + dt)) / dt
lemma slFirstLFTruncError_def (omega alpha a dt dx : ℝ) (q : ℝ → ℝ → ℝ) (t xCenter : ℝ) :
    slFirstLFTruncError omega alpha a dt dx q t xCenter =
      (slFirstLFSampledStep omega alpha a dt dx (fun x ↦ q x t) xCenter - q xCenter (t + dt)) /
        dt := by rfl
@[simp, grind =] lemma slFirstLFTruncError_apply (omega alpha a dt dx : ℝ) (q : ℝ → ℝ → ℝ)
    (t xCenter : ℝ) : slFirstLFTruncError omega alpha a dt dx q t xCenter =
      (slFirstLFSampledStep omega alpha a dt dx (fun x ↦ q x t) xCenter - q xCenter (t + dt)) /
        dt := by rfl

/-- At upwind weight $\omega = \Delta x / (a\,\Delta t)$ (`a ≠ 0`, `dt ≠ 0`, `dx ≠ 0`),
`slFirstLFTruncError` coincides with `slFirstUpwindTruncError`. -/
theorem slFirstLFTruncError_upwindWeight {a dt dx : ℝ} (ha : a ≠ 0) (hdt : dt ≠ 0) (hdx : dx ≠ 0)
    (alpha : ℝ) (q : ℝ → ℝ → ℝ) (t xCenter : ℝ) :
    slFirstLFTruncError (dx / (a * dt)) alpha a dt dx q t xCenter =
      slFirstUpwindTruncError alpha a dt dx q t xCenter := by
  rw [slFirstLFTruncError_apply, slFirstUpwindTruncError_apply,
    slFirstLFSampledStep_upwindWeight ha hdt hdx]

/-- Exactness of `slFirstLFTruncError` (`alpha ≠ 0`, `dt ≠ 0`, `dx ≠ 0`) on affine traveling waves
$q(x, \tau) = c_1\,(x - a\,\tau) + c_0$. -/
theorem slFirstLFTruncError_affine_travelingWave (omega : ℝ) {alpha : ℝ} (halpha : alpha ≠ 0)
    (a : ℝ) {dt dx : ℝ} (hdt : dt ≠ 0) (hdx : dx ≠ 0) (c₁ c₀ t xCenter : ℝ) :
    slFirstLFTruncError omega alpha a dt dx (fun x τ ↦ c₁ * (x - a * τ) + c₀) t xCenter = 0 := by
  rw [slFirstLFTruncError_apply, slFirstLFSampledStep_apply, slFirstLFStencil_def]
  field_simp [halpha, hdt, hdx]; ring

/-- Exactness of `slFirstUpwindTruncError` (`alpha ≠ 0`, `dt ≠ 0`, `dx ≠ 0`) on affine traveling
waves $q(x, \tau) = c_1\,(x - a\,\tau) + c_0$. -/
theorem slFirstUpwindTruncError_affine_travelingWave {alpha : ℝ} (halpha : alpha ≠ 0) (a : ℝ)
    {dt dx : ℝ} (hdt : dt ≠ 0) (hdx : dx ≠ 0) (c₁ c₀ t xCenter : ℝ) :
    slFirstUpwindTruncError alpha a dt dx (fun x τ ↦ c₁ * (x - a * τ) + c₀) t xCenter = 0 := by
  rw [slFirstUpwindTruncError_apply, slFirstUpwindSampledStep_apply, slFirstUpwindStencil_def]
  field_simp [halpha, hdt, hdx]; ring

/-- Exact Modified Equation diffusion coefficient of the $P = 1$ pure-upwind scheme. -/
def slFirstUpwindDiffCoeff (alpha a dt dx : ℝ) : ℝ :=
  (1 / 2) * (alpha ^ 2 * dx ^ 2 / dt) + (1 / 4) * (a * dx) - (1 / 2) * (a ^ 2 * dt)
lemma slFirstUpwindDiffCoeff_def (alpha a dt dx : ℝ) : slFirstUpwindDiffCoeff alpha a dt dx =
    (1 / 2) * (alpha ^ 2 * dx ^ 2 / dt) + (1 / 4) * (a * dx) - (1 / 2) * (a ^ 2 * dt) := by rfl
@[simp, grind =] lemma slFirstUpwindDiffCoeff_apply (alpha a dt dx : ℝ) :
    slFirstUpwindDiffCoeff alpha a dt dx =
      (1 / 2) * (alpha ^ 2 * dx ^ 2 / dt) + (1 / 4) * (a * dx) - (1 / 2) * (a ^ 2 * dt) := by rfl

/-- Exact Modified Equation dispersion coefficient of the $P = 1$ pure-upwind scheme. -/
def slFirstUpwindDispCoeff (alpha a dt dx : ℝ) : ℝ :=
  (1 / 48) * (dx ^ 3 / dt) + (1 / 6) * (a ^ 3 * dt ^ 2) - (1 / 12) * (alpha ^ 2 * dx ^ 3 / dt) -
    (1 / 8) * (a * dx ^ 2) - (1 / 6) * (a * alpha ^ 2 * dx ^ 2)
lemma slFirstUpwindDispCoeff_def (alpha a dt dx : ℝ) : slFirstUpwindDispCoeff alpha a dt dx =
    (1 / 48) * (dx ^ 3 / dt) + (1 / 6) * (a ^ 3 * dt ^ 2) - (1 / 12) * (alpha ^ 2 * dx ^ 3 / dt) -
      (1 / 8) * (a * dx ^ 2) - (1 / 6) * (a * alpha ^ 2 * dx ^ 2) := by rfl
@[simp, grind =] lemma slFirstUpwindDispCoeff_apply (alpha a dt dx : ℝ) :
    slFirstUpwindDispCoeff alpha a dt dx = (1 / 48) * (dx ^ 3 / dt) + (1 / 6) * (a ^ 3 * dt ^ 2) -
      (1 / 12) * (alpha ^ 2 * dx ^ 3 / dt) - (1 / 8) * (a * dx ^ 2) -
      (1 / 6) * (a * alpha ^ 2 * dx ^ 2) := by rfl

/-- Exact Modified Equation diffusion coefficient of the $P = 1$ weighted Lax–Friedrichs scheme. -/
def slFirstLFDiffCoeff (omega alpha a dt dx : ℝ) : ℝ :=
  (1 / 2) * (alpha ^ 2 * dx ^ 2 / dt) + (1 / 4) * (a ^ 2 * omega * dt) - (1 / 2) * (a ^ 2 * dt)
lemma slFirstLFDiffCoeff_def (omega alpha a dt dx : ℝ) : slFirstLFDiffCoeff omega alpha a dt dx =
    (1 / 2) * (alpha ^ 2 * dx ^ 2 / dt) + (1 / 4) * (a ^ 2 * omega * dt) -
      (1 / 2) * (a ^ 2 * dt) := by rfl
@[simp, grind =] lemma slFirstLFDiffCoeff_apply (omega alpha a dt dx : ℝ) :
    slFirstLFDiffCoeff omega alpha a dt dx =
      (1 / 2) * (alpha ^ 2 * dx ^ 2 / dt) + (1 / 4) * (a ^ 2 * omega * dt) -
        (1 / 2) * (a ^ 2 * dt) := by rfl

/-- Exact Modified Equation dispersion coefficient of the $P = 1$ weighted Lax–Friedrichs scheme. -/
def slFirstLFDispCoeff (omega alpha a dt dx : ℝ) : ℝ :=
  (1 / 48) * (a * dx ^ 2 * omega) + (1 / 6) * (a ^ 3 * dt ^ 2) -
    (1 / 12) * (a * alpha ^ 2 * dx ^ 2 * omega) - (1 / 8) * (a * dx ^ 2) -
    (1 / 6) * (a * alpha ^ 2 * dx ^ 2)
lemma slFirstLFDispCoeff_def (omega alpha a dt dx : ℝ) : slFirstLFDispCoeff omega alpha a dt dx =
    (1 / 48) * (a * dx ^ 2 * omega) + (1 / 6) * (a ^ 3 * dt ^ 2) -
      (1 / 12) * (a * alpha ^ 2 * dx ^ 2 * omega) - (1 / 8) * (a * dx ^ 2) -
      (1 / 6) * (a * alpha ^ 2 * dx ^ 2) := by rfl
@[simp, grind =] lemma slFirstLFDispCoeff_apply (omega alpha a dt dx : ℝ) :
    slFirstLFDispCoeff omega alpha a dt dx =
      (1 / 48) * (a * dx ^ 2 * omega) + (1 / 6) * (a ^ 3 * dt ^ 2) -
        (1 / 12) * (a * alpha ^ 2 * dx ^ 2 * omega) - (1 / 8) * (a * dx ^ 2) -
        (1 / 6) * (a * alpha ^ 2 * dx ^ 2) := by rfl

/-- Fourth-derivative Modified Equation coefficient (multiplying $\partial_x^4 q$) of the $P = 1$
weighted Lax–Friedrichs scheme. -/
def slFirstLFFourthCoeff (omega alpha a dt dx : ℝ) : ℝ :=
  (4 * a ^ 2 * dt ^ 2 * (-a ^ 2 * dt ^ 2 + alpha ^ 2 * dx ^ 2 * omega + dx ^ 2 * omega) +
      4 * alpha ^ 4 * dx ^ 4 + 4 * alpha ^ 2 * dx ^ 4 - dx ^ 4) / (96 * dt)
lemma slFirstLFFourthCoeff_def (omega alpha a dt dx : ℝ) :
    slFirstLFFourthCoeff omega alpha a dt dx =
      (4 * a ^ 2 * dt ^ 2 * (-a ^ 2 * dt ^ 2 + alpha ^ 2 * dx ^ 2 * omega + dx ^ 2 * omega) +
          4 * alpha ^ 4 * dx ^ 4 + 4 * alpha ^ 2 * dx ^ 4 - dx ^ 4) / (96 * dt) := by rfl
@[simp, grind =] lemma slFirstLFFourthCoeff_apply (omega alpha a dt dx : ℝ) :
    slFirstLFFourthCoeff omega alpha a dt dx =
      (4 * a ^ 2 * dt ^ 2 * (-a ^ 2 * dt ^ 2 + alpha ^ 2 * dx ^ 2 * omega + dx ^ 2 * omega) +
          4 * alpha ^ 4 * dx ^ 4 + 4 * alpha ^ 2 * dx ^ 4 - dx ^ 4) / (96 * dt) := by rfl

/-- Upwind recovery equating `slFirstLFDiffCoeff` at $\omega = \Delta x / (a\,\Delta t)$ with
`slFirstUpwindDiffCoeff` (`dt ≠ 0`). -/
theorem slFirstLFDiffCoeff_upwindWeight (a : ℝ) {dt : ℝ} (hdt : dt ≠ 0) (dx alpha : ℝ) :
    slFirstLFDiffCoeff (dx / (a * dt)) alpha a dt dx = slFirstUpwindDiffCoeff alpha a dt dx := by
  by_cases ha : a = 0
  · subst ha; simp [slFirstLFDiffCoeff_apply, slFirstUpwindDiffCoeff_apply]
  · rw [slFirstLFDiffCoeff_apply, slFirstUpwindDiffCoeff_apply]; field_simp [ha, hdt]

/-- Upwind recovery equating `slFirstLFDispCoeff` at $\omega = \Delta x / (a\,\Delta t)$ with
`slFirstUpwindDispCoeff` (`a ≠ 0`, `dt ≠ 0`). -/
theorem slFirstLFDispCoeff_upwindWeight {a dt : ℝ} (ha : a ≠ 0) (hdt : dt ≠ 0) (dx alpha : ℝ) :
    slFirstLFDispCoeff (dx / (a * dt)) alpha a dt dx = slFirstUpwindDispCoeff alpha a dt dx := by
  rw [slFirstLFDispCoeff_apply, slFirstUpwindDispCoeff_apply]; field_simp [ha, hdt]

/-- Centered quadratic traveling-wave evaluation of `slFirstLFTruncError`
(`2 * slFirstLFDiffCoeff`). -/
theorem slFirstLFTruncError_quadratic_travelingWave (omega : ℝ) {alpha : ℝ} (halpha : alpha ≠ 0)
    (a : ℝ) {dt dx : ℝ} (hdt : dt ≠ 0) (hdx : dx ≠ 0) (t xCenter : ℝ) :
    slFirstLFTruncError omega alpha a dt dx
        (fun x τ ↦ (x - a * τ - (xCenter - a * t)) ^ 2) t xCenter =
      2 * slFirstLFDiffCoeff omega alpha a dt dx := by
  rw [slFirstLFTruncError_apply, slFirstLFSampledStep_apply, slFirstLFStencil_def,
    slFirstLFDiffCoeff_apply]; field_simp [halpha, hdt, hdx]; ring

/-- Centered cubic traveling-wave evaluation of `slFirstLFTruncError` (`6 * slFirstLFDispCoeff`). -/
theorem slFirstLFTruncError_cubic_travelingWave (omega : ℝ) {alpha : ℝ} (halpha : alpha ≠ 0)
    (a : ℝ) {dt dx : ℝ} (hdt : dt ≠ 0) (hdx : dx ≠ 0) (t xCenter : ℝ) :
    slFirstLFTruncError omega alpha a dt dx
        (fun x τ ↦ (x - a * τ - (xCenter - a * t)) ^ 3) t xCenter =
      6 * slFirstLFDispCoeff omega alpha a dt dx := by
  rw [slFirstLFTruncError_apply, slFirstLFSampledStep_apply, slFirstLFStencil_def,
    slFirstLFDispCoeff_apply]; field_simp [halpha, hdt, hdx]; ring

/-- Centered quartic traveling-wave evaluation of `slFirstLFTruncError`
(`24 * slFirstLFFourthCoeff`). -/
theorem slFirstLFTruncError_quartic_travelingWave (omega : ℝ) {alpha : ℝ} (halpha : alpha ≠ 0)
    (a : ℝ) {dt dx : ℝ} (hdt : dt ≠ 0) (hdx : dx ≠ 0) (t xCenter : ℝ) :
    slFirstLFTruncError omega alpha a dt dx
        (fun x τ ↦ (x - a * τ - (xCenter - a * t)) ^ 4) t xCenter =
      24 * slFirstLFFourthCoeff omega alpha a dt dx := by
  rw [slFirstLFTruncError_apply, slFirstLFSampledStep_apply, slFirstLFStencil_def,
    slFirstLFFourthCoeff_apply]; field_simp [halpha, hdt, hdx]; ring

/-- Centered quadratic traveling-wave evaluation of `slFirstUpwindTruncError`
(`2 * slFirstUpwindDiffCoeff`). -/
theorem slFirstUpwindTruncError_quadratic_travelingWave {alpha : ℝ} (halpha : alpha ≠ 0) (a : ℝ)
    {dt dx : ℝ} (hdt : dt ≠ 0) (hdx : dx ≠ 0) (t xCenter : ℝ) :
    slFirstUpwindTruncError alpha a dt dx
        (fun x τ ↦ (x - a * τ - (xCenter - a * t)) ^ 2) t xCenter =
      2 * slFirstUpwindDiffCoeff alpha a dt dx := by
  rw [slFirstUpwindTruncError_apply, slFirstUpwindSampledStep_apply, slFirstUpwindStencil_def,
    slFirstUpwindDiffCoeff_apply]; field_simp [halpha, hdt, hdx]; ring

/-- Centered cubic traveling-wave evaluation of `slFirstUpwindTruncError`
(`6 * slFirstUpwindDispCoeff`). -/
theorem slFirstUpwindTruncError_cubic_travelingWave {alpha : ℝ} (halpha : alpha ≠ 0) (a : ℝ)
    {dt dx : ℝ} (hdt : dt ≠ 0) (hdx : dx ≠ 0) (t xCenter : ℝ) :
    slFirstUpwindTruncError alpha a dt dx
        (fun x τ ↦ (x - a * τ - (xCenter - a * t)) ^ 3) t xCenter =
      6 * slFirstUpwindDispCoeff alpha a dt dx := by
  rw [slFirstUpwindTruncError_apply, slFirstUpwindSampledStep_apply, slFirstUpwindStencil_def,
    slFirstUpwindDispCoeff_apply]; field_simp [halpha, hdt, hdx]; ring

end FirstOrderTruncationAndCoefficients

section FirstOrderModifiedEquationsAndErrata

private lemma taylorWithinEval_univ_one_eq (u₀ : ℝ → ℝ) (z₀ y : ℝ) :
    taylorWithinEval u₀ 1 Set.univ z₀ y = u₀ z₀ + iteratedDeriv 1 u₀ z₀ * (y - z₀) := by
  simp only [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_univ, smul_eq_mul]
  norm_num [Nat.factorial]; ring

private lemma taylorWithinEval_univ_two_eq (u₀ : ℝ → ℝ) (z₀ y : ℝ) :
    taylorWithinEval u₀ 2 Set.univ z₀ y = u₀ z₀ + iteratedDeriv 1 u₀ z₀ * (y - z₀) +
      (1 / 2) * iteratedDeriv 2 u₀ z₀ * (y - z₀) ^ 2 := by
  simp only [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_univ, smul_eq_mul]
  norm_num [Nat.factorial]; ring

private lemma taylorWithinEval_univ_three_eq (u₀ : ℝ → ℝ) (z₀ y : ℝ) :
    taylorWithinEval u₀ 3 Set.univ z₀ y = u₀ z₀ + iteratedDeriv 1 u₀ z₀ * (y - z₀) +
      (1 / 2) * iteratedDeriv 2 u₀ z₀ * (y - z₀) ^ 2 +
      (1 / 6) * iteratedDeriv 3 u₀ z₀ * (y - z₀) ^ 3 := by
  simp only [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_univ, smul_eq_mul]
  norm_num [Nat.factorial]; ring

private lemma taylorWithinEval_univ_four_eq (u₀ : ℝ → ℝ) (z₀ y : ℝ) :
    taylorWithinEval u₀ 4 Set.univ z₀ y = u₀ z₀ + iteratedDeriv 1 u₀ z₀ * (y - z₀) +
      (1 / 2) * iteratedDeriv 2 u₀ z₀ * (y - z₀) ^ 2 +
      (1 / 6) * iteratedDeriv 3 u₀ z₀ * (y - z₀) ^ 3 +
      (1 / 24) * iteratedDeriv 4 u₀ z₀ * (y - z₀) ^ 4 := by
  simp only [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_univ, smul_eq_mul]
  norm_num [Nat.factorial]; ring

private lemma abs_sub_taylorWithinEval_of_bound {u₀ : ℝ → ℝ} {n : ℕ}
    (hu₀ : ContDiff ℝ (n + 1) u₀) {z₀ R M h : ℝ} (hh : |h| ≤ R)
    (hM : ∀ ξ ∈ Set.Icc (z₀ - R) (z₀ + R), |iteratedDeriv (n + 1) u₀ ξ| ≤ M) :
    |u₀ (z₀ + h) - taylorWithinEval u₀ n Set.univ z₀ (z₀ + h)| ≤
      M * |h| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  have hh_b := abs_le.mp hh
  have hsub : Set.uIcc z₀ (z₀ + h) ⊆ Set.Icc (z₀ - R) (z₀ + R) :=
    Set.uIcc_subset_Icc ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  simpa only [add_sub_cancel_left] using TauCeti.abs_sub_taylorWithinEval_le (f := u₀) (n := n)
    (M := M) (x₀ := z₀) (x := z₀ + h) (fun _ _ ↦ hu₀.contDiffAt)
    (fun ξ hξ ↦ hM ξ (hsub (Set.uIoo_subset_uIcc_self hξ)))

private lemma abs_six_linear_le {c1 c2 c3 c4 c5 c6 r1 r2 r3 r4 r5 r6 B : ℝ}
    (hr1 : |r1| ≤ B) (hr2 : |r2| ≤ B) (hr3 : |r3| ≤ B) (hr4 : |r4| ≤ B)
    (hr5 : |r5| ≤ B) (hr6 : |r6| ≤ B) :
    |c1 * r1 + c2 * r2 + c3 * r3 + c4 * r4 + c5 * r5 + c6 * r6| ≤
      (|c1| + |c2| + |c3| + |c4| + |c5| + |c6|) * B := by
  have m1 : |c1 * r1| ≤ |c1| * B := abs_mul c1 r1 ▸ mul_le_mul_of_nonneg_left hr1 (abs_nonneg _)
  have m2 : |c2 * r2| ≤ |c2| * B := abs_mul c2 r2 ▸ mul_le_mul_of_nonneg_left hr2 (abs_nonneg _)
  have m3 : |c3 * r3| ≤ |c3| * B := abs_mul c3 r3 ▸ mul_le_mul_of_nonneg_left hr3 (abs_nonneg _)
  have m4 : |c4 * r4| ≤ |c4| * B := abs_mul c4 r4 ▸ mul_le_mul_of_nonneg_left hr4 (abs_nonneg _)
  have m5 : |c5 * r5| ≤ |c5| * B := abs_mul c5 r5 ▸ mul_le_mul_of_nonneg_left hr5 (abs_nonneg _)
  have m6 : |c6 * r6| ≤ |c6| * B := abs_mul c6 r6 ▸ mul_le_mul_of_nonneg_left hr6 (abs_nonneg _)
  linarith [abs_add_le (c1 * r1 + c2 * r2 + c3 * r3 + c4 * r4 + c5 * r5) (c6 * r6),
    abs_add_le (c1 * r1 + c2 * r2 + c3 * r3 + c4 * r4) (c5 * r5),
    abs_add_le (c1 * r1 + c2 * r2 + c3 * r3) (c4 * r4),
    abs_add_le (c1 * r1 + c2 * r2) (c3 * r3), abs_add_le (c1 * r1) (c2 * r2)]

private lemma abs_div_mul_le {c d s K B : ℝ} (hd : 0 < d) (hs : |s| ≤ K * B) :
    |(c / d) * s| ≤ (|c| * K / d) * B := by
  rw [abs_mul, abs_div, abs_of_pos hd]
  exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by ring)

private lemma abs_slFirstLF_remainder_comb_le {omega alpha a dt dx rp1 rm1 rm2 rm3 rp2 rp3 rt
    B_sp B_t : ℝ} (halpha : 0 < alpha) (hdt : 0 < dt) (hdx : 0 < dx)
    (hrp1 : |rp1| ≤ B_sp) (hrm1 : |rm1| ≤ B_sp) (hrm2 : |rm2| ≤ B_sp) (hrm3 : |rm3| ≤ B_sp)
    (hrp2 : |rp2| ≤ B_sp) (hrp3 : |rp3| ≤ B_sp) (hrt : |rt| ≤ B_t) :
    |(slFirstLFStencil omega alpha a dt dx rp1 rm1 rm2 rm3 rp2 rp3 - rt) / dt| ≤
      ((8 * alpha + 1) / (8 * alpha * dt) + |a| * (4 + |omega| * (1 + alpha)) / (4 * alpha * dx) +
        |omega| * a ^ 2 * dt / (4 * alpha * dx ^ 2)) * B_sp + B_t / dt := by
  let s1 := 3 / 8 * rp1 + 3 / 8 * rm1 + 1 / 16 * rm2 + 1 / 16 * rm3 + 1 / 16 * rp2 + 1 / 16 * rp3
  let s2 := 0 * rp1 + 0 * rm1 + 1 * rm2 + (-1) * rm3 + 1 * rp2 + (-1) * rp3
  let s3 := (-6) * rp1 + 6 * rm1 + (-1) * rm2 + 1 * rm3 + 1 * rp2 + (-1) * rp3
  let s4 := 0 * rp1 + 0 * rm1 + 1 * rm2 + 1 * rm3 + (-1) * rp2 + (-1) * rp3
  let s5 := 2 * rp1 + (-2) * rm1 + 1 * rm2 + (-1) * rm3 + (-1) * rp2 + 1 * rp3
  have b1 : |s1| ≤ 1 * B_sp := (abs_six_linear_le hrp1 hrm1 hrm2 hrm3 hrp2 hrp3).trans_eq
    (by norm_num)
  have b2 : |s2| ≤ 4 * B_sp := (abs_six_linear_le hrp1 hrm1 hrm2 hrm3 hrp2 hrp3).trans_eq
    (by norm_num)
  have b3 : |s3| ≤ 16 * B_sp := (abs_six_linear_le hrp1 hrm1 hrm2 hrm3 hrp2 hrp3).trans_eq
    (by norm_num)
  have b4 : |s4| ≤ 4 * B_sp := (abs_six_linear_le hrp1 hrm1 hrm2 hrm3 hrp2 hrp3).trans_eq
    (by norm_num)
  have b5 : |s5| ≤ 8 * B_sp := (abs_six_linear_le hrp1 hrm1 hrm2 hrm3 hrp2 hrp3).trans_eq
    (by norm_num)
  have hsplit : (slFirstLFStencil omega alpha a dt dx rp1 rm1 rm2 rm3 rp2 rp3 - rt) / dt =
      (1 / dt) * s1 + (1 / (32 * alpha * dt)) * s2 + (a / (16 * alpha * dx)) * s3 +
        ((omega * a) / (16 * dx)) * s4 + ((omega * a) / (32 * alpha * dx)) * s5 -
        ((omega * a ^ 2 * dt) / (16 * alpha * dx ^ 2)) * s2 - rt / dt := by
    dsimp [s1, s2, s3, s4, s5]; rw [slFirstLFStencil_def]
    field_simp [halpha.ne', hdt.ne', hdx.ne']; ring
  have p0 := abs_div_mul_le (c := 1) hdt b1
  have p1 := abs_div_mul_le (c := 1) (by positivity : 0 < 32 * alpha * dt) b2
  have p2 := abs_div_mul_le (c := a) (by positivity : 0 < 16 * alpha * dx) b3
  have p3 := abs_div_mul_le (c := omega * a) (by positivity : 0 < 16 * dx) b4
  have p4 := abs_div_mul_le (c := omega * a) (by positivity : 0 < 32 * alpha * dx) b5
  have p5 := abs_div_mul_le (by positivity : 0 < 16 * alpha * dx ^ 2) b2 (c := omega * a ^ 2 * dt)
  have pt : |rt / dt| ≤ B_t / dt := by
    rw [abs_div, abs_of_pos hdt]; exact div_le_div_of_nonneg_right hrt hdt.le
  rw [abs_one] at p0 p1
  rw [show |omega * a| = |omega| * |a| from abs_mul omega a] at p3 p4
  rw [show |omega * a ^ 2 * dt| = |omega| * a ^ 2 * dt by
    rw [abs_mul, abs_mul, abs_sq, abs_of_pos hdt]] at p5
  let u1 := (1 / dt) * s1 + (1 / (32 * alpha * dt)) * s2
  let u2 := u1 + (a / (16 * alpha * dx)) * s3
  let u3 := u2 + ((omega * a) / (16 * dx)) * s4
  let u4 := u3 + ((omega * a) / (32 * alpha * dx)) * s5
  let u5 := u4 - ((omega * a ^ 2 * dt) / (16 * alpha * dx ^ 2)) * s2
  have hsum : |u5 - rt / dt| ≤ (1 * 1 / dt + 1 * 4 / (32 * alpha * dt) +
      |a| * 16 / (16 * alpha * dx) + |omega| * |a| * 4 / (16 * dx) +
      |omega| * |a| * 8 / (32 * alpha * dx) +
      |omega| * a ^ 2 * dt * 4 / (16 * alpha * dx ^ 2)) * B_sp + B_t / dt := by
    dsimp [u5, u4, u3, u2, u1]
    linarith [abs_sub u5 (rt / dt),
      abs_sub u4 (((omega * a ^ 2 * dt) / (16 * alpha * dx ^ 2)) * s2),
      abs_add_le u3 (((omega * a) / (32 * alpha * dx)) * s5),
      abs_add_le u2 (((omega * a) / (16 * dx)) * s4), abs_add_le u1 ((a / (16 * alpha * dx)) * s3),
      abs_add_le ((1 / dt) * s1) ((1 / (32 * alpha * dt)) * s2)]
  rw [hsplit]; exact hsum.trans_eq (by field_simp [halpha.ne', hdt.ne', hdx.ne']; ring)

private lemma abs_slFirstUpwind_remainder_comb_le {alpha a dt dx rp1 rm1 rm2 rm3 rt B_sp B_t : ℝ}
    (halpha : 0 < alpha) (hdt : 0 < dt) (hdx : 0 < dx)
    (hrp1 : |rp1| ≤ B_sp) (hrm1 : |rm1| ≤ B_sp) (hrm2 : |rm2| ≤ B_sp) (hrm3 : |rm3| ≤ B_sp)
    (hrt : |rt| ≤ B_t) :
    |(slFirstUpwindStencil alpha a dt dx rp1 rm1 rm2 rm3 - rt) / dt| ≤
      ((4 * alpha + 1) / (4 * alpha * dt) + |a| / (alpha * dx)) * B_sp + B_t / dt := by
  have h0 : |(0 : ℝ)| ≤ B_sp := by simpa using (abs_nonneg rp1).trans hrp1
  let s1 := 3 / 8 * rp1 + 3 / 8 * rm1 + 1 / 8 * rm2 + 1 / 8 * rm3 + 0 * 0 + 0 * 0
  let s2 := 1 * rp1 + (-1) * rm1 + 1 * rm2 + (-1) * rm3 + 0 * 0 + 0 * 0
  let s3 := (-3) * rp1 + 3 * rm1 + (-1) * rm2 + 1 * rm3 + 0 * 0 + 0 * 0
  have b1 : |s1| ≤ 1 * B_sp := (abs_six_linear_le hrp1 hrm1 hrm2 hrm3 h0 h0).trans_eq (by norm_num)
  have b2 : |s2| ≤ 4 * B_sp := (abs_six_linear_le hrp1 hrm1 hrm2 hrm3 h0 h0).trans_eq (by norm_num)
  have b3 : |s3| ≤ 8 * B_sp := (abs_six_linear_le hrp1 hrm1 hrm2 hrm3 h0 h0).trans_eq (by norm_num)
  have hsplit : (slFirstUpwindStencil alpha a dt dx rp1 rm1 rm2 rm3 - rt) / dt =
      (1 / dt) * s1 + (1 / (16 * alpha * dt)) * s2 + (a / (8 * alpha * dx)) * s3 - rt / dt := by
    dsimp [s1, s2, s3]; rw [slFirstUpwindStencil_def]
    field_simp [halpha.ne', hdt.ne', hdx.ne']; ring
  have p0 := abs_div_mul_le (c := 1) hdt b1
  have p1 := abs_div_mul_le (c := 1) (by positivity : 0 < 16 * alpha * dt) b2
  have p2 := abs_div_mul_le (by positivity : 0 < 8 * alpha * dx) b3 (c := a)
  have pt : |rt / dt| ≤ B_t / dt := by
    rw [abs_div, abs_of_pos hdt]; exact div_le_div_of_nonneg_right hrt hdt.le
  rw [abs_one] at p0 p1
  have hsum : |(1 / dt) * s1 + (1 / (16 * alpha * dt)) * s2 + (a / (8 * alpha * dx)) * s3 -
        rt / dt| ≤
      (1 * 1 / dt + 1 * 4 / (16 * alpha * dt) + |a| * 8 / (8 * alpha * dx)) * B_sp + B_t / dt := by
    linarith [abs_sub ((1 / dt) * s1 + (1 / (16 * alpha * dt)) * s2 + (a / (8 * alpha * dx)) * s3)
        (rt / dt),
      abs_add_le ((1 / dt) * s1 + (1 / (16 * alpha * dt)) * s2) ((a / (8 * alpha * dx)) * s3),
      abs_add_le ((1 / dt) * s1) ((1 / (16 * alpha * dt)) * s2)]
  rw [hsplit]; exact hsum.trans_eq (by field_simp [halpha.ne', hdt.ne', hdx.ne']; ring)

private lemma spatial_taylor_remainder_le {u₀ : ℝ → ℝ} {n : ℕ} (hu₀ : ContDiff ℝ (n + 1) u₀)
    {z₀ alpha a dt dx M h : ℝ} (halpha0 : 0 < alpha) (hdx : 0 < dx) (hh : |h| ≤ (1 + alpha) * dx)
    (hM : ∀ ξ ∈ Set.Icc (z₀ - max ((1 + alpha) * dx) (|a| * dt))
      (z₀ + max ((1 + alpha) * dx) (|a| * dt)), |iteratedDeriv (n + 1) u₀ ξ| ≤ M) :
    |u₀ (z₀ + h) - taylorWithinEval u₀ n Set.univ z₀ (z₀ + h)| ≤
      M * ((1 + alpha) * dx) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  have hR : 0 ≤ max ((1 + alpha) * dx) (|a| * dt) :=
    (by positivity : 0 ≤ (1 + alpha) * dx).trans (le_max_left _ _)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM z₀ ⟨by linarith, by linarith⟩)
  exact (abs_sub_taylorWithinEval_of_bound hu₀ (hh.trans (le_max_left _ _)) hM).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg h) hh _)
      hM0) (Nat.cast_nonneg _))

private lemma abs_slFirstLFTruncError_sub_taylor_le {u₀ : ℝ → ℝ} {n : ℕ}
    (hu₀ : ContDiff ℝ (n + 1) u₀) (omega : ℝ) {alpha : ℝ} (halpha0 : 0 < alpha)
    (halpha1 : alpha < 1 / 2) (a : ℝ) {dt dx : ℝ} (hdt : 0 < dt) (hdx : 0 < dx) (t xCenter : ℝ)
    {M : ℝ} (hM : ∀ ξ ∈ Set.Icc (xCenter - a * t - max ((1 + alpha) * dx) (|a| * dt))
      (xCenter - a * t + max ((1 + alpha) * dx) (|a| * dt)), |iteratedDeriv (n + 1) u₀ ξ| ≤ M) :
    |slFirstLFTruncError omega alpha a dt dx (fun x τ ↦ u₀ (x - a * τ)) t xCenter -
        slFirstLFTruncError omega alpha a dt dx
          (fun x τ ↦ taylorWithinEval u₀ n Set.univ (xCenter - a * t) (x - a * τ)) t xCenter| ≤
      (((8 * alpha + 1) / (8 * alpha * dt) +
          |a| * (4 + |omega| * (1 + alpha)) / (4 * alpha * dx) +
          |omega| * a ^ 2 * dt / (4 * alpha * dx ^ 2)) *
        (M * ((1 + alpha) * dx) ^ (n + 1) / ((n + 1).factorial : ℝ)) +
        (M * (|a| * dt) ^ (n + 1) / ((n + 1).factorial : ℝ)) / dt) := by
  let z₀ := xCenter - a * t; let P := taylorWithinEval u₀ n Set.univ z₀
  have h1ma : 0 < 1 - alpha := by linarith
  have b_p1 : |alpha * dx| ≤ (1 + alpha) * dx := by rw [abs_of_pos (by positivity)]; nlinarith
  have b_p2 : |(1 - alpha) * dx| ≤ (1 + alpha) * dx := by rw [abs_of_pos (by positivity)]; nlinarith
  have b_p3 : |(1 + alpha) * dx| ≤ (1 + alpha) * dx := by rw [abs_of_pos (by positivity)]
  have rp1 := spatial_taylor_remainder_le hu₀ halpha0 hdx b_p1 hM
  have rm1 := spatial_taylor_remainder_le hu₀ halpha0 hdx (abs_neg (alpha * dx) ▸ b_p1) hM
  have rm2 := spatial_taylor_remainder_le hu₀ halpha0 hdx (abs_neg ((1 - alpha) * dx) ▸ b_p2) hM
  have rm3 := spatial_taylor_remainder_le hu₀ halpha0 hdx (abs_neg ((1 + alpha) * dx) ▸ b_p3) hM
  have rp2 := spatial_taylor_remainder_le hu₀ halpha0 hdx b_p2 hM
  have rp3 := spatial_taylor_remainder_le hu₀ halpha0 hdx b_p3 hM
  have rt : |u₀ (z₀ + (-(a * dt))) - P (z₀ + (-(a * dt)))| ≤
      M * (|a| * dt) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
    simpa only [P, abs_neg, abs_mul, abs_of_pos hdt] using
      abs_sub_taylorWithinEval_of_bound (n := n) (h := -(a * dt)) hu₀
        (by rw [abs_neg, abs_mul, abs_of_pos hdt]; exact le_max_right _ _) hM
  have hdecomp : slFirstLFTruncError omega alpha a dt dx (fun x τ ↦ u₀ (x - a * τ)) t xCenter -
        slFirstLFTruncError omega alpha a dt dx (fun x τ ↦ P (x - a * τ)) t xCenter =
      (slFirstLFStencil omega alpha a dt dx (u₀ (z₀ + alpha * dx) - P (z₀ + alpha * dx))
        (u₀ (z₀ + (-(alpha * dx))) - P (z₀ + (-(alpha * dx))))
        (u₀ (z₀ + (-((1 - alpha) * dx))) - P (z₀ + (-((1 - alpha) * dx))))
        (u₀ (z₀ + (-((1 + alpha) * dx))) - P (z₀ + (-((1 + alpha) * dx))))
        (u₀ (z₀ + (1 - alpha) * dx) - P (z₀ + (1 - alpha) * dx))
        (u₀ (z₀ + (1 + alpha) * dx) - P (z₀ + (1 + alpha) * dx)) -
        (u₀ (z₀ + (-(a * dt))) - P (z₀ + (-(a * dt))))) / dt := by
    rw [slFirstLFTruncError_apply, slFirstLFTruncError_apply, slFirstLFSampledStep_apply,
      slFirstLFSampledStep_apply, slFirstLFStencil_def, slFirstLFStencil_def, slFirstLFStencil_def]
    simp only [show xCenter + alpha * dx - a * t = z₀ + alpha * dx by dsimp [z₀]; ring,
      show xCenter - alpha * dx - a * t = z₀ + (-(alpha * dx)) by dsimp [z₀]; ring,
      show xCenter - (1 - alpha) * dx - a * t = z₀ + (-((1 - alpha) * dx)) by dsimp [z₀]; ring,
      show xCenter - (1 + alpha) * dx - a * t = z₀ + (-((1 + alpha) * dx)) by dsimp [z₀]; ring,
      show xCenter + (1 - alpha) * dx - a * t = z₀ + (1 - alpha) * dx by dsimp [z₀]; ring,
      show xCenter + (1 + alpha) * dx - a * t = z₀ + (1 + alpha) * dx by dsimp [z₀]; ring,
      show xCenter - a * (t + dt) = z₀ + (-(a * dt)) by dsimp [z₀]; ring]; ring
  change |slFirstLFTruncError omega alpha a dt dx (fun x τ ↦ u₀ (x - a * τ)) t xCenter -
      slFirstLFTruncError omega alpha a dt dx (fun x τ ↦ P (x - a * τ)) t xCenter| ≤ _
  rw [hdecomp]; exact abs_slFirstLF_remainder_comb_le halpha0 hdt hdx rp1 rm1 rm2 rm3 rp2 rp3 rt

private lemma abs_slFirstUpwindTruncError_sub_taylor_le {u₀ : ℝ → ℝ} {n : ℕ}
    (hu₀ : ContDiff ℝ (n + 1) u₀) {alpha : ℝ} (halpha0 : 0 < alpha) (halpha1 : alpha < 1 / 2)
    (a : ℝ) {dt dx : ℝ} (hdt : 0 < dt) (hdx : 0 < dx) (t xCenter : ℝ) {M : ℝ}
    (hM : ∀ ξ ∈ Set.Icc (xCenter - a * t - max ((1 + alpha) * dx) (|a| * dt))
      (xCenter - a * t + max ((1 + alpha) * dx) (|a| * dt)), |iteratedDeriv (n + 1) u₀ ξ| ≤ M) :
    |slFirstUpwindTruncError alpha a dt dx (fun x τ ↦ u₀ (x - a * τ)) t xCenter -
        slFirstUpwindTruncError alpha a dt dx
          (fun x τ ↦ taylorWithinEval u₀ n Set.univ (xCenter - a * t) (x - a * τ)) t xCenter| ≤
      (((4 * alpha + 1) / (4 * alpha * dt) + |a| / (alpha * dx)) *
        (M * ((1 + alpha) * dx) ^ (n + 1) / ((n + 1).factorial : ℝ)) +
        (M * (|a| * dt) ^ (n + 1) / ((n + 1).factorial : ℝ)) / dt) := by
  let z₀ := xCenter - a * t; let P := taylorWithinEval u₀ n Set.univ z₀
  have h1ma : 0 < 1 - alpha := by linarith
  have b_p1 : |alpha * dx| ≤ (1 + alpha) * dx := by rw [abs_of_pos (by positivity)]; nlinarith
  have b_p2 : |(1 - alpha) * dx| ≤ (1 + alpha) * dx := by rw [abs_of_pos (by positivity)]; nlinarith
  have b_p3 : |(1 + alpha) * dx| ≤ (1 + alpha) * dx := by rw [abs_of_pos (by positivity)]
  have rp1 := spatial_taylor_remainder_le hu₀ halpha0 hdx b_p1 hM
  have rm1 := spatial_taylor_remainder_le hu₀ halpha0 hdx (abs_neg (alpha * dx) ▸ b_p1) hM
  have rm2 := spatial_taylor_remainder_le hu₀ halpha0 hdx (abs_neg ((1 - alpha) * dx) ▸ b_p2) hM
  have rm3 := spatial_taylor_remainder_le hu₀ halpha0 hdx (abs_neg ((1 + alpha) * dx) ▸ b_p3) hM
  have rt : |u₀ (z₀ + (-(a * dt))) - P (z₀ + (-(a * dt)))| ≤
      M * (|a| * dt) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
    simpa only [P, abs_neg, abs_mul, abs_of_pos hdt] using
      abs_sub_taylorWithinEval_of_bound (n := n) (h := -(a * dt)) hu₀
        (by rw [abs_neg, abs_mul, abs_of_pos hdt]; exact le_max_right _ _) hM
  have hdecomp : slFirstUpwindTruncError alpha a dt dx (fun x τ ↦ u₀ (x - a * τ)) t xCenter -
        slFirstUpwindTruncError alpha a dt dx (fun x τ ↦ P (x - a * τ)) t xCenter =
      (slFirstUpwindStencil alpha a dt dx (u₀ (z₀ + alpha * dx) - P (z₀ + alpha * dx))
        (u₀ (z₀ + (-(alpha * dx))) - P (z₀ + (-(alpha * dx))))
        (u₀ (z₀ + (-((1 - alpha) * dx))) - P (z₀ + (-((1 - alpha) * dx))))
        (u₀ (z₀ + (-((1 + alpha) * dx))) - P (z₀ + (-((1 + alpha) * dx)))) -
        (u₀ (z₀ + (-(a * dt))) - P (z₀ + (-(a * dt))))) / dt := by
    rw [slFirstUpwindTruncError_apply, slFirstUpwindTruncError_apply,
      slFirstUpwindSampledStep_apply, slFirstUpwindSampledStep_apply, slFirstUpwindStencil_def,
      slFirstUpwindStencil_def, slFirstUpwindStencil_def]
    simp only [show xCenter + alpha * dx - a * t = z₀ + alpha * dx by dsimp [z₀]; ring,
      show xCenter - alpha * dx - a * t = z₀ + (-(alpha * dx)) by dsimp [z₀]; ring,
      show xCenter - (1 - alpha) * dx - a * t = z₀ + (-((1 - alpha) * dx)) by dsimp [z₀]; ring,
      show xCenter - (1 + alpha) * dx - a * t = z₀ + (-((1 + alpha) * dx)) by dsimp [z₀]; ring,
      show xCenter - a * (t + dt) = z₀ + (-(a * dt)) by dsimp [z₀]; ring]; ring
  change |slFirstUpwindTruncError alpha a dt dx (fun x τ ↦ u₀ (x - a * τ)) t xCenter -
      slFirstUpwindTruncError alpha a dt dx (fun x τ ↦ P (x - a * τ)) t xCenter| ≤ _
  rw [hdecomp]; exact abs_slFirstUpwind_remainder_comb_le halpha0 hdt hdx rp1 rm1 rm2 rm3 rt

/-- **Quantitative Fourth-Order Modified Equation Theorem** for `slFirstLFTruncError` on any $C^4$
traveling-wave solution $q(x, \tau) = u_0(x - a\,\tau)$ (`0 < alpha`, `alpha < 1 / 2`, `0 < dt`,
`0 < dx`). -/
theorem abs_slFirstLFTruncError_sub_modifiedEq_le {u₀ : ℝ → ℝ} (hu₀ : ContDiff ℝ 4 u₀)
    (omega : ℝ) {alpha : ℝ} (halpha0 : 0 < alpha) (halpha1 : alpha < 1 / 2) (a : ℝ)
    {dt dx : ℝ} (hdt : 0 < dt) (hdx : 0 < dx) (t xCenter : ℝ) {M : ℝ}
    (hM : ∀ ξ ∈ Set.Icc (xCenter - a * t - max ((1 + alpha) * dx) (|a| * dt))
      (xCenter - a * t + max ((1 + alpha) * dx) (|a| * dt)), |iteratedDeriv 4 u₀ ξ| ≤ M) :
    |slFirstLFTruncError omega alpha a dt dx (fun x τ ↦ u₀ (x - a * τ)) t xCenter -
        (slFirstLFDiffCoeff omega alpha a dt dx * iteratedDeriv 2 u₀ (xCenter - a * t) +
          slFirstLFDispCoeff omega alpha a dt dx * iteratedDeriv 3 u₀ (xCenter - a * t))| ≤
      M * (((8 * alpha + 1) * (1 + alpha) ^ 4 / (8 * alpha)) * (dx ^ 4 / dt) +
        ((4 + |omega| * (1 + alpha)) * (1 + alpha) ^ 4 / (4 * alpha)) * (|a| * dx ^ 3) +
        (|omega| * (1 + alpha) ^ 4 / (4 * alpha)) * (a ^ 2 * dt * dx ^ 2) +
        |a| ^ 4 * dt ^ 3) / 24 := by
  have htaylor : slFirstLFTruncError omega alpha a dt dx
        (fun x τ ↦ taylorWithinEval u₀ 3 Set.univ (xCenter - a * t) (x - a * τ)) t xCenter =
      slFirstLFDiffCoeff omega alpha a dt dx * iteratedDeriv 2 u₀ (xCenter - a * t) +
        slFirstLFDispCoeff omega alpha a dt dx * iteratedDeriv 3 u₀ (xCenter - a * t) := by
    simp only [taylorWithinEval_univ_three_eq, slFirstLFTruncError_apply,
      slFirstLFSampledStep_apply, slFirstLFStencil_def, slFirstLFDiffCoeff_apply,
      slFirstLFDispCoeff_apply]; field_simp [halpha0.ne', hdt.ne', hdx.ne']; ring
  rw [← htaylor]
  refine (abs_slFirstLFTruncError_sub_taylor_le (n := 3) hu₀ omega halpha0 halpha1 a hdt hdx t
    xCenter hM).trans_eq ?_
  norm_num [Nat.factorial]; field_simp [halpha0.ne', hdt.ne', hdx.ne']

/-- Fourth-Order Modified Equation bound directly for any global classical solution `q` of
`IsConservationLawOn (constAdvectionFlux a) Set.univ q` with jointly differentiable `(x, τ) ↦ q x τ`
and $C^4$ initial profile `z ↦ q z 0`. -/
theorem abs_slFirstLFTruncError_sub_modifiedEq_le_of_isConservationLawOn (omega : ℝ) {alpha : ℝ}
    (halpha0 : 0 < alpha) (halpha1 : alpha < 1 / 2) {a : ℝ} {q : ℝ → ℝ → ℝ}
    (hq : IsConservationLawOn (constAdvectionFlux a) Set.univ q)
    (hdiff : ∀ p : ℝ × ℝ, DifferentiableAt ℝ (Function.uncurry q) p)
    (hq₀ : ContDiff ℝ 4 (fun z ↦ q z 0)) {dt dx : ℝ} (hdt : 0 < dt) (hdx : 0 < dx)
    (t xCenter : ℝ) {M : ℝ}
    (hM : ∀ ξ ∈ Set.Icc (xCenter - a * t - max ((1 + alpha) * dx) (|a| * dt))
      (xCenter - a * t + max ((1 + alpha) * dx) (|a| * dt)),
      |iteratedDeriv 4 (fun z ↦ q z 0) ξ| ≤ M) :
    |slFirstLFTruncError omega alpha a dt dx q t xCenter -
        (slFirstLFDiffCoeff omega alpha a dt dx *
            iteratedDeriv 2 (fun z ↦ q z 0) (xCenter - a * t) +
          slFirstLFDispCoeff omega alpha a dt dx *
            iteratedDeriv 3 (fun z ↦ q z 0) (xCenter - a * t))| ≤
      M * (((8 * alpha + 1) * (1 + alpha) ^ 4 / (8 * alpha)) * (dx ^ 4 / dt) +
        ((4 + |omega| * (1 + alpha)) * (1 + alpha) ^ 4 / (4 * alpha)) * (|a| * dx ^ 3) +
        (|omega| * (1 + alpha) ^ 4 / (4 * alpha)) * (a ^ 2 * dt * dx ^ 2) +
        |a| ^ 4 * dt ^ 3) / 24 := by
  have hchar : q = fun x τ ↦ q (x - a * τ) 0 := by
    ext x τ
    simpa only [sub_add_cancel] using isConservationLawOn_const_along_characteristic convex_univ hq
      (x₀ := x - a * τ) (t := τ) trivial trivial (fun r _ ↦ hdiff (x - a * τ + a * r, r))
  nth_rw 1 [hchar]
  exact abs_slFirstLFTruncError_sub_modifiedEq_le hq₀ omega halpha0 halpha1 a hdt hdx t xCenter hM

/-- **Quantitative Fourth-Order Modified Equation Theorem** for `slFirstUpwindTruncError` on any
$C^4$ traveling-wave solution $q(x, \tau) = u_0(x - a\,\tau)$ (`0 < alpha`, `alpha < 1 / 2`,
`0 < dt`, `0 < dx`, valid for arbitrary advection velocity `a : ℝ`). -/
theorem abs_slFirstUpwindTruncError_sub_modifiedEq_le {u₀ : ℝ → ℝ} (hu₀ : ContDiff ℝ 4 u₀)
    {alpha : ℝ} (halpha0 : 0 < alpha) (halpha1 : alpha < 1 / 2) (a : ℝ) {dt dx : ℝ}
    (hdt : 0 < dt) (hdx : 0 < dx) (t xCenter : ℝ) {M : ℝ}
    (hM : ∀ ξ ∈ Set.Icc (xCenter - a * t - max ((1 + alpha) * dx) (|a| * dt))
      (xCenter - a * t + max ((1 + alpha) * dx) (|a| * dt)), |iteratedDeriv 4 u₀ ξ| ≤ M) :
    |slFirstUpwindTruncError alpha a dt dx (fun x τ ↦ u₀ (x - a * τ)) t xCenter -
        (slFirstUpwindDiffCoeff alpha a dt dx * iteratedDeriv 2 u₀ (xCenter - a * t) +
          slFirstUpwindDispCoeff alpha a dt dx * iteratedDeriv 3 u₀ (xCenter - a * t))| ≤
      M * (((4 * alpha + 1) * (1 + alpha) ^ 4 / (4 * alpha)) * (dx ^ 4 / dt) +
        ((1 + alpha) ^ 4 / alpha) * (|a| * dx ^ 3) + |a| ^ 4 * dt ^ 3) / 24 := by
  have htaylor : slFirstUpwindTruncError alpha a dt dx
        (fun x τ ↦ taylorWithinEval u₀ 3 Set.univ (xCenter - a * t) (x - a * τ)) t xCenter =
      slFirstUpwindDiffCoeff alpha a dt dx * iteratedDeriv 2 u₀ (xCenter - a * t) +
        slFirstUpwindDispCoeff alpha a dt dx * iteratedDeriv 3 u₀ (xCenter - a * t) := by
    simp only [taylorWithinEval_univ_three_eq, slFirstUpwindTruncError_apply,
      slFirstUpwindSampledStep_apply, slFirstUpwindStencil_def, slFirstUpwindDiffCoeff_apply,
      slFirstUpwindDispCoeff_apply]; field_simp [halpha0.ne', hdt.ne', hdx.ne']; ring
  rw [← htaylor]
  refine (abs_slFirstUpwindTruncError_sub_taylor_le (n := 3) hu₀ halpha0 halpha1 a hdt hdx t
    xCenter hM).trans_eq ?_
  norm_num [Nat.factorial]; field_simp [halpha0.ne', hdt.ne', hdx.ne']

/-- **Quantitative Fifth-Order Modified Equation Theorem** for `slFirstLFTruncError` on any $C^5$
traveling-wave solution $q(x, \tau) = u_0(x - a\,\tau)$ (`0 < alpha`, `alpha < 1 / 2`, `0 < dt`,
`0 < dx`), resolving `slFirstLFFourthCoeff`. -/
theorem abs_slFirstLFTruncError_sub_fifthOrderModifiedEq_le {u₀ : ℝ → ℝ} (hu₀ : ContDiff ℝ 5 u₀)
    (omega : ℝ) {alpha : ℝ} (halpha0 : 0 < alpha) (halpha1 : alpha < 1 / 2) (a : ℝ)
    {dt dx : ℝ} (hdt : 0 < dt) (hdx : 0 < dx) (t xCenter : ℝ) {M : ℝ}
    (hM : ∀ ξ ∈ Set.Icc (xCenter - a * t - max ((1 + alpha) * dx) (|a| * dt))
      (xCenter - a * t + max ((1 + alpha) * dx) (|a| * dt)), |iteratedDeriv 5 u₀ ξ| ≤ M) :
    |slFirstLFTruncError omega alpha a dt dx (fun x τ ↦ u₀ (x - a * τ)) t xCenter -
        (slFirstLFDiffCoeff omega alpha a dt dx * iteratedDeriv 2 u₀ (xCenter - a * t) +
          slFirstLFDispCoeff omega alpha a dt dx * iteratedDeriv 3 u₀ (xCenter - a * t) +
          slFirstLFFourthCoeff omega alpha a dt dx * iteratedDeriv 4 u₀ (xCenter - a * t))| ≤
      M * (((8 * alpha + 1) * (1 + alpha) ^ 5 / (8 * alpha)) * (dx ^ 5 / dt) +
        ((4 + |omega| * (1 + alpha)) * (1 + alpha) ^ 5 / (4 * alpha)) * (|a| * dx ^ 4) +
        (|omega| * (1 + alpha) ^ 5 / (4 * alpha)) * (a ^ 2 * dt * dx ^ 3) +
        |a| ^ 5 * dt ^ 4) / 120 := by
  have htaylor : slFirstLFTruncError omega alpha a dt dx
        (fun x τ ↦ taylorWithinEval u₀ 4 Set.univ (xCenter - a * t) (x - a * τ)) t xCenter =
      slFirstLFDiffCoeff omega alpha a dt dx * iteratedDeriv 2 u₀ (xCenter - a * t) +
        slFirstLFDispCoeff omega alpha a dt dx * iteratedDeriv 3 u₀ (xCenter - a * t) +
        slFirstLFFourthCoeff omega alpha a dt dx * iteratedDeriv 4 u₀ (xCenter - a * t) := by
    simp only [taylorWithinEval_univ_four_eq, slFirstLFTruncError_apply,
      slFirstLFSampledStep_apply, slFirstLFStencil_def, slFirstLFDiffCoeff_apply,
      slFirstLFDispCoeff_apply, slFirstLFFourthCoeff_apply]
    field_simp [halpha0.ne', hdt.ne', hdx.ne']; ring
  rw [← htaylor]
  refine (abs_slFirstLFTruncError_sub_taylor_le (n := 4) hu₀ omega halpha0 halpha1 a hdt hdx t
    xCenter hM).trans_eq ?_
  norm_num [Nat.factorial]; field_simp [halpha0.ne', hdt.ne', hdx.ne']

private lemma cfl_neighborhood_eq {alpha a cfl dx : ℝ} (halpha1 : alpha < 1 / 2) (ha : 0 < a)
    (hcfl : 0 < cfl) (hdx : 0 < dx) :
    let dt := slCflTimeStep cfl (dx * (1 / 2 - alpha)) a
    0 < 1 / 2 - alpha ∧ 0 < dt ∧
      max ((1 + alpha) * dx) (|a| * dt) = max (1 + alpha) (cfl * (1 / 2 - alpha)) * dx := by
  have hsub : 0 < 1 / 2 - alpha := by linarith
  have hdt_eq : slCflTimeStep cfl (dx * (1 / 2 - alpha)) a =
      cfl * (dx * (1 / 2 - alpha)) / a := slCflTimeStep_apply _ _ _
  have hdt : 0 < slCflTimeStep cfl (dx * (1 / 2 - alpha)) a := by rw [hdt_eq]; positivity
  refine ⟨hsub, hdt, ?_⟩
  rw [hdt_eq, abs_of_pos ha, show a * (cfl * (dx * (1 / 2 - alpha)) / a) =
    (cfl * (1 / 2 - alpha)) * dx by field_simp [ha.ne'], ← max_mul_of_nonneg _ _ hdx.le]

/-- **First-Order $\mathcal{O}(\Delta x)$ Consistency** of `slFirstLFTruncError` under minimum
nodal spacing CFL $\Delta t = \mathrm{cfl}\,\Delta x\,(1 / 2 - \alpha) / a$ on any $C^2$ profile.
-/
theorem abs_slFirstLFTruncError_cfl_le {u₀ : ℝ → ℝ} (hu₀ : ContDiff ℝ 2 u₀) (omega : ℝ)
    {alpha a cfl dx : ℝ} (halpha0 : 0 < alpha) (halpha1 : alpha < 1 / 2) (ha : 0 < a)
    (hcfl : 0 < cfl) (hdx : 0 < dx) (t xCenter : ℝ) {M₂ : ℝ}
    (hM₂ : ∀ ξ ∈ Set.Icc (xCenter - a * t - max (1 + alpha) (cfl * (1 / 2 - alpha)) * dx)
      (xCenter - a * t + max (1 + alpha) (cfl * (1 / 2 - alpha)) * dx),
      |iteratedDeriv 2 u₀ ξ| ≤ M₂) :
    |slFirstLFTruncError omega alpha a (slCflTimeStep cfl (dx * (1 / 2 - alpha)) a) dx
        (fun x τ ↦ u₀ (x - a * τ)) t xCenter| ≤
      (a * (((8 * alpha + 1) / (8 * alpha * cfl * (1 / 2 - alpha)) +
          (4 + |omega| * (1 + alpha + cfl * (1 / 2 - alpha))) / (4 * alpha)) *
          (1 + alpha) ^ 2 + cfl * (1 / 2 - alpha)) / 2) * M₂ * dx := by
  let dt : ℝ := slCflTimeStep cfl (dx * (1 / 2 - alpha)) a
  obtain ⟨hsub, hdt, hR_eq⟩ := cfl_neighborhood_eq halpha1 ha hcfl hdx
  have htaylor : slFirstLFTruncError omega alpha a dt dx
      (fun x τ ↦ taylorWithinEval u₀ 1 Set.univ (xCenter - a * t) (x - a * τ)) t xCenter = 0 := by
    simp only [taylorWithinEval_univ_one_eq]
    simpa only [show ∀ x τ, u₀ (xCenter - a * t) + iteratedDeriv 1 u₀ (xCenter - a * t) *
        (x - a * τ - (xCenter - a * t)) = iteratedDeriv 1 u₀ (xCenter - a * t) * (x - a * τ) +
        (u₀ (xCenter - a * t) - iteratedDeriv 1 u₀ (xCenter - a * t) * (xCenter - a * t)) from
        fun _ _ ↦ by ring] using
      slFirstLFTruncError_affine_travelingWave omega halpha0.ne' a hdt.ne' hdx.ne'
        (iteratedDeriv 1 u₀ (xCenter - a * t))
        (u₀ (xCenter - a * t) - iteratedDeriv 1 u₀ (xCenter - a * t) * (xCenter - a * t)) t xCenter
  have hbound := abs_slFirstLFTruncError_sub_taylor_le (n := 1) hu₀ omega halpha0 halpha1 a hdt
    hdx t xCenter (by rwa [hR_eq])
  rw [htaylor, sub_zero] at hbound
  refine hbound.trans_eq ?_
  norm_num [Nat.factorial]; rw [abs_of_pos ha]
  field_simp [halpha0.ne', ha.ne', hcfl.ne', hsub.ne', hdx.ne']; ring

/-- **First-Order $\mathcal{O}(\Delta x)$ Consistency** of `slFirstUpwindTruncError` under minimum
nodal spacing CFL $\Delta t = \mathrm{cfl}\,\Delta x\,(1 / 2 - \alpha) / a$ on any $C^2$ profile.
-/
theorem abs_slFirstUpwindTruncError_cfl_le {u₀ : ℝ → ℝ} (hu₀ : ContDiff ℝ 2 u₀)
    {alpha a cfl dx : ℝ} (halpha0 : 0 < alpha) (halpha1 : alpha < 1 / 2) (ha : 0 < a)
    (hcfl : 0 < cfl) (hdx : 0 < dx) (t xCenter : ℝ) {M₂ : ℝ}
    (hM₂ : ∀ ξ ∈ Set.Icc (xCenter - a * t - max (1 + alpha) (cfl * (1 / 2 - alpha)) * dx)
      (xCenter - a * t + max (1 + alpha) (cfl * (1 / 2 - alpha)) * dx),
      |iteratedDeriv 2 u₀ ξ| ≤ M₂) :
    |slFirstUpwindTruncError alpha a (slCflTimeStep cfl (dx * (1 / 2 - alpha)) a) dx
        (fun x τ ↦ u₀ (x - a * τ)) t xCenter| ≤
      (a * (((4 * alpha + 1) / (4 * alpha * cfl * (1 / 2 - alpha)) + 1 / alpha) *
          (1 + alpha) ^ 2 + cfl * (1 / 2 - alpha)) / 2) * M₂ * dx := by
  let dt : ℝ := slCflTimeStep cfl (dx * (1 / 2 - alpha)) a
  obtain ⟨hsub, hdt, hR_eq⟩ := cfl_neighborhood_eq halpha1 ha hcfl hdx
  have htaylor : slFirstUpwindTruncError alpha a dt dx
      (fun x τ ↦ taylorWithinEval u₀ 1 Set.univ (xCenter - a * t) (x - a * τ)) t xCenter = 0 := by
    simp only [taylorWithinEval_univ_one_eq]
    simpa only [show ∀ x τ, u₀ (xCenter - a * t) + iteratedDeriv 1 u₀ (xCenter - a * t) *
        (x - a * τ - (xCenter - a * t)) = iteratedDeriv 1 u₀ (xCenter - a * t) * (x - a * τ) +
        (u₀ (xCenter - a * t) - iteratedDeriv 1 u₀ (xCenter - a * t) * (xCenter - a * t)) from
        fun _ _ ↦ by ring] using
      slFirstUpwindTruncError_affine_travelingWave halpha0.ne' a hdt.ne' hdx.ne'
        (iteratedDeriv 1 u₀ (xCenter - a * t))
        (u₀ (xCenter - a * t) - iteratedDeriv 1 u₀ (xCenter - a * t) * (xCenter - a * t)) t xCenter
  have hbound := abs_slFirstUpwindTruncError_sub_taylor_le (n := 1) hu₀ halpha0 halpha1 a hdt hdx
    t xCenter (by rwa [hR_eq])
  rw [htaylor, sub_zero] at hbound
  refine hbound.trans_eq ?_
  norm_num [Nat.factorial]; rw [abs_of_pos ha]
  field_simp [halpha0.ne', ha.ne', hcfl.ne', hsub.ne', hdx.ne']

/-- Under minimum-spacing CFL $\Delta t = \mathrm{cfl}\,\Delta x\,(1 / 2 - \alpha) / a$
(`alpha ≠ 1 / 2`, `a ≠ 0`, `cfl ≠ 0`, `dx ≠ 0`), `slFirstLFDiffCoeff` simplifies to the exact
rational form in $(\alpha, \mathrm{cfl}, \omega)$. -/
theorem slFirstLFDiffCoeff_cfl (omega : ℝ) {alpha a cfl dx : ℝ} (halpha : alpha ≠ 1 / 2)
    (ha : a ≠ 0) (hcfl : cfl ≠ 0) (hdx : dx ≠ 0) :
    slFirstLFDiffCoeff omega alpha a (slCflTimeStep cfl (dx * (1 / 2 - alpha)) a) dx =
      a * dx * ((-2 * alpha ^ 2 + (2 - omega) * cfl ^ 2 * (alpha - 1 / 2) ^ 2) /
        (4 * cfl * (alpha - 1 / 2))) := by
  have h2 : alpha - 1 / 2 ≠ 0 := sub_ne_zero.mpr halpha
  rw [slCflTimeStep_apply, slFirstLFDiffCoeff_apply,
    show (1 / 2 - alpha) = -(alpha - 1 / 2) by ring]
  field_simp [ha, hcfl, hdx, h2]; ring

/-- Under minimum-spacing CFL $\Delta t = \mathrm{cfl}\,\Delta x\,(1 / 2 - \alpha) / a$ (`a ≠ 0`),
`slFirstLFDispCoeff` simplifies with $+\frac{1}{6}\mathrm{cfl}^2(\alpha - 1 / 2)^2$. -/
theorem slFirstLFDispCoeff_cfl (omega alpha : ℝ) {a : ℝ} (ha : a ≠ 0) (cfl dx : ℝ) :
    slFirstLFDispCoeff omega alpha a (slCflTimeStep cfl (dx * (1 / 2 - alpha)) a) dx =
      a * dx ^ 2 * (cfl ^ 2 * (alpha - 1 / 2) ^ 2 / 6 - 1 / 8 + omega / 48 - alpha ^ 2 / 6 -
        alpha ^ 2 * omega / 12) := by
  rw [slCflTimeStep_apply, slFirstLFDispCoeff_apply]; field_simp [ha]; ring

/-- Under minimum-spacing CFL $\Delta t = \mathrm{cfl}\,\Delta x\,(1 / 2 - \alpha) / a$
(`alpha ≠ 1 / 2`, `a ≠ 0`, `cfl ≠ 0`, `dx ≠ 0`), `slFirstUpwindDiffCoeff` simplifies to
$a\,\Delta x\,\bigl(\frac{\alpha^2}{\mathrm{cfl}\,(1 - 2\alpha)} -
\frac{1}{4}\mathrm{cfl}\,(1 - 2\alpha) + \frac{1}{4}\bigr)$. -/
theorem slFirstUpwindDiffCoeff_cfl {alpha a cfl dx : ℝ} (halpha : alpha ≠ 1 / 2) (ha : a ≠ 0)
    (hcfl : cfl ≠ 0) (hdx : dx ≠ 0) :
    slFirstUpwindDiffCoeff alpha a (slCflTimeStep cfl (dx * (1 / 2 - alpha)) a) dx =
      a * dx * (alpha ^ 2 / (cfl * (1 - 2 * alpha)) - (1 / 4) * cfl * (1 - 2 * alpha) +
        1 / 4) := by
  have h2 : 1 - 2 * alpha ≠ 0 := fun h ↦ halpha (by linarith)
  rw [slCflTimeStep_apply, slFirstUpwindDiffCoeff_apply,
    show 1 / 2 - alpha = (1 - 2 * alpha) / 2 by ring]
  field_simp [ha, hcfl, hdx, h2]; ring

/-- Under minimum-spacing CFL $\Delta t = \mathrm{cfl}\,\Delta x\,(1 / 2 - \alpha) / a$
(`alpha ≠ 1 / 2`, `a ≠ 0`, `cfl ≠ 0`, `dx ≠ 0`), `slFirstUpwindDispCoeff` simplifies with
$+\frac{1}{24}\mathrm{cfl}^2(1 - 2\alpha)^2$ and $-\frac{\alpha^2}{6\,\mathrm{cfl}\,(1 - 2\alpha)}$.
-/
theorem slFirstUpwindDispCoeff_cfl {alpha a cfl dx : ℝ} (halpha : alpha ≠ 1 / 2) (ha : a ≠ 0)
    (hcfl : cfl ≠ 0) (hdx : dx ≠ 0) :
    slFirstUpwindDispCoeff alpha a (slCflTimeStep cfl (dx * (1 / 2 - alpha)) a) dx =
      a * dx ^ 2 * (1 / (24 * cfl * (1 - 2 * alpha)) + cfl ^ 2 * (1 - 2 * alpha) ^ 2 / 24 -
        alpha ^ 2 / (6 * cfl * (1 - 2 * alpha)) - 1 / 8 - alpha ^ 2 / 6) := by
  have h2 : 1 - 2 * alpha ≠ 0 := fun h ↦ halpha (by linarith)
  rw [slCflTimeStep_apply, slFirstUpwindDispCoeff_apply,
    show 1 / 2 - alpha = (1 - 2 * alpha) / 2 by ring]
  field_simp [ha, hcfl, hdx, h2]; ring

/-- Literal dispersion coefficient printed with $-\frac{1}{6} a^3 \Delta t^2$ instead of
$+\frac{1}{6} a^3 \Delta t^2$. -/
def slFirstLFPrintedDispCoeff (omega alpha a dt dx : ℝ) : ℝ :=
  (1 / 48) * (a * dx ^ 2 * omega) - (1 / 6) * (a ^ 3 * dt ^ 2) -
    (1 / 12) * (a * alpha ^ 2 * dx ^ 2 * omega) - (1 / 8) * (a * dx ^ 2) -
    (1 / 6) * (a * alpha ^ 2 * dx ^ 2)
lemma slFirstLFPrintedDispCoeff_def (omega alpha a dt dx : ℝ) :
    slFirstLFPrintedDispCoeff omega alpha a dt dx =
      (1 / 48) * (a * dx ^ 2 * omega) - (1 / 6) * (a ^ 3 * dt ^ 2) -
        (1 / 12) * (a * alpha ^ 2 * dx ^ 2 * omega) - (1 / 8) * (a * dx ^ 2) -
        (1 / 6) * (a * alpha ^ 2 * dx ^ 2) := by rfl
@[simp, grind =] lemma slFirstLFPrintedDispCoeff_apply (omega alpha a dt dx : ℝ) :
    slFirstLFPrintedDispCoeff omega alpha a dt dx =
      (1 / 48) * (a * dx ^ 2 * omega) - (1 / 6) * (a ^ 3 * dt ^ 2) -
        (1 / 12) * (a * alpha ^ 2 * dx ^ 2 * omega) - (1 / 8) * (a * dx ^ 2) -
        (1 / 6) * (a * alpha ^ 2 * dx ^ 2) := by rfl

/-- Literal CFL-substituted upwind dimensionless diffusion factor printed with reversed signs on
$2\,\mathrm{cfl}^2(\alpha - 1 / 2)^2$ and $\mathrm{cfl}\,(\alpha - 1 / 2)$. -/
def slFirstUpwindPrintedCflDiffFactor (alpha cfl : ℝ) : ℝ :=
  (-2 * alpha ^ 2 - 2 * cfl ^ 2 * (alpha - 1 / 2) ^ 2 - cfl * (alpha - 1 / 2)) /
    (4 * cfl * (alpha - 1 / 2))
lemma slFirstUpwindPrintedCflDiffFactor_def (alpha cfl : ℝ) :
    slFirstUpwindPrintedCflDiffFactor alpha cfl =
      (-2 * alpha ^ 2 - 2 * cfl ^ 2 * (alpha - 1 / 2) ^ 2 - cfl * (alpha - 1 / 2)) /
        (4 * cfl * (alpha - 1 / 2)) := by rfl
@[simp, grind =] lemma slFirstUpwindPrintedCflDiffFactor_apply (alpha cfl : ℝ) :
    slFirstUpwindPrintedCflDiffFactor alpha cfl =
      (-2 * alpha ^ 2 - 2 * cfl ^ 2 * (alpha - 1 / 2) ^ 2 - cfl * (alpha - 1 / 2)) /
        (4 * cfl * (alpha - 1 / 2)) := by rfl

/-- Literal CFL-substituted upwind dispersion coefficient printed in
`upwind_generalspacing_2order.tex` line 58 (missing `cfl` in the denominator of
`-alpha ^ 2 / (6 * cfl * (1 - 2 * alpha))` and with `-cfl ^ 2 * (1 - 2 * alpha) ^ 2 / 24`). -/
def slFirstUpwindPrintedCflDispCoeff (alpha a cfl dx : ℝ) : ℝ :=
  a * dx ^ 2 * (1 / (24 * cfl * (1 - 2 * alpha)) - cfl ^ 2 * (1 - 2 * alpha) ^ 2 / 24 -
    alpha ^ 2 / (6 * (1 - 2 * alpha)) - 1 / 8 - alpha ^ 2 / 6)
lemma slFirstUpwindPrintedCflDispCoeff_def (alpha a cfl dx : ℝ) :
    slFirstUpwindPrintedCflDispCoeff alpha a cfl dx =
      a * dx ^ 2 * (1 / (24 * cfl * (1 - 2 * alpha)) - cfl ^ 2 * (1 - 2 * alpha) ^ 2 / 24 -
        alpha ^ 2 / (6 * (1 - 2 * alpha)) - 1 / 8 - alpha ^ 2 / 6) := by rfl
@[simp, grind =] lemma slFirstUpwindPrintedCflDispCoeff_apply (alpha a cfl dx : ℝ) :
    slFirstUpwindPrintedCflDispCoeff alpha a cfl dx =
      a * dx ^ 2 * (1 / (24 * cfl * (1 - 2 * alpha)) - cfl ^ 2 * (1 - 2 * alpha) ^ 2 / 24 -
        alpha ^ 2 / (6 * (1 - 2 * alpha)) - 1 / 8 - alpha ^ 2 / 6) := by rfl

/-- Literal left-hand side $2 - \omega - \frac{2\alpha^2}{\mathrm{cfl}^2(\alpha^2 - 1 / 2)}$ of the
printed zero-diffusion relation with denominator $\alpha^2 - 1 / 2$. -/
def slFirstPrintedZeroDiffLHS (alpha cfl omega : ℝ) : ℝ :=
  2 - omega - 2 * alpha ^ 2 / (cfl ^ 2 * (alpha ^ 2 - 1 / 2))
lemma slFirstPrintedZeroDiffLHS_def (alpha cfl omega : ℝ) :
    slFirstPrintedZeroDiffLHS alpha cfl omega =
      2 - omega - 2 * alpha ^ 2 / (cfl ^ 2 * (alpha ^ 2 - 1 / 2)) := by rfl
@[simp, grind =] lemma slFirstPrintedZeroDiffLHS_apply (alpha cfl omega : ℝ) :
    slFirstPrintedZeroDiffLHS alpha cfl omega =
      2 - omega - 2 * alpha ^ 2 / (cfl ^ 2 * (alpha ^ 2 - 1 / 2)) := by rfl

/-- Counterexample on the exact cubic traveling wave $q(x, \tau) = (x - \tau)^3$ at $a = 1$,
$\Delta x = 1$, $\Delta t = 1 / 2$, $\alpha = 1 / 4$, $\omega = 1$: the divided truncation residual
equals $-15 / 32$, refuting $6\,\mathrm{slFirstLFPrintedDispCoeff} = -31 / 32$. -/
theorem slFirstLFTruncError_cubic_erratum :
    IsConservationLawOn (constAdvectionFlux 1) Set.univ (fun x τ ↦ (x - τ) ^ 3) ∧
      slFirstLFTruncError 1 (1 / 4) 1 (1 / 2) 1 (fun x τ ↦ (x - τ) ^ 3) 0 0 = -15 / 32 ∧
      6 * slFirstLFPrintedDispCoeff 1 (1 / 4) 1 (1 / 2) 1 = -31 / 32 ∧
      slFirstLFTruncError 1 (1 / 4) 1 (1 / 2) 1 (fun x τ ↦ (x - τ) ^ 3) 0 0 ≠
        6 * slFirstLFPrintedDispCoeff 1 (1 / 4) 1 (1 / 2) 1 := by
  have hpde : IsConservationLawOn (constAdvectionFlux 1) Set.univ (fun x τ ↦ (x - τ) ^ 3) := by
    simpa only [one_mul] using isConservationLawOn_travelingWave 1 Set.univ (differentiable_pow 3)
  have herr : slFirstLFTruncError 1 (1 / 4) 1 (1 / 2) 1 (fun x τ ↦ (x - τ) ^ 3) 0 0 = -15 / 32 := by
    rw [slFirstLFTruncError_apply, slFirstLFSampledStep_apply, slFirstLFStencil_def]; norm_num
  have hpr : 6 * slFirstLFPrintedDispCoeff 1 (1 / 4) 1 (1 / 2) 1 = -31 / 32 := by
    rw [slFirstLFPrintedDispCoeff_apply]; norm_num
  exact ⟨hpde, herr, hpr, by rw [herr, hpr]; norm_num⟩

/-- Counterexample on the exact quadratic traveling wave $q(x, \tau) = (x - \tau)^2$ at $a = 1$,
$\Delta x = 1$, $\alpha = 1 / 4$, $\mathrm{cfl} = 1$ ($\Delta t = 1 / 4$): the divided truncation
residual equals $1 / 2$, refuting $2\,a\,\Delta x\,\mathrm{slFirstUpwindPrintedCflDiffFactor} = 0$.
-/
theorem slFirstUpwindTruncError_quadratic_cfl_erratum :
    IsConservationLawOn (constAdvectionFlux 1) Set.univ (fun x τ ↦ (x - τ) ^ 2) ∧
      slCflTimeStep 1 (1 * (1 / 2 - 1 / 4)) 1 = 1 / 4 ∧
      slFirstUpwindTruncError (1 / 4) 1 (slCflTimeStep 1 (1 * (1 / 2 - 1 / 4)) 1) 1
          (fun x τ ↦ (x - τ) ^ 2) 0 0 = 1 / 2 ∧
      2 * (1 : ℝ) * 1 * slFirstUpwindPrintedCflDiffFactor (1 / 4) 1 = 0 ∧
      slFirstUpwindTruncError (1 / 4) 1 (slCflTimeStep 1 (1 * (1 / 2 - 1 / 4)) 1) 1
          (fun x τ ↦ (x - τ) ^ 2) 0 0 ≠
        2 * (1 : ℝ) * 1 * slFirstUpwindPrintedCflDiffFactor (1 / 4) 1 := by
  have hpde : IsConservationLawOn (constAdvectionFlux 1) Set.univ (fun x τ ↦ (x - τ) ^ 2) := by
    simpa only [one_mul] using isConservationLawOn_travelingWave 1 Set.univ (differentiable_pow 2)
  have hdt : slCflTimeStep 1 (1 * (1 / 2 - 1 / 4)) 1 = 1 / 4 := by
    rw [slCflTimeStep_apply]; norm_num
  have herr : slFirstUpwindTruncError (1 / 4) 1 (slCflTimeStep 1 (1 * (1 / 2 - 1 / 4)) 1) 1
      (fun x τ ↦ (x - τ) ^ 2) 0 0 = 1 / 2 := by
    rw [hdt, slFirstUpwindTruncError_apply, slFirstUpwindSampledStep_apply,
      slFirstUpwindStencil_def]; norm_num
  have hpr : 2 * (1 : ℝ) * 1 * slFirstUpwindPrintedCflDiffFactor (1 / 4) 1 = 0 := by
    rw [slFirstUpwindPrintedCflDiffFactor_apply]; norm_num
  exact ⟨hpde, hdt, herr, hpr, by rw [herr, hpr]; norm_num⟩

/-- Counterexample on the exact cubic traveling wave $q(x, \tau) = (x - \tau)^3$ at $a = 1$,
$\Delta x = 1$, $\alpha = 1 / 4$, $\mathrm{cfl} = 1 / 2$ ($\Delta t = 1 / 8$): the divided
truncation residual equals `-3 / 64`, refuting `6 * slFirstUpwindPrintedCflDispCoeff = 3 / 64`
(`upwind_generalspacing_2order.tex` line 58). -/
theorem slFirstUpwindTruncError_cubic_cfl_erratum :
    IsConservationLawOn (constAdvectionFlux 1) Set.univ (fun x τ ↦ (x - τ) ^ 3) ∧
      slCflTimeStep (1 / 2) (1 * (1 / 2 - 1 / 4)) 1 = 1 / 8 ∧
      slFirstUpwindTruncError (1 / 4) 1 (slCflTimeStep (1 / 2) (1 * (1 / 2 - 1 / 4)) 1) 1
          (fun x τ ↦ (x - τ) ^ 3) 0 0 = -3 / 64 ∧
      6 * slFirstUpwindPrintedCflDispCoeff (1 / 4) 1 (1 / 2) 1 = 3 / 64 ∧
      slFirstUpwindTruncError (1 / 4) 1 (slCflTimeStep (1 / 2) (1 * (1 / 2 - 1 / 4)) 1) 1
          (fun x τ ↦ (x - τ) ^ 3) 0 0 ≠
        6 * slFirstUpwindPrintedCflDispCoeff (1 / 4) 1 (1 / 2) 1 := by
  have hpde : IsConservationLawOn (constAdvectionFlux 1) Set.univ (fun x τ ↦ (x - τ) ^ 3) := by
    simpa only [one_mul] using isConservationLawOn_travelingWave 1 Set.univ (differentiable_pow 3)
  have hdt : slCflTimeStep (1 / 2) (1 * (1 / 2 - 1 / 4)) 1 = 1 / 8 := by
    rw [slCflTimeStep_apply]; norm_num
  have herr : slFirstUpwindTruncError (1 / 4) 1 (slCflTimeStep (1 / 2) (1 * (1 / 2 - 1 / 4)) 1) 1
      (fun x τ ↦ (x - τ) ^ 3) 0 0 = -3 / 64 := by
    rw [hdt, slFirstUpwindTruncError_apply, slFirstUpwindSampledStep_apply,
      slFirstUpwindStencil_def]; norm_num
  have hpr : 6 * slFirstUpwindPrintedCflDispCoeff (1 / 4) 1 (1 / 2) 1 = 3 / 64 := by
    rw [slFirstUpwindPrintedCflDispCoeff_apply]; norm_num
  exact ⟨hpde, hdt, herr, hpr, by rw [herr, hpr]; norm_num⟩

end FirstOrderModifiedEquationsAndErrata

section CriticalOmegaAndBenchmarkAnalysis

/-- Critical Lax–Friedrichs weight $\omega_{\mathrm{critical}}(\alpha, \mathrm{cfl}) =
2 - \frac{2\alpha^2}{\mathrm{cfl}^2(\alpha - 1 / 2)^2}$ annihilating leading-order numerical
diffusion under minimum-spacing CFL time stepping. -/
def slFirstCriticalOmega (alpha cfl : ℝ) : ℝ :=
  2 - 2 * alpha ^ 2 / (cfl ^ 2 * (alpha - 1 / 2) ^ 2)
lemma slFirstCriticalOmega_def (alpha cfl : ℝ) :
    slFirstCriticalOmega alpha cfl = 2 - 2 * alpha ^ 2 / (cfl ^ 2 * (alpha - 1 / 2) ^ 2) := by rfl
@[simp, grind =] lemma slFirstCriticalOmega_apply (alpha cfl : ℝ) :
    slFirstCriticalOmega alpha cfl = 2 - 2 * alpha ^ 2 / (cfl ^ 2 * (alpha - 1 / 2) ^ 2) := by rfl

private lemma slFirstLFDiffCoeff_cfl_sub_criticalOmega (omega : ℝ) {alpha a cfl dx : ℝ}
    (halpha : alpha ≠ 1 / 2) (ha : a ≠ 0) (hcfl : cfl ≠ 0) (hdx : dx ≠ 0) :
    slFirstLFDiffCoeff omega alpha a (slCflTimeStep cfl (dx * (1 / 2 - alpha)) a) dx =
      (a * dx * cfl * (1 / 2 - alpha) / 4) * (omega - slFirstCriticalOmega alpha cfl) := by
  let s := alpha - 1 / 2
  have hs : s ≠ 0 := sub_ne_zero.mpr halpha
  rw [slFirstLFDiffCoeff_cfl omega halpha ha hcfl hdx, slFirstCriticalOmega_apply]
  change a * dx * ((-2 * alpha ^ 2 + (2 - omega) * cfl ^ 2 * s ^ 2) / (4 * cfl * s)) =
    a * dx * cfl * (1 / 2 - alpha) / 4 * (omega - (2 - 2 * alpha ^ 2 / (cfl ^ 2 * s ^ 2)))
  rw [show (1 / 2 - alpha) = -s by dsimp [s]; ring]
  field_simp [hcfl, hs]; ring

/-- Exact zero-diffusion threshold under minimum-spacing CFL (`alpha ≠ 1 / 2`, `a ≠ 0`, `dx ≠ 0`,
`cfl ≠ 0`): `slFirstLFDiffCoeff` vanishes if and only if `omega = slFirstCriticalOmega alpha cfl`.
-/
theorem slFirstLFDiffCoeff_cfl_eq_zero_iff {alpha a dx cfl : ℝ} (halpha : alpha ≠ 1 / 2)
    (ha : a ≠ 0) (hdx : dx ≠ 0) (hcfl : cfl ≠ 0) (omega : ℝ) :
    slFirstLFDiffCoeff omega alpha a (slCflTimeStep cfl (dx * (1 / 2 - alpha)) a) dx = 0 ↔
      omega = slFirstCriticalOmega alpha cfl := by
  have hcoef : a * dx * cfl * (1 / 2 - alpha) / 4 ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hdx) hcfl) (sub_ne_zero.mpr halpha.symm))
      (by norm_num)
  rw [slFirstLFDiffCoeff_cfl_sub_criticalOmega omega halpha ha hcfl hdx,
    mul_eq_zero_iff_left hcoef, sub_eq_zero]

/-- Exact positive-diffusion threshold under minimum-spacing CFL (`alpha < 1 / 2`, `0 < a`,
`0 < dx`, `0 < cfl`): `0 < slFirstLFDiffCoeff` holds iff `slFirstCriticalOmega alpha cfl < omega`.
-/
theorem slFirstLFDiffCoeff_cfl_pos_iff {alpha a dx cfl : ℝ} (halpha : alpha < 1 / 2)
    (ha : 0 < a) (hdx : 0 < dx) (hcfl : 0 < cfl) (omega : ℝ) :
    0 < slFirstLFDiffCoeff omega alpha a (slCflTimeStep cfl (dx * (1 / 2 - alpha)) a) dx ↔
      slFirstCriticalOmega alpha cfl < omega := by
  have hsub : 0 < 1 / 2 - alpha := by linarith
  rw [slFirstLFDiffCoeff_cfl_sub_criticalOmega omega halpha.ne ha.ne' hcfl.ne' hdx.ne',
    mul_pos_iff_of_pos_left (by positivity)]
  exact sub_pos

/-- **Second-Order $\mathcal{O}(\Delta x^2)$ Order Enhancement** at
$\omega = \mathrm{slFirstCriticalOmega}\,\alpha\,\mathrm{cfl}$ on any $C^3$ traveling-wave profile
(`0 < alpha`, `alpha < 1 / 2`, `0 < a`, `0 < cfl`, `0 < dx`). -/
theorem abs_slFirstLFTruncError_criticalOmega_cfl_le {u₀ : ℝ → ℝ} (hu₀ : ContDiff ℝ 3 u₀)
    {alpha a cfl dx : ℝ} (halpha0 : 0 < alpha) (halpha1 : alpha < 1 / 2) (ha : 0 < a)
    (hcfl : 0 < cfl) (hdx : 0 < dx) (t xCenter : ℝ) {M₃ : ℝ}
    (hM₃ : ∀ ξ ∈ Set.Icc (xCenter - a * t - max (1 + alpha) (cfl * (1 / 2 - alpha)) * dx)
      (xCenter - a * t + max (1 + alpha) (cfl * (1 / 2 - alpha)) * dx),
      |iteratedDeriv 3 u₀ ξ| ≤ M₃) :
    |slFirstLFTruncError (slFirstCriticalOmega alpha cfl) alpha a
        (slCflTimeStep cfl (dx * (1 / 2 - alpha)) a) dx (fun x τ ↦ u₀ (x - a * τ)) t xCenter| ≤
      (a * (((8 * alpha + 1) / (8 * alpha * cfl * (1 / 2 - alpha)) +
          (4 + |slFirstCriticalOmega alpha cfl| * (1 + alpha + cfl * (1 / 2 - alpha))) /
            (4 * alpha)) * (1 + alpha) ^ 3 + cfl ^ 2 * (1 / 2 - alpha) ^ 2) / 6) *
        M₃ * dx ^ 2 := by
  let dt : ℝ := slCflTimeStep cfl (dx * (1 / 2 - alpha)) a
  obtain ⟨hsub, hdt, hR_eq⟩ := cfl_neighborhood_eq halpha1 ha hcfl hdx
  have hdiff0 : slFirstLFDiffCoeff (slFirstCriticalOmega alpha cfl) alpha a dt dx = 0 :=
    (slFirstLFDiffCoeff_cfl_eq_zero_iff halpha1.ne ha.ne' hdx.ne' hcfl.ne' _).mpr rfl
  have htaylor : slFirstLFTruncError (slFirstCriticalOmega alpha cfl) alpha a dt dx
      (fun x τ ↦ taylorWithinEval u₀ 2 Set.univ (xCenter - a * t) (x - a * τ)) t xCenter = 0 := by
    have hquad : slFirstLFTruncError (slFirstCriticalOmega alpha cfl) alpha a dt dx
        (fun x τ ↦ taylorWithinEval u₀ 2 Set.univ (xCenter - a * t) (x - a * τ)) t xCenter =
      slFirstLFDiffCoeff (slFirstCriticalOmega alpha cfl) alpha a dt dx *
        iteratedDeriv 2 u₀ (xCenter - a * t) := by
      simp only [taylorWithinEval_univ_two_eq, slFirstLFTruncError_apply,
        slFirstLFSampledStep_apply, slFirstLFStencil_def, slFirstLFDiffCoeff_apply]
      field_simp [halpha0.ne', hdt.ne', hdx.ne']; ring
    rw [hquad, hdiff0, zero_mul]
  have hbound := abs_slFirstLFTruncError_sub_taylor_le (n := 2) hu₀
    (slFirstCriticalOmega alpha cfl) halpha0 halpha1 a hdt hdx t xCenter (by rwa [hR_eq])
  rw [htaylor, sub_zero] at hbound
  refine hbound.trans_eq ?_
  norm_num [Nat.factorial]
  rw [abs_of_pos ha]
  field_simp [halpha0.ne', ha.ne', hcfl.ne', hsub.ne', hdx.ne']; ring

/-- On equidistant nodes $\alpha = 1 / 4$, `slFirstCriticalOmega (1 / 4) cfl = 2 - 2 / cfl ^ 2`. -/
theorem slFirstCriticalOmega_quarter (cfl : ℝ) :
    slFirstCriticalOmega (1 / 4) cfl = 2 - 2 / cfl ^ 2 := by
  rw [slFirstCriticalOmega_apply]
  by_cases hcfl : cfl = 0
  · subst hcfl; norm_num
  · field_simp [hcfl]; ring

private lemma chebyshev_alpha_lt_half : 1 / (2 * Real.sqrt 2) < (1 / 2 : ℝ) := by
  have hs : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  exact one_div_lt_one_div_of_lt zero_lt_two (by linarith)

/-- On Chebyshev–Gauss nodes $\alpha = 1 / (2\sqrt{2})$,
`slFirstCriticalOmega (1 / (2 * Real.sqrt 2)) cfl = 2 - (6 + 4 * Real.sqrt 2) / cfl ^ 2`. -/
theorem slFirstCriticalOmega_chebyshev (cfl : ℝ) :
    slFirstCriticalOmega (1 / (2 * Real.sqrt 2)) cfl =
      2 - (6 + 4 * Real.sqrt 2) / cfl ^ 2 := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hsub2 : (1 / (2 * Real.sqrt 2) - 1 / 2) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (sub_ne_zero.mpr chebyshev_alpha_lt_half.ne)
  have hrat : 2 * (1 / (2 * Real.sqrt 2)) ^ 2 / (1 / (2 * Real.sqrt 2) - 1 / 2) ^ 2 =
      6 + 4 * Real.sqrt 2 := by
    rw [div_eq_iff hsub2]; field_simp [hs0]; linear_combination (2 - 4 * Real.sqrt 2) * hsq2
  rw [slFirstCriticalOmega_apply, mul_comm (cfl ^ 2), ← div_div, hrat]

/-- At Chebyshev spacing $\alpha = 1 / (2\sqrt{2})$ and $\mathrm{cfl} = 1 / 10$,
`slFirstCriticalOmega` equals $-598 - 400\sqrt{2} \in (-1163.69, -1163.68)$, whereas
$\omega = 206 / 3$ solves `slFirstPrintedZeroDiffLHS = 0`. -/
theorem slFirstCriticalOmega_chebyshev_one_tenth_mem_Ioo :
    slFirstCriticalOmega (1 / (2 * Real.sqrt 2)) (1 / 10) = -598 - 400 * Real.sqrt 2 ∧
      slFirstCriticalOmega (1 / (2 * Real.sqrt 2)) (1 / 10) ∈ Set.Ioo (-1163.69) (-1163.68) ∧
      slFirstPrintedZeroDiffLHS (1 / (2 * Real.sqrt 2)) (1 / 10) (206 / 3) = 0 := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hwc : slFirstCriticalOmega (1 / (2 * Real.sqrt 2)) (1 / 10) = -598 - 400 * Real.sqrt 2 := by
    rw [slFirstCriticalOmega_chebyshev]; ring
  have hlo : (1.4142 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.4142)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hhi : Real.sqrt 2 < (1.414225 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.414225)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpr : slFirstPrintedZeroDiffLHS (1 / (2 * Real.sqrt 2)) (1 / 10) (206 / 3) = 0 := by
    rw [slFirstPrintedZeroDiffLHS_apply, div_pow, mul_pow, hsq2]; norm_num
  exact ⟨hwc, ⟨by linarith, by linarith⟩, hpr⟩

/-- At Chebyshev spacing $\alpha = 1 / (2\sqrt{2})$ and $\mathrm{cfl} = 1 / 10$ (`0 < a`, `0 < dx`),
the root $\omega = 206 / 3$ of `slFirstPrintedZeroDiffLHS = 0` leaves `slFirstLFDiffCoeff` strictly
positive (hence nonzero). -/
theorem slFirstLFDiffCoeff_printedZeroDiffRoot_pos {a dx : ℝ} (ha : 0 < a) (hdx : 0 < dx) :
    0 < slFirstLFDiffCoeff (206 / 3) (1 / (2 * Real.sqrt 2)) a
        (slCflTimeStep (1 / 10) (dx * (1 / 2 - 1 / (2 * Real.sqrt 2))) a) dx ∧
      slFirstLFDiffCoeff (206 / 3) (1 / (2 * Real.sqrt 2)) a
        (slCflTimeStep (1 / 10) (dx * (1 / 2 - 1 / (2 * Real.sqrt 2))) a) dx ≠ 0 := by
  have hpos : 0 < slFirstLFDiffCoeff (206 / 3) (1 / (2 * Real.sqrt 2)) a
      (slCflTimeStep (1 / 10) (dx * (1 / 2 - 1 / (2 * Real.sqrt 2))) a) dx := by
    rw [slFirstLFDiffCoeff_cfl_pos_iff chebyshev_alpha_lt_half ha hdx (by norm_num),
      slFirstCriticalOmega_chebyshev_one_tenth_mem_Ioo.1]
    linarith [Real.sqrt_nonneg 2]
  exact ⟨hpos, hpos.ne'⟩

/-- As $\mathrm{cfl} \to 0^+$ for fixed `alpha ≠ 0`, `alpha ≠ 1 / 2`, the critical weight
`slFirstCriticalOmega alpha cfl` diverges to $-\infty$. -/
theorem tendsto_slFirstCriticalOmega_cfl_zero {alpha : ℝ} (halpha0 : alpha ≠ 0)
    (halpha : alpha ≠ 1 / 2) :
    Filter.Tendsto (fun cfl ↦ slFirstCriticalOmega alpha cfl)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot := by
  rw [Filter.tendsto_atBot]; intro B
  let c : ℝ := 2 * alpha ^ 2 / (alpha - 1 / 2) ^ 2
  have hc : 0 < c := div_pos (mul_pos zero_lt_two (sq_pos_of_ne_zero halpha0))
    (sq_pos_of_ne_zero (sub_ne_zero.mpr halpha))
  let M : ℝ := max (2 - B) 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine Metric.mem_nhdsWithin_iff.mpr
    ⟨Real.sqrt (c / M), Real.sqrt_pos.mpr (div_pos hc hM), fun cfl ⟨hball, hcfl_pos⟩ ↦ ?_⟩
  rw [Set.mem_Ioi] at hcfl_pos
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hcfl_pos] at hball
  have hsq : cfl ^ 2 < c / M := by
    simpa only [Real.sq_sqrt (div_pos hc hM).le] using
      pow_lt_pow_left₀ hball hcfl_pos.le two_ne_zero
  have hdiv : M < c / cfl ^ 2 :=
    (lt_div_iff₀ (sq_pos_of_ne_zero hcfl_pos.ne')).mpr (by linarith [(lt_div_iff₀ hM).mp hsq])
  have hrew : slFirstCriticalOmega alpha cfl = 2 - c / cfl ^ 2 := by
    rw [slFirstCriticalOmega_apply, mul_comm (cfl ^ 2), ← div_div]
  change slFirstCriticalOmega alpha cfl ≤ B; rw [hrew]; linarith [le_max_left (2 - B) 1]

/-- As $\alpha \to (1 / 2)^-$ for fixed `0 < cfl`, the gap between the positive upwind weight
$1 / (\mathrm{cfl}\,(1 / 2 - \alpha))$ and `slFirstCriticalOmega alpha cfl` diverges to $+\infty$.
-/
theorem tendsto_upwind_sub_criticalOmega_alpha_half {cfl : ℝ} (hcfl : 0 < cfl) :
    Filter.Tendsto (fun alpha ↦ 1 / (cfl * (1 / 2 - alpha)) - slFirstCriticalOmega alpha cfl)
      (nhdsWithin (1 / 2) (Set.Iio (1 / 2))) Filter.atTop := by
  rw [Filter.tendsto_atTop]; intro B
  let M : ℝ := max (B + 2) 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine Metric.mem_nhdsWithin_iff.mpr ⟨1 / (cfl * M), by positivity, fun alpha ⟨hball, hlt⟩ ↦ ?_⟩
  rw [Set.mem_Iio] at hlt; have hsub : 0 < 1 / 2 - alpha := by linarith
  rw [Metric.mem_ball, Real.dist_eq, show |alpha - 1 / 2| = 1 / 2 - alpha by
    rw [← abs_neg, neg_sub, abs_of_pos hsub]] at hball
  have hmul : cfl * (1 / 2 - alpha) < 1 / M := by
    simpa only [show cfl * (1 / (cfl * M)) = 1 / M by field_simp [hcfl.ne']] using
      mul_lt_mul_of_pos_left hball hcfl
  have hinv : M ≤ 1 / (cfl * (1 / 2 - alpha)) := by
    have := one_div_lt_one_div_of_lt (by positivity) hmul
    rw [one_div_one_div] at this; exact this.le
  have hnonneg : 0 ≤ 2 * alpha ^ 2 / (cfl ^ 2 * (alpha - 1 / 2) ^ 2) := by positivity
  change B ≤ 1 / (cfl * (1 / 2 - alpha)) - slFirstCriticalOmega alpha cfl
  rw [slFirstCriticalOmega_apply]; linarith [le_max_left (B + 2) 1]

/-- For every nonzero `cfl ≠ 0`, Chebyshev spacing $\alpha = 1 / (2\sqrt{2})$ requires a strictly
more negative critical weight than equidistant spacing $\alpha = 1 / 4$. -/
theorem slFirstCriticalOmega_chebyshev_lt_equidistant {cfl : ℝ} (hcfl : cfl ≠ 0) :
    slFirstCriticalOmega (1 / (2 * Real.sqrt 2)) cfl < slFirstCriticalOmega (1 / 4) cfl := by
  rw [slFirstCriticalOmega_chebyshev, slFirstCriticalOmega_quarter]
  linarith [div_lt_div_of_pos_right (by linarith [Real.sqrt_pos.mpr zero_lt_two] :
    (2 : ℝ) < 6 + 4 * Real.sqrt 2) (sq_pos_of_ne_zero hcfl)]

/-- The periodic sine-wave benchmark $q(x, t) = \sin(2\pi(x - t))$ solves
`IsConservationLawOn (constAdvectionFlux 1) Set.univ` with initial condition $\sin(2\pi x)$ at
$t = 0$ and exact one-period return $\sin(2\pi x)$ at $t = 1$. -/
theorem isConservationLawOn_benchmark_sineWave :
    IsConservationLawOn (constAdvectionFlux 1) Set.univ
        (fun x t ↦ Real.sin (2 * Real.pi * (x - t))) ∧
      (∀ x : ℝ, Real.sin (2 * Real.pi * (x - 0)) = Real.sin (2 * Real.pi * x)) ∧
      (∀ x : ℝ, Real.sin (2 * Real.pi * (x - 1)) = Real.sin (2 * Real.pi * x)) := by
  have hu₀ : Differentiable ℝ (fun z ↦ Real.sin (2 * Real.pi * z)) :=
    Real.differentiable_sin.comp (differentiable_id.const_mul (2 * Real.pi))
  refine ⟨by simpa only [one_mul] using isConservationLawOn_travelingWave 1 Set.univ hu₀,
    fun x ↦ by rw [sub_zero], fun x ↦ ?_⟩
  rw [show 2 * Real.pi * (x - 1) = 2 * Real.pi * x - 2 * Real.pi by ring, Real.sin_sub_two_pi]

/-- Whenever `slFirstCriticalOmega alpha cfl < omega` (`alpha < 1 / 2`, `0 < a`, `0 < cfl`), the
ratio $|\mathrm{slFirstLFDispCoeff}| / \mathrm{slFirstLFDiffCoeff}$ under minimum-spacing CFL
vanishes linearly as $\Delta x \to 0^+$. -/
theorem tendsto_slFirstLF_disp_div_diff_cfl_zero {omega alpha a cfl : ℝ}
    (halpha : alpha < 1 / 2) (ha : 0 < a) (hcfl : 0 < cfl)
    (homega : slFirstCriticalOmega alpha cfl < omega) :
    Filter.Tendsto
      (fun dx ↦
        |slFirstLFDispCoeff omega alpha a (slCflTimeStep cfl (dx * (1 / 2 - alpha)) a) dx| /
          slFirstLFDiffCoeff omega alpha a (slCflTimeStep cfl (dx * (1 / 2 - alpha)) a) dx)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  let K_disp := cfl ^ 2 * (alpha - 1 / 2) ^ 2 / 6 - 1 / 8 + omega / 48 - alpha ^ 2 / 6 -
    alpha ^ 2 * omega / 12
  let K_diff := (cfl * (1 / 2 - alpha) / 4) * (omega - slFirstCriticalOmega alpha cfl)
  have hsub : 0 < 1 / 2 - alpha := by linarith
  have hwo : 0 < omega - slFirstCriticalOmega alpha cfl := sub_pos.mpr homega
  have hcongr : ∀ dx ∈ Set.Ioi (0 : ℝ),
      |slFirstLFDispCoeff omega alpha a (slCflTimeStep cfl (dx * (1 / 2 - alpha)) a) dx| /
          slFirstLFDiffCoeff omega alpha a (slCflTimeStep cfl (dx * (1 / 2 - alpha)) a) dx =
        (|K_disp| / K_diff) * dx := fun dx hdx ↦ by
    rw [Set.mem_Ioi] at hdx
    rw [slFirstLFDispCoeff_cfl omega alpha ha.ne' cfl dx,
      slFirstLFDiffCoeff_cfl_sub_criticalOmega omega halpha.ne ha.ne' hcfl.ne' hdx.ne']
    change |a * dx ^ 2 * K_disp| /
        (a * dx * cfl * (1 / 2 - alpha) / 4 * (omega - slFirstCriticalOmega alpha cfl)) =
      (|K_disp| / K_diff) * dx
    rw [abs_mul, abs_mul, abs_of_pos ha, abs_sq]; dsimp [K_diff]
    field_simp [ha.ne', hdx.ne', hcfl.ne', hsub.ne', hwo.ne']
  have hcont : Continuous (fun dx : ℝ ↦ (|K_disp| / K_diff) * dx) :=
    continuous_const.mul continuous_id'
  have hlim : Filter.Tendsto (fun dx : ℝ ↦ (|K_disp| / K_diff) * dx)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa only [mul_zero] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  exact hlim.congr' (eventually_nhdsWithin_of_forall fun dx hdx ↦ (hcongr dx hdx).symm)

/-- At equidistant spacing $\alpha = 1 / 4$ and $\mathrm{cfl} = 1 / 10$,
`slFirstCriticalOmega (1 / 4) (1 / 10) = -198`. -/
theorem slFirstCriticalOmega_quarter_one_tenth :
    slFirstCriticalOmega (1 / 4) (1 / 10) = -198 := by
  rw [slFirstCriticalOmega_quarter]; norm_num

/-- At equidistant spacing $\alpha = 1 / 4$, $\mathrm{cfl} = 1 / 10$, and critical weight
$\omega = -198$ (`0 < a`, `0 < dx`), `slFirstLFFourthCoeff` equals
$-\frac{268867}{512000}\,a\,\Delta x^3 < 0$ (fourth-order dissipative, since
$(i\kappa)^4 = +\kappa^4$). -/
theorem slFirstLFFourthCoeff_critical_quarter_neg {a dx : ℝ} (ha : 0 < a) (hdx : 0 < dx) :
    slFirstLFFourthCoeff (-198) (1 / 4) a
        (slCflTimeStep (1 / 10) (dx * (1 / 2 - 1 / 4)) a) dx =
      -(268867 / 512000) * a * dx ^ 3 ∧
      slFirstLFFourthCoeff (-198) (1 / 4) a
        (slCflTimeStep (1 / 10) (dx * (1 / 2 - 1 / 4)) a) dx < 0 := by
  have heq : slFirstLFFourthCoeff (-198) (1 / 4) a
      (slCflTimeStep (1 / 10) (dx * (1 / 2 - 1 / 4)) a) dx =
      -(268867 / 512000) * a * dx ^ 3 := by
    rw [slCflTimeStep_apply, slFirstLFFourthCoeff_apply]; field_simp [ha.ne', hdx.ne']; ring
  exact ⟨heq, by rw [heq]; nlinarith [mul_pos ha (pow_pos hdx 3)]⟩

/-- At Chebyshev spacing $\alpha = 1 / (2\sqrt{2})$, $\mathrm{cfl} = 1 / 10$, and critical weight
`slFirstCriticalOmega (1 / (2 * Real.sqrt 2)) (1 / 10)` (`0 < a`, `0 < dx`), `slFirstLFFourthCoeff`
is strictly negative (fourth-order dissipative). -/
theorem slFirstLFFourthCoeff_critical_chebyshev_neg {a dx : ℝ} (ha : 0 < a) (hdx : 0 < dx) :
    slFirstLFFourthCoeff (slFirstCriticalOmega (1 / (2 * Real.sqrt 2)) (1 / 10))
        (1 / (2 * Real.sqrt 2)) a
        (slCflTimeStep (1 / 10) (dx * (1 / 2 - 1 / (2 * Real.sqrt 2))) a) dx < 0 := by
  let al := 1 / (2 * Real.sqrt 2)
  let w := slFirstCriticalOmega al (1 / 10)
  let dt := slCflTimeStep (1 / 10) (dx * (1 / 2 - al)) a
  have hsub : 0 < 1 / 2 - al := sub_pos.mpr chebyshev_alpha_lt_half
  have hdt : 0 < dt := by dsimp [dt]; rw [slCflTimeStep_apply]; positivity
  have hw : w < 0 := by
    dsimp [w, al]; rw [slFirstCriticalOmega_chebyshev_one_tenth_mem_Ioo.1]
    linarith [Real.sqrt_nonneg 2]
  have hal2 : al ^ 2 = 1 / 8 := by
    dsimp [al]; rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hal4 : al ^ 4 = 1 / 64 := by rw [show al ^ 4 = (al ^ 2) ^ 2 by ring, hal2]; norm_num
  change slFirstLFFourthCoeff w al a dt dx < 0
  rw [slFirstLFFourthCoeff_apply, hal2, hal4]
  have hterm1 : 4 * a ^ 2 * dt ^ 2 * (-a ^ 2 * dt ^ 2 + 1 / 8 * dx ^ 2 * w + dx ^ 2 * w) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (by nlinarith [sq_nonneg (a * dt), mul_neg_of_pos_of_neg (sq_pos_of_pos hdx) hw])
  have hterm2 : 4 * (1 / 64) * dx ^ 4 + 4 * (1 / 8) * dx ^ 4 - dx ^ 4 < 0 := by
    nlinarith [pow_pos hdx 4]
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

private lemma cos_three_mul (p : ℝ) : Real.cos (3 * p) = 4 * Real.cos p ^ 3 - 3 * Real.cos p := by
  rw [show 3 * p = 2 * p + p by ring, Real.cos_add, Real.cos_two_mul, Real.sin_two_mul]
  linear_combination -2 * Real.cos p * Real.sin_sq p

private lemma sin_three_mul (p : ℝ) : Real.sin (3 * p) = Real.sin p * (4 * Real.cos p ^ 2 - 1) := by
  rw [show 3 * p = 2 * p + p by ring, Real.sin_add, Real.cos_two_mul, Real.sin_two_mul]; ring

private lemma cos_five_mul (p : ℝ) :
    Real.cos (5 * p) = 16 * Real.cos p ^ 5 - 20 * Real.cos p ^ 3 + 5 * Real.cos p := by
  rw [show 5 * p = 3 * p + 2 * p by ring, Real.cos_add, cos_three_mul, sin_three_mul,
    Real.cos_two_mul, Real.sin_two_mul]
  linear_combination -2 * Real.cos p * (4 * Real.cos p ^ 2 - 1) * Real.sin_sq p

private lemma sin_five_mul (p : ℝ) :
    Real.sin (5 * p) = Real.sin p * (16 * Real.cos p ^ 4 - 12 * Real.cos p ^ 2 + 1) := by
  rw [show 5 * p = 3 * p + 2 * p by ring, Real.sin_add, cos_three_mul, sin_three_mul,
    Real.cos_two_mul, Real.sin_two_mul]; ring

/-- Exact alternating-sign Von Neumann dissipation polynomial at $\alpha = 1 / 4$,
$\mathrm{cfl} = 1 / 10$, $\omega = -198$ ($r = 1 / 40$) in powers of $\sin\phi$. -/
theorem one_sub_norm_sq_slFirstAmplification_critical_quarter (phi : ℝ) :
    1 - ‖slFirstAmplification (-198) (1 / 40) phi‖ ^ 2 =
      (310199 / 40000) * Real.sin phi ^ 4 - (250539 / 8000) * Real.sin phi ^ 6 +
        (460649 / 5000) * Real.sin phi ^ 8 - (930699 / 10000) * Real.sin phi ^ 10 := by
  have hact := slFirst_fourierMode_action (-198) (1 / 40) 1 one_ne_zero (4 * phi) 0
  rw [courantNumber_apply, show (1 / 40 : ℝ) * 1 / 1 = 1 / 40 by norm_num,
    show 4 * phi * 1 / 4 = phi by ring, mul_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    mul_one] at hact
  rw [← hact, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, sub_zero, add_zero, zero_add]
  rw [slFirstLFSampledStep_apply, slFirstLFSampledStep_apply, slFirstLFStencil_def,
    slFirstLFStencil_def,
    show 4 * phi * (0 + 1 / 4 * 1) = phi by ring, show 4 * phi * (0 - 1 / 4 * 1) = -phi by ring,
    show 4 * phi * (0 - (1 - 1 / 4) * 1) = -(3 * phi) by ring,
    show 4 * phi * (0 - (1 + 1 / 4) * 1) = -(5 * phi) by ring,
    show 4 * phi * (0 + (1 - 1 / 4) * 1) = 3 * phi by ring,
    show 4 * phi * (0 + (1 + 1 / 4) * 1) = 5 * phi by ring,
    Real.cos_neg, Real.sin_neg, Real.cos_neg, Real.sin_neg, Real.cos_neg, Real.sin_neg,
    cos_three_mul, sin_three_mul, cos_five_mul, sin_five_mul]
  ring_nf
  rw [show Real.cos phi ^ 10 = (Real.cos phi ^ 2) ^ 5 by ring,
    show Real.cos phi ^ 8 = (Real.cos phi ^ 2) ^ 4 by ring,
    show Real.cos phi ^ 6 = (Real.cos phi ^ 2) ^ 3 by ring,
    show Real.cos phi ^ 4 = (Real.cos phi ^ 2) ^ 2 by ring, Real.cos_sq']
  ring

/-- At sub-cell Nyquist phase $\phi = \pi / 2$, the critical-weight amplification factor
`slFirstAmplification (-198) (1 / 40) (Real.pi / 2)` has norm $101 / 20$. -/
theorem norm_slFirstAmplification_critical_quarter_pi_div_two :
    ‖slFirstAmplification (-198) (1 / 40) (Real.pi / 2)‖ = 101 / 20 := by
  have hd := one_sub_norm_sq_slFirstAmplification_critical_quarter (Real.pi / 2)
  rw [Real.sin_pi_div_two] at hd
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp (by linarith)

/-- Von Neumann instability witness at the critical zero-diffusion weight $\omega = -198$
($\alpha = 1 / 4$, $\mathrm{cfl} = 1 / 10$, $r = 1 / 40$): there exists $\phi \in \mathbb{R}$ with
`1 < ‖slFirstAmplification (-198) (1 / 40) phi‖`. -/
theorem exists_one_lt_norm_slFirstAmplification_critical_quarter :
    ∃ phi : ℝ, 1 < ‖slFirstAmplification (-198) (1 / 40) phi‖ :=
  ⟨Real.pi / 2, by rw [norm_slFirstAmplification_critical_quarter_pi_div_two]; norm_num⟩

end CriticalOmegaAndBenchmarkAnalysis

end Papers.arxiv_2212_11407
end
