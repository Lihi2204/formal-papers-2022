module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurent Duchemin, Jens Eggers, "MARS : a
   Method for the Adaptive Removal of Stiffness in PDEs", arXiv:2207.10646,
   https://arxiv.org/abs/2207.10646, DOI: https://doi.org/10.1016/j.jcp.2022.111624. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.ExplicitImplicitNull
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Explicit-Implicit-Null (EIN) Time-Stepping and Richardson Stability

Formalization of Section 1 of Duchemin and Eggers, *MARS: a Method for the Adaptive Removal of
Stiffness in PDEs* (`arXiv:2207.10646`): the Explicit-Implicit-Null (EIN) splitting scheme in
Fourier and physical space, second-order Richardson extrapolation with error estimation, and
frozen-coefficient linear stability and local truncation error analysis.

## Main declarations

- `einStepFourier`, `einStepFourier_iff_implicit`: Fourier-space EIN time step and equivalence
  with the implicit formulation.
- `fourierMultiplierOp`, `einStepPhysical`, `dft_einStepPhysical`,
  `einStepPhysical_implicit_eq`: physical-space diagonal Fourier stabilization operator and EIN
  step via discrete Fourier transform on `ZMod N`.
- `richardsonExtrap`, `richardsonError`, `richardsonExtrap_error_order`,
  `einStepPhysicalRichardson`: Richardson extrapolation and error estimator with `O(dt^3)` local
  error cancellation.
- `einAmp1`, `einAmpHalf`, `einAmpRichardson`: first-order, two-half-step, and
  Richardson-extrapolated amplification factors under frozen-coefficient linearization.
- `abs_einAmp1_lt_one_iff_fixed_dt`, `abs_einAmp1_lt_one_of_ge`,
  `unconditional_abs_einAmp1_lt_one_iff`: first-order EIN stability (`λ ≥ e / 2` unconditionally
  across all time steps `dt > 0`).
- `abs_einAmpRichardson_lt_one_of_ge`, `abs_einAmpRichardson_lt_one_of_gt`,
  `einAmpRichardson_large_dt_limit`, `unconditional_abs_einAmpRichardson_lt_one_iff`:
  second-order Richardson EIN stability (`λ > (2 / 3) e` unconditionally across all `dt > 0`, with
  asymptotic limit `(1 - e / λ)(1 - 2 e / λ)` reaching `1` at `λ = (2 / 3) e`).
- `abs_einAmp1_zero_lt_one_iff`, `abs_einAmpRichardson_zero_lt_one_iff`: explicit stability
  threshold `e < 2 / dt` when `λ = 0`.
- `einAmpRichardson_truncation_identity`, `abs_einAmpRichardson_sub_taylor2_le`,
  `abs_einAmpRichardson_sub_taylor2_le_uniform`, `einAmpRichardson_sub_exp_isBigO`: exact
  `O(λ dt^3)` local truncation error identity, cubic upper bounds, and asymptotic agreement with
  `exp(-e * dt)`.

## Source correspondence

- Equation `discrete` (`Stiff.tex`, lines 234–239): `fourierMultiplierOp`, `einStepPhysical`,
  `einStepPhysical_implicit_eq`.
- Equations `discrete_F` and `discrete_F_solve` (`Stiff.tex`, lines 268–287): `einStepFourier`,
  `einStepFourier_iff_implicit`, `dft_einStepPhysical`.
- Equations `R` and `error` (`Stiff.tex`, lines 294–302): `richardsonExtrap`, `richardsonError`,
  `richardsonExtrap_error_order`, `einStepPhysicalRichardson`.
- Equation `linearize` (`Stiff.tex`, lines 320–323): `einAmp1`, `einAmpHalf`, `einAmpRichardson`,
  `einStepFourier_linear`.
- First-order stability (`Stiff.tex`, line 329): `abs_einAmp1_lt_one_iff_fixed_dt`,
  `abs_einAmp1_lt_one_of_ge`, `unconditional_abs_einAmp1_lt_one_iff`.
- Equation `2ndstab` (`Stiff.tex`, lines 336–339): `abs_einAmpRichardson_lt_one_of_ge`,
  `abs_einAmpRichardson_lt_one_of_gt`, `einAmpRichardson_large_dt_limit`,
  `unconditional_abs_einAmpRichardson_lt_one_iff`.
- Local truncation error (`Stiff.tex`, lines 341–344): `einAmpRichardson_truncation_identity`,
  `abs_einAmpRichardson_sub_taylor2_le`, `abs_einAmpRichardson_sub_taylor2_le_uniform`,
  `einAmpRichardson_sub_exp_isBigO`.
- Equation `def_ke` (`Stiff.tex`, lines 351–354): `abs_einAmp1_zero_lt_one_iff`,
  `abs_einAmpRichardson_zero_lt_one_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_10646

open Asymptotics Filter Topology

section FourierAndPhysical

/-- One Fourier-space Explicit-Implicit-Null (EIN) time step on mode `k` with time step `dt`,
non-negative damping spectrum `lam`, current Fourier coefficients `uHat`, and right-hand-side
Fourier coefficients `fHat`. -/
noncomputable def einStepFourier {N : ℕ} (dt : ℝ) (lam : ZMod N → ℝ) (uHat fHat : ZMod N → ℂ)
    (k : ZMod N) : ℂ :=
  uHat k + fHat k / ((dt⁻¹ : ℂ) + (lam k : ℂ))

@[simp]
theorem einStepFourier_apply {N : ℕ} (dt : ℝ) (lam : ZMod N → ℝ) (uHat fHat : ZMod N → ℂ)
    (k : ZMod N) :
    einStepFourier dt lam uHat fHat k = uHat k + fHat k / ((dt⁻¹ : ℂ) + (lam k : ℂ)) := by
  unfold einStepFourier
  rfl

/-- With zero damping (`lam = 0`), the Fourier-space EIN step reduces to forward Euler. -/
theorem einStepFourier_zero_lam {N : ℕ} (dt : ℝ) (uHat fHat : ZMod N → ℂ) (k : ZMod N) :
    einStepFourier dt 0 uHat fHat k = uHat k + (dt : ℂ) * fHat k := by
  simp only [einStepFourier_apply, Pi.zero_apply, Complex.ofReal_zero, add_zero,
    ← Complex.ofReal_inv, inv_inv, div_eq_mul_inv]
  ring

private lemma ofReal_inv_add_ne_zero {dt lam : ℝ} (hdt : 0 < dt) (hlam : 0 ≤ lam) :
    ((dt⁻¹ : ℂ) + (lam : ℂ)) ≠ 0 := by
  have hpos : 0 < dt⁻¹ + lam := by positivity
  exact_mod_cast hpos.ne'

/-- Equivalence between the explicit closed-form Fourier EIN update and its implicit
finite-difference formulation `(uNext - uHat k) / dt = fHat k + lam k * uHat k - lam k * uNext`
for `0 < dt` and `0 ≤ lam k`. -/
theorem einStepFourier_iff_implicit {N : ℕ} {dt : ℝ} (hdt : 0 < dt) {lam : ZMod N → ℝ}
    {k : ZMod N} (hlam : 0 ≤ lam k) {uHat fHat : ZMod N → ℂ} {uNext : ℂ} :
    uNext = einStepFourier dt lam uHat fHat k ↔
      (uNext - uHat k) / (dt : ℂ) =
        fHat k + (lam k : ℂ) * uHat k - (lam k : ℂ) * uNext := by
  have hdt0 : (dt : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdt.ne'
  have hden : ((dt⁻¹ : ℂ) + (lam k : ℂ)) ≠ 0 := ofReal_inv_add_ne_zero hdt hlam
  have hmul : (dt : ℂ) * ((dt⁻¹ : ℂ) + (lam k : ℂ)) = 1 + (dt : ℂ) * (lam k : ℂ) := by
    rw [mul_add, mul_inv_cancel₀ hdt0]
  have h1lam : 1 + (dt : ℂ) * (lam k : ℂ) ≠ 0 := by
    rw [← hmul]
    exact mul_ne_zero hdt0 hden
  rw [einStepFourier_apply]
  constructor
  · rintro rfl
    field_simp [hdt0, hden, h1lam]
    ring
  · intro himp
    have h1 : uNext - uHat k =
        (fHat k + (lam k : ℂ) * uHat k - (lam k : ℂ) * uNext) * (dt : ℂ) :=
      (div_eq_iff hdt0).mp himp
    have h2 : (dt : ℂ) * ((dt⁻¹ : ℂ) + (lam k : ℂ)) * (uNext - uHat k) =
        (dt : ℂ) * fHat k := by
      rw [hmul]
      linear_combination h1
    have h3 : ((dt⁻¹ : ℂ) + (lam k : ℂ)) * (uNext - uHat k) = fHat k :=
      mul_left_cancel₀ hdt0 (by linear_combination h2)
    have h4 : uNext - uHat k = fHat k / ((dt⁻¹ : ℂ) + (lam k : ℂ)) :=
      (eq_div_iff hden).mpr (by linear_combination h3)
    linear_combination h4

/-- Diagonal Fourier multiplier operator on `ZMod N` with real spectrum `lam`, representing `-𝓓`
where `𝓓` is the dissipative stabilization operator of symbol `-lam(k)`. -/
noncomputable def fourierMultiplierOp {N : ℕ} [NeZero N] (lam : ZMod N → ℝ) (u : ZMod N → ℂ) :
    ZMod N → ℂ :=
  ZMod.dft.symm (fun k ↦ (lam k : ℂ) * ZMod.dft u k)

@[simp]
theorem dft_fourierMultiplierOp {N : ℕ} [NeZero N] (lam : ZMod N → ℝ) (u : ZMod N → ℂ)
    (k : ZMod N) :
    ZMod.dft (fourierMultiplierOp lam u) k = (lam k : ℂ) * ZMod.dft u k := by
  unfold fourierMultiplierOp
  simp

/-- One physical-space EIN time step on a periodic grid `ZMod N`, computed by applying the
Fourier-space EIN update and inverting the discrete Fourier transform. -/
noncomputable def einStepPhysical {N : ℕ} [NeZero N] (dt : ℝ) (lam : ZMod N → ℝ)
    (u f : ZMod N → ℂ) : ZMod N → ℂ :=
  ZMod.dft.symm (einStepFourier dt lam (ZMod.dft u) (ZMod.dft f))

@[simp]
theorem dft_einStepPhysical {N : ℕ} [NeZero N] (dt : ℝ) (lam : ZMod N → ℝ) (u f : ZMod N → ℂ) :
    ZMod.dft (einStepPhysical dt lam u f) = einStepFourier dt lam (ZMod.dft u) (ZMod.dft f) := by
  unfold einStepPhysical
  exact ZMod.dft.apply_symm_apply _

/-- With zero damping (`lam = 0`), the physical-space EIN step reduces to forward Euler. -/
theorem einStepPhysical_zero_lam {N : ℕ} [NeZero N] (dt : ℝ)
    (u f : ZMod N → ℂ) (j : ZMod N) :
    einStepPhysical dt 0 u f j = u j + (dt : ℂ) * f j := by
  have hfun : einStepFourier dt 0 (ZMod.dft u) (ZMod.dft f) =
      ZMod.dft u + (dt : ℂ) • ZMod.dft f := by
    ext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, einStepFourier_zero_lam]
  unfold einStepPhysical
  rw [hfun, map_add, map_smul, ZMod.dft.symm_apply_apply, ZMod.dft.symm_apply_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- Physical-space implicit EIN equation `(u^{n+1}_j - u^n_j) / dt = f_j - 𝓓_j[u^n] + 𝓓_j[u^{n+1}]`
with `𝓓 = -fourierMultiplierOp lam`. -/
theorem einStepPhysical_implicit_eq {N : ℕ} [NeZero N] {dt : ℝ} (hdt : 0 < dt)
    {lam : ZMod N → ℝ} (hlam : ∀ k, 0 ≤ lam k) (u f : ZMod N → ℂ) (j : ZMod N) :
    (einStepPhysical dt lam u f j - u j) / (dt : ℂ) =
      f j + fourierMultiplierOp lam u j -
        fourierMultiplierOp lam (einStepPhysical dt lam u f) j := by
  set uNext := einStepPhysical dt lam u f
  have hdft : ∀ k, (ZMod.dft uNext k - ZMod.dft u k) / (dt : ℂ) =
      ZMod.dft f k + (lam k : ℂ) * ZMod.dft u k - (lam k : ℂ) * ZMod.dft uNext k := by
    intro k
    refine (einStepFourier_iff_implicit hdt (hlam k)).mp ?_
    exact congr_fun (dft_einStepPhysical dt lam u f) k
  have hfreq : (fun k ↦ (ZMod.dft uNext k - ZMod.dft u k) / (dt : ℂ)) =
      (fun k ↦ ZMod.dft f k + (lam k : ℂ) * ZMod.dft u k - (lam k : ℂ) * ZMod.dft uNext k) :=
    funext hdft
  have hinv := congr_fun (congr_arg ZMod.dft.symm hfreq) j
  have hsub : ZMod.dft.symm (fun k ↦ (ZMod.dft uNext k - ZMod.dft u k) / (dt : ℂ)) j =
      (uNext j - u j) / (dt : ℂ) := by
    have hfun : (fun k ↦ (ZMod.dft uNext k - ZMod.dft u k) / (dt : ℂ)) =
        (dt : ℂ)⁻¹ • (ZMod.dft uNext - ZMod.dft u) := by
      ext k
      simp [div_eq_inv_mul]
    rw [hfun, map_smul, map_sub, ZMod.dft.symm_apply_apply, ZMod.dft.symm_apply_apply]
    simp [div_eq_inv_mul]
  have hrhs : ZMod.dft.symm (fun k ↦
      ZMod.dft f k + (lam k : ℂ) * ZMod.dft u k - (lam k : ℂ) * ZMod.dft uNext k) j =
      f j + fourierMultiplierOp lam u j - fourierMultiplierOp lam uNext j := by
    have hfun : (fun k ↦ ZMod.dft f k + (lam k : ℂ) * ZMod.dft u k -
        (lam k : ℂ) * ZMod.dft uNext k) =
        ZMod.dft f + (fun k ↦ (lam k : ℂ) * ZMod.dft u k) -
          (fun k ↦ (lam k : ℂ) * ZMod.dft uNext k) := by
      ext k
      rfl
    rw [hfun, map_sub, map_add, ZMod.dft.symm_apply_apply]
    rfl
  exact hsub.symm.trans (hinv.trans hrhs)

end FourierAndPhysical

section Richardson

/-- Second-order Richardson extrapolation `2 u₂ - u₁` combining a full step `u₁` of size `dt` and
two half-steps `u₂` of size `dt / 2`. -/
public noncomputable abbrev richardsonExtrap {α : Type*} [AddCommGroup α] [Module ℝ α]
    (u1 u2 : α) : α :=
  NumericalAnalysis.richardsonExtrap 1 u2 u1

/-- Richardson error estimator `u₁ - u₂` measuring the discrepancy between one full step `u₁` and
two half-steps `u₂`. -/
public abbrev richardsonError {α : Type*} [AddCommGroup α] (u1 u2 : α) : α :=
  NumericalAnalysis.richardsonError u1 u2

theorem richardsonExtrap_real (u1 u2 : ℝ) : richardsonExtrap u1 u2 = 2 * u2 - u1 := by
  rw [richardsonExtrap, NumericalAnalysis.richardsonExtrap_def]
  norm_num

theorem richardsonError_real (u1 u2 : ℝ) : richardsonError u1 u2 = u1 - u2 :=
  NumericalAnalysis.richardsonError_real u1 u2

/-- If one full step `u₁` and two half-steps `u₂` admit second-order asymptotic expansions
`uExact + dt² • c₂ + O(dt³)` and `uExact + (dt² / 2) • c₂ + O(dt³)`, then `richardsonExtrap u₁ u₂`
cancels the `O(dt²)` term to achieve `O(dt³)` accuracy and `richardsonError u₁ u₂` estimates the
leading local error `(dt² / 2) • c₂` up to `O(dt³)`. -/
theorem richardsonExtrap_error_order {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {u1 u2 uExact c2 : α} {dt C1 C2 : ℝ} (hdt : 0 ≤ dt)
    (h1 : ‖u1 - (uExact + dt ^ 2 • c2)‖ ≤ C1 * dt ^ 3)
    (h2 : ‖u2 - (uExact + (dt ^ 2 / 2) • c2)‖ ≤ C2 * dt ^ 3) :
    ‖richardsonExtrap u1 u2 - uExact‖ ≤ (2 * C2 + C1) * dt ^ 3 ∧
      ‖richardsonError u1 u2 - ((1 / 2 : ℝ) * dt ^ 2) • c2‖ ≤ (C1 + C2) * dt ^ 3 :=
  NumericalAnalysis.richardsonExtrap_one_error_order hdt h1 h2

/-- One second-order Richardson-extrapolated physical-space EIN step for an autonomous operator
`f`, combining one full step of size `dt` with two half-steps of size `dt / 2`. -/
noncomputable def einStepPhysicalRichardson {N : ℕ} [NeZero N] (dt : ℝ) (lam : ZMod N → ℝ)
    (f : (ZMod N → ℂ) → (ZMod N → ℂ)) (u : ZMod N → ℂ) : ZMod N → ℂ :=
  let u1 := einStepPhysical dt lam u (f u)
  let uHalf := einStepPhysical (dt / 2) lam u (f u)
  let u2 := einStepPhysical (dt / 2) lam uHalf (f uHalf)
  richardsonExtrap u1 u2

end Richardson

section LinearStability

/-- First-order frozen-coefficient amplification factor `1 - e / (dt⁻¹ + lam)` for eigenvalue `e`
and damping coefficient `lam`. -/
public noncomputable abbrev einAmp1 (dt e lam : ℝ) : ℝ :=
  NumericalAnalysis.einAmp1 dt e lam

/-- Amplification factor `(einAmp1 (dt / 2) e lam) ^ 2` of two consecutive half-steps of size
`dt / 2`. -/
public noncomputable abbrev einAmpHalf (dt e lam : ℝ) : ℝ :=
  NumericalAnalysis.einAmpHalf dt e lam

/-- Second-order Richardson-extrapolated frozen-coefficient amplification factor
`2 * einAmpHalf dt e lam - einAmp1 dt e lam`. -/
public noncomputable abbrev einAmpRichardson (dt e lam : ℝ) : ℝ :=
  NumericalAnalysis.einAmpRichardson dt e lam

/-- Under frozen-coefficient linearization `fHat k = -e * uHat k`, one Fourier EIN step multiplies
mode `k` by `einAmp1 dt e (lam k)`. -/
theorem einStepFourier_linear {N : ℕ} (dt e : ℝ) (lam : ZMod N → ℝ) (uHat : ZMod N → ℂ)
    (k : ZMod N) :
    einStepFourier dt lam uHat (fun m ↦ -(e : ℂ) * uHat m) k =
      (einAmp1 dt e (lam k) : ℂ) * uHat k := by
  simp only [einStepFourier_apply, NumericalAnalysis.einAmp1_apply, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_inv]
  ring

/-- Rational form `(1 + dt * (lam - e)) / (1 + dt * lam)` of `einAmp1` for `0 < dt` and
`0 ≤ lam`. -/
theorem einAmp1_eq {dt e lam : ℝ} (hdt : 0 < dt) (hlam : 0 ≤ lam) :
    einAmp1 dt e lam = (1 + dt * (lam - e)) / (1 + dt * lam) :=
  NumericalAnalysis.einAmp1_eq hdt.ne' (by positivity)

/-- Rational form `((2 + dt * (lam - e)) / (2 + dt * lam)) ^ 2` of `einAmpHalf` for `0 < dt` and
`0 ≤ lam`. -/
theorem einAmpHalf_eq {dt e lam : ℝ} (hdt : 0 < dt) (hlam : 0 ≤ lam) :
    einAmpHalf dt e lam = ((2 + dt * (lam - e)) / (2 + dt * lam)) ^ 2 := by
  rw [einAmpHalf, NumericalAnalysis.einAmpHalf_eq hdt.ne' (by positivity)]
  congr 1
  have hden : 2 + dt * lam ≠ 0 := by positivity
  field_simp [hden]

/-- Rational form of `einAmpRichardson` for `0 < dt` and `0 ≤ lam`. -/
theorem einAmpRichardson_eq {dt e lam : ℝ} (hdt : 0 < dt) (hlam : 0 ≤ lam) :
    einAmpRichardson dt e lam =
      2 * ((2 + dt * (lam - e)) / (2 + dt * lam)) ^ 2 -
        (1 + dt * (lam - e)) / (1 + dt * lam) := by
  rw [einAmpRichardson, NumericalAnalysis.einAmpRichardson_eq]
  change 2 * einAmpHalf dt e lam - einAmp1 dt e lam = _
  rw [einAmpHalf_eq hdt hlam, einAmp1_eq hdt hlam]

/-- Exact fixed-step stability characterization for first-order EIN: for `0 < dt`, `0 < e`, and
`0 ≤ lam`, `|einAmp1 dt e lam| < 1 ↔ e / 2 - dt⁻¹ < lam`. -/
theorem abs_einAmp1_lt_one_iff_fixed_dt {dt e lam : ℝ} (hdt : 0 < dt) (he : 0 < e)
    (hlam : 0 ≤ lam) :
    |einAmp1 dt e lam| < 1 ↔ e / 2 - dt⁻¹ < lam :=
  NumericalAnalysis.abs_einAmp1_lt_one_iff_fixed_dt hdt he hlam

/-- If `e / 2 ≤ lam` (with `0 < e`), first-order EIN satisfies `|einAmp1 dt e lam| < 1` for every
time step `dt > 0`. -/
theorem abs_einAmp1_lt_one_of_ge {dt e lam : ℝ} (hdt : 0 < dt) (he : 0 < e)
    (hlam : e / 2 ≤ lam) :
    |einAmp1 dt e lam| < 1 :=
  NumericalAnalysis.abs_einAmp1_lt_one_of_ge hdt he hlam

/-- Strict inequality version of `abs_einAmp1_lt_one_of_ge` for `e / 2 < lam`. -/
theorem abs_einAmp1_lt_one_of_gt {dt e lam : ℝ} (hdt : 0 < dt) (he : 0 < e)
    (hlam : e / 2 < lam) :
    |einAmp1 dt e lam| < 1 :=
  NumericalAnalysis.abs_einAmp1_lt_one_of_ge hdt he hlam.le

/-- Large-`dt` limit of the first-order amplification factor: for `0 < lam`, `einAmp1 dt e lam`
converges to `1 - e / lam` as `dt → ∞`. -/
theorem einAmp1_large_dt_limit {e lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun dt ↦ einAmp1 dt e lam) atTop (nhds (1 - e / lam)) := by
  have h1 : Tendsto (fun dt : ℝ ↦ dt⁻¹ + lam) atTop (nhds (0 + lam)) :=
    tendsto_inv_atTop_zero.add tendsto_const_nhds
  rw [zero_add] at h1
  exact tendsto_const_nhds.sub (tendsto_const_nhds.div h1 hlam.ne')

/-- First-order EIN is unconditionally stable across all `dt > 0` if and only if `e / 2 ≤ lam`. -/
theorem unconditional_abs_einAmp1_lt_one_iff {e lam : ℝ} (he : 0 < e) (hlam : 0 ≤ lam) :
    (∀ dt : ℝ, 0 < dt → |einAmp1 dt e lam| < 1) ↔ e / 2 ≤ lam :=
  NumericalAnalysis.unconditional_abs_einAmp1_lt_one_iff he hlam

/-- Second-order Richardson EIN unconditional stability (`(2 / 3) * e ≤ lam`): for all `0 < dt`
and `0 < e`, if `(2 / 3 : ℝ) * e ≤ lam` then `|einAmpRichardson dt e lam| < 1`. -/
theorem abs_einAmpRichardson_lt_one_of_ge {dt e lam : ℝ} (hdt : 0 < dt) (he : 0 < e)
    (hlam : (2 / 3 : ℝ) * e ≤ lam) :
    |einAmpRichardson dt e lam| < 1 :=
  NumericalAnalysis.abs_einAmpRichardson_lt_one_of_ge hdt he hlam

/-- Second-order Richardson EIN unconditional stability (`(2 / 3) * e < lam`): for all `0 < dt`
and `0 < e`, if `(2 / 3 : ℝ) * e < lam` then `|einAmpRichardson dt e lam| < 1`. -/
theorem abs_einAmpRichardson_lt_one_of_gt {dt e lam : ℝ} (hdt : 0 < dt) (he : 0 < e)
    (hlam : (2 / 3 : ℝ) * e < lam) :
    |einAmpRichardson dt e lam| < 1 :=
  NumericalAnalysis.abs_einAmpRichardson_lt_one_of_ge hdt he hlam.le

/-- Large-`dt` limit of the Richardson amplification factor: for `0 < lam`,
`einAmpRichardson dt e lam` converges to `(1 - e / lam) * (1 - 2 * e / lam)` as `dt → ∞`. -/
theorem einAmpRichardson_large_dt_limit {e lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun dt ↦ einAmpRichardson dt e lam) atTop
      (nhds ((1 - e / lam) * (1 - 2 * e / lam))) :=
  NumericalAnalysis.einAmpRichardson_large_dt_limit hlam

/-- At the critical threshold `lam = (2 / 3) * e`, the large-`dt` asymptotic amplification factor
`(1 - e / lam) * (1 - 2 * e / lam)` equals `1`. -/
theorem einAmpRichardson_limit_at_threshold {e : ℝ} (he : e ≠ 0) :
    (1 - e / ((2 / 3 : ℝ) * e)) * (1 - 2 * e / ((2 / 3 : ℝ) * e)) = 1 := by
  field_simp [he]
  ring

/-- Second-order Richardson EIN is unconditionally stable across all `dt > 0` if and only if
`(2 / 3) * e ≤ lam`. -/
theorem unconditional_abs_einAmpRichardson_lt_one_iff {e lam : ℝ} (he : 0 < e) (hlam : 0 < lam) :
    (∀ dt : ℝ, 0 < dt → |einAmpRichardson dt e lam| < 1) ↔ (2 / 3 : ℝ) * e ≤ lam :=
  NumericalAnalysis.unconditional_abs_einAmpRichardson_lt_one_iff he hlam

end LinearStability

section ExplicitThreshold

/-- At `lam = 0`, the first-order EIN amplification factor reduces to the forward Euler factor
`1 - e * dt`. -/
theorem einAmp1_zero {dt e : ℝ} (hdt : 0 < dt) : einAmp1 dt e 0 = 1 - e * dt := by
  rw [einAmp1, NumericalAnalysis.einAmp1_eq hdt.ne' (by norm_num)]
  ring

/-- At `lam = 0`, the second-order Richardson EIN amplification factor reduces to the explicit
two-stage Runge-Kutta polynomial `1 - e * dt + (e * dt) ^ 2 / 2`. -/
theorem einAmpRichardson_zero {dt e : ℝ} (hdt : 0 < dt) :
    einAmpRichardson dt e 0 = 1 - e * dt + (e * dt) ^ 2 / 2 := by
  rw [einAmpRichardson, NumericalAnalysis.einAmpRichardson_eq, NumericalAnalysis.einAmpHalf_apply]
  change 2 * (einAmp1 (dt / 2) e 0) ^ 2 - einAmp1 dt e 0 = _
  rw [einAmp1_zero (half_pos hdt), einAmp1_zero hdt]
  ring

/-- Explicit stability threshold (`lam = 0`) for first-order EIN: for `0 < dt` and `0 < e`,
`|einAmp1 dt e 0| < 1 ↔ e < 2 / dt`. -/
theorem abs_einAmp1_zero_lt_one_iff {dt e : ℝ} (hdt : 0 < dt) (he : 0 < e) :
    |einAmp1 dt e 0| < 1 ↔ e < 2 / dt :=
  NumericalAnalysis.abs_einAmp1_zero_lt_one_iff hdt he

/-- Explicit stability threshold (`lam = 0`) for second-order Richardson EIN: for `0 < dt` and
`0 < e`, `|einAmpRichardson dt e 0| < 1 ↔ e < 2 / dt`. -/
theorem abs_einAmpRichardson_zero_lt_one_iff {dt e : ℝ} (hdt : 0 < dt) (he : 0 < e) :
    |einAmpRichardson dt e 0| < 1 ↔ e < 2 / dt :=
  NumericalAnalysis.abs_einAmpRichardson_zero_lt_one_iff hdt he

end ExplicitThreshold

section TruncationError

/-- Exact algebraic local truncation error identity for `einAmpRichardson dt e lam` relative to
`1 - e * dt + (e * dt) ^ 2 / 2` (for `0 < dt` and `0 ≤ lam`), exhibiting exact `O(dt^2)`
cancellation and an `O(lam * dt^3)` splitting residual. -/
theorem einAmpRichardson_truncation_identity {dt e lam : ℝ} (hdt : 0 < dt) (hlam : 0 ≤ lam) :
    einAmpRichardson dt e lam - (1 - e * dt + (e * dt) ^ 2 / 2) =
      lam * e * (2 * lam * (2 + lam * dt) - e * (1 + lam * dt) * (4 + lam * dt)) * dt ^ 3 /
        (2 * (1 + lam * dt) * (2 + lam * dt) ^ 2) := by
  rw [NumericalAnalysis.einAmpRichardson_truncation_identity hdt.ne' (by positivity)
    (by positivity)]
  have hden : 2 + lam * dt ≠ 0 := by positivity
  field_simp [hden]
  ring

/-- Explicit `O(lam * dt^3)` local truncation error bound for `einAmpRichardson dt e lam` when
`0 < dt`, `0 ≤ lam`, and `0 ≤ e`. -/
theorem abs_einAmpRichardson_sub_taylor2_le {dt e lam : ℝ} (hdt : 0 < dt) (hlam : 0 ≤ lam)
    (he : 0 ≤ e) :
    |einAmpRichardson dt e lam - (1 - e * dt + (e * dt) ^ 2 / 2)| ≤
      lam * e * (2 * lam * (2 + lam * dt) + e * (1 + lam * dt) * (4 + lam * dt)) / 8 *
        dt ^ 3 := by
  rw [einAmpRichardson_truncation_identity hdt hlam, abs_div]
  have hden_pos : 0 < 2 * (1 + lam * dt) * (2 + lam * dt) ^ 2 := by positivity
  have hden_ge : 8 ≤ 2 * (1 + lam * dt) * (2 + lam * dt) ^ 2 := by
    have h1 : 1 ≤ 1 + lam * dt := by nlinarith
    have h2 : 4 ≤ (2 + lam * dt) ^ 2 := by nlinarith
    nlinarith
  rw [abs_of_pos hden_pos]
  have hnum_abs :
      |lam * e * (2 * lam * (2 + lam * dt) - e * (1 + lam * dt) * (4 + lam * dt)) * dt ^ 3| ≤
        lam * e * (2 * lam * (2 + lam * dt) + e * (1 + lam * dt) * (4 + lam * dt)) * dt ^ 3 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ lam * e),
      abs_of_nonneg (by positivity : 0 ≤ dt ^ 3)]
    have habs_diff :
        |2 * lam * (2 + lam * dt) - e * (1 + lam * dt) * (4 + lam * dt)| ≤
          2 * lam * (2 + lam * dt) + e * (1 + lam * dt) * (4 + lam * dt) :=
      (abs_sub _ _).trans (by
        rw [abs_of_nonneg (by positivity : 0 ≤ 2 * lam * (2 + lam * dt)),
          abs_of_nonneg (by positivity : 0 ≤ e * (1 + lam * dt) * (4 + lam * dt))])
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left habs_diff (by positivity)) (by positivity)
  calc
    |lam * e * (2 * lam * (2 + lam * dt) - e * (1 + lam * dt) * (4 + lam * dt)) * dt ^ 3| /
        (2 * (1 + lam * dt) * (2 + lam * dt) ^ 2)
        ≤ (lam * e * (2 * lam * (2 + lam * dt) + e * (1 + lam * dt) * (4 + lam * dt)) * dt ^ 3) /
            8 :=
          div_le_div₀ (by positivity) hnum_abs (by norm_num) hden_ge
    _ = lam * e * (2 * lam * (2 + lam * dt) + e * (1 + lam * dt) * (4 + lam * dt)) / 8 *
          dt ^ 3 := by ring

/-- Uniform cubic local truncation error bound
`|einAmpRichardson dt e lam - (1 - e * dt + (e * dt) ^ 2 / 2)| ≤ 2 * e * lam * (e + lam) * dt ^ 3`
for all `0 < dt`, `0 ≤ e`, and `0 ≤ lam`. -/
theorem abs_einAmpRichardson_sub_taylor2_le_uniform {dt e lam : ℝ} (hdt : 0 < dt) (he : 0 ≤ e)
    (hlam : 0 ≤ lam) :
    |einAmpRichardson dt e lam - (1 - e * dt + (e * dt) ^ 2 / 2)| ≤
      2 * e * lam * (e + lam) * dt ^ 3 :=
  NumericalAnalysis.abs_einAmpRichardson_sub_taylor2_le hdt he hlam

/-- Second-order accuracy of `einAmpRichardson dt e lam` relative to the exact exponential
amplification factor `Real.exp (-e * dt)` as `dt → 0` (`dt ≠ 0`), showing `O(dt^3)` local error. -/
theorem einAmpRichardson_sub_exp_isBigO (e lam : ℝ) :
    (fun dt ↦ einAmpRichardson dt e lam - Real.exp (-e * dt)) =O[nhdsWithin 0 {0}ᶜ] (· ^ 3) := by
  by_cases he : e = 0
  · subst he
    refine (isBigO_zero (fun dt : ℝ ↦ dt ^ 3) (nhdsWithin (0 : ℝ) {0}ᶜ)).congr' ?_
      EventuallyEq.rfl
    filter_upwards with dt
    simp [NumericalAnalysis.einAmpRichardson_apply, NumericalAnalysis.einAmpHalf_apply,
      NumericalAnalysis.einAmp1_apply]
  · obtain ⟨r, rfl⟩ : ∃ r : ℝ, lam = r * e := ⟨lam / e, (div_mul_cancel₀ lam he).symm⟩
    have hord := (NumericalAnalysis.hasExpOrder_iff.mp
      (NumericalAnalysis.hasExpOrder_einStabilityAmpRichardson r)).comp_tendsto
      ((continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero (-e)))
    have hpow : (fun dt : ℝ ↦ (-e * dt) ^ 3) =O[nhds 0] (· ^ 3) := by
      refine IsBigO.of_bound (|e| ^ 3) (Eventually.of_forall fun dt ↦ ?_)
      simp only [Real.norm_eq_abs, abs_pow, abs_mul, abs_neg]
      rw [mul_pow]
    have hstab : (fun dt : ℝ ↦
        NumericalAnalysis.einStabilityAmpRichardson r (-e * dt) - Real.exp (-e * dt))
        =O[nhdsWithin 0 {0}ᶜ] (· ^ 3) :=
      (hord.trans hpow).mono nhdsWithin_le_nhds
    refine hstab.congr' ?_ EventuallyEq.rfl
    have hden1 : ContinuousAt (fun dt : ℝ ↦ 1 + r * e * dt) 0 := by fun_prop
    have hden2 : ContinuousAt (fun dt : ℝ ↦ 1 + (r * e / 2) * dt) 0 := by fun_prop
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (hden1.eventually_ne (by norm_num : (1 + r * e * 0 : ℝ) ≠ 0)),
      nhdsWithin_le_nhds (hden2.eventually_ne (by norm_num : (1 + (r * e / 2) * 0 : ℝ) ≠ 0))]
      with dt hdt0 h1 h2
    have h2' : 2 + r * e * dt ≠ 0 := by
      intro h0
      apply h2
      linarith
    have h1' : 1 + dt * (r * e) ≠ 0 := by
      convert h1 using 1
      ring
    have h2'' : 1 + dt / 2 * (r * e) ≠ 0 := by
      convert h2 using 1
      ring
    simp only [NumericalAnalysis.einStabilityAmpRichardson_apply,
      NumericalAnalysis.einStabilityAmp1_apply, NumericalAnalysis.einAmpRichardson_apply,
      NumericalAnalysis.einAmpHalf_apply, NumericalAnalysis.richardsonExtrap_def, smul_eq_mul]
    rw [NumericalAnalysis.einAmp1_eq hdt0 h1',
      NumericalAnalysis.einAmp1_eq (div_ne_zero hdt0 two_ne_zero) h2'']
    field_simp [h1, h2', h1', h2'']
    ring

end TruncationError

end Papers.arxiv_2207_10646
