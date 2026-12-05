module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Capaldo, Paul Mella, "Damping
   analysis of Floating Offshore Wind Turbine (FOWT): a new control strategy reducing the
   platform vibrations", arXiv:2211.10362 (v1), https://arxiv.org/abs/2211.10362. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_10362.StateSpace
public import Papers.arxiv_2211_10362.NonMinimumPhaseZeros
public import Papers.arxiv_2211_10362.DampingAnalysis

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Platform Artificial Damping ($\zeta_{\mathrm{plt}}$-Fixed Strategy)

This module formalizes Section 1.5 (`Ptfm`, `main.tex:850-930`) and the analytical
frequency-domain identities of Section 2 (`main.tex:969-972, 1080`) of Capaldo and Mella
(`arXiv:2211.10362v1`) using only standard Lean axioms:

- **$\zeta_{\mathrm{plt}}$-fixed strategy** (`k_b_strategy`, `main.tex:856-859`): natural platform
  damping `zetaPltNatural`, imposed-damping gain `zetaFixedKBeta`, controller constructor
  `zetaFixedController`, exact equivalence `zetaPlt_eq_iff_kBeta_eq_zetaFixed`, and invariance of
  the platform natural frequency $\nu_{\mathrm{plt}}$.
- **ROSCO first-order decoupling gain and Erratum 4 sign analysis** (`main.tex:861-865, 1127,
  1237`): `roscoDecouplingKBeta`, vanishing of $A_{2,4}$ and characteristic-polynomial decoupling,
  exact sign theorems `zetaFixedKBeta_pos` and `roscoDecouplingKBeta_neg`, and concrete baseline
  counterexamples `zetaFixedKBeta_table1Baseline_pos_counterexample` and
  `roscoDecouplingKBeta_table1Baseline_neg_counterexample`.
- **Second-order low-pass filter amplitude, quality factor, and $I_{\mathrm{damped}}$**
  (`main.tex:869-888, 971, 1080`): `lowPassNormalized`, `norm_sq_lowPassNormalized`, strict
  monotonicity in $\zeta$, resonance quality factor $Q = 1 / (2\zeta)$ (including $Q = 5$ at
  $\zeta = 0.1$ and $Q = 2$ at $\zeta = 0.25$), under-damped peak amplitude, connection to
  `platformTransferMatrix`, and the damped frequency band $I_{\mathrm{damped}}$.
- **First-order effect on rotor dynamics** (`main.tex:891-929`): zero-input rotor equation
  `firstOrderRotorODE`, explicit coupling entry `couplingA24`, above-rated sign inequalities,
  and strict positivity of $\frac{\partial}{\partial \zeta_{\mathrm{plt}}} |A_{2,4}|$ (including
  both the $k_{\tau_g} = 0$ specialization and the Stockhouse generator-torque regime).
-/

public section

namespace Papers.arxiv_2211_10362

open scoped Polynomial
open Matrix Polynomial Set

/-! ## The $\zeta_{\mathrm{plt}}$-Fixed Damping Strategy -/

/-- Natural (uncompensated) platform pitch damping ratio
$\zeta_{\mathrm{plt,natural}} = \frac{1}{2\sqrt{K_t J_t}}(D_t + h_t^2 \partial_v F_a)$. -/
noncomputable def zetaPltNatural (p : FowtLinearization) : ℝ :=
  (1 / (2 * Real.sqrt (p.Kt * p.Jt))) * (p.Dt + p.ht ^ 2 * p.dFaV)

/-- Definitional equation for `zetaPltNatural`. -/
lemma zetaPltNatural_def (p : FowtLinearization) :
    zetaPltNatural p = (1 / (2 * Real.sqrt (p.Kt * p.Jt))) * (p.Dt + p.ht ^ 2 * p.dFaV) := by
  rfl

/-- Without platform pitch-velocity compensation ($k_\beta = 0$), the decoupled platform damping
ratio coincides with `zetaPltNatural`. -/
theorem zetaPlt_reference_eq_natural (p : FowtLinearization) (kP kI : ℝ) :
    zetaPlt p (PitchController.reference kP kI) = zetaPltNatural p := by
  rw [zetaPlt_def, zetaPltNatural_def, PitchController.reference_kBeta]
  ring

/-- Platform pitch-velocity blade-pitch gain $k_\beta$ imposing a target platform damping ratio
$\zeta_{\mathrm{plt}}$. -/
noncomputable def zetaFixedKBeta (p : FowtLinearization) (zetaTarget : ℝ) : ℝ :=
  (1 / (p.ht * p.dFaBeta)) *
    (p.Dt + p.ht ^ 2 * p.dFaV - 2 * Real.sqrt (p.Kt * p.Jt) * zetaTarget)

/-- Definitional equation for `zetaFixedKBeta`. -/
lemma zetaFixedKBeta_def (p : FowtLinearization) (zetaTarget : ℝ) :
    zetaFixedKBeta p zetaTarget =
      (1 / (p.ht * p.dFaBeta)) *
        (p.Dt + p.ht ^ 2 * p.dFaV - 2 * Real.sqrt (p.Kt * p.Jt) * zetaTarget) := by
  rfl

/-- Controller obtained by setting $k_\beta$ to `zetaFixedKBeta p zetaTarget`. -/
noncomputable def zetaFixedController (p : FowtLinearization)
    (kP kI kTaug zetaTarget : ℝ) : PitchController :=
  ⟨kP, kI, zetaFixedKBeta p zetaTarget, kTaug⟩

/-- Proportional-gain projection of `zetaFixedController`. -/
@[simp]
lemma zetaFixedController_kP (p : FowtLinearization) (kP kI kTaug zetaTarget : ℝ) :
    (zetaFixedController p kP kI kTaug zetaTarget).kP = kP := by
  rfl

/-- Integral-gain projection of `zetaFixedController`. -/
@[simp]
lemma zetaFixedController_kI (p : FowtLinearization) (kP kI kTaug zetaTarget : ℝ) :
    (zetaFixedController p kP kI kTaug zetaTarget).kI = kI := by
  rfl

/-- Platform-pitch blade-pitch gain projection of `zetaFixedController`. -/
@[simp]
lemma zetaFixedController_kBeta (p : FowtLinearization) (kP kI kTaug zetaTarget : ℝ) :
    (zetaFixedController p kP kI kTaug zetaTarget).kBeta = zetaFixedKBeta p zetaTarget := by
  rfl

/-- Generator-torque gain projection of `zetaFixedController`. -/
@[simp]
lemma zetaFixedController_kTaug (p : FowtLinearization) (kP kI kTaug zetaTarget : ℝ) :
    (zetaFixedController p kP kI kTaug zetaTarget).kTaug = kTaug := by
  rfl

private lemma sqrt_Kt_Jt_pos {p : FowtLinearization} (hp : p.IsPhysical) :
    0 < Real.sqrt (p.Kt * p.Jt) := by
  rw [FowtLinearization.isPhysical_iff] at hp
  rcases hp with ⟨-, -, hJt, -, hKt, -⟩
  exact Real.sqrt_pos.mpr (mul_pos hKt hJt)

/-- Exact characterization of the gain $k_\beta$ achieving a target decoupled platform damping
ratio $\zeta_{\mathrm{plt}} = \zeta^*$. -/
theorem zetaPlt_eq_iff_kBeta_eq_zetaFixed (p : FowtLinearization) (K : PitchController)
    (zetaTarget : ℝ) (hp : p.IsPhysical) (hdFaBeta : p.dFaBeta ≠ 0) :
    zetaPlt p K = zetaTarget ↔ K.kBeta = zetaFixedKBeta p zetaTarget := by
  have hsqrt : Real.sqrt (p.Kt * p.Jt) ≠ 0 := ne_of_gt (sqrt_Kt_Jt_pos hp)
  have hht : p.ht ≠ 0 := ne_of_gt ((FowtLinearization.isPhysical_iff p).mp hp).2.2.2.2.2
  rw [zetaPlt_def, zetaFixedKBeta_def]
  constructor
  · intro h
    have hmul : p.Dt + p.ht ^ 2 * p.dFaV - K.kBeta * p.ht * p.dFaBeta =
        2 * Real.sqrt (p.Kt * p.Jt) * zetaTarget := by
      field_simp [hsqrt] at h
      linarith
    have hk : K.kBeta * (p.ht * p.dFaBeta) =
        p.Dt + p.ht ^ 2 * p.dFaV - 2 * Real.sqrt (p.Kt * p.Jt) * zetaTarget := by
      linarith
    field_simp [hht, hdFaBeta]
    linarith
  · intro hk
    rw [hk]
    field_simp [hsqrt, hht, hdFaBeta]
    ring

/-- The $\zeta_{\mathrm{plt}}$-fixed controller achieves the prescribed platform damping ratio
`zetaTarget`. -/
theorem zetaPlt_zetaFixedController (p : FowtLinearization) (kP kI kTaug zetaTarget : ℝ)
    (hp : p.IsPhysical) (hdFaBeta : p.dFaBeta ≠ 0) :
    zetaPlt p (zetaFixedController p kP kI kTaug zetaTarget) = zetaTarget := by
  rw [zetaPlt_eq_iff_kBeta_eq_zetaFixed p _ zetaTarget hp hdFaBeta, zetaFixedController_kBeta]

/-- Imposing a target platform damping ratio via `zetaFixedController` places the decoupled
platform characteristic polynomial in standard second-order form with damping `zetaTarget` while
leaving the natural angular frequency `nuPlt p` unchanged. -/
theorem chiPlt_zetaFixedController (p : FowtLinearization) (kP kI kTaug zetaTarget : ℝ)
    (hp : p.IsPhysical) (hdFaBeta : p.dFaBeta ≠ 0) :
    chiPlt p (zetaFixedController p kP kI kTaug zetaTarget) =
      X ^ 2 + C (2 * zetaTarget * nuPlt p) * X + C (nuPlt p ^ 2) := by
  rw [chiPlt_eq_standard_form p _ hp, zetaPlt_zetaFixedController p kP kI kTaug zetaTarget hp
    hdFaBeta]

/-! ## ROSCO First-Order Decoupling Gain and Sign Analysis -/

/-- First-order rotor-platform decoupling gain $k_\beta = h_t \partial_v \tau_a /
\partial_\beta \tau_a$. -/
noncomputable def roscoDecouplingKBeta (p : FowtLinearization) : ℝ :=
  p.ht * p.dTaV / p.dTaBeta

/-- Definitional equation for `roscoDecouplingKBeta`. -/
lemma roscoDecouplingKBeta_def (p : FowtLinearization) :
    roscoDecouplingKBeta p = p.ht * p.dTaV / p.dTaBeta := by
  rfl

/-- Selecting $k_\beta = h_t \partial_v \tau_a / \partial_\beta \tau_a$ with $k_{\tau_g} = 0$
annihilates the rotor-platform coupling entry $A_{2,4}$ of the closed-loop state matrix. -/
theorem closedLoopMatrix_1_3_eq_zero_of_rosco (p : FowtLinearization) (kP kI : ℝ)
    (hdTaBeta : p.dTaBeta ≠ 0) :
    closedLoopMatrix p ⟨kP, kI, roscoDecouplingKBeta p, 0⟩ 1 3 = 0 := by
  rw [closedLoopMatrix_1_3, roscoDecouplingKBeta_def]
  field_simp [hdTaBeta]
  ring

/-- With the ROSCO first-order decoupling gain and $k_{\tau_g} = 0$, the 4D closed-loop
characteristic polynomial factors identically as $\chi_{\mathrm{rot}}(s)\,\chi_{\mathrm{plt}}(s)$.
-/
theorem fowtCharPoly_decouples_of_rosco (p : FowtLinearization) (kP kI : ℝ)
    (hdTaBeta : p.dTaBeta ≠ 0) :
    fowtCharPoly p ⟨kP, kI, roscoDecouplingKBeta p, 0⟩ =
      chiRot p ⟨kP, kI, roscoDecouplingKBeta p, 0⟩ *
        chiPlt p ⟨kP, kI, roscoDecouplingKBeta p, 0⟩ := by
  refine fowtCharPoly_eq_mul_of_coupling_zero p ⟨kP, kI, roscoDecouplingKBeta p, 0⟩ ?_
  rw [roscoDecouplingKBeta_def]
  field_simp [hdTaBeta]
  ring

private lemma damping_excess_nonpos {p : FowtLinearization} {zetaTarget : ℝ}
    (hp : p.IsPhysical) (hzeta : zetaPltNatural p ≤ zetaTarget) :
    p.Dt + p.ht ^ 2 * p.dFaV - 2 * Real.sqrt (p.Kt * p.Jt) * zetaTarget ≤ 0 := by
  have hs : 0 < Real.sqrt (p.Kt * p.Jt) := sqrt_Kt_Jt_pos hp
  have h2s : 0 < 2 * Real.sqrt (p.Kt * p.Jt) := mul_pos two_pos hs
  rw [zetaPltNatural_def] at hzeta
  have hmul := mul_le_mul_of_nonneg_left hzeta (le_of_lt h2s)
  have hcancel : 2 * Real.sqrt (p.Kt * p.Jt) *
      (1 / (2 * Real.sqrt (p.Kt * p.Jt)) * (p.Dt + p.ht ^ 2 * p.dFaV)) =
      p.Dt + p.ht ^ 2 * p.dFaV := by
    field_simp [ne_of_gt hs]
  rw [hcancel] at hmul
  linarith

private lemma damping_excess_neg {p : FowtLinearization} {zetaTarget : ℝ}
    (hp : p.IsPhysical) (hzeta : zetaPltNatural p < zetaTarget) :
    p.Dt + p.ht ^ 2 * p.dFaV - 2 * Real.sqrt (p.Kt * p.Jt) * zetaTarget < 0 := by
  have hs : 0 < Real.sqrt (p.Kt * p.Jt) := sqrt_Kt_Jt_pos hp
  have h2s : 0 < 2 * Real.sqrt (p.Kt * p.Jt) := mul_pos two_pos hs
  rw [zetaPltNatural_def] at hzeta
  have hmul := mul_lt_mul_of_pos_left hzeta h2s
  have hcancel : 2 * Real.sqrt (p.Kt * p.Jt) *
      (1 / (2 * Real.sqrt (p.Kt * p.Jt)) * (p.Dt + p.ht ^ 2 * p.dFaV)) =
      p.Dt + p.ht ^ 2 * p.dFaV := by
    field_simp [ne_of_gt hs]
  rw [hcancel] at hmul
  linarith

/-- Under the model's sign conventions (`IsPhysical` and `IsAboveRated`), strictly increasing
platform damping above the natural value requires a strictly positive gain $k_\beta > 0$. -/
theorem zetaFixedKBeta_pos (p : FowtLinearization) {zetaTarget : ℝ}
    (hp : p.IsPhysical) (har : p.IsAboveRated) (hzeta : zetaPltNatural p < zetaTarget) :
    0 < zetaFixedKBeta p zetaTarget := by
  have hht : 0 < p.ht := ((FowtLinearization.isPhysical_iff p).mp hp).2.2.2.2.2
  have hdFaBeta : p.dFaBeta < 0 := ((FowtLinearization.isAboveRated_iff p).mp har).2.2.2.2.2
  have hden_neg : p.ht * p.dFaBeta < 0 := mul_neg_of_pos_of_neg hht hdFaBeta
  have hinv_neg : 1 / (p.ht * p.dFaBeta) < 0 := div_neg_of_pos_of_neg one_pos hden_neg
  rw [zetaFixedKBeta_def]
  exact mul_pos_of_neg_of_neg hinv_neg (damping_excess_neg hp hzeta)

/-- Under `IsPhysical` and `IsAboveRated`, imposing $\zeta_{\mathrm{plt}} \ge
\zeta_{\mathrm{plt,natural}}$ yields a nonnegative gain $k_\beta \ge 0$. -/
theorem zetaFixedKBeta_nonneg (p : FowtLinearization) {zetaTarget : ℝ}
    (hp : p.IsPhysical) (har : p.IsAboveRated) (hzeta : zetaPltNatural p ≤ zetaTarget) :
    0 ≤ zetaFixedKBeta p zetaTarget := by
  have hht : 0 < p.ht := ((FowtLinearization.isPhysical_iff p).mp hp).2.2.2.2.2
  have hdFaBeta : p.dFaBeta < 0 := ((FowtLinearization.isAboveRated_iff p).mp har).2.2.2.2.2
  have hden_neg : p.ht * p.dFaBeta < 0 := mul_neg_of_pos_of_neg hht hdFaBeta
  have hinv_nonpos : 1 / (p.ht * p.dFaBeta) ≤ 0 :=
    le_of_lt (div_neg_of_pos_of_neg one_pos hden_neg)
  rw [zetaFixedKBeta_def]
  exact mul_nonneg_of_nonpos_of_nonpos hinv_nonpos (damping_excess_nonpos hp hzeta)

/-- Under the model's sign conventions (`IsPhysical` and `IsAboveRated`), the ROSCO first-order
decoupling gain $k_\beta = h_t \partial_v \tau_a / \partial_\beta \tau_a$ is strictly negative. -/
theorem roscoDecouplingKBeta_neg (p : FowtLinearization)
    (hp : p.IsPhysical) (har : p.IsAboveRated) :
    roscoDecouplingKBeta p < 0 := by
  have hht : 0 < p.ht := ((FowtLinearization.isPhysical_iff p).mp hp).2.2.2.2.2
  have har' := (FowtLinearization.isAboveRated_iff p).mp har
  rw [roscoDecouplingKBeta_def]
  exact div_neg_of_pos_of_neg (mul_pos hht har'.1) har'.2.2.2.2.1

/-- Concrete baseline counterexample demonstrating that increasing damping above the natural
damping ratio produces a strictly positive $\zeta_{\mathrm{plt}}$-fixed gain $k_\beta > 0$
at `table1BaselinePoint` for $\zeta^* = 1 > \zeta_{\mathrm{plt,natural}}$. -/
theorem zetaFixedKBeta_table1Baseline_pos_counterexample :
    0 < zetaFixedKBeta table1BaselinePoint 1 := by
  obtain ⟨hp, har⟩ := table1BaselinePoint_isPhysical_and_aboveRated
  refine zetaFixedKBeta_pos table1BaselinePoint hp har ?_
  rw [zetaPltNatural_def, table1BaselinePoint_def]
  have h2s : 0 < 2 * Real.sqrt ((1450000 : ℝ) * 30000000) := by positivity
  have hlt : (100000 : ℝ) + 150 ^ 2 * 354.8 < 2 * Real.sqrt ((1450000 : ℝ) * 30000000) := by
    have hsq : ((100000 : ℝ) + 150 ^ 2 * 354.8) ^ 2 <
        (2 * Real.sqrt ((1450000 : ℝ) * 30000000)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (le_of_lt h2s) hsq
  have hdiv : ((100000 : ℝ) + 150 ^ 2 * 354.8) / (2 * Real.sqrt ((1450000 : ℝ) * 30000000)) <
      1 := (div_lt_one h2s).mpr hlt
  simpa [one_div, div_eq_inv_mul] using hdiv

/-- Concrete baseline counterexample demonstrating that the ROSCO first-order decoupling gain is
strictly negative at `table1BaselinePoint`. -/
theorem roscoDecouplingKBeta_table1Baseline_neg_counterexample :
    roscoDecouplingKBeta table1BaselinePoint < 0 := by
  obtain ⟨hp, har⟩ := table1BaselinePoint_isPhysical_and_aboveRated
  exact roscoDecouplingKBeta_neg table1BaselinePoint hp har

/-! ## Low-Pass Filter Amplitude, Quality Factor, and Damped Frequency Band -/

/-- Normalized second-order low-pass frequency response
$H(\nu; \nu_0, \zeta) = \bigl(1 - (\nu/\nu_0)^2 + 2 i \zeta (\nu/\nu_0)\bigr)^{-1}$. -/
noncomputable def lowPassNormalized (nu nu0 zeta : ℝ) : ℂ :=
  (1 - ((nu / nu0 : ℝ) : ℂ) ^ 2 + 2 * Complex.I * (zeta : ℂ) * ((nu / nu0 : ℝ) : ℂ))⁻¹

/-- Definitional equation for `lowPassNormalized`. -/
lemma lowPassNormalized_def (nu nu0 zeta : ℝ) :
    lowPassNormalized nu nu0 zeta =
      (1 - ((nu / nu0 : ℝ) : ℂ) ^ 2 + 2 * Complex.I * (zeta : ℂ) * ((nu / nu0 : ℝ) : ℂ))⁻¹ := by
  rfl

/-- Exact squared modulus of `lowPassNormalized`. -/
theorem norm_sq_lowPassNormalized (nu nu0 zeta : ℝ) :
    ‖lowPassNormalized nu nu0 zeta‖ ^ 2 =
      ((1 - (nu / nu0) ^ 2) ^ 2 + (2 * zeta * (nu / nu0)) ^ 2)⁻¹ := by
  rw [lowPassNormalized_def, norm_inv, inv_pow, Complex.sq_norm]
  congr 1
  set z : ℂ := 1 - ((nu / nu0 : ℝ) : ℂ) ^ 2 + 2 * Complex.I * (zeta : ℂ) * ((nu / nu0 : ℝ) : ℂ)
  have hre : z.re = 1 - (nu / nu0) ^ 2 := by
    simp [z, sq]
  have him : z.im = 2 * zeta * (nu / nu0) := by
    simp [z, sq]
  rw [Complex.normSq_apply, hre, him]
  ring

/-- At every strictly positive frequency $\nu > 0$ and natural frequency $\nu_0 > 0$, the
normalized low-pass filter amplitude strictly decreases as the positive damping ratio $\zeta$
increases. -/
theorem norm_lowPassNormalized_strictAnti_zeta (nu nu0 : ℝ) (hnu : 0 < nu) (hnu0 : 0 < nu0)
    {zeta1 zeta2 : ℝ} (hz1 : 0 < zeta1) (h12 : zeta1 < zeta2) :
    ‖lowPassNormalized nu nu0 zeta2‖ < ‖lowPassNormalized nu nu0 zeta1‖ := by
  have hr : 0 < nu / nu0 := div_pos hnu hnu0
  have hd1_pos : 0 < (1 - (nu / nu0) ^ 2) ^ 2 + (2 * zeta1 * (nu / nu0)) ^ 2 := by
    have h2 : 0 < (2 * zeta1 * (nu / nu0)) ^ 2 := sq_pos_of_pos (by positivity)
    linarith [sq_nonneg (1 - (nu / nu0) ^ 2)]
  have hd_lt : (1 - (nu / nu0) ^ 2) ^ 2 + (2 * zeta1 * (nu / nu0)) ^ 2 <
      (1 - (nu / nu0) ^ 2) ^ 2 + (2 * zeta2 * (nu / nu0)) ^ 2 := by
    have hmul : 2 * zeta1 * (nu / nu0) < 2 * zeta2 * (nu / nu0) := by nlinarith
    have hpos1 : 0 < 2 * zeta1 * (nu / nu0) := by positivity
    nlinarith
  have hsq : ‖lowPassNormalized nu nu0 zeta2‖ ^ 2 < ‖lowPassNormalized nu nu0 zeta1‖ ^ 2 := by
    rw [norm_sq_lowPassNormalized, norm_sq_lowPassNormalized]
    exact inv_strictAnti₀ hd1_pos hd_lt
  nlinarith [norm_nonneg (lowPassNormalized nu nu0 zeta1),
    norm_nonneg (lowPassNormalized nu nu0 zeta2)]

/-- Resonance quality factor $Q(\zeta) = 1 / (2 \zeta)$ of a second-order oscillator. -/
noncomputable def qualityFactor (zeta : ℝ) : ℝ :=
  1 / (2 * zeta)

/-- Definitional equation for `qualityFactor`. -/
lemma qualityFactor_def (zeta : ℝ) : qualityFactor zeta = 1 / (2 * zeta) := by
  rfl

/-- At natural resonance $\nu = \nu_0 > 0$, the normalized low-pass filter amplitude equals the
quality factor $Q(\zeta) = 1 / (2 \zeta)$. -/
theorem norm_lowPassNormalized_at_resonance (nu0 zeta : ℝ) (hnu0 : 0 < nu0) (hzeta : 0 < zeta) :
    ‖lowPassNormalized nu0 nu0 zeta‖ = qualityFactor zeta := by
  have hsq : ‖lowPassNormalized nu0 nu0 zeta‖ ^ 2 = (qualityFactor zeta) ^ 2 := by
    rw [norm_sq_lowPassNormalized, qualityFactor_def, div_self (ne_of_gt hnu0)]
    field_simp [ne_of_gt hzeta]
    ring
  have hQ_pos : 0 < qualityFactor zeta := by
    rw [qualityFactor_def]; positivity
  nlinarith [norm_nonneg (lowPassNormalized nu0 nu0 zeta)]

/-- Numerical quality-factor identities $Q(0.1) = 5$ and $Q(0.25) = 2$. -/
theorem qualityFactor_test_cases :
    qualityFactor (0.1 : ℝ) = 5 ∧ qualityFactor (0.25 : ℝ) = 2 := by
  rw [qualityFactor_def, qualityFactor_def]
  norm_num

/-- Global amplitude upper bound for an under-damped second-order low-pass filter
($0 < \zeta < 1 / \sqrt{2}$). -/
theorem norm_lowPassNormalized_le_underdamped_peak (nu nu0 zeta : ℝ)
    (hz_pos : 0 < zeta) (hz_lt : 2 * zeta ^ 2 < 1) :
    ‖lowPassNormalized nu nu0 zeta‖ ≤ 1 / (2 * zeta * Real.sqrt (1 - zeta ^ 2)) := by
  have h1z : 0 < 1 - zeta ^ 2 := by nlinarith
  have hmin_pos : 0 < 4 * zeta ^ 2 * (1 - zeta ^ 2) := by positivity
  have hden_ge : 4 * zeta ^ 2 * (1 - zeta ^ 2) ≤
      (1 - (nu / nu0) ^ 2) ^ 2 + (2 * zeta * (nu / nu0)) ^ 2 := by
    have hcomp : (1 - (nu / nu0) ^ 2) ^ 2 + (2 * zeta * (nu / nu0)) ^ 2 =
        ((nu / nu0) ^ 2 - (1 - 2 * zeta ^ 2)) ^ 2 + 4 * zeta ^ 2 * (1 - zeta ^ 2) := by
      ring
    rw [hcomp]
    linarith [sq_nonneg ((nu / nu0) ^ 2 - (1 - 2 * zeta ^ 2))]
  have hrhs : (1 / (2 * zeta * Real.sqrt (1 - zeta ^ 2))) ^ 2 =
      (4 * zeta ^ 2 * (1 - zeta ^ 2))⁻¹ := by
    rw [one_div, inv_pow, mul_pow, mul_pow, Real.sq_sqrt (le_of_lt h1z)]
    ring
  have hsq : ‖lowPassNormalized nu nu0 zeta‖ ^ 2 ≤
      (1 / (2 * zeta * Real.sqrt (1 - zeta ^ 2))) ^ 2 := by
    rw [norm_sq_lowPassNormalized, hrhs]
    exact inv_anti₀ hmin_pos hden_ge
  have hrhs_pos : 0 < 1 / (2 * zeta * Real.sqrt (1 - zeta ^ 2)) := by positivity
  nlinarith [norm_nonneg (lowPassNormalized nu nu0 zeta)]

/-- Exact under-damped resonant peak amplitude attained at
$\nu = \nu_0 \sqrt{1 - 2\zeta^2}$ for $0 < \zeta < 1 / \sqrt{2}$. -/
theorem norm_lowPassNormalized_at_underdamped_peak (nu0 zeta : ℝ)
    (hnu0 : 0 < nu0) (hz_pos : 0 < zeta) (hz_lt : 2 * zeta ^ 2 < 1) :
    ‖lowPassNormalized (nu0 * Real.sqrt (1 - 2 * zeta ^ 2)) nu0 zeta‖ =
      1 / (2 * zeta * Real.sqrt (1 - zeta ^ 2)) := by
  have h1z : 0 < 1 - zeta ^ 2 := by nlinarith
  have h12z : 0 < 1 - 2 * zeta ^ 2 := by linarith
  have hratio : nu0 * Real.sqrt (1 - 2 * zeta ^ 2) / nu0 = Real.sqrt (1 - 2 * zeta ^ 2) := by
    field_simp [ne_of_gt hnu0]
  have hrhs : (1 / (2 * zeta * Real.sqrt (1 - zeta ^ 2))) ^ 2 =
      (4 * zeta ^ 2 * (1 - zeta ^ 2))⁻¹ := by
    rw [one_div, inv_pow, mul_pow, mul_pow, Real.sq_sqrt (le_of_lt h1z)]
    ring
  have hsq : ‖lowPassNormalized (nu0 * Real.sqrt (1 - 2 * zeta ^ 2)) nu0 zeta‖ ^ 2 =
      (1 / (2 * zeta * Real.sqrt (1 - zeta ^ 2))) ^ 2 := by
    rw [norm_sq_lowPassNormalized, hratio, hrhs]
    congr 1
    rw [Real.sq_sqrt (le_of_lt h12z), mul_pow, Real.sq_sqrt (le_of_lt h12z)]
    ring
  have hrhs_pos : 0 < 1 / (2 * zeta * Real.sqrt (1 - zeta ^ 2)) := by positivity
  nlinarith [norm_nonneg (lowPassNormalized (nu0 * Real.sqrt (1 - 2 * zeta ^ 2)) nu0 zeta)]

/-- Factorization of the decoupled platform frequency response in terms of `lowPassNormalized`. -/
theorem platformTransferMatrix_row0_eq_lowPassNormalized (p : FowtLinearization)
    (K : PitchController) (hp : p.IsPhysical) (nu : ℝ)
    (hs : ((chiPlt p K).map Complex.ofRealHom).eval (Complex.I * (nu : ℂ)) ≠ 0) :
    platformTransferMatrix p K (Complex.I * (nu : ℂ)) 0 0 =
      lowPassNormalized nu (nuPlt p) (zetaPlt p K) * (((p.ht / p.Kt) * p.dFaV : ℝ) : ℂ) ∧
    platformTransferMatrix p K (Complex.I * (nu : ℂ)) 0 1 =
      lowPassNormalized nu (nuPlt p) (zetaPlt p K) * (((1 / p.Kt) * p.dTaW : ℝ) : ℂ) := by
  simpa [lowPassNormalized_def] using platformTransferMatrix_row0_freq_response p K hp nu hs

/-- Whenever a physical FOWT has strictly positive platform damping $\zeta_{\mathrm{plt}} > 0$,
the decoupled platform characteristic polynomial has no purely imaginary roots. -/
theorem chiPlt_map_eval_imag_ne_zero (p : FowtLinearization) (K : PitchController)
    (hp : p.IsPhysical) (hzeta : 0 < zetaPlt p K) (nu : ℝ) :
    ((chiPlt p K).map Complex.ofRealHom).eval (Complex.I * (nu : ℂ)) ≠ 0 := by
  intro hzero
  rw [chiPlt_eq_standard_form p K hp] at hzero
  simp only [Polynomial.eval_map, Polynomial.eval₂_add, Polynomial.eval₂_mul,
    Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X] at hzero
  have hre : -(nu * nu) + nuPlt p * nuPlt p = 0 := by
    simpa [sq] using congr_arg Complex.re hzero
  have him : (zetaPlt p K = 0 ∨ nuPlt p = 0) ∨ nu = 0 := by
    simpa [sq] using congr_arg Complex.im hzero
  have hnuPlt : 0 < nuPlt p := nuPlt_pos p hp
  have hnu0 : nu = 0 := by
    rcases him with (hz | hnp) | hnu0
    · exact absurd hz (ne_of_gt hzeta)
    · exact absurd hnp (ne_of_gt hnuPlt)
    · exact hnu0
  rw [hnu0] at hre
  nlinarith [sq_pos_of_pos hnuPlt]

/-- Frequency response of the decoupled platform transfer matrix under `zetaFixedController` for
any strictly positive target damping ratio `zetaTarget > 0`. -/
theorem platformTransferMatrix_row0_zetaFixedController_freq_response (p : FowtLinearization)
    (kP kI kTaug zetaTarget : ℝ) (hp : p.IsPhysical) (hdFaBeta : p.dFaBeta ≠ 0)
    (hzeta : 0 < zetaTarget) (nu : ℝ) :
    platformTransferMatrix p (zetaFixedController p kP kI kTaug zetaTarget)
        (Complex.I * (nu : ℂ)) 0 0 =
      lowPassNormalized nu (nuPlt p) zetaTarget * (((p.ht / p.Kt) * p.dFaV : ℝ) : ℂ) ∧
    platformTransferMatrix p (zetaFixedController p kP kI kTaug zetaTarget)
        (Complex.I * (nu : ℂ)) 0 1 =
      lowPassNormalized nu (nuPlt p) zetaTarget * (((1 / p.Kt) * p.dTaW : ℝ) : ℂ) := by
  have hz : zetaPlt p (zetaFixedController p kP kI kTaug zetaTarget) = zetaTarget :=
    zetaPlt_zetaFixedController p kP kI kTaug zetaTarget hp hdFaBeta
  have hs : ((chiPlt p (zetaFixedController p kP kI kTaug zetaTarget)).map Complex.ofRealHom).eval
      (Complex.I * (nu : ℂ)) ≠ 0 :=
    chiPlt_map_eval_imag_ne_zero p _ hp (by rw [hz]; exact hzeta) nu
  simpa [hz] using platformTransferMatrix_row0_eq_lowPassNormalized p _ hp nu hs

/-- Damped angular frequency band
$I_{\mathrm{damped}}(\nu_0) = [\nu_0 / \sqrt{2},\, \sqrt{2}\,\nu_0]$. -/
noncomputable def dampedFreqInterval (nu0 : ℝ) : Set ℝ :=
  Set.Icc (nu0 / Real.sqrt 2) (Real.sqrt 2 * nu0)

/-- Definitional equation for `dampedFreqInterval`. -/
lemma dampedFreqInterval_def (nu0 : ℝ) :
    dampedFreqInterval nu0 = Set.Icc (nu0 / Real.sqrt 2) (Real.sqrt 2 * nu0) := by
  rfl

/-- Any positive natural frequency $\nu_0 > 0$ lies inside `dampedFreqInterval nu0`. -/
theorem nu0_mem_dampedFreqInterval {nu0 : ℝ} (hnu0 : 0 < nu0) :
    nu0 ∈ dampedFreqInterval nu0 := by
  rw [dampedFreqInterval_def, Set.mem_Icc]
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hs2 : 0 < Real.sqrt 2 := by positivity
  constructor
  · exact (div_le_iff₀ hs2).mpr (by nlinarith)
  · nlinarith

/-- For every $\nu \in I_{\mathrm{damped}}(\nu_0)$ with $\nu_0 > 0$, the squared frequency ratio
satisfies $\frac{1}{2} \le (\nu / \nu_0)^2 \le 2$. -/
theorem sq_ratio_mem_of_mem_dampedFreqInterval {nu nu0 : ℝ} (hnu0 : 0 < nu0)
    (hmem : nu ∈ dampedFreqInterval nu0) :
    1 / 2 ≤ (nu / nu0) ^ 2 ∧ (nu / nu0) ^ 2 ≤ 2 := by
  rw [dampedFreqInterval_def, Set.mem_Icc] at hmem
  rcases hmem with ⟨hlo, hhi⟩
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlo' : 1 / Real.sqrt 2 ≤ nu / nu0 := by
    rw [div_le_div_iff₀ hs2 hnu0]
    have := (div_le_iff₀ hs2).mp hlo
    linarith
  have hhi' : nu / nu0 ≤ Real.sqrt 2 := (div_le_iff₀ hnu0).mpr (by linarith)
  have hinv_pos : 0 < 1 / Real.sqrt 2 := by positivity
  have hr_nonneg : 0 ≤ nu / nu0 := le_trans (le_of_lt hinv_pos) hlo'
  constructor
  · have h1 : (1 / Real.sqrt 2) ^ 2 ≤ (nu / nu0) ^ 2 := by nlinarith
    have h2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, hsq2]
    linarith
  · have h1 : (nu / nu0) ^ 2 ≤ Real.sqrt 2 ^ 2 := by nlinarith
    linarith

/-! ## First-Order Effect on Rotor Dynamics ($A_{2,4}$ and $\zeta_{\mathrm{plt}}$-Sensitivity) -/

/-- Zero-input rotor acceleration equation
$\dot{\omega} = \ddot{\theta} = A_{2,1}\theta + A_{2,2}\dot{\theta} + A_{2,4}\dot{\phi}$,
reflecting $A_{2,3} = 0$. -/
theorem firstOrderRotorODE (p : FowtLinearization) (K : PitchController) (x : Fin 4 → ℝ) :
    ((closedLoopMatrix p K).mulVec x) 1 =
      closedLoopMatrix p K 1 0 * x 0 +
      closedLoopMatrix p K 1 1 * x 1 +
      closedLoopMatrix p K 1 3 * x 3 := by
  have h12 : closedLoopMatrix p K 1 2 = 0 := by
    rw [closedLoopMatrix_eq_explicit]; rfl
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, h12, zero_mul, add_zero]

/-- Rotor-platform coupling coefficient $A_{2,4}$ expressed directly as a function of the
generator-torque gain $k_{\tau_g}$ and imposed platform damping ratio $\zeta_{\mathrm{plt}}$. -/
noncomputable def couplingA24 (p : FowtLinearization) (kTaug zetaTarget : ℝ) : ℝ :=
  (p.Ng / p.Jr) *
    (-p.ht * p.dTaV +
      (p.dTaBeta / (p.ht * p.dFaBeta)) *
        (p.Dt + p.ht ^ 2 * p.dFaV - 2 * Real.sqrt (p.Kt * p.Jt) * zetaTarget) -
      kTaug * p.Ng)

/-- Definitional equation for `couplingA24`. -/
lemma couplingA24_def (p : FowtLinearization) (kTaug zetaTarget : ℝ) :
    couplingA24 p kTaug zetaTarget =
      (p.Ng / p.Jr) *
        (-p.ht * p.dTaV +
          (p.dTaBeta / (p.ht * p.dFaBeta)) *
            (p.Dt + p.ht ^ 2 * p.dFaV - 2 * Real.sqrt (p.Kt * p.Jt) * zetaTarget) -
          kTaug * p.Ng) := by
  rfl

/-- Under `zetaFixedController`, the closed-loop entry $A_{2,4}$ agrees identically with
`couplingA24`. -/
theorem closedLoopMatrix_1_3_zetaFixedController (p : FowtLinearization)
    (kP kI kTaug zetaTarget : ℝ) :
    closedLoopMatrix p (zetaFixedController p kP kI kTaug zetaTarget) 1 3 =
      couplingA24 p kTaug zetaTarget := by
  rw [closedLoopMatrix_1_3, zetaFixedController_kBeta, zetaFixedController_kTaug,
    zetaFixedKBeta_def, couplingA24_def]
  ring

/-- Above-rated aerodynamic blade-pitch sensitivity ratio $\partial_\beta \tau_a /
\partial_\beta F_a > 0$. -/
theorem aboveRated_dTaBeta_div_dFaBeta_pos (p : FowtLinearization) (har : p.IsAboveRated) :
    0 < p.dTaBeta / p.dFaBeta := by
  have har' := (FowtLinearization.isAboveRated_iff p).mp har
  exact div_pos_of_neg_of_neg har'.2.2.2.2.1 har'.2.2.2.2.2

/-- Non-positivity of the coupling entry $A_{2,4}$ at an above-rated physical operating point
when $h_t \partial_v \tau_a + k_{\tau_g} N_g \ge 0$ and
$\zeta_{\mathrm{plt}} \ge \zeta_{\mathrm{plt,natural}}$. -/
theorem couplingA24_nonpos (p : FowtLinearization) {kTaug zetaTarget : ℝ}
    (hp : p.IsPhysical) (har : p.IsAboveRated)
    (h1 : 0 ≤ p.ht * p.dTaV + kTaug * p.Ng)
    (h3 : zetaPltNatural p ≤ zetaTarget) :
    couplingA24 p kTaug zetaTarget ≤ 0 := by
  have hp' := (FowtLinearization.isPhysical_iff p).mp hp
  have hNgJr : 0 < p.Ng / p.Jr := div_pos hp'.1 hp'.2.1
  have hratio : 0 < p.dTaBeta / (p.ht * p.dFaBeta) := by
    have heq : p.dTaBeta / (p.ht * p.dFaBeta) = (p.dTaBeta / p.dFaBeta) / p.ht := by ring
    rw [heq]
    exact div_pos (aboveRated_dTaBeta_div_dFaBeta_pos p har) hp'.2.2.2.2.2
  have hexcess : p.Dt + p.ht ^ 2 * p.dFaV - 2 * Real.sqrt (p.Kt * p.Jt) * zetaTarget ≤ 0 :=
    damping_excess_nonpos hp h3
  have hterm2 : (p.dTaBeta / (p.ht * p.dFaBeta)) *
      (p.Dt + p.ht ^ 2 * p.dFaV - 2 * Real.sqrt (p.Kt * p.Jt) * zetaTarget) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (le_of_lt hratio) hexcess
  rw [couplingA24_def]
  exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hNgJr) (by linarith)

/-- Strict negativity of $A_{2,4}$ whenever either $h_t \partial_v \tau_a + k_{\tau_g} N_g > 0$
or $\zeta_{\mathrm{plt}} > \zeta_{\mathrm{plt,natural}}$. -/
theorem couplingA24_neg_of_lt (p : FowtLinearization) {kTaug zetaTarget : ℝ}
    (hp : p.IsPhysical) (har : p.IsAboveRated)
    (h1 : 0 ≤ p.ht * p.dTaV + kTaug * p.Ng)
    (h3 : zetaPltNatural p ≤ zetaTarget)
    (hstrict : 0 < p.ht * p.dTaV + kTaug * p.Ng ∨ zetaPltNatural p < zetaTarget) :
    couplingA24 p kTaug zetaTarget < 0 := by
  have hp' := (FowtLinearization.isPhysical_iff p).mp hp
  have hNgJr : 0 < p.Ng / p.Jr := div_pos hp'.1 hp'.2.1
  have hratio : 0 < p.dTaBeta / (p.ht * p.dFaBeta) := by
    have heq : p.dTaBeta / (p.ht * p.dFaBeta) = (p.dTaBeta / p.dFaBeta) / p.ht := by ring
    rw [heq]
    exact div_pos (aboveRated_dTaBeta_div_dFaBeta_pos p har) hp'.2.2.2.2.2
  rw [couplingA24_def]
  refine mul_neg_of_pos_of_neg hNgJr ?_
  rcases hstrict with h1s | h3s
  · have hterm2 : (p.dTaBeta / (p.ht * p.dFaBeta)) *
        (p.Dt + p.ht ^ 2 * p.dFaV - 2 * Real.sqrt (p.Kt * p.Jt) * zetaTarget) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hratio) (damping_excess_nonpos hp h3)
    linarith
  · have hterm2 : (p.dTaBeta / (p.ht * p.dFaBeta)) *
        (p.Dt + p.ht ^ 2 * p.dFaV - 2 * Real.sqrt (p.Kt * p.Jt) * zetaTarget) < 0 :=
      mul_neg_of_pos_of_neg hratio (damping_excess_neg hp h3s)
    linarith

/-- Positive slope $\frac{\partial}{\partial \zeta_{\mathrm{plt}}} |A_{2,4}|$ of the
rotor-platform coupling magnitude with respect to imposed platform damping. -/
noncomputable def couplingA24AbsSlope (p : FowtLinearization) : ℝ :=
  (2 * p.Ng * Real.sqrt (p.Kt * p.Jt) / (p.Jr * p.ht)) * (p.dTaBeta / p.dFaBeta)

/-- Definitional equation for `couplingA24AbsSlope`. -/
lemma couplingA24AbsSlope_def (p : FowtLinearization) :
    couplingA24AbsSlope p =
      (2 * p.Ng * Real.sqrt (p.Kt * p.Jt) / (p.Jr * p.ht)) * (p.dTaBeta / p.dFaBeta) := by
  rfl

/-- Strict positivity of `couplingA24AbsSlope` at every physical above-rated operating point. -/
theorem couplingA24AbsSlope_pos (p : FowtLinearization)
    (hp : p.IsPhysical) (har : p.IsAboveRated) :
    0 < couplingA24AbsSlope p := by
  have hp' := (FowtLinearization.isPhysical_iff p).mp hp
  have hsqrt : 0 < Real.sqrt (p.Kt * p.Jt) := sqrt_Kt_Jt_pos hp
  have hratio : 0 < p.dTaBeta / p.dFaBeta := aboveRated_dTaBeta_div_dFaBeta_pos p har
  rw [couplingA24AbsSlope_def]
  exact mul_pos (div_pos (mul_pos (mul_pos two_pos hp'.1) hsqrt) (mul_pos hp'.2.1 hp'.2.2.2.2.2))
    hratio

private lemma couplingA24_eq_affine (p : FowtLinearization) (kTaug z : ℝ) :
    couplingA24 p kTaug z = couplingA24 p kTaug 0 - couplingA24AbsSlope p * z := by
  rw [couplingA24_def, couplingA24_def, couplingA24AbsSlope_def]
  ring

private lemma hasDerivAt_neg_couplingA24 (p : FowtLinearization) (kTaug zetaTarget : ℝ) :
    HasDerivAt (fun z ↦ -couplingA24 p kTaug z) (couplingA24AbsSlope p) zetaTarget := by
  have hfun : (fun z ↦ -couplingA24 p kTaug z) =
      fun z ↦ couplingA24AbsSlope p * z - couplingA24 p kTaug 0 := by
    funext z
    rw [couplingA24_eq_affine]
    ring
  rw [hfun]
  simpa using ((hasDerivAt_id zetaTarget).const_mul (couplingA24AbsSlope p)).sub_const
    (couplingA24 p kTaug 0)

/-- Exact two-sided derivative $\frac{\partial}{\partial \zeta_{\mathrm{plt}}} |A_{2,4}|$,
equal to `couplingA24AbsSlope p`, wherever $A_{2,4} < 0$. -/
theorem hasDerivAt_abs_couplingA24 (p : FowtLinearization) {kTaug zetaTarget : ℝ}
    (hp : p.IsPhysical) (har : p.IsAboveRated)
    (h1 : 0 ≤ p.ht * p.dTaV + kTaug * p.Ng)
    (h3 : zetaPltNatural p ≤ zetaTarget)
    (hstrict : 0 < p.ht * p.dTaV + kTaug * p.Ng ∨ zetaPltNatural p < zetaTarget) :
    HasDerivAt (fun z ↦ |couplingA24 p kTaug z|) (couplingA24AbsSlope p) zetaTarget := by
  have hneg : couplingA24 p kTaug zetaTarget < 0 :=
    couplingA24_neg_of_lt p hp har h1 h3 hstrict
  have hcont : Continuous (fun z ↦ couplingA24 p kTaug z) := by
    have hfun : (fun z ↦ couplingA24 p kTaug z) =
        fun z ↦ couplingA24 p kTaug 0 - couplingA24AbsSlope p * z :=
      funext (couplingA24_eq_affine p kTaug)
    rw [hfun]
    fun_prop
  have hev : ∀ᶠ z in nhds zetaTarget, |couplingA24 p kTaug z| = -couplingA24 p kTaug z := by
    have hlt : ∀ᶠ z in nhds zetaTarget, couplingA24 p kTaug z < 0 :=
      (isOpen_lt hcont continuous_const).mem_nhds hneg
    filter_upwards [hlt] with z hz
    exact abs_of_neg hz
  exact (hasDerivAt_neg_couplingA24 p kTaug zetaTarget).congr_of_eventuallyEq hev

/-- Specialization to zero generator-torque feedback ($k_{\tau_g} = 0$): for every
$\zeta_{\mathrm{plt}} \ge \zeta_{\mathrm{plt,natural}}$, $|A_{2,4}|$ is differentiable with
strictly positive derivative `couplingA24AbsSlope p`. -/
theorem hasDerivAt_abs_couplingA24_zero_kTaug (p : FowtLinearization) {zetaTarget : ℝ}
    (hp : p.IsPhysical) (har : p.IsAboveRated)
    (h3 : zetaPltNatural p ≤ zetaTarget) :
    HasDerivAt (fun z ↦ |couplingA24 p 0 z|) (couplingA24AbsSlope p) zetaTarget ∧
      0 < couplingA24AbsSlope p := by
  have hht : 0 < p.ht := ((FowtLinearization.isPhysical_iff p).mp hp).2.2.2.2.2
  have hdTaV : 0 < p.dTaV := ((FowtLinearization.isAboveRated_iff p).mp har).1
  have hpos : 0 < p.ht * p.dTaV + 0 * p.Ng := by
    rw [zero_mul, add_zero]
    exact mul_pos hht hdTaV
  exact ⟨hasDerivAt_abs_couplingA24 p hp har (le_of_lt hpos) h3 (Or.inl hpos),
    couplingA24AbsSlope_pos p hp har⟩

/-- Right/within-interval derivative on $[\zeta_{\mathrm{plt,natural}}, \infty)$, valid even at
the boundary where $h_t \partial_v \tau_a + k_{\tau_g} N_g = 0$ and
$\zeta_{\mathrm{plt}} = \zeta_{\mathrm{plt,natural}}$. -/
theorem hasDerivWithinAt_abs_couplingA24_Ici (p : FowtLinearization) {kTaug zetaTarget : ℝ}
    (hp : p.IsPhysical) (har : p.IsAboveRated)
    (h1 : 0 ≤ p.ht * p.dTaV + kTaug * p.Ng)
    (h3 : zetaPltNatural p ≤ zetaTarget) :
    HasDerivWithinAt (fun z ↦ |couplingA24 p kTaug z|) (couplingA24AbsSlope p)
      (Set.Ici (zetaPltNatural p)) zetaTarget := by
  refine (hasDerivAt_neg_couplingA24 p kTaug zetaTarget).hasDerivWithinAt.congr ?_ ?_
  · intro z hz
    exact abs_of_nonpos (couplingA24_nonpos p hp har h1 hz)
  · exact abs_of_nonpos (couplingA24_nonpos p hp har h1 h3)

/-- Strict monotonicity of the rotor-platform coupling magnitude $|A_{2,4}|$ on
$[\zeta_{\mathrm{plt,natural}}, \infty)$ as the imposed damping ratio $\zeta_{\mathrm{plt}}$
increases. -/
theorem strictMonoOn_abs_couplingA24 (p : FowtLinearization) {kTaug : ℝ}
    (hp : p.IsPhysical) (har : p.IsAboveRated)
    (h1 : 0 ≤ p.ht * p.dTaV + kTaug * p.Ng) :
    StrictMonoOn (fun z ↦ |couplingA24 p kTaug z|) (Set.Ici (zetaPltNatural p)) := by
  intro z1 hz1 z2 hz2 h12
  dsimp only
  rw [abs_of_nonpos (couplingA24_nonpos p hp har h1 hz1),
    abs_of_nonpos (couplingA24_nonpos p hp har h1 hz2),
    couplingA24_eq_affine p kTaug z1, couplingA24_eq_affine p kTaug z2]
  have hslope : 0 < couplingA24AbsSlope p := couplingA24AbsSlope_pos p hp har
  nlinarith

/-- Under Stockhouse generator-torque compensation with $m_{\tau_g} \le 1$, the rotor-platform
coupling magnitude $|A_{2,4}|$ has strictly positive derivative within
$[\zeta_{\mathrm{plt,natural}}, \infty)$ and is strictly increasing in $\zeta_{\mathrm{plt}}$. -/
theorem abs_couplingA24_stockhouse (p : FowtLinearization) {mTaug zetaTarget : ℝ}
    (hp : p.IsPhysical) (har : p.IsAboveRated) (hm : mTaug ≤ 1)
    (h3 : zetaPltNatural p ≤ zetaTarget) :
    HasDerivWithinAt (fun z ↦ |couplingA24 p (stockhouseKTaug p mTaug) z|)
        (couplingA24AbsSlope p) (Set.Ici (zetaPltNatural p)) zetaTarget ∧
      StrictMonoOn (fun z ↦ |couplingA24 p (stockhouseKTaug p mTaug) z|)
        (Set.Ici (zetaPltNatural p)) := by
  have h1 := stockhouseKTaug_ineq p hp har hm
  exact ⟨hasDerivWithinAt_abs_couplingA24_Ici p hp har h1 h3,
    strictMonoOn_abs_couplingA24 p hp har h1⟩

end Papers.arxiv_2211_10362
