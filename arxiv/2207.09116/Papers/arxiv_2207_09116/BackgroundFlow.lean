module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huimin Yu, Xiaomin Zhang, Jiawei Sun,
   "Time-periodic solution to nonhomogeneous isentropic compressible Euler equations with
   time-periodic boundary conditions", arXiv:2207.09116, https://arxiv.org/abs/2207.09116.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2207_09116.Thermodynamics

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Admissible Time-Periodic Forcing and Supersonic Background State

Time-periodic $C^2$ external forcing coefficients $\alpha(t)$, cumulative integral properties,
uniform $C^2$ bounds, and the time-periodic background supersonic state
$(u_\alpha, r_\alpha, s_\alpha)$ for `arXiv:2207.09116v1`.

## Main declarations

- `Papers.arxiv_2207_09116.forcingIntegral`,
  `Papers.arxiv_2207_09116.IsAdmissibleForcing`,
  `Papers.arxiv_2207_09116.forcingIntegral_periodic`,
  `Papers.arxiv_2207_09116.forcingIntegral_nonneg_all`,
  `Papers.arxiv_2207_09116.exists_uniform_bound_of_isAdmissibleForcing`,
  `Papers.arxiv_2207_09116.isAdmissibleForcing_zero`,
  `Papers.arxiv_2207_09116.isAdmissibleForcing_sin`.
- `Papers.arxiv_2207_09116.bgVelocity`, `Papers.arxiv_2207_09116.bgRiemannR`,
  `Papers.arxiv_2207_09116.bgRiemannS`,
  `Papers.arxiv_2207_09116.hasDerivAt_bgVelocity`,
  `Papers.arxiv_2207_09116.hasDerivAt_bgRiemannR`,
  `Papers.arxiv_2207_09116.hasDerivAt_bgRiemannS`,
  `Papers.arxiv_2207_09116.contDiff_one_bgVelocity`,
  `Papers.arxiv_2207_09116.contDiff_one_bgRiemannR`,
  `Papers.arxiv_2207_09116.contDiff_one_bgRiemannS`.

## Source correspondence

Corresponds to external force conditions `(1.5)`–`(1.6)` and the
background periodic solution `(2.6)` in Section 2 of `Manuscript1.tex` (`arXiv:2207.09116v1`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2207_09116

open CompressibleEuler Filter MeasureTheory Set Topology intervalIntegral

/-! ### 1. Admissible External Forcing -/

section Forcing

/-- Cumulative external-forcing integral $\int_0^t \alpha(s)\,ds$. -/
def forcingIntegral (α : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, α s

theorem forcingIntegral_def (α : ℝ → ℝ) (t : ℝ) :
    forcingIntegral α t = ∫ s in (0 : ℝ)..t, α s := rfl

@[simp, grind =]
theorem forcingIntegral_zero_time (α : ℝ → ℝ) : forcingIntegral α 0 = 0 := by
  simp [forcingIntegral_def]

@[simp, grind =]
theorem forcingIntegral_zero_fn (t : ℝ) : forcingIntegral (fun _ ↦ 0) t = 0 := by
  simp [forcingIntegral_def]

@[simp, grind =]
theorem forcingIntegral_zero (t : ℝ) : forcingIntegral 0 t = 0 := by
  simp [forcingIntegral_def]

/-- Classical derivative of `forcingIntegral α` for continuous $\alpha$. -/
theorem hasDerivAt_forcingIntegral {α : ℝ → ℝ} (hα : Continuous α) (t : ℝ) :
    HasDerivAt (forcingIntegral α) (α t) t := by
  rw [show forcingIntegral α = fun τ ↦ ∫ s in (0 : ℝ)..τ, α s from rfl]
  exact intervalIntegral.integral_hasDerivAt_right (hα.intervalIntegrable 0 t)
    (hα.stronglyMeasurableAtFilter volume (𝓝 t)) hα.continuousAt

/-- Smoothness boost: if $\alpha \in C^n(\mathbb{R})$, then `forcingIntegral α` is $C^{n+1}$. -/
theorem contDiff_forcingIntegral {n : ℕ} {α : ℝ → ℝ} (hα : ContDiff ℝ n α) :
    ContDiff ℝ ((n : WithTop ℕ∞) + 1) (forcingIntegral α) := by
  have hd : ∀ t, HasDerivAt (forcingIntegral α) (α t) t :=
    hasDerivAt_forcingIntegral hα.continuous
  have hderiv : deriv (forcingIntegral α) = α := funext fun t ↦ (hd t).deriv
  rw [contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hd t).differentiableAt, fun htop ↦ absurd htop WithTop.coe_ne_top, ?_⟩
  rwa [hderiv]

/-- Admissible $P$-periodic $C^2$ external forcing $\alpha$: $C^2$ regularity, period $P$,
nonnegative cumulative integral on $[0, \infty)$, and zero mean over $[0, P]$. -/
def IsAdmissibleForcing (P : ℝ) (α : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 α ∧ Function.Periodic α P ∧
  (∀ t : ℝ, 0 ≤ t → 0 ≤ forcingIntegral α t) ∧ ∫ t in (0 : ℝ)..P, α t = 0

theorem isAdmissibleForcing_def (P : ℝ) (α : ℝ → ℝ) :
    IsAdmissibleForcing P α ↔
      ContDiff ℝ 2 α ∧ Function.Periodic α P ∧
      (∀ t : ℝ, 0 ≤ t → 0 ≤ forcingIntegral α t) ∧ ∫ t in (0 : ℝ)..P, α t = 0 := Iff.rfl

/-- Extract $C^2$ regularity from `IsAdmissibleForcing`. -/
theorem IsAdmissibleForcing.contDiff {P : ℝ} {α : ℝ → ℝ} (h : IsAdmissibleForcing P α) :
    ContDiff ℝ 2 α := h.1

/-- Extract continuity from `IsAdmissibleForcing`. -/
theorem IsAdmissibleForcing.continuous {P : ℝ} {α : ℝ → ℝ} (h : IsAdmissibleForcing P α) :
    Continuous α := h.1.continuous

/-- Extract periodicity from `IsAdmissibleForcing`. -/
theorem IsAdmissibleForcing.periodic {P : ℝ} {α : ℝ → ℝ} (h : IsAdmissibleForcing P α) :
    Function.Periodic α P := h.2.1

/-- Nonnegativity of `forcingIntegral` on $[0, \infty)$ under `IsAdmissibleForcing`. -/
theorem IsAdmissibleForcing.forcingIntegral_nonneg {P : ℝ} {α : ℝ → ℝ}
    (h : IsAdmissibleForcing P α) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ forcingIntegral α t := h.2.2.1 t ht

/-- Zero mean of $\alpha$ over $[0, P]$ under `IsAdmissibleForcing`. -/
theorem IsAdmissibleForcing.integral_period_eq_zero {P : ℝ} {α : ℝ → ℝ}
    (h : IsAdmissibleForcing P α) : ∫ t in (0 : ℝ)..P, α t = 0 := h.2.2.2

/-- Under `IsAdmissibleForcing P α`, `forcingIntegral α` is $P$-periodic. -/
theorem forcingIntegral_periodic {P : ℝ} {α : ℝ → ℝ} (hα : IsAdmissibleForcing P α) :
    Function.Periodic (forcingIntegral α) P := by
  intro t
  have hcont := hα.continuous
  rw [forcingIntegral_def, forcingIntegral_def,
    ← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 P)
      (hcont.intervalIntegrable P (t + P)),
    hα.integral_period_eq_zero, zero_add]
  have hshift := intervalIntegral.integral_comp_add_right α P (a := 0) (b := t)
  simp only [zero_add, hα.periodic _] at hshift
  exact hshift.symm

/-- For $P > 0$ and `IsAdmissibleForcing P α`, periodicity extends $\int_0^t \alpha(s)\,ds \ge 0$
to every $t \in \mathbb{R}$. -/
theorem forcingIntegral_nonneg_all {P : ℝ} (hP : 0 < P) {α : ℝ → ℝ}
    (hα : IsAdmissibleForcing P α) (t : ℝ) : 0 ≤ forcingIntegral α t := by
  let n : ℕ := Nat.ceil (-t / P)
  have hmul : -t ≤ (n : ℝ) * P := (div_le_iff₀ hP).mp (Nat.le_ceil (-t / P))
  have ht_shift : 0 ≤ t + n • P := by rw [nsmul_eq_mul]; linarith
  rw [← (forcingIntegral_periodic hα).nsmul n t]
  exact hα.forcingIntegral_nonneg ht_shift

private lemma periodic_deriv_of_periodic {P : ℝ} {g : ℝ → ℝ} (hper : Function.Periodic g P) :
    Function.Periodic (deriv g) P := by
  intro t
  have hfun : (fun s ↦ g (s + P)) = g := funext fun s ↦ hper s
  have hd : deriv (fun s ↦ g (s + P)) t = deriv g (t + P) := deriv_comp_add_const g P t
  rw [← hd, hfun]

private lemma exists_nonneg_abs_le_of_continuous_periodic {P : ℝ} (hP : 0 < P) {g : ℝ → ℝ}
    (hcont : Continuous g) (hper : Function.Periodic g P) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |g t| ≤ M := by
  obtain ⟨t₀, -, ht₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hP.le)
    (hcont.norm.continuousOn)
  refine ⟨|g t₀|, abs_nonneg _, fun t ↦ ?_⟩
  let k : ℤ := Int.floor (t / P)
  let r : ℝ := t - (k : ℝ) * P
  have hr0 : 0 ≤ r := by linarith [(le_div_iff₀ hP).mp (Int.floor_le (t / P))]
  have hrP : r ≤ P := by linarith [(div_lt_iff₀ hP).mp (Int.lt_floor_add_one (t / P))]
  have hper_eq : g t = g r := by
    have heq : t = r + k • P := by simp [r, zsmul_eq_mul]
    rw [heq, hper.zsmul k r]
  rw [hper_eq]
  exact isMaxOn_iff.mp ht₀ r ⟨hr0, hrP⟩

/-- Uniform $C^2$ bound $C_3 \ge 0$ for $|\alpha(t)|$, $|\alpha'(t)|$, $|\alpha''(t)|$, and
$\int_0^t \alpha(s)\,ds$ on $\mathbb{R}$ under `IsAdmissibleForcing`. -/
theorem exists_uniform_bound_of_isAdmissibleForcing {P : ℝ} (hP : 0 < P) {α : ℝ → ℝ}
    (hα : IsAdmissibleForcing P α) :
    ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ t : ℝ,
      |α t| ≤ C₃ ∧ |deriv α t| ≤ C₃ ∧ |deriv (deriv α) t| ≤ C₃ ∧ forcingIntegral α t ≤ C₃ := by
  have hd1_cd : ContDiff ℝ 1 (deriv α) :=
    (contDiff_succ_iff_deriv.mp (hα.contDiff : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) α)).2.2
  have hF_cont : Continuous (forcingIntegral α) :=
    (contDiff_forcingIntegral (n := 2) hα.contDiff).continuous
  obtain ⟨M₀, hM₀_nn, hM₀⟩ :=
    exists_nonneg_abs_le_of_continuous_periodic hP hα.continuous hα.periodic
  obtain ⟨M₁, -, hM₁⟩ := exists_nonneg_abs_le_of_continuous_periodic hP hd1_cd.continuous
    (periodic_deriv_of_periodic hα.periodic)
  obtain ⟨M₂, -, hM₂⟩ := exists_nonneg_abs_le_of_continuous_periodic hP
    (hd1_cd.continuous_deriv le_rfl)
    (periodic_deriv_of_periodic (periodic_deriv_of_periodic hα.periodic))
  obtain ⟨M₃, -, hM₃⟩ := exists_nonneg_abs_le_of_continuous_periodic hP hF_cont
    (forcingIntegral_periodic hα)
  let C₃ := max (max M₀ M₁) (max M₂ M₃)
  refine ⟨C₃, le_trans hM₀_nn (le_trans (le_max_left M₀ M₁) (le_max_left _ _)), fun t ↦ ?_⟩
  refine ⟨le_trans (hM₀ t) (le_trans (le_max_left _ _) (le_max_left _ _)),
    le_trans (hM₁ t) (le_trans (le_max_right _ _) (le_max_left _ _)),
    le_trans (hM₂ t) (le_trans (le_max_left _ _) (le_max_right _ _)),
    le_trans (le_abs_self _) (le_trans (hM₃ t) (le_trans (le_max_right _ _) (le_max_right _ _)))⟩

/-- Zero forcing is admissible for every period $P$. -/
theorem isAdmissibleForcing_zero (P : ℝ) : IsAdmissibleForcing P (fun _ ↦ 0) :=
  ⟨contDiff_const, fun _ ↦ rfl, fun _ _ ↦ by simp, by simp⟩

/-- Sinusoidal forcing $\alpha(t) = \kappa \sin(2\pi t / P)$ is admissible for $P > 0$ and
$\kappa \ge 0$. -/
theorem isAdmissibleForcing_sin {P κ : ℝ} (hP : 0 < P) (hκ : 0 ≤ κ) :
    IsAdmissibleForcing P (fun t ↦ κ * Real.sin (2 * Real.pi * t / P)) := by
  let freq : ℝ := 2 * Real.pi / P
  have hfreq_pos : 0 < freq := div_pos (mul_pos two_pos Real.pi_pos) hP
  have hfn_eq :
      (fun t ↦ κ * Real.sin (2 * Real.pi * t / P)) = fun t ↦ κ * Real.sin (freq * t) := by
    ext t; congr 2; ring
  have hcd : ContDiff ℝ 2 (fun t ↦ κ * Real.sin (2 * Real.pi * t / P)) := by
    rw [hfn_eq]
    exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  have hper : Function.Periodic (fun t ↦ κ * Real.sin (2 * Real.pi * t / P)) P := by
    intro t; dsimp only
    have harg : 2 * Real.pi * (t + P) / P = 2 * Real.pi * t / P + 2 * Real.pi := by
      field_simp [hP.ne']
    rw [harg, Real.sin_add_two_pi]
  have hantideriv : ∀ τ : ℝ,
      HasDerivAt (fun s ↦ -(κ / freq) * Real.cos (freq * s))
        (κ * Real.sin (2 * Real.pi * τ / P)) τ := by
    intro τ
    have h1 : HasDerivAt (fun z ↦ freq * z) freq τ := by
      simpa using (hasDerivAt_id τ).const_mul freq
    have h2 : HasDerivAt (fun z ↦ Real.cos (freq * z)) (-Real.sin (freq * τ) * freq) τ :=
      (Real.hasDerivAt_cos (freq * τ)).comp τ h1
    refine (h2.const_mul (-(κ / freq))).congr_deriv ?_
    have hmul : 2 * Real.pi * τ / P = freq * τ := by dsimp [freq]; ring
    rw [hmul]; field_simp [hfreq_pos.ne']
  have hint_val : ∀ t : ℝ,
      (∫ s in (0 : ℝ)..t, κ * Real.sin (2 * Real.pi * s / P)) =
        (κ / freq) * (1 - Real.cos (freq * t)) := by
    intro t
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hantideriv s)
      (hcd.continuous.intervalIntegrable 0 t)]
    simp only [mul_zero, Real.cos_zero]; ring
  refine ⟨hcd, hper, fun t _ ↦ ?_, ?_⟩
  · rw [forcingIntegral_def, hint_val t]
    exact mul_nonneg (div_nonneg hκ hfreq_pos.le) (sub_nonneg.mpr (Real.cos_le_one _))
  · rw [hint_val P]
    have hfreqP : freq * P = 2 * Real.pi := div_mul_cancel₀ _ hP.ne'
    rw [hfreqP, Real.cos_two_pi, sub_self, mul_zero]

end Forcing

/-! ### 2. Time-Periodic Supersonic Background State -/

section BackgroundState

/-- Background fluid velocity $u_\alpha(t) = e^{\int_0^t \alpha(s)\,ds}\underline{u}$. -/
def bgVelocity (uBar : ℝ) (α : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (forcingIntegral α t) * uBar

theorem bgVelocity_def (uBar : ℝ) (α : ℝ → ℝ) (t : ℝ) :
    bgVelocity uBar α t = Real.exp (forcingIntegral α t) * uBar := rfl

@[simp, grind =]
theorem bgVelocity_zero_time (uBar : ℝ) (α : ℝ → ℝ) : bgVelocity uBar α 0 = uBar := by
  simp [bgVelocity_def]

@[simp, grind =]
theorem bgVelocity_zero_fn (uBar t : ℝ) : bgVelocity uBar (fun _ ↦ 0) t = uBar := by
  simp [bgVelocity_def]

@[simp, grind =]
theorem bgVelocity_zero (uBar t : ℝ) : bgVelocity uBar 0 t = uBar := by
  simp [bgVelocity_def]

/-- First background Riemann invariant $r_\alpha(t) = r(\underline{\rho}, u_\alpha(t))$. -/
def bgRiemannR (a γ ρBar uBar : ℝ) (α : ℝ → ℝ) (t : ℝ) : ℝ :=
  riemannInvariantR a γ ρBar (bgVelocity uBar α t)

theorem bgRiemannR_def (a γ ρBar uBar : ℝ) (α : ℝ → ℝ) (t : ℝ) :
    bgRiemannR a γ ρBar uBar α t = riemannInvariantR a γ ρBar (bgVelocity uBar α t) := rfl

/-- Expanded half-difference form of `bgRiemannR`. -/
theorem bgRiemannR_eq_half_sub (a γ ρBar uBar : ℝ) (α : ℝ → ℝ) (t : ℝ) :
    bgRiemannR a γ ρBar uBar α t =
      (1 / 2) * bgVelocity uBar α t - (1 / (γ - 1)) * isenSoundSpeed a γ ρBar :=
  riemannInvariantR_eq_half_sub a γ ρBar (bgVelocity uBar α t)

/-- Second background Riemann invariant $s_\alpha(t) = s(\underline{\rho}, u_\alpha(t))$. -/
def bgRiemannS (a γ ρBar uBar : ℝ) (α : ℝ → ℝ) (t : ℝ) : ℝ :=
  riemannInvariantS a γ ρBar (bgVelocity uBar α t)

theorem bgRiemannS_def (a γ ρBar uBar : ℝ) (α : ℝ → ℝ) (t : ℝ) :
    bgRiemannS a γ ρBar uBar α t = riemannInvariantS a γ ρBar (bgVelocity uBar α t) := rfl

/-- Expanded half-sum form of `bgRiemannS`. -/
theorem bgRiemannS_eq_half_add (a γ ρBar uBar : ℝ) (α : ℝ → ℝ) (t : ℝ) :
    bgRiemannS a γ ρBar uBar α t =
      (1 / 2) * bgVelocity uBar α t + (1 / (γ - 1)) * isenSoundSpeed a γ ρBar :=
  riemannInvariantS_eq_half_add a γ ρBar (bgVelocity uBar α t)

@[simp, grind =]
theorem bgRiemannR_zero_time (a γ ρBar uBar : ℝ) (α : ℝ → ℝ) :
    bgRiemannR a γ ρBar uBar α 0 = riemannInvariantR a γ ρBar uBar := by simp [bgRiemannR_def]

@[simp, grind =]
theorem bgRiemannS_zero_time (a γ ρBar uBar : ℝ) (α : ℝ → ℝ) :
    bgRiemannS a γ ρBar uBar α 0 = riemannInvariantS a γ ρBar uBar := by simp [bgRiemannS_def]

@[simp, grind =]
theorem bgRiemannR_add_bgRiemannS (a γ ρBar uBar : ℝ) (α : ℝ → ℝ) (t : ℝ) :
    bgRiemannR a γ ρBar uBar α t + bgRiemannS a γ ρBar uBar α t = bgVelocity uBar α t := by
  rw [bgRiemannR_def, bgRiemannS_def, riemannInvariantR_add_riemannInvariantS]

@[simp, grind =]
theorem bgRiemannS_sub_bgRiemannR (a γ ρBar uBar : ℝ) (α : ℝ → ℝ) (t : ℝ) :
    bgRiemannS a γ ρBar uBar α t - bgRiemannR a γ ρBar uBar α t =
      (2 / (γ - 1)) * isenSoundSpeed a γ ρBar := by
  rw [bgRiemannR_def, bgRiemannS_def, riemannInvariantS_sub_riemannInvariantR]

/-- $P$-periodicity of `bgVelocity` under `IsAdmissibleForcing`. -/
theorem bgVelocity_periodic {P : ℝ} {α : ℝ → ℝ} (hα : IsAdmissibleForcing P α) (uBar : ℝ) :
    Function.Periodic (bgVelocity uBar α) P := fun t ↦ by
  rw [bgVelocity_def, bgVelocity_def, forcingIntegral_periodic hα t]

/-- $P$-periodicity of `bgRiemannR` under `IsAdmissibleForcing`. -/
theorem bgRiemannR_periodic {P : ℝ} {α : ℝ → ℝ} (hα : IsAdmissibleForcing P α)
    (a γ ρBar uBar : ℝ) :
    Function.Periodic (bgRiemannR a γ ρBar uBar α) P := fun t ↦ by
  rw [bgRiemannR_def, bgRiemannR_def, bgVelocity_periodic hα uBar t]

/-- $P$-periodicity of `bgRiemannS` under `IsAdmissibleForcing`. -/
theorem bgRiemannS_periodic {P : ℝ} {α : ℝ → ℝ} (hα : IsAdmissibleForcing P α)
    (a γ ρBar uBar : ℝ) :
    Function.Periodic (bgRiemannS a γ ρBar uBar α) P := fun t ↦ by
  rw [bgRiemannS_def, bgRiemannS_def, bgVelocity_periodic hα uBar t]

/-- Lower bound $\underline{u} \le u_\alpha(t)$ for $P > 0$, $\underline{u} \ge 0$, and
admissible $\alpha$. -/
theorem uBar_le_bgVelocity {P uBar : ℝ} (hP : 0 < P) (huBar : 0 ≤ uBar) {α : ℝ → ℝ}
    (hα : IsAdmissibleForcing P α) (t : ℝ) : uBar ≤ bgVelocity uBar α t := by
  rw [bgVelocity_def]
  have hexp : 1 ≤ Real.exp (forcingIntegral α t) :=
    Real.one_le_exp (forcingIntegral_nonneg_all hP hα t)
  nlinarith

/-- ODE identity $u_\alpha'(t) = \alpha(t) u_\alpha(t)$. -/
theorem hasDerivAt_bgVelocity {α : ℝ → ℝ} (hα : Continuous α) (uBar t : ℝ) :
    HasDerivAt (bgVelocity uBar α) (α t * bgVelocity uBar α t) t := by
  have h1 := (Real.hasDerivAt_exp (forcingIntegral α t)).comp t (hasDerivAt_forcingIntegral hα t)
  refine (h1.mul_const uBar).congr_deriv ?_
  rw [bgVelocity_def]; ring

/-- ODE identity $r_\alpha'(t) = \frac{\alpha(t)}{2}(r_\alpha(t) + s_\alpha(t))$. -/
theorem hasDerivAt_bgRiemannR {α : ℝ → ℝ} (hα : Continuous α) (a γ ρBar uBar t : ℝ) :
    HasDerivAt (bgRiemannR a γ ρBar uBar α)
      ((α t / 2) * (bgRiemannR a γ ρBar uBar α t + bgRiemannS a γ ρBar uBar α t)) t := by
  have heq : bgRiemannR a γ ρBar uBar α =
      fun τ ↦ (1 / 2) * bgVelocity uBar α τ - (1 / (γ - 1)) * isenSoundSpeed a γ ρBar :=
    funext (bgRiemannR_eq_half_sub a γ ρBar uBar α)
  rw [bgRiemannR_add_bgRiemannS, heq]
  refine (((hasDerivAt_bgVelocity hα uBar t).const_mul (1 / 2)).sub_const _).congr_deriv ?_; ring

/-- ODE identity $s_\alpha'(t) = \frac{\alpha(t)}{2}(r_\alpha(t) + s_\alpha(t))$. -/
theorem hasDerivAt_bgRiemannS {α : ℝ → ℝ} (hα : Continuous α) (a γ ρBar uBar t : ℝ) :
    HasDerivAt (bgRiemannS a γ ρBar uBar α)
      ((α t / 2) * (bgRiemannR a γ ρBar uBar α t + bgRiemannS a γ ρBar uBar α t)) t := by
  have heq : bgRiemannS a γ ρBar uBar α =
      fun τ ↦ (1 / 2) * bgVelocity uBar α τ + (1 / (γ - 1)) * isenSoundSpeed a γ ρBar :=
    funext (bgRiemannS_eq_half_add a γ ρBar uBar α)
  rw [bgRiemannR_add_bgRiemannS, heq]
  refine (((hasDerivAt_bgVelocity hα uBar t).const_mul (1 / 2)).add_const _).congr_deriv ?_; ring

/-- $C^1$ regularity of `bgVelocity` for continuous $\alpha$. -/
theorem contDiff_one_bgVelocity {α : ℝ → ℝ} (hα : Continuous α) (uBar : ℝ) :
    ContDiff ℝ 1 (bgVelocity uBar α) := by
  have hF : ContDiff ℝ 1 (forcingIntegral α) := by
    simpa using contDiff_forcingIntegral (n := 0) (contDiff_zero.mpr hα)
  exact (Real.contDiff_exp.comp hF).mul contDiff_const

/-- $C^1$ regularity of `bgRiemannR` for continuous $\alpha$. -/
theorem contDiff_one_bgRiemannR {α : ℝ → ℝ} (hα : Continuous α) (a γ ρBar uBar : ℝ) :
    ContDiff ℝ 1 (bgRiemannR a γ ρBar uBar α) := by
  have heq : bgRiemannR a γ ρBar uBar α =
      fun τ ↦ (1 / 2) * bgVelocity uBar α τ - (1 / (γ - 1)) * isenSoundSpeed a γ ρBar :=
    funext (bgRiemannR_eq_half_sub a γ ρBar uBar α)
  rw [heq]; exact (contDiff_const.mul (contDiff_one_bgVelocity hα uBar)).sub contDiff_const

/-- $C^1$ regularity of `bgRiemannS` for continuous $\alpha$. -/
theorem contDiff_one_bgRiemannS {α : ℝ → ℝ} (hα : Continuous α) (a γ ρBar uBar : ℝ) :
    ContDiff ℝ 1 (bgRiemannS a γ ρBar uBar α) := by
  have heq : bgRiemannS a γ ρBar uBar α =
      fun τ ↦ (1 / 2) * bgVelocity uBar α τ + (1 / (γ - 1)) * isenSoundSpeed a γ ρBar :=
    funext (bgRiemannS_eq_half_add a γ ρBar uBar α)
  rw [heq]; exact (contDiff_const.mul (contDiff_one_bgVelocity hα uBar)).add contDiff_const

/-- Evaluation of `lambda1OfRiemann` along `(bgRiemannR, bgRiemannS)`. -/
theorem lambda1OfRiemann_bg_eq {a γ ρBar uBar : ℝ} (hγ : γ ≠ 1) (α : ℝ → ℝ) (t : ℝ) :
    lambda1OfRiemann γ (bgRiemannR a γ ρBar uBar α t) (bgRiemannS a γ ρBar uBar α t) =
      bgVelocity uBar α t - isenSoundSpeed a γ ρBar := by
  rw [bgRiemannR_def, bgRiemannS_def, lambda1OfRiemann_riemannInvariant hγ, eulerLambda1_def]

/-- Evaluation of `lambda2OfRiemann` along `(bgRiemannR, bgRiemannS)`. -/
theorem lambda2OfRiemann_bg_eq {a γ ρBar uBar : ℝ} (hγ : γ ≠ 1) (α : ℝ → ℝ) (t : ℝ) :
    lambda2OfRiemann γ (bgRiemannR a γ ρBar uBar α t) (bgRiemannS a γ ρBar uBar α t) =
      bgVelocity uBar α t + isenSoundSpeed a γ ρBar := by
  rw [bgRiemannR_def, bgRiemannS_def, lambda2OfRiemann_riemannInvariant hγ, eulerLambda2_def]

end BackgroundState

end Papers.arxiv_2207_09116

end
