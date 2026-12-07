module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A M Ishtiaque Mahbub, Viet-Anh Le, Andreas
   A. Malikopoulos, "A Safety-Prioritized Receding Horizon Control Framework for Platoon
   Formation in a Mixed Traffic Environment", arXiv:2205.10673 (v2),
   https://arxiv.org/abs/2205.10673. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_10673.Feasibility

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Platoon Formation Feasibility, Catch-Up Timing, and Roadway Screens

This module formalizes, under standard Lean axioms, leader-to-tail excess spacing,
piecewise-braking catch-up timing formulas, trajectory-level necessary roadway feasibility
screens, and multi-vehicle boundary counterexamples in `arXiv:2205.10673v2`.

## Main declarations

* **Leader-to-tail excess spacing (`\Delta p_s`)**: `excessSpacing`,
  `excessSpacing_eq_leader_sub_last`, `excessSpacing_congr_of_informationSet_eq`,
  `IsRearEndSafeAt.excessSpacing_nonneg`, `IsPlatoonFormedAt.tendsto_excessSpacing_zero`, and
  `IsPlatoonFormedAt.excessSpacing_eq_zero_of_continuousAt`.
* **Braking catch-up displacement and catch-up timing**: `piecewiseBrakingPos_shift`,
  `brakingCatchUpDisplacement`, `catchUpDurationShort`, `catchUpShortDiscriminant_pos`,
  `catchUpShortDiscriminant_nonneg`, `catchUpDurationLongLiteral`, `catchUpDurationLong`,
  `catchUpDurationShort_mem_Ioc_iff_and_attains`, and `catchUpDurationLong_attains_and_le_iff`.
* **Trajectory-level displacement identity and roadway screens**:
  `IsPlatoonControlSolution.excessSpacing_add_speedShift_eq`,
  `IsPlatoonControlSolution.excessSpacing_le_brakingCatchUp_envelope`,
  `not_isPlatoonControlSolution_of_excessSpacing_gt`, and
  `not_isPlatoonControlSolution_of_excessSpacing_gt_closedForm`.
* **Multi-vehicle counterexamples on `IsPlatoonControlSolution` carriers**:
  `counterexample_lemma2_case_a_not_sufficient` and `counterexample_lemma2_case_b_literal_sign`.

## Source correspondence

* `main.tex`, `\label{eq:feasiblity_platoon_2}`: `excessSpacing`,
  `brakingCatchUpDisplacement`, `catchUpDurationShort`, `catchUpDurationLongLiteral`,
  `catchUpDurationLong`, `catchUpDurationShort_mem_Ioc_iff_and_attains`,
  `catchUpDurationLong_attains_and_le_iff`.
* `main.tex`, Remark 4 (`main.tex:436-439`):
  `IsPlatoonControlSolution.excessSpacing_add_speedShift_eq`,
  `IsPlatoonControlSolution.excessSpacing_le_brakingCatchUp_envelope`,
  `not_isPlatoonControlSolution_of_excessSpacing_gt`,
  `not_isPlatoonControlSolution_of_excessSpacing_gt_closedForm`,
  `counterexample_lemma2_case_a_not_sufficient`.

## Formalization Notes

* **Sufficiency vs. necessary screen in Lemma 2 (`arXiv:2205.10673v2`, and Remark 4,
  `main.tex:436-439`)**:
  Lemma 2 states that Problem 1 is feasible if (11) (`L_s > L`) or (12) (`L_s ≤ L`) holds, while
  Remark 4 notes these conditions do not guarantee a solution to Problem 1. Because the proof's
  balance compares constant-speed tail travel against maximum CAV `1` braking without enforcing
  `v_i(t^p) = v_1(t^p)` under bounded `u_{\max}` or dynamic safe gaps `\rho_i v_1(t^p) + s_0`,
  (11) can hold when no `IsPlatoonControlSolution` exists; see
  `counterexample_lemma2_case_a_not_sufficient`.
* **Sign and guard discrepancies in Lemma 2 Case (b) (`arXiv:2205.10673v2`, `main.tex:417-435`)**:
  In Case (b) (`L_s ≤ L`, printed as `L_s ≥ L` at `main.tex:433`), closing `\Delta p_s > 0`
  post-switch requires `v_N(t^0)\tau_p - (L_s + v_{\min}(\tau_p - \tau_s)) = \Delta p_s`, giving
  `\tau_p = (-\Delta p_s + v_{\min}\tau_s - L_s) / (v_{\min} - v_N(t^0))` under
  `v_N(t^0) > v_{\min}` and repaired `\tau_2`. Solving the negated equation in `main.tex:433-434`
  flips the sign on `\Delta p_s` in (12), making the literal ratio negative on admissible
  long-road solutions; see `counterexample_lemma2_case_b_literal_sign`.
-/

public section

namespace Papers.arxiv_2205_10673

/-! ### 1. Leader-to-Tail Excess Spacing -/

/-- Total excess spacing `\Delta p_s(t) = \sum_{i=2}^N (\Delta p_i(t) - s_i(t))` on `hdvSet N`. -/
def excessSpacing {T : Type*} (N : ℕ) (lc s₀ : ℝ) (ρ : ℕ → ℝ) (p v : ℕ → T → ℝ) (t : T) : ℝ :=
  ∑ i ∈ hdvSet N, (headway lc p i t - vehicleSafeGap ρ s₀ v i t)

theorem excessSpacing_def {T : Type*} (N : ℕ) (lc s₀ : ℝ) (ρ : ℕ → ℝ) (p v : ℕ → T → ℝ) (t : T) :
    excessSpacing N lc s₀ ρ p v t =
      ∑ i ∈ hdvSet N, (headway lc p i t - vehicleSafeGap ρ s₀ v i t) := by rfl

@[simp, grind =] theorem excessSpacing_apply {T : Type*} (N : ℕ) (lc s₀ : ℝ) (ρ : ℕ → ℝ)
    (p v : ℕ → T → ℝ) (t : T) :
    excessSpacing N lc s₀ ρ p v t =
      ∑ i ∈ hdvSet N, (headway lc p i t - vehicleSafeGap ρ s₀ v i t) := by rfl

/-- Telescoping expansion of `excessSpacing` via `p 1 t`, `p N t`, and speeds (`1 ≤ N`). -/
theorem excessSpacing_eq_leader_sub_last {T : Type*} {N : ℕ} (hN : 1 ≤ N)
    (lc s₀ : ℝ) (ρ : ℕ → ℝ) (p v : ℕ → T → ℝ) (t : T) :
    excessSpacing N lc s₀ ρ p v t = (p 1 t - p N t - ((N : ℝ) - 1) * lc) -
      (((N : ℝ) - 1) * s₀ + ∑ i ∈ hdvSet N, ρ i * v i t) := by
  rw [excessSpacing_def, sum_hdvSet_headway_sub_vehicleSafeGap hN]

/-- Equality of `informationSet N` at `t` implies equality of `excessSpacing N` at `t`. -/
theorem excessSpacing_congr_of_informationSet_eq {T : Type*} {N : ℕ} (lc s₀ : ℝ) (ρ : ℕ → ℝ)
    {p₁ v₁ p₂ v₂ : ℕ → T → ℝ} {t : T}
    (hI : informationSet N p₁ v₁ t = informationSet N p₂ v₂ t) :
    excessSpacing N lc s₀ ρ p₁ v₁ t = excessSpacing N lc s₀ ρ p₂ v₂ t := by
  have hobs := observables_congr_of_informationSet_eq hI
  rw [excessSpacing_def, excessSpacing_def]; refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hiV := hdvSet_subset_vehicleSet N hi
  rw [hobs.2.1 lc i hiV, hobs.2.2.2.1 ρ s₀ i hiV]

/-- Rear-end safety across any superset `S` of `hdvSet N` implies `0 ≤ excessSpacing`. -/
theorem IsRearEndSafeAt.excessSpacing_nonneg {T : Type*} {N : ℕ} {lc s₀ : ℝ} {ρ : ℕ → ℝ}
    {p v : ℕ → T → ℝ} {S : Finset ℕ} {t : T}
    (hsafe : IsRearEndSafeAt lc s₀ ρ p v S t) (hsub : hdvSet N ⊆ S) :
    0 ≤ excessSpacing N lc s₀ ρ p v t := by
  rw [excessSpacing_def]; rw [isRearEndSafeAt_iff] at hsafe
  exact Finset.sum_nonneg fun i hi ↦ sub_nonneg.mpr (hsafe i (hsub hi))

/-- Along any trajectory achieving `IsPlatoonFormedAt` at `tp`, `excessSpacing` tends to `0`. -/
theorem IsPlatoonFormedAt.tendsto_excessSpacing_zero {N : ℕ} {lc s₀ : ℝ} {ρ : ℕ → ℝ}
    {p v : ℕ → ℝ → ℝ} {tp : ℝ} (h : IsPlatoonFormedAt N lc s₀ ρ p v tp) :
    Filter.Tendsto (excessSpacing N lc s₀ ρ p v) (nhds tp) (nhds 0) := by
  rw [funext (excessSpacing_def N lc s₀ ρ p v)]; exact h.tendsto_sum_headway_sub_vehicleSafeGap

/-- Under continuity at `tp`, `IsPlatoonFormedAt` implies `excessSpacing N lc s₀ ρ p v tp = 0`. -/
theorem IsPlatoonFormedAt.excessSpacing_eq_zero_of_continuousAt {N : ℕ} {lc s₀ : ℝ} {ρ : ℕ → ℝ}
    {p v : ℕ → ℝ → ℝ} {tp : ℝ} (h : IsPlatoonFormedAt N lc s₀ ρ p v tp)
    (hcont : ∀ i ∈ platoonSet N, ContinuousAt (p i) tp ∧ ContinuousAt (v i) tp) :
    excessSpacing N lc s₀ ρ p v tp = 0 := by
  rw [excessSpacing_def]; exact Finset.sum_eq_zero fun i hi ↦
    sub_eq_zero.mpr (((isPlatoonFormedAt_iff_of_continuousAt hcont).mp h).1 i hi)

/-! ### 2. Braking Catch-Up Displacement and Catch-Up Timing -/

/-- Space-time shift invariance of net displacement along `piecewiseBrakingPos`. -/
theorem piecewiseBrakingPos_shift (p₁₀ t₀ vMin v₁₀ uMin τp : ℝ) :
    piecewiseBrakingPos p₁₀ t₀ vMin v₁₀ uMin (t₀ + τp) - p₁₀ =
      piecewiseBrakingPos 0 0 vMin v₁₀ uMin τp := by
  rw [piecewiseBrakingPos_def, piecewiseBrakingPos_def, add_sub_cancel_left, sub_zero]
  split_ifs <;> linarith

/-- Net catch-up displacement `v_{N0} \tau_p - p_{\mathrm{brake}}(0, 0, \tau_p)` over `τp`. -/
noncomputable def brakingCatchUpDisplacement (vMin v₁₀ vN₀ uMin τp : ℝ) : ℝ :=
  vN₀ * τp - piecewiseBrakingPos 0 0 vMin v₁₀ uMin τp

theorem brakingCatchUpDisplacement_def (vMin v₁₀ vN₀ uMin τp : ℝ) :
    brakingCatchUpDisplacement vMin v₁₀ vN₀ uMin τp =
      vN₀ * τp - piecewiseBrakingPos 0 0 vMin v₁₀ uMin τp := by rfl

@[simp, grind =] theorem brakingCatchUpDisplacement_zero (vMin v₁₀ vN₀ uMin : ℝ) :
    brakingCatchUpDisplacement vMin v₁₀ vN₀ uMin 0 = 0 := by
  rw [brakingCatchUpDisplacement_def, piecewiseBrakingPos_at_init, mul_zero, sub_self]

/-- Pre-switch quadratic expansion of `brakingCatchUpDisplacement` (`0 ≤ τp ≤ τs`). -/
theorem brakingCatchUpDisplacement_of_le_switch {vMin v₁₀ vN₀ uMin τp : ℝ}
    (hτ₀ : 0 ≤ τp) (hτs : τp ≤ switchingDuration vMin v₁₀ uMin) :
    brakingCatchUpDisplacement vMin v₁₀ vN₀ uMin τp =
      (vN₀ - v₁₀) * τp - (1 / 2) * uMin * τp ^ 2 := by
  rw [brakingCatchUpDisplacement_def, piecewiseBrakingPos_of_mem_preSwitch ⟨hτ₀, by linarith⟩]
  ring

/-- Post-switch affine expansion (`uMin < 0`, `vMin ≤ v₁₀`, `τs ≤ τp`). -/
theorem brakingCatchUpDisplacement_of_ge_switch {vMin v₁₀ vN₀ uMin τp : ℝ}
    (hu : uMin < 0) (hv : vMin ≤ v₁₀) (hτs : switchingDuration vMin v₁₀ uMin ≤ τp) :
    brakingCatchUpDisplacement vMin v₁₀ vN₀ uMin τp = (vN₀ - vMin) * τp +
      vMin * switchingDuration vMin v₁₀ uMin - switchingDistance vMin v₁₀ uMin := by
  rw [brakingCatchUpDisplacement_def, piecewiseBrakingPos_of_ge_switch hu hv (by linarith)]; ring

/-- Monotonicity of `brakingCatchUpDisplacement` on `[0, +∞)` (`uMin < 0`, `vMin ≤ v₁₀ ≤ vN₀`). -/
theorem monotoneOn_brakingCatchUpDisplacement {vMin v₁₀ vN₀ uMin : ℝ}
    (hu : uMin < 0) (hv₁₀ : vMin ≤ v₁₀) (hvN₀ : v₁₀ ≤ vN₀) :
    MonotoneOn (brakingCatchUpDisplacement vMin v₁₀ vN₀ uMin) (Set.Ici 0) := by
  intro τ₁ hτ₁ τ₂ _ hle; rw [brakingCatchUpDisplacement_def, brakingCatchUpDisplacement_def]
  have hpb := (isVehicleTrajectoryOn_piecewiseBraking 0 0 τ₂ hu hv₁₀).mono hτ₁ le_rfl
  linarith [hpb.pos_le_of_vel_le (vUpper := vN₀) ⟨hle, le_rfl⟩ fun s hs ↦
    ((piecewiseBraking_bounds hu hv₁₀ (Set.mem_Ici.mp hτ₁ |>.trans hs.1)).1.2).trans hvN₀]

/-- Value of `brakingCatchUpDisplacement` at `horizonUpperBound L vMin v₁₀ uMin`. -/
theorem brakingCatchUpDisplacement_at_horizonUpperBound {L vMin v₁₀ vN₀ uMin : ℝ}
    (hL : 0 < L) (hu : uMin < 0) (hvMin : 0 < vMin) (hv₁₀ : vMin ≤ v₁₀) :
    brakingCatchUpDisplacement vMin v₁₀ vN₀ uMin (horizonUpperBound L vMin v₁₀ uMin) =
      vN₀ * horizonUpperBound L vMin v₁₀ uMin - L := by
  have hatt := (piecewiseBraking_attains_horizonUpperBound 0 0 hL hu hvMin hv₁₀).1
  rw [zero_add, zero_add] at hatt; rw [brakingCatchUpDisplacement_def, hatt]

/-- Pre-switch catch-up duration
`((v_{N0} - v_{10}) - \sqrt{(v_{N0} - v_{10})^2 - 2 u_{\min} \Delta p_s}) / u_{\min}`. -/
noncomputable def catchUpDurationShort (v₁₀ vN₀ uMin Δps : ℝ) : ℝ :=
  (vN₀ - v₁₀ - Real.sqrt ((vN₀ - v₁₀) ^ 2 - 2 * uMin * Δps)) / uMin

theorem catchUpDurationShort_def (v₁₀ vN₀ uMin Δps : ℝ) :
    catchUpDurationShort v₁₀ vN₀ uMin Δps =
      (vN₀ - v₁₀ - Real.sqrt ((vN₀ - v₁₀) ^ 2 - 2 * uMin * Δps)) / uMin := by rfl

/-- Strict positivity of `(vN₀ - v₁₀)^2 - 2 uMin Δps` when `uMin < 0` and `0 < Δps`. -/
theorem catchUpShortDiscriminant_pos (v₁₀ vN₀ : ℝ) {uMin Δps : ℝ} (hu : uMin < 0) (hΔ : 0 < Δps) :
    0 < (vN₀ - v₁₀) ^ 2 - 2 * uMin * Δps := by nlinarith [sq_nonneg (vN₀ - v₁₀)]

/-- Nonnegativity of `(vN₀ - v₁₀)^2 - 2 uMin Δps` when `uMin < 0` and `0 ≤ Δps`. -/
theorem catchUpShortDiscriminant_nonneg (v₁₀ vN₀ : ℝ) {uMin Δps : ℝ} (hu : uMin < 0)
    (hΔ : 0 ≤ Δps) : 0 ≤ (vN₀ - v₁₀) ^ 2 - 2 * uMin * Δps := by nlinarith [sq_nonneg (vN₀ - v₁₀)]

/-- Strict positivity of `catchUpDurationShort` whenever `uMin < 0` and `0 < Δps`. -/
theorem catchUpDurationShort_pos (v₁₀ vN₀ : ℝ) {uMin Δps : ℝ} (hu : uMin < 0) (hΔ : 0 < Δps) :
    0 < catchUpDurationShort v₁₀ vN₀ uMin Δps := by
  rw [catchUpDurationShort_def]
  have hlt := Real.sqrt_lt_sqrt (sq_nonneg (vN₀ - v₁₀)) (by nlinarith :
    (vN₀ - v₁₀) ^ 2 < (vN₀ - v₁₀) ^ 2 - 2 * uMin * Δps)
  rw [Real.sqrt_sq_eq_abs] at hlt
  exact div_pos_of_neg_of_neg (by linarith [le_abs_self (vN₀ - v₁₀)]) hu

/-- Quadratic identity `(vN₀ - v₁₀) τp - (1 / 2) uMin τp^2 = Δps` for `catchUpDurationShort`. -/
theorem quad_catchUpDurationShort {v₁₀ vN₀ uMin Δps : ℝ} (hu : uMin ≠ 0)
    (hrad : 0 ≤ (vN₀ - v₁₀) ^ 2 - 2 * uMin * Δps) :
    (vN₀ - v₁₀) * catchUpDurationShort v₁₀ vN₀ uMin Δps -
      (1 / 2) * uMin * (catchUpDurationShort v₁₀ vN₀ uMin Δps) ^ 2 = Δps := by
  rw [catchUpDurationShort_def]; have hsq := Real.sq_sqrt hrad; field_simp [hu]; nlinarith [hsq]

/-- Pre-switch catch-up characterization on short roadways `0 < L < switchingDistance`
(`uMin < 0`, `0 ≤ vMin ≤ v₁₀`, and `0 < Δps` or `v₁₀ ≤ vN₀`). -/
theorem catchUpDurationShort_mem_Ioc_iff_and_attains (p₁₀ t₀ : ℝ)
    {L vMin v₁₀ vN₀ uMin Δps : ℝ} (hu : uMin < 0) (hvMin : 0 ≤ vMin) (hv₁₀ : vMin ≤ v₁₀)
    (hL₀ : 0 < L) (hL : L < switchingDistance vMin v₁₀ uMin) (hdom : 0 < Δps ∨ v₁₀ ≤ vN₀) :
    ((0 < catchUpDurationShort v₁₀ vN₀ uMin Δps ∧
        catchUpDurationShort v₁₀ vN₀ uMin Δps ≤ horizonUpperShort L v₁₀ uMin) ↔
      (0 < Δps ∧ Δps ≤ vN₀ * horizonUpperShort L v₁₀ uMin - L)) ∧
    ((0 < catchUpDurationShort v₁₀ vN₀ uMin Δps ∧
        catchUpDurationShort v₁₀ vN₀ uMin Δps ≤ horizonUpperShort L v₁₀ uMin) →
      catchUpDurationShort v₁₀ vN₀ uMin Δps < switchingDuration vMin v₁₀ uMin ∧
        brakingCatchUpDisplacement vMin v₁₀ vN₀ uMin
          (catchUpDurationShort v₁₀ vN₀ uMin Δps) = Δps ∧
        piecewiseBrakingPos p₁₀ t₀ vMin v₁₀ uMin
          (t₀ + catchUpDurationShort v₁₀ vN₀ uMin Δps) - p₁₀ ≤ L) := by
  let τp := catchUpDurationShort v₁₀ vN₀ uMin Δps; let τ₁ := horizonUpperShort L v₁₀ uMin
  have hradL := (sq_nonneg vMin).trans (sq_le_radicand_of_le_switchingDistance hu hL.le)
  have hτ₁_pos : 0 < τ₁ := horizonUpperShort_pos hu (by nlinarith [hvMin.trans hv₁₀]) hL₀ hL.le
  have hquadL := quad_horizonUpperShort hu.ne hradL
  have hiff_of_pos (hΔ : 0 < Δps) : (0 < τp ∧ τp ≤ τ₁) ↔ (0 < Δps ∧ Δps ≤ vN₀ * τ₁ - L) := by
    have hτp_pos : 0 < τp := catchUpDurationShort_pos v₁₀ vN₀ hu hΔ
    have hquadp :=
      quad_catchUpDurationShort hu.ne (catchUpShortDiscriminant_nonneg v₁₀ vN₀ hu hΔ.le)
    have hmul3 : uMin * (τ₁ * τp) < 0 := mul_neg_of_neg_of_pos hu (mul_pos hτ₁_pos hτp_pos)
    have hslope_mul : 0 < τp * ((vN₀ - v₁₀) - (1 / 2) * uMin * (τ₁ + τp)) := by
      linarith [show τp * ((vN₀ - v₁₀) - (1 / 2) * uMin * (τ₁ + τp)) =
        ((vN₀ - v₁₀) * τp - (1 / 2) * uMin * τp ^ 2) - (1 / 2) * (uMin * (τ₁ * τp)) by ring]
    have hslope_pos : 0 < (vN₀ - v₁₀) - (1 / 2) * uMin * (τ₁ + τp) := by nlinarith
    have hdiff : (vN₀ * τ₁ - L) - Δps =
        (τ₁ - τp) * ((vN₀ - v₁₀) - (1 / 2) * uMin * (τ₁ + τp)) := by linarith
    exact ⟨fun ⟨_, _⟩ ↦ ⟨hΔ, by nlinarith⟩, fun ⟨_, _⟩ ↦ ⟨hτp_pos, by nlinarith⟩⟩
  have hiff : (0 < τp ∧ τp ≤ τ₁) ↔ (0 < Δps ∧ Δps ≤ vN₀ * τ₁ - L) := by
    rcases hdom with hΔ | hvN₀
    · exact hiff_of_pos hΔ
    · by_cases hΔ : 0 < Δps
      · exact hiff_of_pos hΔ
      · push Not at hΔ
        have hsqrt_le : Real.sqrt ((vN₀ - v₁₀) ^ 2 - 2 * uMin * Δps) ≤ vN₀ - v₁₀ :=
          (Real.sqrt_le_sqrt (by nlinarith)).trans (Real.sqrt_sq (sub_nonneg.mpr hvN₀)).le
        have hτp_nonpos : τp ≤ 0 := by
          dsimp only [τp]; rw [catchUpDurationShort_def]
          exact div_nonpos_of_nonneg_of_nonpos (by linarith) hu.le
        exact ⟨fun ⟨hpos, _⟩ ↦ absurd hpos (not_lt.mpr hτp_nonpos),
          fun ⟨hpos, _⟩ ↦ absurd hpos (not_lt.mpr hΔ)⟩
  refine ⟨hiff, fun hmem ↦ ?_⟩; have hΔ : 0 < Δps := (hiff.mp hmem).1
  have hτp_lt_sw := hmem.2.trans_lt (horizonUpperShort_lt_switchingDuration hu hvMin hL)
  refine ⟨hτp_lt_sw, ?_, ?_⟩
  · rw [brakingCatchUpDisplacement_of_le_switch hmem.1.le hτp_lt_sw.le]
    exact quad_catchUpDurationShort hu.ne (catchUpShortDiscriminant_nonneg v₁₀ vN₀ hu hΔ.le)
  · have hpb := (isVehicleTrajectoryOn_piecewiseBraking p₁₀ t₀ (t₀ + τ₁) hu hv₁₀).mono
      (s₀ := t₀ + τp) (s₁ := t₀ + τ₁) (by linarith [hmem.1]) le_rfl
    linarith [hpb.pos_ge_of_vel_ge ⟨by linarith [hmem.2], le_rfl⟩ (vLower := 0) fun s hs ↦
      hvMin.trans (piecewiseBraking_bounds hu hv₁₀ (by linarith [hmem.1, hs.1])).1.1,
      piecewiseBrakingPos_at_horizonUpperShort p₁₀ t₀ hu hvMin hv₁₀ hL₀.le hL.le]

/-- Literal printed post-switch catch-up ratio
`(\Delta p_s + v_{\min} \tau_s - L_s) / (v_{\min} - v_{N0})`. -/
noncomputable def catchUpDurationLongLiteral (vMin v₁₀ vN₀ uMin Δps : ℝ) : ℝ :=
  (Δps + vMin * switchingDuration vMin v₁₀ uMin - switchingDistance vMin v₁₀ uMin) / (vMin - vN₀)

theorem catchUpDurationLongLiteral_def (vMin v₁₀ vN₀ uMin Δps : ℝ) :
    catchUpDurationLongLiteral vMin v₁₀ vN₀ uMin Δps =
      (Δps + vMin * switchingDuration vMin v₁₀ uMin - switchingDistance vMin v₁₀ uMin) /
        (vMin - vN₀) := by rfl

/-- Repaired post-switch catch-up duration
`(-\Delta p_s + v_{\min} \tau_s - L_s) / (v_{\min} - v_{N0})`. -/
noncomputable def catchUpDurationLong (vMin v₁₀ vN₀ uMin Δps : ℝ) : ℝ :=
  (-Δps + vMin * switchingDuration vMin v₁₀ uMin - switchingDistance vMin v₁₀ uMin) / (vMin - vN₀)

theorem catchUpDurationLong_def (vMin v₁₀ vN₀ uMin Δps : ℝ) :
    catchUpDurationLong vMin v₁₀ vN₀ uMin Δps =
      (-Δps + vMin * switchingDuration vMin v₁₀ uMin - switchingDistance vMin v₁₀ uMin) /
        (vMin - vN₀) := by rfl

/-- Positive-denominator form `(\Delta p_s + L_s - v_{\min} \tau_s) / (v_{N0} - v_{\min})`. -/
theorem catchUpDurationLong_eq_pos_denom (vMin v₁₀ vN₀ uMin Δps : ℝ) :
    catchUpDurationLong vMin v₁₀ vN₀ uMin Δps =
      (Δps + switchingDistance vMin v₁₀ uMin - vMin * switchingDuration vMin v₁₀ uMin) /
        (vN₀ - vMin) := by rw [catchUpDurationLong_def, ← neg_div_neg_eq]; congr 1 <;> ring

/-- Positivity of `catchUpDurationLong` (`uMin < 0`, `vMin ≤ v₁₀`, `vMin < vN₀`, `0 < Δps`). -/
theorem catchUpDurationLong_pos {vMin v₁₀ vN₀ uMin Δps : ℝ} (hu : uMin < 0)
    (hv₁₀ : vMin ≤ v₁₀) (hvN₀ : vMin < vN₀) (hΔ : 0 < Δps) :
    0 < catchUpDurationLong vMin v₁₀ vN₀ uMin Δps := by
  rw [catchUpDurationLong_eq_pos_denom]; have hτs := switchingDuration_nonneg hu hv₁₀
  have hdiff : 0 ≤ switchingDistance vMin v₁₀ uMin - vMin * switchingDuration vMin v₁₀ uMin := by
    rw [switchingDistance_eq_avg_mul_duration]; nlinarith
  exact div_pos (by linarith) (sub_pos.mpr hvN₀)

/-- Post-switch catch-up characterization on long roadways `switchingDistance ≤ L` (`uMin < 0`,
`0 < vMin ≤ v₁₀`, `vMin < vN₀`, and post-switch `Δps`). -/
theorem catchUpDurationLong_attains_and_le_iff (p₁₀ t₀ : ℝ)
    {L vMin v₁₀ vN₀ uMin Δps : ℝ} (hu : uMin < 0) (hvMin : 0 < vMin) (hv₁₀ : vMin ≤ v₁₀)
    (hvN₀ : vMin < vN₀) (hL : switchingDistance vMin v₁₀ uMin ≤ L)
    (hpost : brakingCatchUpDisplacement vMin v₁₀ vN₀ uMin
      (switchingDuration vMin v₁₀ uMin) ≤ Δps) :
    switchingDuration vMin v₁₀ uMin ≤ catchUpDurationLong vMin v₁₀ vN₀ uMin Δps ∧
      brakingCatchUpDisplacement vMin v₁₀ vN₀ uMin
        (catchUpDurationLong vMin v₁₀ vN₀ uMin Δps) = Δps ∧
      (catchUpDurationLong vMin v₁₀ vN₀ uMin Δps ≤ horizonUpperLong L vMin v₁₀ uMin ↔
        Δps ≤ vN₀ * horizonUpperLong L vMin v₁₀ uMin - L) ∧
      (catchUpDurationLong vMin v₁₀ vN₀ uMin Δps ≤ horizonUpperLong L vMin v₁₀ uMin →
        piecewiseBrakingPos p₁₀ t₀ vMin v₁₀ uMin
          (t₀ + catchUpDurationLong vMin v₁₀ vN₀ uMin Δps) - p₁₀ ≤ L) := by
  let τs := switchingDuration vMin v₁₀ uMin; let Ls := switchingDistance vMin v₁₀ uMin
  let τp := catchUpDurationLong vMin v₁₀ vN₀ uMin Δps; let τ₂ := horizonUpperLong L vMin v₁₀ uMin
  have hden : 0 < vN₀ - vMin := sub_pos.mpr hvN₀
  rw [brakingCatchUpDisplacement_of_ge_switch hu hv₁₀ le_rfl] at hpost
  have hτp_eq : (vN₀ - vMin) * τp = Δps + Ls - vMin * τs := by
    dsimp only [τp, Ls, τs]; rw [catchUpDurationLong_eq_pos_denom, mul_div_cancel₀ _ hden.ne']
  have hτs_le : τs ≤ τp := by nlinarith
  have hatt : brakingCatchUpDisplacement vMin v₁₀ vN₀ uMin τp = Δps := by
    rw [brakingCatchUpDisplacement_of_ge_switch hu hv₁₀ hτs_le]; linarith [hτp_eq]
  have hL_eq : vMin * (τ₂ - τs) = L - Ls := by
    dsimp only [τ₂, τs, Ls]
    rw [horizonUpperLong_eq_switchingDuration_add, add_sub_cancel_left,
      mul_div_cancel₀ _ hvMin.ne']
  have hiff : τp ≤ τ₂ ↔ Δps ≤ vN₀ * τ₂ - L := by
    have hrel : (vN₀ * τ₂ - L) - Δps = (vN₀ - vMin) * (τ₂ - τp) := by linarith [hτp_eq, hL_eq]
    exact ⟨fun _ ↦ by nlinarith, fun _ ↦ by nlinarith⟩
  refine ⟨hτs_le, hatt, hiff, fun hle ↦ ?_⟩
  have hτs_nonneg : 0 ≤ τs := switchingDuration_nonneg hu hv₁₀
  linarith [(strictMonoOn_piecewiseBrakingPos p₁₀ t₀ hu hvMin hv₁₀).monotoneOn
    (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith))
    (by linarith : t₀ + τp ≤ t₀ + τ₂),
    piecewiseBrakingPos_at_horizonUpperLong p₁₀ t₀ hu hv₁₀ hvMin hL]

/-! ### 3. Trajectory-Level Displacement Identity and Roadway Feasibility Screens -/

section TrajectoryScreens

variable {N : ℕ} {vMin vMax uMin uMax lc s₀ : ℝ} {ρ : ℕ → ℝ} {S : Finset ℕ}
  {p v u : ℕ → ℝ → ℝ} {t₀ tp tf : ℝ}

private lemma IsPlatoonControlSolution.platoonFormed_pointwise
    (hsol : IsPlatoonControlSolution N vMin vMax uMin uMax lc s₀ ρ S p v u t₀ tp tf) :
    (∀ i ∈ hdvSet N, headway lc p i tp = vehicleSafeGap ρ s₀ v i tp) ∧
      (∀ i ∈ platoonSet N, v i tp = v 1 tp) := by
  rw [isPlatoonControlSolution_iff] at hsol; obtain ⟨_, htp₀, htpf, htraj, _, _, hform⟩ := hsol
  rw [isPlatoonFormedAt_iff, isPlatoonFormedAtOn_iff_tendsto_zero] at hform
  let I := Set.Icc t₀ (t₀ + tf); have htp_mem : tp ∈ I := ⟨htp₀.le, htpf⟩
  have hne := mem_closure_iff_nhdsWithin_neBot.mp (subset_closure htp_mem)
  rw [← forall_hdvSet_approachRate_eq_zero_iff]; refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have hiP := hdvSet_subset_platoonSet N hi
    have hpredP : i - 1 ∈ platoonSet N := by rw [mem_hdvSet] at hi; rw [mem_platoonSet]; omega
    have hcont : ContinuousWithinAt
        (fun t ↦ headway lc p i t - vehicleSafeGap ρ s₀ v i t) I tp := by
      simp only [headway_def, vehicleSafeGap_def, safeGap_def]
      exact ((((htraj (i - 1) hpredP).continuousOn_pos _ htp_mem).sub
        ((htraj i hiP).continuousOn_pos _ htp_mem)).sub continuousWithinAt_const).sub
        ((continuousWithinAt_const.mul ((htraj i hiP).continuousOn_vel _ htp_mem)).add
          continuousWithinAt_const)
    exact sub_eq_zero.mp (@tendsto_nhds_unique _ _ _ _ _ _ _ _ hne hcont
      ((hform i hi).1.mono_left nhdsWithin_le_nhds))
  · have hiP := hdvSet_subset_platoonSet N hi
    have hpredP : i - 1 ∈ platoonSet N := by rw [mem_hdvSet] at hi; rw [mem_platoonSet]; omega
    exact @tendsto_nhds_unique _ _ _ _ _ _ _ _ hne
      (((htraj (i - 1) hpredP).continuousOn_vel _ htp_mem).sub
        ((htraj i hiP).continuousOn_vel _ htp_mem)) ((hform i hi).2.mono_left nhdsWithin_le_nhds)

/-- Exact leader-to-tail displacement identity along any `IsPlatoonControlSolution` (`2 ≤ N`). -/
theorem IsPlatoonControlSolution.excessSpacing_add_speedShift_eq
    (hsol : IsPlatoonControlSolution N vMin vMax uMin uMax lc s₀ ρ S p v u t₀ tp tf)
    (hN : 2 ≤ N) :
    excessSpacing N lc s₀ ρ p v t₀ + ∑ i ∈ hdvSet N, ρ i * (v i t₀ - v 1 tp) =
      (p N tp - p N t₀) - (p 1 tp - p 1 t₀) := by
  have hN1 : 1 ≤ N := by omega
  obtain ⟨hgap_tp, hvel_tp⟩ := hsol.platoonFormed_pointwise
  have hex_tp : excessSpacing N lc s₀ ρ p v tp = 0 := by
    rw [excessSpacing_def]; exact Finset.sum_eq_zero fun i hi ↦ sub_eq_zero.mpr (hgap_tp i hi)
  have hv_sum_tp : ∑ i ∈ hdvSet N, ρ i * v i tp = ∑ i ∈ hdvSet N, ρ i * v 1 tp :=
    Finset.sum_congr rfl fun i hi ↦ by rw [hvel_tp i (hdvSet_subset_platoonSet N hi)]
  have hsum_sub : ∑ i ∈ hdvSet N, ρ i * (v i t₀ - v 1 tp) =
      (∑ i ∈ hdvSet N, ρ i * v i t₀) - ∑ i ∈ hdvSet N, ρ i * v 1 tp := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ mul_sub _ _ _
  linarith [excessSpacing_eq_leader_sub_last hN1 lc s₀ ρ p v t₀,
    excessSpacing_eq_leader_sub_last hN1 lc s₀ ρ p v tp]

/-- Necessary braking catch-up envelope along any `IsPlatoonControlSolution` (`2 ≤ N`,
`uMin < 0`), under both maximum-speed and maximum-acceleration tail bounds. -/
theorem IsPlatoonControlSolution.excessSpacing_le_brakingCatchUp_envelope
    (hsol : IsPlatoonControlSolution N vMin vMax uMin uMax lc s₀ ρ S p v u t₀ tp tf)
    (hN : 2 ≤ N) (huMin : uMin < 0) :
    excessSpacing N lc s₀ ρ p v t₀ + ∑ i ∈ hdvSet N, ρ i * (v i t₀ - v 1 tp) ≤
        vMax * (tp - t₀) - piecewiseBrakingPos 0 0 vMin (v 1 t₀) uMin (tp - t₀) ∧
      excessSpacing N lc s₀ ρ p v t₀ + ∑ i ∈ hdvSet N, ρ i * (v i t₀ - v 1 tp) ≤
        v N t₀ * (tp - t₀) + (uMax / 2) * (tp - t₀) ^ 2 -
          piecewiseBrakingPos 0 0 vMin (v 1 t₀) uMin (tp - t₀) := by
  have heq := hsol.excessSpacing_add_speedShift_eq hN
  rw [isPlatoonControlSolution_iff] at hsol; obtain ⟨_, htp₀, htpf, htraj, hbds, _, _⟩ := hsol
  have htp : tp ∈ Set.Icc t₀ (t₀ + tf) := ⟨htp₀.le, htpf⟩
  have h1 : 1 ∈ platoonSet N := mem_platoonSet.mpr (Or.inl rfl)
  have hN_mem : N ∈ platoonSet N := (mem_platoonSet_iff_Icc (by omega)).mpr ⟨by omega, le_rfl⟩
  have hpb_le := (piecewiseBraking_le_of_trajectory (htraj 1 h1) rfl rfl huMin
    (fun t ht ↦ (hbds t ht 1 h1).1.1) (fun t ht ↦ (hbds t ht 1 h1).2.1) tp htp).2
  have hshift := piecewiseBrakingPos_shift (p 1 t₀) t₀ vMin (v 1 t₀) uMin (tp - t₀)
  rw [show t₀ + (tp - t₀) = tp by ring] at hshift
  have hpN_vmax := (htraj N hN_mem).pos_le_of_vel_le htp fun τ hτ ↦
    (hbds τ ⟨hτ.1, hτ.2.trans htpf⟩ N hN_mem).1.2
  have hpN_umax := (htraj N hN_mem).pos_le_of_control_le htp fun τ hτ ↦
    (hbds τ ⟨hτ.1, hτ.2.trans htpf⟩ N hN_mem).2.2
  exact ⟨by linarith, by linarith⟩

/-- Finite-roadway infeasibility screen over `(0, horizonUpperBound L vMin (v 1 t₀) uMin]` when
`2 ≤ N`, `0 < vMin`, `uMin < 0`, `p 1 (t₀ + tf) - p 1 t₀ = L > 0`, and `u 1 ≤ 0`. -/
theorem not_isPlatoonControlSolution_of_excessSpacing_gt {L : ℝ} (hN : 2 ≤ N)
    (hvMin : 0 < vMin) (huMin : uMin < 0) (hL : 0 < L) (hρ : ∀ i ∈ hdvSet N, 0 ≤ ρ i)
    (hpL : p 1 (t₀ + tf) - p 1 t₀ = L) (hu₁ : ∀ t ∈ Set.Icc t₀ (t₀ + tf), u 1 t ≤ 0)
    (hgt : ∀ τ ∈ Set.Ioc 0 (horizonUpperBound L vMin (v 1 t₀) uMin),
      min (brakingCatchUpDisplacement vMin (v 1 t₀) vMax uMin τ)
        (brakingCatchUpDisplacement vMin (v 1 t₀) (v N t₀) uMin τ + (uMax / 2) * τ ^ 2) -
        ∑ i ∈ hdvSet N, ρ i * (v i t₀ - v 1 t₀) <
      excessSpacing N lc s₀ ρ p v t₀) :
    ¬ IsPlatoonControlSolution N vMin vMax uMin uMax lc s₀ ρ S p v u t₀ tp tf := by
  intro hsol; have htf_mem := hsol.finalTime_mem_Icc_horizonBounds hvMin huMin hL hpL hu₁
  have henv := hsol.excessSpacing_le_brakingCatchUp_envelope hN huMin
  rw [isPlatoonControlSolution_iff] at hsol; obtain ⟨_, htp₀, htpf, htraj, _, _, _⟩ := hsol
  have h1 : 1 ∈ platoonSet N := mem_platoonSet.mpr (Or.inl rfl)
  have hv₁_le : v 1 tp ≤ v 1 t₀ := by
    linarith [(htraj 1 h1).vel_le_of_control_le ⟨htp₀.le, htpf⟩ (uUpper := 0) fun s hs ↦
      hu₁ s ⟨hs.1, hs.2.trans htpf⟩]
  have hsum_le : ∑ i ∈ hdvSet N, ρ i * (v i t₀ - v 1 t₀) ≤
      ∑ i ∈ hdvSet N, ρ i * (v i t₀ - v 1 tp) :=
    Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (by linarith) (hρ i hi)
  have hlt := hgt (tp - t₀) ⟨by linarith, by linarith [htf_mem.2]⟩
  have hle1 : excessSpacing N lc s₀ ρ p v t₀ + ∑ i ∈ hdvSet N, ρ i * (v i t₀ - v 1 t₀) ≤
      brakingCatchUpDisplacement vMin (v 1 t₀) vMax uMin (tp - t₀) := by
    rw [brakingCatchUpDisplacement_def]; linarith [henv.1]
  have hle2 : excessSpacing N lc s₀ ρ p v t₀ + ∑ i ∈ hdvSet N, ρ i * (v i t₀ - v 1 t₀) ≤
      brakingCatchUpDisplacement vMin (v 1 t₀) (v N t₀) uMin (tp - t₀) +
        (uMax / 2) * (tp - t₀) ^ 2 := by rw [brakingCatchUpDisplacement_def]; linarith [henv.2]
  linarith [le_min hle1 hle2]

/-- Closed-form finite-roadway infeasibility screen evaluated at
`horizonUpperBound L vMin (v 1 t₀) uMin`. -/
theorem not_isPlatoonControlSolution_of_excessSpacing_gt_closedForm {L : ℝ} (hN : 2 ≤ N)
    (hvMin : 0 < vMin) (huMin : uMin < 0) (hL : 0 < L) (hρ : ∀ i ∈ hdvSet N, 0 ≤ ρ i)
    (hpL : p 1 (t₀ + tf) - p 1 t₀ = L) (hu₁ : ∀ t ∈ Set.Icc t₀ (t₀ + tf), u 1 t ≤ 0)
    (hgt : vMax * horizonUpperBound L vMin (v 1 t₀) uMin - L -
        ∑ i ∈ hdvSet N, ρ i * (v i t₀ - v 1 t₀) <
      excessSpacing N lc s₀ ρ p v t₀) :
    ¬ IsPlatoonControlSolution N vMin vMax uMin uMax lc s₀ ρ S p v u t₀ tp tf := by
  intro hsol; have hv₁_bds : v 1 t₀ ∈ Set.Icc vMin vMax := by
    rw [isPlatoonControlSolution_iff] at hsol
    exact (hsol.2.2.2.2.1 t₀ ⟨le_rfl, by linarith [hsol.2.1, hsol.2.2.1]⟩
      1 (mem_platoonSet.mpr (Or.inl rfl))).1
  have hatt := brakingCatchUpDisplacement_at_horizonUpperBound (vN₀ := vMax)
    hL huMin hvMin hv₁_bds.1
  refine not_isPlatoonControlSolution_of_excessSpacing_gt hN hvMin huMin hL hρ hpL hu₁
    (fun τ hτ ↦ ?_) hsol
  linarith [monotoneOn_brakingCatchUpDisplacement huMin hv₁_bds.1 hv₁_bds.2
    (Set.mem_Ici.mpr hτ.1.le) (Set.mem_Ici.mpr (hτ.1.le.trans hτ.2)) hτ.2,
    min_le_left (brakingCatchUpDisplacement vMin (v 1 t₀) vMax uMin τ)
      (brakingCatchUpDisplacement vMin (v 1 t₀) (v N t₀) uMin τ + (uMax / 2) * τ ^ 2)]

end TrajectoryScreens

/-! ### 4. Multi-Vehicle Counterexamples on Platoon Control Carriers -/

private lemma hasDerivAt_of_cubic_eq {f : ℝ → ℝ} {d : ℝ} (c₀ c₁ c₂ c₃ t : ℝ)
    (hf : ∀ x, f x = c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3)
    (hd : c₁ + 2 * c₂ * t + 3 * c₃ * t ^ 2 = d) : HasDerivAt f d t := by
  have hid : HasDerivAt (fun x : ℝ ↦ x) 1 t := hasDerivAt_id' t
  exact (((((hasDerivAt_const t c₀).fun_add (hid.const_mul c₁)).fun_add
    ((hid.pow 2).const_mul c₂)).fun_add ((hid.pow 3).const_mul c₃)).congr_deriv
    (by rw [← hd]; ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall hf)

/-- Concrete two-vehicle (`N = 2`, nonempty `hdvSet 2`) initial state on a short roadway
`0 < L < switchingDistance` satisfying all standing bounds, `IsRearEndSafeAt` on `platoonSet 2`,
and `0 < catchUpDurationShort ≤ horizonUpperShort`, yet admitting no `IsPlatoonControlSolution`
either with `tf ≤ horizonUpperShort` or with `p 1 tf - p 1 0 = L` and `u 1 ≤ 0`. -/
theorem counterexample_lemma2_case_a_not_sufficient :
    ∃ (vMin vMax uMin uMax lc s₀ L : ℝ) (ρ : ℕ → ℝ) (pInit vInit : ℕ → ℝ),
      (hdvSet 2).Nonempty ∧ 0 < vMin ∧ vMin < vMax ∧ uMin < 0 ∧ 0 < uMax ∧ 0 < lc ∧ 0 < s₀ ∧
        (∀ i ∈ vehicleSet 2, 0 < ρ i ∧ vInit i ∈ Set.Icc vMin vMax) ∧
        IsRearEndSafeAt lc s₀ ρ (fun i _ ↦ pInit i) (fun i _ ↦ vInit i) (platoonSet 2) (0 : ℝ) ∧
        0 < L ∧ L < switchingDistance vMin (vInit 1) uMin ∧
        0 < excessSpacing 2 lc s₀ ρ (fun i _ ↦ pInit i) (fun i _ ↦ vInit i) (0 : ℝ) ∧
        0 < catchUpDurationShort (vInit 1) (vInit 2) uMin
          (excessSpacing 2 lc s₀ ρ (fun i _ ↦ pInit i) (fun i _ ↦ vInit i) (0 : ℝ)) ∧
        catchUpDurationShort (vInit 1) (vInit 2) uMin
          (excessSpacing 2 lc s₀ ρ (fun i _ ↦ pInit i) (fun i _ ↦ vInit i) (0 : ℝ)) ≤
          horizonUpperShort L (vInit 1) uMin ∧
        (∀ (p v u : ℕ → ℝ → ℝ) (tp tf : ℝ),
          (∀ i ∈ platoonSet 2, p i 0 = pInit i ∧ v i 0 = vInit i) →
          tf ≤ horizonUpperShort L (vInit 1) uMin →
          ¬ IsPlatoonControlSolution 2 vMin vMax uMin uMax lc s₀ ρ (hdvSet 2) p v u 0 tp tf) ∧
        (∀ (p v u : ℕ → ℝ → ℝ) (tp tf : ℝ),
          (∀ i ∈ platoonSet 2, p i 0 = pInit i ∧ v i 0 = vInit i) →
          p 1 tf - p 1 0 = L → (∀ t ∈ Set.Icc 0 tf, u 1 t ≤ 0) →
          ¬ IsPlatoonControlSolution 2 vMin vMax uMin uMax lc s₀ ρ (hdvSet 2) p v u 0 tp tf) := by
  let ρ : ℕ → ℝ := fun _ ↦ 1
  let pInit : ℕ → ℝ := fun i ↦ if i = 0 then 100 else if i = 1 then 27 + 9 / 160 else 0
  let vInit : ℕ → ℝ := fun _ ↦ 20
  have hhdv2 : hdvSet 2 = {2} := by ext i; simp only [mem_hdvSet, Finset.mem_singleton]; omega
  have hex : excessSpacing 2 5 2 ρ (fun i _ ↦ pInit i) (fun i _ ↦ vInit i) (0 : ℝ) = 9 / 160 := by
    rw [excessSpacing_def, hhdv2, Finset.sum_singleton]
    norm_num [headway_apply, vehicleSafeGap_apply, ρ, pInit, vInit]
  have hτ₁ : horizonUpperShort (39 / 10) (vInit 1) (-5) = 1 / 5 := by
    rw [horizonUpperShort_def, show (vInit 1) ^ 2 + 2 * (-5 : ℝ) * (39 / 10) = 19 ^ 2 by
      norm_num [vInit], Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 19)]; norm_num [vInit]
  have hτp : catchUpDurationShort (vInit 1) (vInit 2) (-5) (9 / 160) = 3 / 20 := by
    rw [catchUpDurationShort_def, show (vInit 2 - vInit 1) ^ 2 - 2 * (-5 : ℝ) * (9 / 160) =
      (3 / 4) ^ 2 by norm_num [vInit], Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    norm_num [vInit]
  have hno_sol : ∀ (p v u : ℕ → ℝ → ℝ) (tp tf : ℝ),
      (∀ i ∈ platoonSet 2, p i 0 = pInit i ∧ v i 0 = vInit i) → tf ≤ 1 / 5 →
      ¬ IsPlatoonControlSolution 2 10 20 (-5) 1 5 2 ρ (hdvSet 2) p v u 0 tp tf := by
    intro p v u tp tf hinit htf hsol
    have h1 : 1 ∈ platoonSet 2 := mem_platoonSet.mpr (Or.inl rfl)
    have h2 : 2 ∈ platoonSet 2 := mem_platoonSet.mpr (Or.inr ⟨le_rfl, le_rfl⟩)
    obtain ⟨hp10, _⟩ := hinit 1 h1; obtain ⟨hp20, hv20⟩ := hinit 2 h2
    have hdisp := hsol.excessSpacing_add_speedShift_eq (by omega)
    rw [excessSpacing_def, hhdv2, Finset.sum_singleton, Finset.sum_singleton] at hdisp
    rw [isPlatoonControlSolution_iff] at hsol; obtain ⟨_, htp₀, htpf, htraj, hbds, _, _⟩ := hsol
    have htp_mem : tp ∈ Set.Icc 0 (0 + tf) := ⟨htp₀.le, htpf⟩
    let vEq := v 1 tp; have hvEq_le : vEq ≤ 20 := (hbds tp htp_mem 1 h1).1.2
    have hp2_le := (htraj 2 h2).pos_le_of_vel_le htp_mem fun τ hτ ↦
      (hbds τ ⟨hτ.1, hτ.2.trans htpf⟩ 2 h2).1.2
    have hv1_lower : ∀ τ ∈ Set.Icc 0 tp, vEq - (tp - τ) ≤ v 1 τ := fun τ hτ ↦ by
      linarith [((htraj 1 h1).mono (s₀ := τ) (s₁ := tp) hτ.1 htpf).vel_le_of_control_le
        ⟨hτ.2, le_rfl⟩ (uUpper := 1) fun s hs ↦
          (hbds s ⟨hτ.1.trans hs.1, hs.2.trans htpf⟩ 1 h1).2.2]
    have hint_aff : IntervalIntegrable (fun τ ↦ vEq - (tp - τ)) MeasureTheory.volume 0 tp :=
      (by fun_prop : Continuous fun τ ↦ vEq - (tp - τ)).intervalIntegrable 0 tp
    have hint_eq : ∫ τ in (0 : ℝ)..tp, (vEq - (tp - τ)) = vEq * tp - (1 / 2) * tp ^ 2 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦
        (vEq - tp) * x + (1 / 2) * x ^ 2) (fun τ _ ↦
        hasDerivAt_of_cubic_eq 0 (vEq - tp) (1 / 2) 0 τ (fun _ ↦ by ring) (by ring)) hint_aff]
      ring
    have hp1_ge : p 1 0 + vEq * tp - (1 / 2) * tp ^ 2 ≤ p 1 tp := by
      rw [(htraj 1 h1).pos_eq_add_integral htp_mem]
      have hsub_uIcc : Set.uIcc 0 tp ⊆ Set.Icc 0 (0 + tf) := by
        rw [Set.uIcc_of_le htp₀.le]; exact Set.Icc_subset_Icc_right htpf
      linarith [intervalIntegral.integral_mono_on htp₀.le hint_aff
        (((htraj 1 h1).continuousOn_vel.mono hsub_uIcc).intervalIntegrable) hv1_lower]
    have hgap0 : headway 5 p 2 0 - vehicleSafeGap ρ 2 v 2 0 = 9 / 160 := by
      simp only [headway_apply, vehicleSafeGap_apply, show 2 - 1 = 1 by omega, hp10, hp20, hv20]
      norm_num [ρ, pInit, vInit]
    have hshift0 : ρ 2 * (v 2 0 - vEq) = 20 - vEq := by rw [hv20]; dsimp only [ρ, vInit]; ring
    nlinarith
  refine ⟨10, 20, -5, 1, 5, 2, 39 / 10, ρ, pInit, vInit, ⟨2, by simp⟩,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun _ _ ↦ by norm_num [Set.mem_Icc, ρ, vInit], ?_, by norm_num,
    by norm_num [switchingDistance_def, vInit], by rw [hex]; norm_num,
    by rw [hex, hτp]; norm_num, by rw [hex, hτp, hτ₁]; norm_num,
    fun p v u tp tf hinit htf ↦ hno_sol p v u tp tf hinit (hτ₁ ▸ htf), ?_⟩
  · rw [isRearEndSafeAt_iff]; intro i hi; rw [mem_platoonSet_iff_Icc (by omega)] at hi
    rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl <;>
      norm_num [vehicleSafeGap_apply, headway_apply, ρ, pInit, vInit]
  · intro p v u tp tf hinit hpL hu₁ hsol
    have h2 := (hsol.finalTime_mem_Icc_horizonBounds (L := 39 / 10) (by norm_num) (by norm_num)
      (by norm_num) (by simpa only [zero_add] using hpL) (by simpa only [zero_add] using hu₁)).2
    rw [(hinit 1 (mem_platoonSet.mpr (Or.inl rfl))).2, horizonUpperBound_of_le
      (by norm_num [switchingDistance_def, vInit]), hτ₁] at h2
    exact hno_sol p v u tp tf hinit h2 hsol

/-- Concrete two-vehicle (`N = 2`, nonempty `hdvSet 2`) smooth polynomial
`IsPlatoonControlSolution` on a long roadway (`0 < switchingDistance ≤ L`) with
`u 1 t ∈ [uMin, 0]`, `0 < vMin < v 2 0`, and `0 < excessSpacing`, for which
`0 < catchUpDurationLong ≤ horizonUpperLong` holds while `catchUpDurationLongLiteral < 0`. -/
theorem counterexample_lemma2_case_b_literal_sign :
    ∃ (vMin vMax uMin uMax lc s₀ tp tf L : ℝ) (ρ : ℕ → ℝ) (p v u : ℕ → ℝ → ℝ),
      (hdvSet 2).Nonempty ∧ 0 < vMin ∧ vMin < v 2 0 ∧ vMin < vMax ∧ uMin < 0 ∧ 0 < uMax ∧
        0 < lc ∧ 0 < s₀ ∧ 0 < tp ∧ tp < tf ∧
        (∀ i ∈ vehicleSet 2, 0 < ρ i ∧ IsSmoothVehicleTrajectoryOn (p i) (v i) (u i) Set.univ) ∧
        IsPlatoonControlSolution 2 vMin vMax uMin uMax lc s₀ ρ (platoonSet 2) p v u 0 tp tf ∧
        (∀ t ∈ Set.Icc 0 tf, u 1 t ∈ Set.Icc uMin 0) ∧ L = p 1 tf - p 1 0 ∧
        0 < switchingDistance vMin (v 1 0) uMin ∧ switchingDistance vMin (v 1 0) uMin ≤ L ∧
        0 < excessSpacing 2 lc s₀ ρ p v 0 ∧
        0 < catchUpDurationLong vMin (v 1 0) (v 2 0) uMin (excessSpacing 2 lc s₀ ρ p v 0) ∧
        catchUpDurationLong vMin (v 1 0) (v 2 0) uMin (excessSpacing 2 lc s₀ ρ p v 0) ≤
          horizonUpperLong L vMin (v 1 0) uMin ∧
        catchUpDurationLongLiteral vMin (v 1 0) (v 2 0) uMin (excessSpacing 2 lc s₀ ρ p v 0) <
          0 := by
  let ρ : ℕ → ℝ := fun _ ↦ 1
  let p : ℕ → ℝ → ℝ := fun i t ↦ if i = 0 then 100 + 15 * t
    else if i = 1 then 50 + 14 * t - (1 / 6) * t ^ 2
    else 61 / 2 + (32 / 3) * t + 3 * t ^ 2 - t ^ 3
  let v : ℕ → ℝ → ℝ := fun i t ↦ if i = 0 then 15 else if i = 1 then 14 - (1 / 3) * t
    else 32 / 3 + 6 * t - 3 * t ^ 2
  let u : ℕ → ℝ → ℝ := fun i t ↦ if i = 0 then 0 else if i = 1 then -1 / 3 else 6 - 6 * t
  have h20 : (2 : ℕ) ≠ 0 := by omega
  have h21 : (2 : ℕ) ≠ 1 := by omega
  have hsmooth_all : ∀ i ≤ 2, IsSmoothVehicleTrajectoryOn (p i) (v i) (u i) Set.univ := by
    intro i hi; rw [isSmoothVehicleTrajectoryOn_iff]; intro t _
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> refine ⟨?_, ?_⟩
    · exact hasDerivAt_of_cubic_eq 100 15 0 0 t (fun _ ↦ by simp only [p, ↓reduceIte]; ring)
        (by simp only [v, ↓reduceIte]; ring)
    · exact hasDerivAt_of_cubic_eq 15 0 0 0 t (fun _ ↦ by simp only [v, ↓reduceIte]; ring)
        (by simp only [u, ↓reduceIte]; ring)
    · exact hasDerivAt_of_cubic_eq 50 14 (-1 / 6) 0 t
        (fun _ ↦ by simp only [p, ↓reduceIte, one_ne_zero]; ring)
        (by simp only [v, ↓reduceIte, one_ne_zero]; ring)
    · exact hasDerivAt_of_cubic_eq 14 (-1 / 3) 0 0 t
        (fun _ ↦ by simp only [v, ↓reduceIte, one_ne_zero]; ring)
        (by simp only [u, ↓reduceIte, one_ne_zero]; ring)
    · exact hasDerivAt_of_cubic_eq (61 / 2) (32 / 3) 3 (-1) t
        (fun _ ↦ by simp only [p, ↓reduceIte, h20, h21]; ring)
        (by simp only [v, ↓reduceIte, h20, h21]; ring)
    · exact hasDerivAt_of_cubic_eq (32 / 3) 6 (-3) 0 t
        (fun _ ↦ by simp only [v, ↓reduceIte, h20, h21]; ring)
        (by simp only [u, ↓reduceIte, h20, h21]; ring)
  have hhdv2 : hdvSet 2 = {2} := by ext i; simp only [mem_hdvSet, Finset.mem_singleton]; omega
  have hex : excessSpacing 2 5 2 ρ p v 0 = 11 / 6 := by
    rw [excessSpacing_def, hhdv2, Finset.sum_singleton]
    norm_num [headway_apply, vehicleSafeGap_apply, ρ, p, v]
  refine ⟨8, 25, -10, 6, 5, 2, 1, 3 / 2, 165 / 8, ρ, p, v, u, ⟨2, by simp⟩, by norm_num,
    by norm_num [v], by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, fun i hi ↦ ⟨by norm_num [ρ], hsmooth_all i (mem_vehicleSet.mp hi)⟩, ?_,
    fun _ _ ↦ by norm_num [Set.mem_Icc, u], by norm_num [p],
    by norm_num [switchingDistance_def, v], by norm_num [switchingDistance_def, v],
    by rw [hex]; norm_num,
    by rw [hex, catchUpDurationLong_def, switchingDuration_def, switchingDistance_def]
       norm_num [v],
    by rw [hex, catchUpDurationLong_def, horizonUpperLong_def, switchingDuration_def,
         switchingDistance_def]; norm_num [v],
    by rw [hex, catchUpDurationLongLiteral_def, switchingDuration_def, switchingDistance_def]
       norm_num [v]⟩
  rw [isPlatoonControlSolution_iff]
  refine ⟨by norm_num, by norm_num, by norm_num, fun i hi ↦ ?_, fun t ht i hi ↦ ?_,
    fun t ht ↦ ?_, ?_⟩
  · have hiV : i ≤ 2 := mem_vehicleSet.mp (platoonSet_subset_vehicleSet (by omega) hi)
    have hu_cont : Continuous (u i) := by dsimp only [u]; split_ifs <;> fun_prop
    exact IsSmoothVehicleTrajectoryOn.isVehicleTrajectoryOn
      (fun t _ ↦ isSmoothVehicleTrajectoryOn_iff.mp (hsmooth_all i hiV) t trivial)
      hu_cont.continuousOn
  · rw [mem_platoonSet_iff_Icc (by omega)] at hi; simp only [Set.mem_Icc] at ht
    rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl <;>
      simp only [Set.mem_Icc, v, u, h20, h21, ↓reduceIte, one_ne_zero]
    · exact ⟨⟨by linarith, by linarith⟩, ⟨by norm_num, by norm_num⟩⟩
    · exact ⟨⟨by nlinarith, by nlinarith [sq_nonneg (t - 1)]⟩, ⟨by linarith, by linarith⟩⟩
  · rw [isRearEndSafeAt_iff]; intro i hi; rw [mem_platoonSet_iff_Icc (by omega)] at hi
    rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl <;>
      norm_num [vehicleSafeGap_apply, headway_apply, ρ, p, v]
    · nlinarith [(Set.mem_Icc.mp ht).1, sq_nonneg t]
    · nlinarith [sq_nonneg (t - 1), mul_nonneg (sq_nonneg (t - 1)) (Set.mem_Icc.mp ht).1]
  · have hp_cont (i : ℕ) : Continuous (p i) := by dsimp only [p]; split_ifs <;> fun_prop
    have hv_cont (i : ℕ) : Continuous (v i) := by dsimp only [v]; split_ifs <;> fun_prop
    rw [isPlatoonFormedAt_iff_of_continuousAt
      (fun i _ ↦ ⟨(hp_cont i).continuousAt, (hv_cont i).continuousAt⟩)]
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rw [mem_hdvSet] at hi; obtain rfl : i = 2 := by omega
      norm_num [headway_apply, vehicleSafeGap_apply, ρ, p, v]
    · rw [mem_platoonSet_iff_Icc (by omega)] at hi
      rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl <;> norm_num [v]

end Papers.arxiv_2205_10673
