module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shumon Koga, Cenk Demir, Miroslav Krstic,
   "Event-Triggered Safe Stabilizing Boundary Control for the Stefan PDE System with Actuator
   Dynamics", arXiv:2210.01454 (v1), https://arxiv.org/abs/2210.01454. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.OnePhaseStefan.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Control Barrier Functions, Event-Triggered ZOH Control, and Single-Epoch Dwell Time

Formalizes the Control Barrier Functions (CBFs), standing assumptions, nominal safe controller,
Zero-Order Hold (ZOH) safety and stability triggering mechanisms, minimum dwell-time bounds, and
single-epoch ZOH ODE barrier/margin trajectories from Sections II, III-A/B, and IV-A of Koga, Demir,
and Krstic (`arXiv:2210.01454v1`), under standard Lean axioms.

## Main declarations

* **CBFs & assumptions (Sec. II)**: `stefanRefError`, `stefanTempOffset`, `stefanEnergyDeficit`,
  `stefanEnergyDeficit_eq_sub_enthalpy`, `stefanInitEnergyDeficit`, `stefanEnergyDeficit_zero_eq`,
  `stefanBarrierH1`, `stefanBarrierH2`, `stefanBarrierH3`, `stefanBarrierH2_eq_neg_h3_add`,
  `IsInitialStefanAssum`, `IsInitialFluxAssum`, `IsSetpointAssum`,
  `setpoint_le_iff_initEnergyDeficit_nonneg`, `setpoint_lt_iff_initEnergyDeficit_pos`.
* **Nominal control & triggering (Sec. III)**: `nominalControlVal`, `nominalSafeControl`,
  `nominalSafeControl_eq_flux_sigma`, `c1_gain_cond_iff`, `zohInputError`, `safetyBarC1`,
  `safetyBarC2`, `combinedMu1`, `combinedMu1_pos`, `combinedMu1_eq_zero_of_delta1_zero`,
  `safety_dissipation_iff_cond_safe`, `cond_safe_and_stability_of_combined`, `safetyTriggerSet`,
  `combinedTriggerSet`, `triggerMarginM1`, `triggerMarginM2`.
* **Minimum dwell time & single-step ZOH analysis (Sec. IV-A)**: `minDwellTau1`, `minDwellTau2`,
  `minDwellTau`, `minDwellTau1_pos`, `minDwellTau2_pos`, `minDwellTau_pos`, `zohStepFlux`,
  `zohStepSigma`, `zohStepH3`, `zohStepUStar`, `hasDerivAt_triggerMarginM1_zohStep`,
  `hasDerivAt_deriv_triggerMarginM1_zohStep`, `hasDerivAt_triggerMarginM2_zohStep`,
  `hasDerivAt_deriv_triggerMarginM2_zohStep`, `triggerMarginM1_zohStep_quad`,
  `triggerMarginM2_zohStep_quad`, `triggerMarginM1_zohStep_ge`, `triggerMarginM2_zohStep_ge`,
  `zohStepTriggerSet_nonempty`, `zohStepTriggerSet_bddBelow`, `zohStepNextTime_sub_ge`,
  `zohStep_margins_and_barriers_nonneg_on_Icc`.

## Source correspondence

Assumptions and equations refer to `tex/{ProblemStatement,ControlDesign,Analysis}.tex`
(`arXiv:2210.01454v1`): Assumption 1, Eqs. (11)–(14) (Sec. II); Eq. (21),
Eqs. (34)–(54) (Sec. III); Eqs. (57)–(64) (Sec. IV-A).

## Formalization Notes

* In Eq. (61) (`tex/Analysis.tex`, line 47), expanding $\dot m_1(t_j)$ from
  Eq. (57) gives the linear $h_3(t_j)$ coefficient $(\mu_1 + c_1 + (1 - \delta_2)c_2)c_2$
  rather than $c_2(c_1 + c_2(1 - \delta_2))$; since $\mu_1 c_2 h_3(t_j)(t - t_j) \ge 0$ for
  $t \ge t_j$, Eq. (63) and $\tau_1$ are unaffected (`triggerMarginM1_zohStep_quad`,
  `triggerMarginM1_zohStep_ge`).
-/

public section

namespace Papers.arxiv_2210_01454

open Filter MeasureTheory PDE Set intervalIntegral
open scoped Topology

/-! ### 1. Control Barrier Functions, Reference Error, and Standing Assumptions -/
section CBFDefs

/-- Interface position reference error $X(t) = s(t) - s_r$. -/
@[expose] def stefanRefError (sr : ℝ) (s : ℝ → ℝ) (t : ℝ) : ℝ := s t - sr
theorem stefanRefError_def (sr : ℝ) (s : ℝ → ℝ) : stefanRefError sr s = fun t ↦ s t - sr := rfl
@[simp, grind =] theorem stefanRefError_apply (sr : ℝ) (s : ℝ → ℝ) (t : ℝ) :
    stefanRefError sr s t = s t - sr := rfl

/-- Liquid superheating temperature offset $h(x, t) = T(x, t) - T_{\mathrm{m}}$. -/
@[expose] def stefanTempOffset (Tm : ℝ) (T : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := T x t - Tm
theorem stefanTempOffset_def (Tm : ℝ) (T : ℝ → ℝ → ℝ) :
    stefanTempOffset Tm T = fun x t ↦ T x t - Tm := rfl
@[simp, grind =] theorem stefanTempOffset_apply (Tm : ℝ) (T : ℝ → ℝ → ℝ) (x t : ℝ) :
    stefanTempOffset Tm T x t = T x t - Tm := rfl
/-- Thermal-latent energy deficit $\sigma(t) = -\bigl(\frac{k}{\alpha}\int_0^{s(t)} (T(x, t) -
T_{\mathrm{m}})\,\mathrm{d}x + \frac{k}{\beta}(s(t) - s_r)\bigr)$ relative to setpoint $s_r$. -/
@[expose]
noncomputable def stefanEnergyDeficit (α β k Tm sr : ℝ) (T : ℝ → ℝ → ℝ) (s : ℝ → ℝ) (t : ℝ) : ℝ :=
  -((k / α) * (∫ x in (0 : ℝ)..(s t), (T x t - Tm)) + (k / β) * (s t - sr))
theorem stefanEnergyDeficit_def (α β k Tm sr : ℝ) (T : ℝ → ℝ → ℝ) (s : ℝ → ℝ) :
    stefanEnergyDeficit α β k Tm sr T s = fun t ↦
      -((k / α) * (∫ x in (0 : ℝ)..(s t), (T x t - Tm)) + (k / β) * (s t - sr)) := rfl
@[simp, grind =] theorem stefanEnergyDeficit_apply (α β k Tm sr : ℝ) (T : ℝ → ℝ → ℝ) (s : ℝ → ℝ)
    (t : ℝ) : stefanEnergyDeficit α β k Tm sr T s t =
      -((k / α) * (∫ x in (0 : ℝ)..(s t), (T x t - Tm)) + (k / β) * (s t - sr)) := rfl
/-- Decomposition $\sigma(t) = \frac{k}{\beta} s_r - H(t)$ relating `stefanEnergyDeficit` to
`stefanTotalEnthalpy`. -/
theorem stefanEnergyDeficit_eq_sub_enthalpy (α β k Tm sr : ℝ) (T : ℝ → ℝ → ℝ) (s : ℝ → ℝ) (t : ℝ) :
    stefanEnergyDeficit α β k Tm sr T s t =
      (k / β) * sr - stefanTotalEnthalpy α β k Tm T s t := by
  rw [stefanEnergyDeficit_apply, stefanTotalEnthalpy_apply]; ring
/-- Initial energy deficit $\sigma_0 = -\bigl(\frac{k}{\alpha}\int_0^{s_0} (T_0(x) -
T_{\mathrm{m}})\,\mathrm{d}x + \frac{k}{\beta}(s_0 - s_r)\bigr)$ determined by $(s_0, T_0)$. -/
@[expose] noncomputable def stefanInitEnergyDeficit (α β k Tm s₀ sr : ℝ) (T₀ : ℝ → ℝ) : ℝ :=
  -((k / α) * (∫ x in (0 : ℝ)..s₀, (T₀ x - Tm)) + (k / β) * (s₀ - sr))
theorem stefanInitEnergyDeficit_def (α β k Tm s₀ sr : ℝ) (T₀ : ℝ → ℝ) :
    stefanInitEnergyDeficit α β k Tm s₀ sr T₀ =
      -((k / α) * (∫ x in (0 : ℝ)..s₀, (T₀ x - Tm)) + (k / β) * (s₀ - sr)) := rfl
@[simp, grind =] theorem stefanInitEnergyDeficit_apply (α β k Tm s₀ sr : ℝ) (T₀ : ℝ → ℝ) :
    stefanInitEnergyDeficit α β k Tm s₀ sr T₀ =
      -((k / α) * (∫ x in (0 : ℝ)..s₀, (T₀ x - Tm)) + (k / β) * (s₀ - sr)) := rfl
/-- Evaluation of `stefanEnergyDeficit` at $t = 0$ for initial data $(s_0, T_0)$ with $s_0 \ge 0$.
-/
theorem stefanEnergyDeficit_zero_eq (α β k Tm : ℝ) {s₀ : ℝ} (sr : ℝ) {T₀ : ℝ → ℝ}
    {T : ℝ → ℝ → ℝ} {s : ℝ → ℝ} (hs₀ : 0 ≤ s₀) (hs0 : s 0 = s₀)
    (hT0 : ∀ x ∈ Set.Icc 0 s₀, T x 0 = T₀ x) :
    stefanEnergyDeficit α β k Tm sr T s 0 = stefanInitEnergyDeficit α β k Tm s₀ sr T₀ := by
  rw [stefanEnergyDeficit_apply, stefanInitEnergyDeficit_apply, hs0]; congr 3
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le hs₀] at hx; rw [hT0 x hx]
/-- Primary enthalpy Control Barrier Function $h_1(t) = \sigma(t)$. -/
@[expose]
noncomputable def stefanBarrierH1 (α β k Tm sr : ℝ) (T : ℝ → ℝ → ℝ) (s : ℝ → ℝ) (t : ℝ) : ℝ :=
  stefanEnergyDeficit α β k Tm sr T s t
theorem stefanBarrierH1_def (α β k Tm sr : ℝ) (T : ℝ → ℝ → ℝ) (s : ℝ → ℝ) :
    stefanBarrierH1 α β k Tm sr T s = stefanEnergyDeficit α β k Tm sr T s := rfl
@[simp, grind =] theorem stefanBarrierH1_apply (α β k Tm sr : ℝ) (T : ℝ → ℝ → ℝ) (s : ℝ → ℝ)
    (t : ℝ) : stefanBarrierH1 α β k Tm sr T s t = stefanEnergyDeficit α β k Tm sr T s t := rfl
/-- Boundary heat-flux Control Barrier Function $h_2(t) = q_{\mathrm{c}}(t)$. -/
@[expose] def stefanBarrierH2 (qc : ℝ → ℝ) (t : ℝ) : ℝ := qc t
theorem stefanBarrierH2_def (qc : ℝ → ℝ) : stefanBarrierH2 qc = qc := rfl
@[simp, grind =] theorem stefanBarrierH2_apply (qc : ℝ → ℝ) (t : ℝ) :
    stefanBarrierH2 qc t = qc t := rfl
/-- High-order Control Barrier Function $h_3(t) = -q_{\mathrm{c}}(t) + c_1 \sigma(t)$. -/
@[expose] noncomputable def stefanBarrierH3 (α β k Tm sr c₁ : ℝ) (T : ℝ → ℝ → ℝ) (s qc : ℝ → ℝ)
    (t : ℝ) : ℝ := -qc t + c₁ * stefanEnergyDeficit α β k Tm sr T s t
theorem stefanBarrierH3_def (α β k Tm sr c₁ : ℝ) (T : ℝ → ℝ → ℝ) (s qc : ℝ → ℝ) :
    stefanBarrierH3 α β k Tm sr c₁ T s qc = fun t ↦
      -qc t + c₁ * stefanEnergyDeficit α β k Tm sr T s t := rfl
@[simp, grind =] theorem stefanBarrierH3_apply (α β k Tm sr c₁ : ℝ) (T : ℝ → ℝ → ℝ)
    (s qc : ℝ → ℝ) (t : ℝ) : stefanBarrierH3 α β k Tm sr c₁ T s qc t =
      -qc t + c₁ * stefanEnergyDeficit α β k Tm sr T s t := rfl
/-- Algebraic elimination $h_2(t) = -h_3(t) + c_1 h_1(t)$ among the three CBFs. -/
theorem stefanBarrierH2_eq_neg_h3_add (α β k Tm sr c₁ : ℝ) (T : ℝ → ℝ → ℝ) (s qc : ℝ → ℝ) (t : ℝ) :
    stefanBarrierH2 qc t =
      -stefanBarrierH3 α β k Tm sr c₁ T s qc t + c₁ * stefanBarrierH1 α β k Tm sr T s t := by simp
/-- Initial physical domain and superheating assumption: $0 < s_0 < L$, $T_0 \in C^1([0, s_0])$,
$T_0(x) \ge T_{\mathrm{m}}$ on $[0, s_0]$, and $T_0(s_0) = T_{\mathrm{m}}$. -/
@[expose] def IsInitialStefanAssum (L Tm s₀ : ℝ) (T₀ : ℝ → ℝ) : Prop :=
  0 < s₀ ∧ s₀ < L ∧ ContDiffOn ℝ 1 T₀ (Set.Icc 0 s₀) ∧
    (∀ x ∈ Set.Icc 0 s₀, Tm ≤ T₀ x) ∧ T₀ s₀ = Tm
theorem isInitialStefanAssum_def (L Tm s₀ : ℝ) (T₀ : ℝ → ℝ) : IsInitialStefanAssum L Tm s₀ T₀ =
    (0 < s₀ ∧ s₀ < L ∧ ContDiffOn ℝ 1 T₀ (Set.Icc 0 s₀) ∧
      (∀ x ∈ Set.Icc 0 s₀, Tm ≤ T₀ x) ∧ T₀ s₀ = Tm) := rfl
@[simp, grind =] theorem isInitialStefanAssum_iff {L Tm s₀ : ℝ} {T₀ : ℝ → ℝ} :
    IsInitialStefanAssum L Tm s₀ T₀ ↔ 0 < s₀ ∧ s₀ < L ∧ ContDiffOn ℝ 1 T₀ (Set.Icc 0 s₀) ∧
      (∀ x ∈ Set.Icc 0 s₀, Tm ≤ T₀ x) ∧ T₀ s₀ = Tm := Iff.rfl
/-- Initial boundary heat-flux nonnegativity assumption $0 \le q_{\mathrm{c}}(0)$. -/
@[expose] def IsInitialFluxAssum (qc : ℝ → ℝ) : Prop := 0 ≤ qc 0
theorem isInitialFluxAssum_def (qc : ℝ → ℝ) : IsInitialFluxAssum qc = (0 ≤ qc 0) := rfl
@[simp, grind =] theorem isInitialFluxAssum_iff {qc : ℝ → ℝ} :
    IsInitialFluxAssum qc ↔ 0 ≤ qc 0 := Iff.rfl
/-- Setpoint feasibility assumption $s_0 + \frac{\beta}{\alpha}\int_0^{s_0} (T_0(x) -
T_{\mathrm{m}})\,\mathrm{d}x \le s_r < L$. -/
@[expose] def IsSetpointAssum (α β L Tm s₀ sr : ℝ) (T₀ : ℝ → ℝ) : Prop :=
  s₀ + (β / α) * (∫ x in (0 : ℝ)..s₀, (T₀ x - Tm)) ≤ sr ∧ sr < L
theorem isSetpointAssum_def (α β L Tm s₀ sr : ℝ) (T₀ : ℝ → ℝ) : IsSetpointAssum α β L Tm s₀ sr T₀ =
    (s₀ + (β / α) * (∫ x in (0 : ℝ)..s₀, (T₀ x - Tm)) ≤ sr ∧ sr < L) := rfl
@[simp, grind =] theorem isSetpointAssum_iff {α β L Tm s₀ sr : ℝ} {T₀ : ℝ → ℝ} :
    IsSetpointAssum α β L Tm s₀ sr T₀ ↔
      s₀ + (β / α) * (∫ x in (0 : ℝ)..s₀, (T₀ x - Tm)) ≤ sr ∧ sr < L := Iff.rfl
private lemma initEnergyDeficit_eq_mul_sub (α : ℝ) {β : ℝ} (hβ : 0 < β) (k Tm s₀ sr : ℝ)
    (T₀ : ℝ → ℝ) : stefanInitEnergyDeficit α β k Tm s₀ sr T₀ =
      (k / β) * (sr - (s₀ + (β / α) * (∫ x in (0 : ℝ)..s₀, (T₀ x - Tm)))) := by
  rw [stefanInitEnergyDeficit_apply]; field_simp [hβ.ne']; ring
/-- For $\beta > 0$ and $k > 0$, $s_0 + \frac{\beta}{\alpha}\int_0^{s_0} (T_0(x) -
T_{\mathrm{m}})\,\mathrm{d}x \le s_r \iff 0 \le \sigma_0$. -/
theorem setpoint_le_iff_initEnergyDeficit_nonneg (α : ℝ) {β k : ℝ} (hβ : 0 < β) (hk : 0 < k)
    (Tm s₀ sr : ℝ) (T₀ : ℝ → ℝ) :
    s₀ + (β / α) * (∫ x in (0 : ℝ)..s₀, (T₀ x - Tm)) ≤ sr ↔
      0 ≤ stefanInitEnergyDeficit α β k Tm s₀ sr T₀ := by
  rw [initEnergyDeficit_eq_mul_sub α hβ, mul_nonneg_iff_of_pos_left (div_pos hk hβ), sub_nonneg]
/-- For $\beta > 0$ and $k > 0$, $s_0 + \frac{\beta}{\alpha}\int_0^{s_0} (T_0(x) -
T_{\mathrm{m}})\,\mathrm{d}x < s_r \iff 0 < \sigma_0$. -/
theorem setpoint_lt_iff_initEnergyDeficit_pos (α : ℝ) {β k : ℝ} (hβ : 0 < β) (hk : 0 < k)
    (Tm s₀ sr : ℝ) (T₀ : ℝ → ℝ) :
    s₀ + (β / α) * (∫ x in (0 : ℝ)..s₀, (T₀ x - Tm)) < sr ↔
      0 < stefanInitEnergyDeficit α β k Tm s₀ sr T₀ := by
  rw [initEnergyDeficit_eq_mul_sub α hβ, mul_pos_iff_of_pos_left (div_pos hk hβ), sub_pos]
end CBFDefs
/-! ### 2. Nominal Safe Controller, ZOH Error, and Triggering Conditions -/
section TriggeringDesign
/-- Algebraic nominal continuous-time safe control law $U^* = -c_1 h_2 + c_2 h_3$. -/
@[expose] def nominalControlVal (c₁ c₂ h₂ h₃ : ℝ) : ℝ := -c₁ * h₂ + c₂ * h₃
theorem nominalControlVal_def (c₁ c₂ h₂ h₃ : ℝ) :
    nominalControlVal c₁ c₂ h₂ h₃ = -c₁ * h₂ + c₂ * h₃ := rfl
@[simp, grind =] theorem nominalControlVal_apply (c₁ c₂ h₂ h₃ : ℝ) :
    nominalControlVal c₁ c₂ h₂ h₃ = -c₁ * h₂ + c₂ * h₃ := rfl
/-- Nominal continuous-time safe stabilizing boundary controller
$U^*(t) = -c_1 h_2(t) + c_2 h_3(t)$ along $(T, s, q_{\mathrm{c}})$. -/
@[expose]
noncomputable def nominalSafeControl (α β k Tm sr c₁ c₂ : ℝ) (T : ℝ → ℝ → ℝ) (s qc : ℝ → ℝ)
    (t : ℝ) : ℝ := -c₁ * stefanBarrierH2 qc t + c₂ * stefanBarrierH3 α β k Tm sr c₁ T s qc t
theorem nominalSafeControl_def (α β k Tm sr c₁ c₂ : ℝ) (T : ℝ → ℝ → ℝ) (s qc : ℝ → ℝ) :
    nominalSafeControl α β k Tm sr c₁ c₂ T s qc = fun t ↦
      -c₁ * stefanBarrierH2 qc t + c₂ * stefanBarrierH3 α β k Tm sr c₁ T s qc t := rfl
@[simp, grind =] theorem nominalSafeControl_apply (α β k Tm sr c₁ c₂ : ℝ) (T : ℝ → ℝ → ℝ)
    (s qc : ℝ → ℝ) (t : ℝ) : nominalSafeControl α β k Tm sr c₁ c₂ T s qc t =
      -c₁ * stefanBarrierH2 qc t + c₂ * stefanBarrierH3 α β k Tm sr c₁ T s qc t := rfl
/-- Expanded flux-deficit representation $U^*(t) = -(c_1 + c_2) q_{\mathrm{c}}(t) + c_1 c_2
\sigma(t)$ of `nominalSafeControl`. -/
theorem nominalSafeControl_eq_flux_sigma (α β k Tm sr c₁ c₂ : ℝ) (T : ℝ → ℝ → ℝ) (s qc : ℝ → ℝ)
    (t : ℝ) : nominalSafeControl α β k Tm sr c₁ c₂ T s qc t =
      -(c₁ + c₂) * qc t + c₁ * c₂ * stefanEnergyDeficit α β k Tm sr T s t := by simp; ring
/-- Equivalence of $q_{\mathrm{c}}(0) / \sigma(0) \le c_1$ with $0 \le -q_{\mathrm{c}}(0) + c_1
\sigma(0)$ when $\sigma(0) > 0$. -/
theorem c1_gain_cond_iff {qc₀ σ₀ c₁ : ℝ} (hσ₀ : 0 < σ₀) :
    qc₀ / σ₀ ≤ c₁ ↔ 0 ≤ -qc₀ + c₁ * σ₀ := by
  rw [div_le_iff₀ hσ₀]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
/-- Zero-Order Hold (ZOH) sampling error $\tilde{U}^*(t) = U^*(t) - U^*(t_j)$. -/
@[expose] def zohInputError (uStar : ℝ → ℝ) (tj t : ℝ) : ℝ := uStar t - uStar tj
theorem zohInputError_def (uStar : ℝ → ℝ) (tj : ℝ) :
    zohInputError uStar tj = fun t ↦ uStar t - uStar tj := rfl
@[simp, grind =] theorem zohInputError_apply (uStar : ℝ → ℝ) (tj t : ℝ) :
    zohInputError uStar tj t = uStar t - uStar tj := rfl
/-- Vanishing of `zohInputError` at $t = t_j$. -/
theorem zohInputError_self (uStar : ℝ → ℝ) (tj : ℝ) : zohInputError uStar tj tj = 0 :=
  sub_self (uStar tj)
/-- Relaxed $h_2$-CBF decay gain $\bar c_1 = (1 + \delta_1) c_1$. -/
@[expose] def safetyBarC1 (c₁ δ₁ : ℝ) : ℝ := (1 + δ₁) * c₁
theorem safetyBarC1_def (c₁ δ₁ : ℝ) : safetyBarC1 c₁ δ₁ = (1 + δ₁) * c₁ := rfl
@[simp, grind =] theorem safetyBarC1_apply (c₁ δ₁ : ℝ) : safetyBarC1 c₁ δ₁ = (1 + δ₁) * c₁ := rfl
/-- Relaxed $h_3$-CBF decay gain $\bar c_2 = (1 + \delta_2) c_2$. -/
@[expose] def safetyBarC2 (c₂ δ₂ : ℝ) : ℝ := (1 + δ₂) * c₂
theorem safetyBarC2_def (c₂ δ₂ : ℝ) : safetyBarC2 c₂ δ₂ = (1 + δ₂) * c₂ := rfl
@[simp, grind =] theorem safetyBarC2_apply (c₂ δ₂ : ℝ) : safetyBarC2 c₂ δ₂ = (1 + δ₂) * c₂ := rfl

/-- Combined safety-and-stability gain $\mu_1 = \min\{\delta_1 c_1, (1 - \delta_2) c_2\}$. -/
@[expose] def combinedMu1 (c₁ c₂ δ₁ δ₂ : ℝ) : ℝ := min (δ₁ * c₁) ((1 - δ₂) * c₂)
theorem combinedMu1_def (c₁ c₂ δ₁ δ₂ : ℝ) :
    combinedMu1 c₁ c₂ δ₁ δ₂ = min (δ₁ * c₁) ((1 - δ₂) * c₂) := rfl
@[simp, grind =] theorem combinedMu1_apply (c₁ c₂ δ₁ δ₂ : ℝ) :
    combinedMu1 c₁ c₂ δ₁ δ₂ = min (δ₁ * c₁) ((1 - δ₂) * c₂) := rfl
/-- Strict positivity $\mu_1 > 0$ when $c_1 > 0$, $c_2 > 0$, $\delta_1 > 0$, and $\delta_2 < 1$. -/
theorem combinedMu1_pos {c₁ c₂ δ₁ δ₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hδ₁ : 0 < δ₁)
    (hδ₂ : δ₂ < 1) : 0 < combinedMu1 c₁ c₂ δ₁ δ₂ := by
  rw [combinedMu1_apply]; exact lt_min (mul_pos hδ₁ hc₁) (mul_pos (sub_pos.mpr hδ₂) hc₂)
/-- Nonnegativity $\mu_1 \ge 0$ when $c_1 \ge 0$, $c_2 \ge 0$, $\delta_1 \ge 0$, and
$\delta_2 \le 1$. -/
theorem combinedMu1_nonneg {c₁ c₂ δ₁ δ₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hδ₁ : 0 ≤ δ₁)
    (hδ₂ : δ₂ ≤ 1) : 0 ≤ combinedMu1 c₁ c₂ δ₁ δ₂ := by
  rw [combinedMu1_apply]; exact le_min (mul_nonneg hδ₁ hc₁) (mul_nonneg (sub_nonneg.mpr hδ₂) hc₂)
/-- Degeneracy $\mu_1 = 0$ at $\delta_1 = 0$ whenever $0 \le (1 - \delta_2) c_2$. -/
theorem combinedMu1_eq_zero_of_delta1_zero (c₁ : ℝ) {c₂ δ₂ : ℝ} (h : 0 ≤ (1 - δ₂) * c₂) :
    combinedMu1 c₁ c₂ 0 δ₂ = 0 := by rw [combinedMu1_apply, zero_mul, min_eq_left h]
/-- Exact equivalence between the CBF differential-inequality rates
$\dot h_2 \ge -\bar c_1 h_2 \wedge \dot h_3 \ge -\bar c_2 h_3$ and the two-sided ZOH safety bound
$-\delta_2 c_2 h_3 \le \tilde{U}^* \le \delta_1 c_1 h_2 + c_2 h_3$. -/
theorem safety_dissipation_iff_cond_safe (c₁ c₂ δ₁ δ₂ h₂ h₃ uTil : ℝ) :
    (-c₁ * h₂ + c₂ * h₃ - uTil ≥ -safetyBarC1 c₁ δ₁ * h₂ ∧
        -c₂ * h₃ + uTil ≥ -safetyBarC2 c₂ δ₂ * h₃) ↔
      (-δ₂ * c₂ * h₃ ≤ uTil ∧ uTil ≤ δ₁ * c₁ * h₂ + c₂ * h₃) := by
  rw [safetyBarC1_apply, safetyBarC2_apply]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
/-- For $h_2 \ge 0$, $h_3 \ge 0$, $c_2 \ge 0$, and $\delta_2 \le 1$, the combined ZOH bound
$-\delta_2 c_2 h_3 \le \tilde{U}^* \le \mu_1 h_2 + \delta_2 c_2 h_3$ implies both the safety ZOH
bound and the stability absolute-value bound $|\tilde{U}^*| \le (1 - \delta_2) c_2 h_2 + \delta_2
c_2 h_3$. -/
theorem cond_safe_and_stability_of_combined {c₁ c₂ δ₁ δ₂ h₂ h₃ uTil : ℝ}
    (hc₂ : 0 ≤ c₂) (hδ₂ : δ₂ ≤ 1) (hh₂ : 0 ≤ h₂) (hh₃ : 0 ≤ h₃)
    (hcomb : -δ₂ * c₂ * h₃ ≤ uTil ∧ uTil ≤ combinedMu1 c₁ c₂ δ₁ δ₂ * h₂ + δ₂ * c₂ * h₃) :
    (-δ₂ * c₂ * h₃ ≤ uTil ∧ uTil ≤ δ₁ * c₁ * h₂ + c₂ * h₃) ∧
      |uTil| ≤ (1 - δ₂) * c₂ * h₂ + δ₂ * c₂ * h₃ := by
  have hμ_l : combinedMu1 c₁ c₂ δ₁ δ₂ * h₂ ≤ δ₁ * c₁ * h₂ :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) hh₂
  have hμ_r : combinedMu1 c₁ c₂ δ₁ δ₂ * h₂ ≤ (1 - δ₂) * c₂ * h₂ :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) hh₂
  have hδ₂_h₃ : δ₂ * c₂ * h₃ ≤ c₂ * h₃ := by
    have hm := mul_le_mul_of_nonneg_right hδ₂ (mul_nonneg hc₂ hh₃)
    linarith
  have h1_nn : 0 ≤ (1 - δ₂) * c₂ * h₂ :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hδ₂) hc₂) hh₂
  refine ⟨⟨hcomb.1, by linarith [hcomb.2]⟩,
    abs_le.mpr ⟨by linarith [hcomb.1], by linarith [hcomb.2]⟩⟩
/-- Safety event-triggering violation set
$\mathcal{S}_{\mathrm{safe}}(t_j) = \{t > t_j \mid -\delta_2 c_2 h_3(t) > \tilde{U}^*(t) \vee
\tilde{U}^*(t) > \delta_1 c_1 h_2(t) + c_2 h_3(t)\}$. -/
@[expose] def safetyTriggerSet (c₁ c₂ δ₁ δ₂ : ℝ) (h₂ h₃ uStar : ℝ → ℝ) (tj : ℝ) : Set ℝ :=
  {t : ℝ | tj < t ∧
    (-δ₂ * c₂ * h₃ t > zohInputError uStar tj t ∨
      zohInputError uStar tj t > δ₁ * c₁ * h₂ t + c₂ * h₃ t)}
theorem safetyTriggerSet_def (c₁ c₂ δ₁ δ₂ : ℝ) (h₂ h₃ uStar : ℝ → ℝ) (tj : ℝ) :
    safetyTriggerSet c₁ c₂ δ₁ δ₂ h₂ h₃ uStar tj = {t : ℝ | tj < t ∧
      (-δ₂ * c₂ * h₃ t > zohInputError uStar tj t ∨
        zohInputError uStar tj t > δ₁ * c₁ * h₂ t + c₂ * h₃ t)} := rfl
@[simp, grind =] theorem mem_safetyTriggerSet_iff {c₁ c₂ δ₁ δ₂ : ℝ} {h₂ h₃ uStar : ℝ → ℝ}
    {tj t : ℝ} : t ∈ safetyTriggerSet c₁ c₂ δ₁ δ₂ h₂ h₃ uStar tj ↔ tj < t ∧
      (-δ₂ * c₂ * h₃ t > zohInputError uStar tj t ∨
        zohInputError uStar tj t > δ₁ * c₁ * h₂ t + c₂ * h₃ t) := Iff.rfl
/-- Combined safety-and-stability event-triggering violation set
$\mathcal{S}(t_j) = \{t > t_j \mid -\delta_2 c_2 h_3(t) > \tilde{U}^*(t) \vee
\tilde{U}^*(t) > \mu_1 h_2(t) + \delta_2 c_2 h_3(t)\}$. -/
@[expose] def combinedTriggerSet (c₁ c₂ δ₁ δ₂ : ℝ) (h₂ h₃ uStar : ℝ → ℝ) (tj : ℝ) : Set ℝ :=
  {t : ℝ | tj < t ∧ (-δ₂ * c₂ * h₃ t > zohInputError uStar tj t ∨
    zohInputError uStar tj t > combinedMu1 c₁ c₂ δ₁ δ₂ * h₂ t + δ₂ * c₂ * h₃ t)}
theorem combinedTriggerSet_def (c₁ c₂ δ₁ δ₂ : ℝ) (h₂ h₃ uStar : ℝ → ℝ) (tj : ℝ) :
    combinedTriggerSet c₁ c₂ δ₁ δ₂ h₂ h₃ uStar tj = {t : ℝ | tj < t ∧
      (-δ₂ * c₂ * h₃ t > zohInputError uStar tj t ∨
        zohInputError uStar tj t > combinedMu1 c₁ c₂ δ₁ δ₂ * h₂ t + δ₂ * c₂ * h₃ t)} := rfl
@[simp, grind =] theorem mem_combinedTriggerSet_iff {c₁ c₂ δ₁ δ₂ : ℝ} {h₂ h₃ uStar : ℝ → ℝ}
    {tj t : ℝ} : t ∈ combinedTriggerSet c₁ c₂ δ₁ δ₂ h₂ h₃ uStar tj ↔ tj < t ∧
      (-δ₂ * c₂ * h₃ t > zohInputError uStar tj t ∨
        zohInputError uStar tj t > combinedMu1 c₁ c₂ δ₁ δ₂ * h₂ t + δ₂ * c₂ * h₃ t) := Iff.rfl
/-- Upper-bound triggering margin $m_1(t) = \mu_1 h_2(t) + \delta_2 c_2 h_3(t) - \tilde{U}^*(t)$. -/
@[expose] def triggerMarginM1 (c₁ c₂ δ₁ δ₂ : ℝ) (h₂ h₃ uStar : ℝ → ℝ) (tj t : ℝ) : ℝ :=
  combinedMu1 c₁ c₂ δ₁ δ₂ * h₂ t + δ₂ * c₂ * h₃ t - zohInputError uStar tj t
theorem triggerMarginM1_def (c₁ c₂ δ₁ δ₂ : ℝ) (h₂ h₃ uStar : ℝ → ℝ) (tj : ℝ) :
    triggerMarginM1 c₁ c₂ δ₁ δ₂ h₂ h₃ uStar tj = fun t ↦
      combinedMu1 c₁ c₂ δ₁ δ₂ * h₂ t + δ₂ * c₂ * h₃ t - zohInputError uStar tj t := rfl
@[simp, grind =] theorem triggerMarginM1_apply (c₁ c₂ δ₁ δ₂ : ℝ) (h₂ h₃ uStar : ℝ → ℝ)
    (tj t : ℝ) : triggerMarginM1 c₁ c₂ δ₁ δ₂ h₂ h₃ uStar tj t =
      combinedMu1 c₁ c₂ δ₁ δ₂ * h₂ t + δ₂ * c₂ * h₃ t - zohInputError uStar tj t := rfl
/-- Lower-bound triggering margin $m_2(t) = \tilde{U}^*(t) + \delta_2 c_2 h_3(t)$. -/
@[expose] def triggerMarginM2 (c₂ δ₂ : ℝ) (h₃ uStar : ℝ → ℝ) (tj t : ℝ) : ℝ :=
  zohInputError uStar tj t + δ₂ * c₂ * h₃ t
theorem triggerMarginM2_def (c₂ δ₂ : ℝ) (h₃ uStar : ℝ → ℝ) (tj : ℝ) :
    triggerMarginM2 c₂ δ₂ h₃ uStar tj = fun t ↦ zohInputError uStar tj t + δ₂ * c₂ * h₃ t := rfl
@[simp, grind =] theorem triggerMarginM2_apply (c₂ δ₂ : ℝ) (h₃ uStar : ℝ → ℝ) (tj t : ℝ) :
    triggerMarginM2 c₂ δ₂ h₃ uStar tj t = zohInputError uStar tj t + δ₂ * c₂ * h₃ t := rfl
/-- Characterization of `combinedTriggerSet` via negativity of `triggerMarginM1` or $m_2$. -/
theorem mem_combinedTriggerSet_iff_margins {c₁ c₂ δ₁ δ₂ : ℝ} {h₂ h₃ uStar : ℝ → ℝ} {tj t : ℝ} :
    t ∈ combinedTriggerSet c₁ c₂ δ₁ δ₂ h₂ h₃ uStar tj ↔ tj < t ∧
      (triggerMarginM2 c₂ δ₂ h₃ uStar tj t < 0 ∨
        triggerMarginM1 c₁ c₂ δ₁ δ₂ h₂ h₃ uStar tj t < 0) := by
  rw [mem_combinedTriggerSet_iff, triggerMarginM1_apply, triggerMarginM2_apply]
  exact and_congr_right' (or_congr ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩)
end TriggeringDesign
/-! ### 3. Minimum Dwell Time, Inter-Event ZOH Trajectories, and Global Closed-Loop Schedule -/
section DwellAndTrajectories
/-- First dwell-time bound
$\tau_1 = \frac{-c_1(\mu_1 + c_1) + \sqrt{c_1^2(\mu_1 + c_1)^2 + 2\mu_1(1 - \delta_2)c_1^2 c_2}}
{(1 - \delta_2) c_1^2 c_2}$. -/
@[expose] noncomputable def minDwellTau1 (c₁ c₂ δ₁ δ₂ : ℝ) : ℝ :=
  let μ₁ := combinedMu1 c₁ c₂ δ₁ δ₂
  (-c₁ * (μ₁ + c₁) +
      Real.sqrt (c₁ ^ 2 * (μ₁ + c₁) ^ 2 + 2 * μ₁ * (1 - δ₂) * c₁ ^ 2 * c₂)) /
    ((1 - δ₂) * c₁ ^ 2 * c₂)
theorem minDwellTau1_def (c₁ c₂ δ₁ δ₂ : ℝ) : minDwellTau1 c₁ c₂ δ₁ δ₂ =
    (-c₁ * (combinedMu1 c₁ c₂ δ₁ δ₂ + c₁) + Real.sqrt (c₁ ^ 2 * (combinedMu1 c₁ c₂ δ₁ δ₂ + c₁) ^ 2 +
      2 * combinedMu1 c₁ c₂ δ₁ δ₂ * (1 - δ₂) * c₁ ^ 2 * c₂)) / ((1 - δ₂) * c₁ ^ 2 * c₂) := rfl
@[simp, grind =] theorem minDwellTau1_apply (c₁ c₂ δ₁ δ₂ : ℝ) : minDwellTau1 c₁ c₂ δ₁ δ₂ =
    (-c₁ * (combinedMu1 c₁ c₂ δ₁ δ₂ + c₁) + Real.sqrt (c₁ ^ 2 * (combinedMu1 c₁ c₂ δ₁ δ₂ + c₁) ^ 2 +
      2 * combinedMu1 c₁ c₂ δ₁ δ₂ * (1 - δ₂) * c₁ ^ 2 * c₂)) / ((1 - δ₂) * c₁ ^ 2 * c₂) := rfl
/-- Second dwell-time bound
$\tau_2 = \frac{-(c_1 + \bar c_2) + \sqrt{(c_1 + \bar c_2)^2 + 2\delta_2 c_1 \bar c_2}}
{c_1 \bar c_2}$. -/
@[expose] noncomputable def minDwellTau2 (c₁ c₂ δ₂ : ℝ) : ℝ :=
  let bc₂ := safetyBarC2 c₂ δ₂
  (-(c₁ + bc₂) + Real.sqrt ((c₁ + bc₂) ^ 2 + 2 * δ₂ * c₁ * bc₂)) / (c₁ * bc₂)
theorem minDwellTau2_def (c₁ c₂ δ₂ : ℝ) : minDwellTau2 c₁ c₂ δ₂ =
    (-(c₁ + safetyBarC2 c₂ δ₂) + Real.sqrt ((c₁ + safetyBarC2 c₂ δ₂) ^ 2 +
      2 * δ₂ * c₁ * safetyBarC2 c₂ δ₂)) / (c₁ * safetyBarC2 c₂ δ₂) := rfl
@[simp, grind =] theorem minDwellTau2_apply (c₁ c₂ δ₂ : ℝ) : minDwellTau2 c₁ c₂ δ₂ =
    (-(c₁ + safetyBarC2 c₂ δ₂) + Real.sqrt ((c₁ + safetyBarC2 c₂ δ₂) ^ 2 +
      2 * δ₂ * c₁ * safetyBarC2 c₂ δ₂)) / (c₁ * safetyBarC2 c₂ δ₂) := rfl
/-- Minimum inter-event dwell time $\tau = \min\{\tau_1, \tau_2\}$. -/
@[expose] noncomputable def minDwellTau (c₁ c₂ δ₁ δ₂ : ℝ) : ℝ :=
  min (minDwellTau1 c₁ c₂ δ₁ δ₂) (minDwellTau2 c₁ c₂ δ₂)
theorem minDwellTau_def (c₁ c₂ δ₁ δ₂ : ℝ) :
    minDwellTau c₁ c₂ δ₁ δ₂ = min (minDwellTau1 c₁ c₂ δ₁ δ₂) (minDwellTau2 c₁ c₂ δ₂) := rfl
@[simp, grind =] theorem minDwellTau_apply (c₁ c₂ δ₁ δ₂ : ℝ) :
    minDwellTau c₁ c₂ δ₁ δ₂ = min (minDwellTau1 c₁ c₂ δ₁ δ₂) (minDwellTau2 c₁ c₂ δ₂) := rfl
private noncomputable def quadPosRoot (A B C : ℝ) : ℝ :=
  (-B + Real.sqrt (B ^ 2 + 4 * A * C)) / (2 * A)
private lemma quadPosRoot_pos {A B C : ℝ} (hA : 0 < A) (_hB : 0 ≤ B) (hC : 0 < C) :
    0 < quadPosRoot A B C := by
  have hlt : B < Real.sqrt (B ^ 2 + 4 * A * C) := by
    have hsq : B ^ 2 < Real.sqrt (B ^ 2 + 4 * A * C) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; linarith [mul_pos hA hC]
    exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) hsq
  exact div_pos (by linarith) (by positivity)
private lemma quad_nonneg_of_le_quadPosRoot {A B C s : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hC : 0 < C)
    (hs0 : 0 ≤ s) (hs_le : s ≤ quadPosRoot A B C) : 0 ≤ -A * s ^ 2 - B * s + C := by
  set r := quadPosRoot A B C
  have hlin : 2 * A * r + B = Real.sqrt (B ^ 2 + 4 * A * C) := by
    dsimp [r, quadPosRoot]; field_simp [hA.ne']; ring
  have hsq : (2 * A * r + B) ^ 2 = B ^ 2 + 4 * A * C := by rw [hlin, Real.sq_sqrt (by positivity)]
  have hroot : -A * r ^ 2 - B * r + C = 0 := by
    have h4 : (4 * A) * (-A * r ^ 2 - B * r + C) = 0 := by linear_combination -hsq
    exact (mul_eq_zero.mp h4).resolve_left (by positivity)
  have hs2 : A * s ^ 2 ≤ A * r ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0 hs_le 2) hA.le
  have hBs : B * s ≤ B * r := mul_le_mul_of_nonneg_left hs_le hB
  linarith
private lemma minDwellTau1_eq_quadPosRoot (c₁ c₂ δ₁ δ₂ : ℝ) : minDwellTau1 c₁ c₂ δ₁ δ₂ =
    quadPosRoot ((1 - δ₂) * c₁ ^ 2 * c₂ / 2) (c₁ * (combinedMu1 c₁ c₂ δ₁ δ₂ + c₁))
      (combinedMu1 c₁ c₂ δ₁ δ₂) := by
  rw [minDwellTau1_apply, quadPosRoot]; ring_nf
private lemma minDwellTau2_eq_quadPosRoot (c₁ c₂ δ₂ : ℝ) : minDwellTau2 c₁ c₂ δ₂ =
    quadPosRoot (c₁ * safetyBarC2 c₂ δ₂ / 2) (c₁ + safetyBarC2 c₂ δ₂) δ₂ := by
  rw [minDwellTau2_apply, quadPosRoot]; ring_nf
/-- Strict positivity $\tau_1 > 0$ when $c_1 > 0$, $c_2 > 0$, $\delta_1 > 0$, and
$\delta_2 < 1$. -/
theorem minDwellTau1_pos {c₁ c₂ δ₁ δ₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hδ₁ : 0 < δ₁)
    (hδ₂ : δ₂ < 1) : 0 < minDwellTau1 c₁ c₂ δ₁ δ₂ := by
  have hμ := combinedMu1_pos hc₁ hc₂ hδ₁ hδ₂; have h1 := sub_pos.mpr hδ₂
  rw [minDwellTau1_eq_quadPosRoot]; exact quadPosRoot_pos (by positivity) (by positivity) hμ
/-- Strict positivity $\tau_2 > 0$ when $c_1 > 0$, $c_2 > 0$, and $\delta_2 > 0$. -/
theorem minDwellTau2_pos {c₁ c₂ δ₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hδ₂ : 0 < δ₂) :
    0 < minDwellTau2 c₁ c₂ δ₂ := by
  have hbc₂ : 0 < safetyBarC2 c₂ δ₂ := by rw [safetyBarC2_apply]; positivity
  rw [minDwellTau2_eq_quadPosRoot]; exact quadPosRoot_pos (by positivity) (by positivity) hδ₂
/-- Strict positivity $\tau > 0$ of the minimum dwell time for $c_1 > 0$, $c_2 > 0$,
$\delta_1 > 0$, and $\delta_2 \in (0, 1)$. -/
theorem minDwellTau_pos {c₁ c₂ δ₁ δ₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hδ₁ : 0 < δ₁)
    (hδ₂ : δ₂ ∈ Set.Ioo 0 1) : 0 < minDwellTau c₁ c₂ δ₁ δ₂ := by
  rw [minDwellTau_apply]
  exact lt_min (minDwellTau1_pos hc₁ hc₂ hδ₁ hδ₂.2) (minDwellTau2_pos hc₁ hc₂ hδ₂.1)
/-- Single-interval ZOH boundary heat-flux trajectory
$q_{\mathrm{c}}(t) = q_j + U^*(t_j)(t - t_j)$ held from $(t_j, \sigma_j, q_j)$. -/
@[expose] def zohStepFlux (c₁ c₂ tj σ_j q_j t : ℝ) : ℝ :=
  q_j + nominalControlVal c₁ c₂ q_j (-q_j + c₁ * σ_j) * (t - tj)
theorem zohStepFlux_def (c₁ c₂ tj σ_j q_j : ℝ) : zohStepFlux c₁ c₂ tj σ_j q_j = fun t ↦
    q_j + nominalControlVal c₁ c₂ q_j (-q_j + c₁ * σ_j) * (t - tj) := rfl
@[simp, grind =] theorem zohStepFlux_apply (c₁ c₂ tj σ_j q_j t : ℝ) :
    zohStepFlux c₁ c₂ tj σ_j q_j t =
      q_j + nominalControlVal c₁ c₂ q_j (-q_j + c₁ * σ_j) * (t - tj) := rfl
/-- Single-interval ZOH energy-deficit trajectory
$\sigma(t) = \sigma_j - q_j(t - t_j) - \frac{1}{2} U^*(t_j)(t - t_j)^2$. -/
@[expose] noncomputable def zohStepSigma (c₁ c₂ tj σ_j q_j t : ℝ) : ℝ :=
  σ_j - q_j * (t - tj) - (1 / 2 : ℝ) * nominalControlVal c₁ c₂ q_j (-q_j + c₁ * σ_j) * (t - tj) ^ 2
theorem zohStepSigma_def (c₁ c₂ tj σ_j q_j : ℝ) : zohStepSigma c₁ c₂ tj σ_j q_j = fun t ↦
    σ_j - q_j * (t - tj) -
      (1 / 2 : ℝ) * nominalControlVal c₁ c₂ q_j (-q_j + c₁ * σ_j) * (t - tj) ^ 2 := rfl
@[simp, grind =] theorem zohStepSigma_apply (c₁ c₂ tj σ_j q_j t : ℝ) :
    zohStepSigma c₁ c₂ tj σ_j q_j t = σ_j - q_j * (t - tj) -
      (1 / 2 : ℝ) * nominalControlVal c₁ c₂ q_j (-q_j + c₁ * σ_j) * (t - tj) ^ 2 := rfl
/-- Single-interval ZOH high-order CBF trajectory $h_3(t) = -h_2(t) + c_1 \sigma(t)$. -/
@[expose] noncomputable def zohStepH3 (c₁ c₂ tj σ_j q_j t : ℝ) : ℝ :=
  -zohStepFlux c₁ c₂ tj σ_j q_j t + c₁ * zohStepSigma c₁ c₂ tj σ_j q_j t
theorem zohStepH3_def (c₁ c₂ tj σ_j q_j : ℝ) : zohStepH3 c₁ c₂ tj σ_j q_j = fun t ↦
    -zohStepFlux c₁ c₂ tj σ_j q_j t + c₁ * zohStepSigma c₁ c₂ tj σ_j q_j t := rfl
@[simp, grind =] theorem zohStepH3_apply (c₁ c₂ tj σ_j q_j t : ℝ) :
    zohStepH3 c₁ c₂ tj σ_j q_j t =
      -zohStepFlux c₁ c₂ tj σ_j q_j t + c₁ * zohStepSigma c₁ c₂ tj σ_j q_j t := rfl
/-- Single-interval nominal control profile $U^*(t) = -c_1 h_2(t) + c_2 h_3(t)$ along a ZOH step.
-/
@[expose] noncomputable def zohStepUStar (c₁ c₂ tj σ_j q_j t : ℝ) : ℝ :=
  nominalControlVal c₁ c₂ (zohStepFlux c₁ c₂ tj σ_j q_j t) (zohStepH3 c₁ c₂ tj σ_j q_j t)
theorem zohStepUStar_def (c₁ c₂ tj σ_j q_j : ℝ) : zohStepUStar c₁ c₂ tj σ_j q_j = fun t ↦
    nominalControlVal c₁ c₂ (zohStepFlux c₁ c₂ tj σ_j q_j t) (zohStepH3 c₁ c₂ tj σ_j q_j t) := rfl
@[simp, grind =] theorem zohStepUStar_apply (c₁ c₂ tj σ_j q_j t : ℝ) :
    zohStepUStar c₁ c₂ tj σ_j q_j t =
      nominalControlVal c₁ c₂ (zohStepFlux c₁ c₂ tj σ_j q_j t) (zohStepH3 c₁ c₂ tj σ_j q_j t) := rfl
/-- Time derivative $\dot h_2(t) = U^*(t_j)$ of `zohStepFlux`. -/
theorem hasDerivAt_zohStepFlux (c₁ c₂ tj σ_j q_j t : ℝ) : HasDerivAt (zohStepFlux c₁ c₂ tj σ_j q_j)
    (nominalControlVal c₁ c₂ q_j (-q_j + c₁ * σ_j)) t := by
  have hd := (((hasDerivAt_id t).sub_const tj).const_mul
    (nominalControlVal c₁ c₂ q_j (-q_j + c₁ * σ_j))).const_add q_j
  exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
/-- Time derivative $\dot \sigma(t) = -h_2(t)$ of `zohStepSigma`. -/
theorem hasDerivAt_zohStepSigma (c₁ c₂ tj σ_j q_j t : ℝ) :
    HasDerivAt (zohStepSigma c₁ c₂ tj σ_j q_j) (-zohStepFlux c₁ c₂ tj σ_j q_j t) t := by
  let uj := nominalControlVal c₁ c₂ q_j (-q_j + c₁ * σ_j)
  have h1 : HasDerivAt (fun τ ↦ σ_j - q_j * (τ - tj)) (-q_j) t := by
    simpa using (((hasDerivAt_id t).sub_const tj).const_mul q_j).const_sub σ_j
  have h2 : HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * uj * (τ - tj) ^ 2) (uj * (t - tj)) t := by
    have hp := (((hasDerivAt_id t).sub_const tj).mul ((hasDerivAt_id t).sub_const tj)).const_mul
      ((1 / 2 : ℝ) * uj)
    exact (hp.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by
      dsimp only [Pi.mul_apply, id_eq]; ring)).congr_deriv (by dsimp only [id_eq]; ring)
  refine ((h1.sub h2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  rw [zohStepFlux_apply]; dsimp [uj]; ring
/-- Time derivative $\dot h_3(t) = -U^*(t_j) - c_1 h_2(t)$ of `zohStepH3`. -/
theorem hasDerivAt_zohStepH3 (c₁ c₂ tj σ_j q_j t : ℝ) : HasDerivAt (zohStepH3 c₁ c₂ tj σ_j q_j)
    (-nominalControlVal c₁ c₂ q_j (-q_j + c₁ * σ_j) - c₁ * zohStepFlux c₁ c₂ tj σ_j q_j t) t := by
  have hd := (hasDerivAt_zohStepFlux c₁ c₂ tj σ_j q_j t).neg.add
    ((hasDerivAt_zohStepSigma c₁ c₂ tj σ_j q_j t).const_mul c₁)
  exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
/-- First time derivative of $m_1(t)$ along a ZOH interval:
$\dot m_1(t) = (\mu_1 + c_1 + (1 - \delta_2) c_2) U^*(t_j) + (1 - \delta_2) c_1 c_2 h_2(t)$. -/
theorem hasDerivAt_triggerMarginM1_zohStep (c₁ c₂ δ₁ δ₂ tj σ_j q_j t : ℝ) :
    HasDerivAt (triggerMarginM1 c₁ c₂ δ₁ δ₂ (zohStepFlux c₁ c₂ tj σ_j q_j)
        (zohStepH3 c₁ c₂ tj σ_j q_j) (zohStepUStar c₁ c₂ tj σ_j q_j) tj)
      ((combinedMu1 c₁ c₂ δ₁ δ₂ + c₁ + (1 - δ₂) * c₂) *
          nominalControlVal c₁ c₂ q_j (-q_j + c₁ * σ_j) +
        (1 - δ₂) * c₁ * c₂ * zohStepFlux c₁ c₂ tj σ_j q_j t) t := by
  let h₂ := zohStepFlux c₁ c₂ tj σ_j q_j; let h₃ := zohStepH3 c₁ c₂ tj σ_j q_j
  let μ₁ := combinedMu1 c₁ c₂ δ₁ δ₂; let uj := nominalControlVal c₁ c₂ q_j (-q_j + c₁ * σ_j)
  have heq : triggerMarginM1 c₁ c₂ δ₁ δ₂ h₂ h₃ (zohStepUStar c₁ c₂ tj σ_j q_j) tj =
      fun τ ↦ (μ₁ + c₁) * h₂ τ - (1 - δ₂) * c₂ * h₃ τ + uj := funext fun τ ↦ by
    dsimp [h₂, h₃, μ₁, uj]; simp; ring
  rw [heq]
  have hd := (((hasDerivAt_zohStepFlux c₁ c₂ tj σ_j q_j t).const_mul (μ₁ + c₁)).sub
    ((hasDerivAt_zohStepH3 c₁ c₂ tj σ_j q_j t).const_mul ((1 - δ₂) * c₂))).add_const uj
  exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
    (by dsimp [h₂, μ₁, uj]; ring)
/-- Constant second time derivative $\ddot m_1(t) = (1 - \delta_2) c_1 c_2 U^*(t_j)$ along a ZOH
interval. -/
theorem hasDerivAt_deriv_triggerMarginM1_zohStep (c₁ c₂ δ₁ δ₂ tj σ_j q_j t : ℝ) :
    HasDerivAt (deriv (triggerMarginM1 c₁ c₂ δ₁ δ₂ (zohStepFlux c₁ c₂ tj σ_j q_j)
        (zohStepH3 c₁ c₂ tj σ_j q_j) (zohStepUStar c₁ c₂ tj σ_j q_j) tj))
      ((1 - δ₂) * c₁ * c₂ * nominalControlVal c₁ c₂ q_j (-q_j + c₁ * σ_j)) t := by
  have hd_eq : deriv (triggerMarginM1 c₁ c₂ δ₁ δ₂ (zohStepFlux c₁ c₂ tj σ_j q_j)
      (zohStepH3 c₁ c₂ tj σ_j q_j) (zohStepUStar c₁ c₂ tj σ_j q_j) tj) = fun τ ↦
        (combinedMu1 c₁ c₂ δ₁ δ₂ + c₁ + (1 - δ₂) * c₂) *
          nominalControlVal c₁ c₂ q_j (-q_j + c₁ * σ_j) +
          (1 - δ₂) * c₁ * c₂ * zohStepFlux c₁ c₂ tj σ_j q_j τ :=
    funext fun τ ↦ (hasDerivAt_triggerMarginM1_zohStep c₁ c₂ δ₁ δ₂ tj σ_j q_j τ).deriv
  rw [hd_eq]
  have hd := ((hasDerivAt_zohStepFlux c₁ c₂ tj σ_j q_j t).const_mul
    ((1 - δ₂) * c₁ * c₂)).const_add ((combinedMu1 c₁ c₂ δ₁ δ₂ + c₁ + (1 - δ₂) * c₂) *
      nominalControlVal c₁ c₂ q_j (-q_j + c₁ * σ_j))
  exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
/-- First time derivative of $m_2(t)$ along a ZOH interval:
$\dot m_2(t) = -(c_1 + \bar c_2) U^*(t_j) - \bar c_2 c_1 h_2(t)$. -/
theorem hasDerivAt_triggerMarginM2_zohStep (c₁ c₂ δ₂ tj σ_j q_j t : ℝ) :
    HasDerivAt (triggerMarginM2 c₂ δ₂ (zohStepH3 c₁ c₂ tj σ_j q_j)
        (zohStepUStar c₁ c₂ tj σ_j q_j) tj)
      (-(c₁ + safetyBarC2 c₂ δ₂) * nominalControlVal c₁ c₂ q_j (-q_j + c₁ * σ_j) -
        safetyBarC2 c₂ δ₂ * c₁ * zohStepFlux c₁ c₂ tj σ_j q_j t) t := by
  let h₂ := zohStepFlux c₁ c₂ tj σ_j q_j; let h₃ := zohStepH3 c₁ c₂ tj σ_j q_j
  let bc₂ := safetyBarC2 c₂ δ₂; let uj := nominalControlVal c₁ c₂ q_j (-q_j + c₁ * σ_j)
  have heq : triggerMarginM2 c₂ δ₂ h₃ (zohStepUStar c₁ c₂ tj σ_j q_j) tj =
      fun τ ↦ -uj - c₁ * h₂ τ + bc₂ * h₃ τ := funext fun τ ↦ by dsimp [h₂, h₃, bc₂, uj]; simp; ring
  rw [heq]
  have hd := (((hasDerivAt_zohStepFlux c₁ c₂ tj σ_j q_j t).const_mul c₁).const_sub (-uj)).add
    ((hasDerivAt_zohStepH3 c₁ c₂ tj σ_j q_j t).const_mul bc₂)
  exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
    (by dsimp [h₂, bc₂, uj]; ring)
/-- Constant second time derivative $\ddot m_2(t) = -c_1 \bar c_2 U^*(t_j)$ along a ZOH interval.
-/
theorem hasDerivAt_deriv_triggerMarginM2_zohStep (c₁ c₂ δ₂ tj σ_j q_j t : ℝ) :
    HasDerivAt (deriv (triggerMarginM2 c₂ δ₂ (zohStepH3 c₁ c₂ tj σ_j q_j)
        (zohStepUStar c₁ c₂ tj σ_j q_j) tj))
      (-c₁ * safetyBarC2 c₂ δ₂ * nominalControlVal c₁ c₂ q_j (-q_j + c₁ * σ_j)) t := by
  have hd_eq : deriv (triggerMarginM2 c₂ δ₂ (zohStepH3 c₁ c₂ tj σ_j q_j)
      (zohStepUStar c₁ c₂ tj σ_j q_j) tj) = fun τ ↦
        -(c₁ + safetyBarC2 c₂ δ₂) * nominalControlVal c₁ c₂ q_j (-q_j + c₁ * σ_j) -
          safetyBarC2 c₂ δ₂ * c₁ * zohStepFlux c₁ c₂ tj σ_j q_j τ :=
    funext fun τ ↦ (hasDerivAt_triggerMarginM2_zohStep c₁ c₂ δ₂ tj σ_j q_j τ).deriv
  rw [hd_eq]
  have hd := ((hasDerivAt_zohStepFlux c₁ c₂ tj σ_j q_j t).const_mul
    (safetyBarC2 c₂ δ₂ * c₁)).const_sub (-(c₁ + safetyBarC2 c₂ δ₂) *
      nominalControlVal c₁ c₂ q_j (-q_j + c₁ * σ_j))
  exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
/-- Exact quadratic expansion of $m_1(t)$ around $t_j$ along a ZOH interval (with exact linear
$h_3(t_j)$ coefficient $(\mu_1 + c_1 + (1 - \delta_2) c_2) c_2$). -/
theorem triggerMarginM1_zohStep_quad (c₁ c₂ δ₁ δ₂ tj σ_j q_j t : ℝ) :
    let h₃_j := -q_j + c₁ * σ_j; let μ₁ := combinedMu1 c₁ c₂ δ₁ δ₂
    triggerMarginM1 c₁ c₂ δ₁ δ₂ (zohStepFlux c₁ c₂ tj σ_j q_j)
        (zohStepH3 c₁ c₂ tj σ_j q_j) (zohStepUStar c₁ c₂ tj σ_j q_j) tj t =
      -((1 - δ₂) * c₁ * c₂ / 2) * (c₁ * q_j - c₂ * h₃_j) * (t - tj) ^ 2 -
        (c₁ * (μ₁ + c₁) * q_j - (μ₁ + c₁ + (1 - δ₂) * c₂) * c₂ * h₃_j) * (t - tj) +
        μ₁ * q_j + δ₂ * c₂ * h₃_j := by
  intro h₃_j μ₁; dsimp only [h₃_j, μ₁]
  simp only [triggerMarginM1_apply, zohInputError_apply, zohStepUStar_apply, zohStepH3_apply,
    zohStepSigma_apply, zohStepFlux_apply, nominalControlVal_apply]; ring
/-- Exact quadratic expansion of $m_2(t)$ around $t_j$ along a ZOH interval. -/
theorem triggerMarginM2_zohStep_quad (c₁ c₂ δ₂ tj σ_j q_j t : ℝ) :
    let h₃_j := -q_j + c₁ * σ_j; let bc₂ := safetyBarC2 c₂ δ₂
    triggerMarginM2 c₂ δ₂ (zohStepH3 c₁ c₂ tj σ_j q_j) (zohStepUStar c₁ c₂ tj σ_j q_j) tj t =
      (c₁ * bc₂ * (c₁ * q_j - c₂ * h₃_j) / 2) * (t - tj) ^ 2 +
        (c₁ ^ 2 * q_j - (c₁ + bc₂) * c₂ * h₃_j) * (t - tj) + δ₂ * c₂ * h₃_j := by
  intro h₃_j bc₂; dsimp only [h₃_j, bc₂]
  simp only [triggerMarginM2_apply, zohInputError_apply, zohStepUStar_apply, zohStepH3_apply,
    zohStepSigma_apply, zohStepFlux_apply, nominalControlVal_apply, safetyBarC2_apply]; ring
/-- Quadratic lower bound on $m_1(t)$ for $t \ge t_j$ when $c_1 \ge 0$, $c_2 \ge 0$,
$\delta_1 \ge 0$, $\delta_2 \in [0, 1]$, and $h_3(t_j) \ge 0$. -/
theorem triggerMarginM1_zohStep_ge {c₁ c₂ δ₁ δ₂ tj σ_j q_j t : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hδ₁ : 0 ≤ δ₁) (hδ₂ : δ₂ ∈ Set.Icc 0 1)
    (hh₃ : 0 ≤ -q_j + c₁ * σ_j) (ht : tj ≤ t) :
    let μ₁ := combinedMu1 c₁ c₂ δ₁ δ₂
    q_j * (-((1 - δ₂) * c₁ ^ 2 * c₂ / 2) * (t - tj) ^ 2 - c₁ * (μ₁ + c₁) * (t - tj) + μ₁) ≤
      triggerMarginM1 c₁ c₂ δ₁ δ₂ (zohStepFlux c₁ c₂ tj σ_j q_j)
        (zohStepH3 c₁ c₂ tj σ_j q_j) (zohStepUStar c₁ c₂ tj σ_j q_j) tj t := by
  intro μ₁; rw [triggerMarginM1_zohStep_quad]
  set h₃_j := -q_j + c₁ * σ_j; set d := t - tj
  have hd : 0 ≤ d := sub_nonneg.mpr ht; have h1 : 0 ≤ 1 - δ₂ := sub_nonneg.mpr hδ₂.2
  have hμ : 0 ≤ μ₁ := combinedMu1_nonneg hc₁ hc₂ hδ₁ hδ₂.2
  have hrem : 0 ≤ h₃_j * (((1 - δ₂) * c₁ * c₂ ^ 2 / 2) * d ^ 2 +
      (μ₁ + c₁ + (1 - δ₂) * c₂) * c₂ * d + δ₂ * c₂) :=
    mul_nonneg hh₃ (add_nonneg (add_nonneg (by positivity) (by positivity)) (mul_nonneg hδ₂.1 hc₂))
  have hid : -((1 - δ₂) * c₁ * c₂ / 2) * (c₁ * q_j - c₂ * h₃_j) * d ^ 2 -
        (c₁ * (μ₁ + c₁) * q_j - (μ₁ + c₁ + (1 - δ₂) * c₂) * c₂ * h₃_j) * d +
        μ₁ * q_j + δ₂ * c₂ * h₃_j =
      q_j * (-((1 - δ₂) * c₁ ^ 2 * c₂ / 2) * d ^ 2 - c₁ * (μ₁ + c₁) * d + μ₁) +
        h₃_j * (((1 - δ₂) * c₁ * c₂ ^ 2 / 2) * d ^ 2 +
          (μ₁ + c₁ + (1 - δ₂) * c₂) * c₂ * d + δ₂ * c₂) := by ring
  dsimp only [μ₁] at hid ⊢; linarith
/-- Quadratic lower bound on $m_2(t)$ for $t \ge t_j$ when $c_1 \ge 0$, $c_2 \ge 0$,
$\delta_2 \ge 0$, and $q_j \ge 0$. -/
theorem triggerMarginM2_zohStep_ge {c₁ c₂ δ₂ tj σ_j q_j t : ℝ}
    (hc₂ : 0 ≤ c₂) (hδ₂ : 0 ≤ δ₂) (hq : 0 ≤ q_j) (ht : tj ≤ t) :
    let bc₂ := safetyBarC2 c₂ δ₂
    c₂ * (-q_j + c₁ * σ_j) * (-(c₁ * bc₂ / 2) * (t - tj) ^ 2 - (c₁ + bc₂) * (t - tj) + δ₂) ≤
      triggerMarginM2 c₂ δ₂ (zohStepH3 c₁ c₂ tj σ_j q_j) (zohStepUStar c₁ c₂ tj σ_j q_j) tj t := by
  intro bc₂; rw [triggerMarginM2_zohStep_quad]
  set h₃_j := -q_j + c₁ * σ_j; set d := t - tj; have hd : 0 ≤ d := sub_nonneg.mpr ht
  have hbc₂ : 0 ≤ bc₂ := mul_nonneg (by linarith) hc₂
  have hrem : 0 ≤ q_j * ((c₁ ^ 2 * bc₂ / 2) * d ^ 2 + c₁ ^ 2 * d) := by positivity
  have hid : (c₁ * bc₂ * (c₁ * q_j - c₂ * h₃_j) / 2) * d ^ 2 +
        (c₁ ^ 2 * q_j - (c₁ + bc₂) * c₂ * h₃_j) * d + δ₂ * c₂ * h₃_j =
      c₂ * h₃_j * (-(c₁ * bc₂ / 2) * d ^ 2 - (c₁ + bc₂) * d + δ₂) +
        q_j * ((c₁ ^ 2 * bc₂ / 2) * d ^ 2 + c₁ ^ 2 * d) := by ring
  dsimp only [bc₂] at hid ⊢; linarith
private lemma exists_gt_of_neg_quad {A : ℝ} (hA : 0 < A) (B C tj : ℝ) :
    ∃ t > tj, -A * (t - tj) ^ 2 + B * (t - tj) + C < 0 := by
  set d := max 1 ((|B| + |C| + 1) / A)
  have hd1 : 1 ≤ d := le_max_left _ _; have hd0 : 0 ≤ d := zero_le_one.trans hd1
  have hAd : |B| + |C| + 1 ≤ A * d := by
    have h := (div_le_iff₀ hA).mp (le_max_right (1 : ℝ) ((|B| + |C| + 1) / A)); linarith
  have hAd2 : (|B| + |C| + 1) * d ≤ A * d ^ 2 := by
    simpa [sq, mul_assoc] using mul_le_mul_of_nonneg_right hAd hd0
  have hBd : B * d ≤ |B| * d := mul_le_mul_of_nonneg_right (le_abs_self B) hd0
  have hCd : |C| + 1 ≤ (|C| + 1) * d := by
    simpa using mul_le_mul_of_nonneg_left hd1 (by positivity : 0 ≤ |C| + 1)
  have hC : C ≤ |C| := le_abs_self C
  refine ⟨tj + d, by linarith, ?_⟩; rw [add_sub_cancel_left]
  have hexp : (|B| + |C| + 1) * d = |B| * d + (|C| + 1) * d := by ring
  linarith
section StepAnalysis
variable {c₁ c₂ δ₁ δ₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hδ₁ : 0 < δ₁)
  (hδ₂ : δ₂ ∈ Set.Ioo 0 1)
include hc₁ hc₂ hδ₁ hδ₂
omit hδ₁ in
/-- Nonemptiness of the single-step combined violation set whenever $q_j \ge 0$, $h_{3,j} \ge 0$,
and $q_j + h_{3,j} > 0$. -/
theorem zohStepTriggerSet_nonempty (tj : ℝ) {σ_j q_j : ℝ}
    (hq : 0 ≤ q_j) (hh₃ : 0 ≤ -q_j + c₁ * σ_j) (hsum : 0 < q_j + (-q_j + c₁ * σ_j)) :
    (combinedTriggerSet c₁ c₂ δ₁ δ₂ (zohStepFlux c₁ c₂ tj σ_j q_j)
      (zohStepH3 c₁ c₂ tj σ_j q_j) (zohStepUStar c₁ c₂ tj σ_j q_j) tj).Nonempty := by
  set h₃_j := -q_j + c₁ * σ_j; set uj := nominalControlVal c₁ c₂ q_j h₃_j
  have h1 : 0 < 1 - δ₂ := sub_pos.mpr hδ₂.2
  have hbc₂ : 0 < safetyBarC2 c₂ δ₂ := by
    rw [safetyBarC2_apply]; exact mul_pos (by linarith [hδ₂.1]) hc₂
  rcases lt_trichotomy uj 0 with huj_neg | huj_zero | huj_pos
  · have hA : 0 < -((1 - δ₂) * c₁ * c₂ * uj / 2) := by
      have hm2 := mul_neg_of_pos_of_neg (mul_pos (mul_pos h1 hc₁) hc₂) huj_neg; linarith
    let μ₁ := combinedMu1 c₁ c₂ δ₁ δ₂
    obtain ⟨t, htj, ht_neg⟩ := exists_gt_of_neg_quad hA
      (-(c₁ * (μ₁ + c₁) * q_j - (μ₁ + c₁ + (1 - δ₂) * c₂) * c₂ * h₃_j))
      (μ₁ * q_j + δ₂ * c₂ * h₃_j) tj
    refine ⟨t, mem_combinedTriggerSet_iff_margins.mpr ⟨htj, Or.inr ?_⟩⟩
    rw [triggerMarginM1_zohStep_quad]; dsimp only [μ₁] at ht_neg ⊢
    have hval : -((1 - δ₂) * c₁ * c₂ / 2) * (c₁ * q_j - c₂ * h₃_j) * (t - tj) ^ 2 =
        -(-((1 - δ₂) * c₁ * c₂ * uj / 2)) * (t - tj) ^ 2 := by
      dsimp only [uj]; rw [nominalControlVal_apply]; ring
    linarith
  · have hqj_pos : 0 < q_j := by
      have heq : -c₁ * q_j + c₂ * h₃_j = 0 := huj_zero; by_contra hle
      have hq0 : q_j = 0 := le_antisymm (not_lt.mp hle) hq
      have hheq' : c₂ * h₃_j = 0 := by calc c₂ * h₃_j = -c₁ * q_j + c₂ * h₃_j := by rw [hq0]; ring
        _ = 0 := heq
      have hh0 : h₃_j = 0 := (mul_eq_zero.mp hheq').resolve_left hc₂.ne'; linarith
    have hslope : 0 < safetyBarC2 c₂ δ₂ * c₁ * q_j := mul_pos (mul_pos hbc₂ hc₁) hqj_pos
    let t := tj + (δ₂ * c₂ * h₃_j + 1) / (safetyBarC2 c₂ δ₂ * c₁ * q_j)
    have htj : tj < t := by
      have hnn : 0 ≤ δ₂ * c₂ * h₃_j := mul_nonneg (mul_nonneg hδ₂.1.le hc₂.le) hh₃
      have hdiv : 0 < (δ₂ * c₂ * h₃_j + 1) / (safetyBarC2 c₂ δ₂ * c₁ * q_j) :=
        div_pos (by linarith) hslope
      exact lt_add_of_pos_right tj hdiv
    refine ⟨t, mem_combinedTriggerSet_iff_margins.mpr ⟨htj, Or.inl ?_⟩⟩
    rw [triggerMarginM2_zohStep_quad]
    have hc1q : c₁ * q_j - c₂ * h₃_j = 0 := by
      have heq : -c₁ * q_j + c₂ * h₃_j = 0 := huj_zero; linarith
    have hh3_eq : c₂ * h₃_j = c₁ * q_j := by linarith
    have hlin : c₁ ^ 2 * q_j - (c₁ + safetyBarC2 c₂ δ₂) * c₂ * h₃_j =
        -(safetyBarC2 c₂ δ₂ * c₁ * q_j) := by linear_combination -(c₁ + safetyBarC2 c₂ δ₂) * hh3_eq
    have hquad_zero : c₁ * safetyBarC2 c₂ δ₂ * (c₁ * q_j - c₂ * h₃_j) / 2 * (t - tj) ^ 2 = 0 := by
      rw [hc1q]; ring
    have hmul_cancel : -(safetyBarC2 c₂ δ₂ * c₁ * q_j) * (t - tj) = -(δ₂ * c₂ * h₃_j + 1) := by
      dsimp only [t]; rw [add_sub_cancel_left]; field_simp [hslope.ne']
    have hmul_eq : (c₁ ^ 2 * q_j - (c₁ + safetyBarC2 c₂ δ₂) * c₂ * h₃_j) * (t - tj) =
        -(δ₂ * c₂ * h₃_j + 1) := by rw [hlin, hmul_cancel]
    change (c₁ * safetyBarC2 c₂ δ₂ * (c₁ * q_j - c₂ * h₃_j) / 2) * (t - tj) ^ 2 +
        (c₁ ^ 2 * q_j - (c₁ + safetyBarC2 c₂ δ₂) * c₂ * h₃_j) * (t - tj) + δ₂ * c₂ * h₃_j < 0
    linarith [hquad_zero, hmul_eq]
  · have hA : 0 < c₁ * safetyBarC2 c₂ δ₂ * uj / 2 := by positivity
    let bc₂ := safetyBarC2 c₂ δ₂
    obtain ⟨t, htj, ht_neg⟩ := exists_gt_of_neg_quad hA
      (c₁ ^ 2 * q_j - (c₁ + bc₂) * c₂ * h₃_j) (δ₂ * c₂ * h₃_j) tj
    refine ⟨t, mem_combinedTriggerSet_iff_margins.mpr ⟨htj, Or.inl ?_⟩⟩
    rw [triggerMarginM2_zohStep_quad]
    have hid : c₁ * bc₂ * (c₁ * q_j - c₂ * h₃_j) / 2 = -(c₁ * bc₂ * uj / 2) := by
      dsimp only [uj]; rw [nominalControlVal_apply]; ring
    dsimp only [bc₂] at ht_neg hid ⊢
    have hval : c₁ * safetyBarC2 c₂ δ₂ * (c₁ * q_j - c₂ * h₃_j) / 2 * (t - tj) ^ 2 =
        -(c₁ * safetyBarC2 c₂ δ₂ * uj / 2) * (t - tj) ^ 2 := by rw [← hid]
    linarith
/-- On $[t_j, t_j + \tau]$, both margins $m_1(t) \ge 0$ and $m_2(t) \ge 0$ remain nonnegative
whenever $q_j \ge 0$ and $h_{3,j} \ge 0$. -/
theorem zohStep_margins_nonneg_of_le_dwell {tj σ_j q_j t : ℝ}
    (hq : 0 ≤ q_j) (hh₃ : 0 ≤ -q_j + c₁ * σ_j) (ht_lo : tj ≤ t)
    (ht_hi : t ≤ tj + minDwellTau c₁ c₂ δ₁ δ₂) :
    0 ≤ triggerMarginM1 c₁ c₂ δ₁ δ₂ (zohStepFlux c₁ c₂ tj σ_j q_j)
          (zohStepH3 c₁ c₂ tj σ_j q_j) (zohStepUStar c₁ c₂ tj σ_j q_j) tj t ∧
      0 ≤ triggerMarginM2 c₂ δ₂ (zohStepH3 c₁ c₂ tj σ_j q_j)
          (zohStepUStar c₁ c₂ tj σ_j q_j) tj t := by
  have hd0 : 0 ≤ t - tj := sub_nonneg.mpr ht_lo
  have hd_le : t - tj ≤ minDwellTau c₁ c₂ δ₁ δ₂ := by linarith
  have hd_le1 : t - tj ≤ minDwellTau1 c₁ c₂ δ₁ δ₂ := hd_le.trans (min_le_left _ _)
  have hd_le2 : t - tj ≤ minDwellTau2 c₁ c₂ δ₂ := hd_le.trans (min_le_right _ _)
  have h1 : 0 < 1 - δ₂ := sub_pos.mpr hδ₂.2
  have hμ : 0 < combinedMu1 c₁ c₂ δ₁ δ₂ := combinedMu1_pos hc₁ hc₂ hδ₁ hδ₂.2
  have hbc₂ : 0 < safetyBarC2 c₂ δ₂ := by
    rw [safetyBarC2_apply]; exact mul_pos (by linarith [hδ₂.1]) hc₂
  have hq1 : 0 ≤ -((1 - δ₂) * c₁ ^ 2 * c₂ / 2) * (t - tj) ^ 2 -
      c₁ * (combinedMu1 c₁ c₂ δ₁ δ₂ + c₁) * (t - tj) + combinedMu1 c₁ c₂ δ₁ δ₂ :=
    quad_nonneg_of_le_quadPosRoot (mul_pos (mul_pos (mul_pos h1 (sq_pos_of_pos hc₁)) hc₂)
      (by norm_num : (0 : ℝ) < 1 / 2) |>.trans_eq (by ring)) (by positivity) hμ hd0
      (minDwellTau1_eq_quadPosRoot c₁ c₂ δ₁ δ₂ ▸ hd_le1)
  have hq2 : 0 ≤ -(c₁ * safetyBarC2 c₂ δ₂ / 2) * (t - tj) ^ 2 -
      (c₁ + safetyBarC2 c₂ δ₂) * (t - tj) + δ₂ :=
    quad_nonneg_of_le_quadPosRoot (by positivity) (by positivity) hδ₂.1 hd0
      (minDwellTau2_eq_quadPosRoot c₁ c₂ δ₂ ▸ hd_le2)
  have hm1 := triggerMarginM1_zohStep_ge hc₁.le hc₂.le hδ₁.le ⟨hδ₂.1.le, hδ₂.2.le⟩ hh₃ ht_lo
  have hm2 := triggerMarginM2_zohStep_ge (c₁ := c₁) (σ_j := σ_j) hc₂.le hδ₂.1.le hq ht_lo
  exact ⟨(mul_nonneg hq hq1).trans hm1, (mul_nonneg (mul_nonneg hc₂.le hh₃) hq2).trans hm2⟩
/-- Every trigger candidate in `combinedTriggerSet` along a ZOH step satisfies
$t_j + \tau \le t$, hence the trigger set is bounded below. -/
theorem zohStepTriggerSet_bddBelow {tj σ_j q_j : ℝ} (hq : 0 ≤ q_j) (hh₃ : 0 ≤ -q_j + c₁ * σ_j) :
    (∀ t ∈ combinedTriggerSet c₁ c₂ δ₁ δ₂ (zohStepFlux c₁ c₂ tj σ_j q_j)
        (zohStepH3 c₁ c₂ tj σ_j q_j) (zohStepUStar c₁ c₂ tj σ_j q_j) tj,
      tj + minDwellTau c₁ c₂ δ₁ δ₂ ≤ t) ∧
    BddBelow (combinedTriggerSet c₁ c₂ δ₁ δ₂ (zohStepFlux c₁ c₂ tj σ_j q_j)
      (zohStepH3 c₁ c₂ tj σ_j q_j) (zohStepUStar c₁ c₂ tj σ_j q_j) tj) := by
  have hlb : ∀ t ∈ combinedTriggerSet c₁ c₂ δ₁ δ₂ (zohStepFlux c₁ c₂ tj σ_j q_j)
      (zohStepH3 c₁ c₂ tj σ_j q_j) (zohStepUStar c₁ c₂ tj σ_j q_j) tj,
      tj + minDwellTau c₁ c₂ δ₁ δ₂ ≤ t := fun t ht ↦ by
    rw [mem_combinedTriggerSet_iff_margins] at ht; by_contra hlt; push Not at hlt
    have ⟨hm1, hm2⟩ := zohStep_margins_nonneg_of_le_dwell hc₁ hc₂ hδ₁ hδ₂ hq hh₃ ht.1.le hlt.le
    rcases ht.2 with h2 | h1 <;> linarith
  exact ⟨hlb, ⟨tj + minDwellTau c₁ c₂ δ₁ δ₂, hlb⟩⟩
/-- Next event time $\inf \mathcal{S}(t_j)$ exceeds $t_j$ by at least `minDwellTau`. -/
theorem zohStepNextTime_sub_ge (tj : ℝ) {σ_j q_j : ℝ}
    (hq : 0 ≤ q_j) (hh₃ : 0 ≤ -q_j + c₁ * σ_j) (hsum : 0 < q_j + (-q_j + c₁ * σ_j)) :
    minDwellTau c₁ c₂ δ₁ δ₂ ≤
      sInf (combinedTriggerSet c₁ c₂ δ₁ δ₂ (zohStepFlux c₁ c₂ tj σ_j q_j)
        (zohStepH3 c₁ c₂ tj σ_j q_j) (zohStepUStar c₁ c₂ tj σ_j q_j) tj) - tj := by
  have hne := zohStepTriggerSet_nonempty hc₁ hc₂ (δ₁ := δ₁) hδ₂ tj hq hh₃ hsum
  have ⟨hlb, _⟩ := zohStepTriggerSet_bddBelow hc₁ hc₂ hδ₁ hδ₂ (tj := tj) hq hh₃
  linarith [le_csInf hne hlb]
omit hc₁ hc₂ hδ₁ hδ₂ in
private lemma exp_lower_bound_of_deriv_ge {a b γ : ℝ} {f f' : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hge : ∀ t ∈ Set.Icc a b, -γ * f t ≤ f' t)
    {t : ℝ} (ht : t ∈ Set.Icc a b) : Real.exp (-γ * (t - a)) * f a ≤ f t := by
  let g : ℝ → ℝ := fun τ ↦ Real.exp (γ * (τ - a)) * f τ
  have hdg : ∀ τ, HasDerivAt g (Real.exp (γ * (τ - a)) * (γ * f τ + f' τ)) τ := fun τ ↦ by
    have hexp : HasDerivAt (fun s ↦ Real.exp (γ * (s - a))) (Real.exp (γ * (τ - a)) * γ) τ := by
      simpa [mul_one] using (((hasDerivAt_id τ).sub_const a).const_mul γ).exp
    exact (hexp.mul (hf τ)).congr_deriv (by ring)
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun τ _ ↦ (hdg τ).continuousAt.continuousWithinAt)
    (fun τ _ ↦ (hdg τ).differentiableAt.differentiableWithinAt)
    (fun τ hτ ↦ by
      rw [(hdg τ).deriv]
      exact mul_nonneg (Real.exp_pos _).le (by linarith [hge τ (interior_subset hτ)]))
    ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  dsimp [g] at hmono; rw [sub_self, mul_zero, Real.exp_zero, one_mul] at hmono
  have hm := mul_le_mul_of_nonneg_left hmono (Real.exp_pos (-γ * (t - a))).le
  rwa [← mul_assoc, ← Real.exp_add, show -γ * (t - a) + γ * (t - a) = 0 by ring,
    Real.exp_zero, one_mul] at hm
omit hc₁ hc₂ hδ₁ hδ₂ in
private lemma nonneg_right_endpoint_of_Ioo {a b : ℝ} {m : ℝ → ℝ} (hab : a < b)
    (hm : ContinuousAt m b) (hnn : ∀ s, a < s → s < b → 0 ≤ m s) : 0 ≤ m b := by
  by_contra hneg; push Not at hneg
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hm (-m b / 2) (by linarith)
  set s := max ((a + b) / 2) (b - r / 2)
  have hsa : a < s := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hsb : s < b := max_lt (by linarith) (by linarith)
  have hs_dist : dist s b < r := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hsb)]
    linarith [le_max_right ((a + b) / 2) (b - r / 2)]
  have hc : |m s - m b| < -m b / 2 := by simpa [Real.dist_eq] using hr hs_dist
  linarith [(abs_lt.mp hc).2, hnn s hsa hsb]
/-- Across the closed inter-event interval $[t_j, t_{j+1}]$ ($t_{j+1} = \inf \mathcal{S}(t_j)$),
both margins $m_1, m_2$ and both CBFs $h_2, h_3$ remain nonnegative, with exponential decay lower
bounds and strict sum positivity $h_2(t_{j+1}) + h_3(t_{j+1}) > 0$. -/
theorem zohStep_margins_and_barriers_nonneg_on_Icc (tj : ℝ) {σ_j q_j : ℝ}
    (hq : 0 ≤ q_j) (hh₃ : 0 ≤ -q_j + c₁ * σ_j) (hsum : 0 < q_j + (-q_j + c₁ * σ_j)) :
    let S := combinedTriggerSet c₁ c₂ δ₁ δ₂ (zohStepFlux c₁ c₂ tj σ_j q_j)
      (zohStepH3 c₁ c₂ tj σ_j q_j) (zohStepUStar c₁ c₂ tj σ_j q_j) tj
    let tj_next := sInf S
    (∀ t ∈ Set.Icc tj tj_next,
      0 ≤ triggerMarginM1 c₁ c₂ δ₁ δ₂ (zohStepFlux c₁ c₂ tj σ_j q_j)
            (zohStepH3 c₁ c₂ tj σ_j q_j) (zohStepUStar c₁ c₂ tj σ_j q_j) tj t ∧
        0 ≤ triggerMarginM2 c₂ δ₂ (zohStepH3 c₁ c₂ tj σ_j q_j)
            (zohStepUStar c₁ c₂ tj σ_j q_j) tj t ∧
        Real.exp (-safetyBarC1 c₁ δ₁ * (t - tj)) * q_j ≤ zohStepFlux c₁ c₂ tj σ_j q_j t ∧
        Real.exp (-safetyBarC2 c₂ δ₂ * (t - tj)) * (-q_j + c₁ * σ_j) ≤
          zohStepH3 c₁ c₂ tj σ_j q_j t ∧
        0 ≤ zohStepFlux c₁ c₂ tj σ_j q_j t ∧
        0 ≤ zohStepH3 c₁ c₂ tj σ_j q_j t) ∧
      0 < zohStepFlux c₁ c₂ tj σ_j q_j tj_next + zohStepH3 c₁ c₂ tj σ_j q_j tj_next := by
  intro S tj_next
  have ⟨_, hbdd⟩ := zohStepTriggerSet_bddBelow hc₁ hc₂ hδ₁ hδ₂ (tj := tj) hq hh₃
  have hdwell := zohStepNextTime_sub_ge hc₁ hc₂ hδ₁ hδ₂ tj hq hh₃ hsum
  have hτ_pos := minDwellTau_pos hc₁ hc₂ hδ₁ hδ₂
  have htj_lt : tj < tj_next := by dsimp [tj_next, S]; linarith
  let h₂ := zohStepFlux c₁ c₂ tj σ_j q_j; let h₃ := zohStepH3 c₁ c₂ tj σ_j q_j
  let uStar := zohStepUStar c₁ c₂ tj σ_j q_j
  let m₁ := triggerMarginM1 c₁ c₂ δ₁ δ₂ h₂ h₃ uStar tj; let m₂ := triggerMarginM2 c₂ δ₂ h₃ uStar tj
  have hm_Ioo : ∀ s, tj < s → s < tj_next → 0 ≤ m₁ s ∧ 0 ≤ m₂ s := fun s hgt hlt ↦ by
    have hnot : s ∉ S := notMem_of_lt_csInf hlt hbdd
    rw [mem_combinedTriggerSet_iff_margins] at hnot
    exact ⟨by by_contra h; exact hnot ⟨hgt, Or.inr (not_le.mp h)⟩,
      by by_contra h; exact hnot ⟨hgt, Or.inl (not_le.mp h)⟩⟩
  have hm_Icc : ∀ t ∈ Set.Icc tj tj_next, 0 ≤ m₁ t ∧ 0 ≤ m₂ t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | hgt
    · have hμ := combinedMu1_pos hc₁ hc₂ hδ₁ hδ₂.2; dsimp only [m₁, m₂, h₂, h₃, uStar]
      rw [triggerMarginM1_apply, triggerMarginM2_apply, zohInputError_self, sub_zero, zero_add]
      have hfq : zohStepFlux c₁ c₂ tj σ_j q_j tj = q_j := by simp
      have hfh3 : zohStepH3 c₁ c₂ tj σ_j q_j tj = -q_j + c₁ * σ_j := by simp
      rw [hfq, hfh3]
      exact ⟨add_nonneg (mul_nonneg hμ.le hq) (mul_nonneg (mul_nonneg hδ₂.1.le hc₂.le) hh₃),
        mul_nonneg (mul_nonneg hδ₂.1.le hc₂.le) hh₃⟩
    · rcases lt_or_eq_of_le ht.2 with hlt | rfl
      · exact hm_Ioo t hgt hlt
      · exact ⟨nonneg_right_endpoint_of_Ioo htj_lt
            (hasDerivAt_triggerMarginM1_zohStep c₁ c₂ δ₁ δ₂ tj σ_j q_j tj_next).continuousAt
            (fun s hsa hsb ↦ (hm_Ioo s hsa hsb).1),
          nonneg_right_endpoint_of_Ioo htj_lt
            (hasDerivAt_triggerMarginM2_zohStep c₁ c₂ δ₂ tj σ_j q_j tj_next).continuousAt
            (fun s hsa hsb ↦ (hm_Ioo s hsa hsb).2)⟩
  have hfq0 : zohStepFlux c₁ c₂ tj σ_j q_j tj = q_j := by simp
  have hfh30 : zohStepH3 c₁ c₂ tj σ_j q_j tj = -q_j + c₁ * σ_j := by simp
  have hh3_exp : ∀ t ∈ Set.Icc tj tj_next,
      Real.exp (-safetyBarC2 c₂ δ₂ * (t - tj)) * (-q_j + c₁ * σ_j) ≤ h₃ t := fun t ht ↦ by
    rw [← hfh30]
    refine exp_lower_bound_of_deriv_ge (hasDerivAt_zohStepH3 c₁ c₂ tj σ_j q_j) (fun τ hτ ↦ ?_) ht
    have hm2_nn : 0 ≤ triggerMarginM2 c₂ δ₂ h₃ uStar tj τ := (hm_Icc τ hτ).2
    dsimp only [uStar, h₃, h₂] at hm2_nn
    rw [triggerMarginM2_apply, zohInputError_apply, zohStepUStar_apply, zohStepUStar_apply,
      hfq0, hfh30, nominalControlVal_apply, nominalControlVal_apply] at hm2_nn
    rw [safetyBarC2_apply, nominalControlVal_apply]; linarith
  have hh2_exp : ∀ t ∈ Set.Icc tj tj_next,
      Real.exp (-safetyBarC1 c₁ δ₁ * (t - tj)) * q_j ≤ h₂ t := fun t ht ↦ by
    let μ₁ := combinedMu1 c₁ c₂ δ₁ δ₂
    have h_mu : Real.exp (-(c₁ + μ₁) * (t - tj)) * h₂ tj ≤ h₂ t := by
      refine exp_lower_bound_of_deriv_ge (hasDerivAt_zohStepFlux c₁ c₂ tj σ_j q_j)
        (fun τ hτ ↦ ?_) ht
      have hm1_nn : 0 ≤ triggerMarginM1 c₁ c₂ δ₁ δ₂ h₂ h₃ uStar tj τ := (hm_Icc τ hτ).1
      have h1c2 : 0 ≤ (1 - δ₂) * c₂ * h₃ τ := mul_nonneg
        (mul_nonneg (sub_pos.mpr hδ₂.2).le hc₂.le)
        ((mul_nonneg (Real.exp_pos _).le hh₃).trans (hh3_exp τ hτ))
      dsimp only [μ₁, uStar, h₃, h₂] at hm1_nn h1c2 ⊢
      rw [triggerMarginM1_apply, zohInputError_apply, zohStepUStar_apply, zohStepUStar_apply,
        hfq0, hfh30, nominalControlVal_apply, nominalControlVal_apply] at hm1_nn
      rw [nominalControlVal_apply]; linarith
    dsimp only [h₂] at h_mu ⊢; rw [hfq0] at h_mu
    have hμ_le : μ₁ ≤ δ₁ * c₁ := min_le_left (δ₁ * c₁) ((1 - δ₂) * c₂)
    have hbar_ge : c₁ + μ₁ ≤ safetyBarC1 c₁ δ₁ := by
      rw [safetyBarC1_apply]; nlinarith
    have hexp_le : Real.exp (-safetyBarC1 c₁ δ₁ * (t - tj)) ≤
        Real.exp (-(c₁ + μ₁) * (t - tj)) :=
      Real.exp_le_exp.mpr
        (by have := mul_le_mul_of_nonneg_right hbar_ge (sub_nonneg.mpr ht.1); linarith)
    exact (mul_le_mul_of_nonneg_right hexp_le hq).trans h_mu
  have hmain : ∀ t ∈ Set.Icc tj tj_next, 0 ≤ m₁ t ∧ 0 ≤ m₂ t ∧
      Real.exp (-safetyBarC1 c₁ δ₁ * (t - tj)) * q_j ≤ h₂ t ∧
      Real.exp (-safetyBarC2 c₂ δ₂ * (t - tj)) * (-q_j + c₁ * σ_j) ≤ h₃ t ∧
      0 ≤ h₂ t ∧ 0 ≤ h₃ t := fun t ht ↦
    ⟨(hm_Icc t ht).1, (hm_Icc t ht).2, hh2_exp t ht, hh3_exp t ht,
      (mul_nonneg (Real.exp_pos _).le hq).trans (hh2_exp t ht),
      (mul_nonneg (Real.exp_pos _).le hh₃).trans (hh3_exp t ht)⟩
  refine ⟨hmain, ?_⟩
  have ⟨_, _, he2, he3, _, _⟩ := hmain tj_next ⟨htj_lt.le, le_rfl⟩
  set e₁ := Real.exp (-safetyBarC1 c₁ δ₁ * (tj_next - tj))
  set e₂ := Real.exp (-safetyBarC2 c₂ δ₂ * (tj_next - tj))
  have hm_pos : 0 < min e₁ e₂ := lt_min (Real.exp_pos _) (Real.exp_pos _)
  have h1 : min e₁ e₂ * q_j ≤ e₁ * q_j := mul_le_mul_of_nonneg_right (min_le_left _ _) hq
  have h2 : min e₁ e₂ * (-q_j + c₁ * σ_j) ≤ e₂ * (-q_j + c₁ * σ_j) :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) hh₃
  linarith [mul_pos hm_pos hsum]

end StepAnalysis

end DwellAndTrajectories

end Papers.arxiv_2210_01454
