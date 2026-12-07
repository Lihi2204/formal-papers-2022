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

public import Papers.arxiv_2210_01454.ControlAndTriggering

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Global Non-Zeno ZOH Closed-Loop Schedule and Actuator-CBF Lyapunov Dissipation

Formalizes the global inductive Zero-Order Hold (ZOH) event schedule `closedLoopSchedule`,
piecewise-smooth actuator/energy-deficit trajectories (`closedLoopFlux`, `closedLoopSigma`,
`closedLoopInput`), uniform dwell-time and non-Zeno divergence guarantees, the $\delta_1 = 0$
immediate-triggering Zeno counterexample, and the auxiliary actuator-CBF Lyapunov functional
$V_h(t)$ together with its Young-inequality dissipation bound from Sections III-A/B and IV-A/B of
Koga, Demir, and Krstic (`arXiv:2210.01454v1`), under standard Lean axioms.

## Main declarations

* **Global closed-loop ZOH schedule & trajectories (Sec. III–IV-A)**: `closedLoopEpochState`,
  `closedLoopSchedule`, `closedLoopEpochSigma`, `closedLoopEpochFlux`, `closedLoopFlux`,
  `closedLoopSigma`, `closedLoopInput`, `closedLoopSchedule_sub_ge`,
  `isEventSchedule_closedLoopSchedule`, `hasDwellTime_closedLoopSchedule`,
  `not_isZenoSchedule_closedLoopSchedule`, `tendsto_closedLoopSchedule_atTop`,
  `continuousOn_closedLoopFlux`, `continuousOn_closedLoopSigma`,
  `isPiecewiseContinuousOnIci_closedLoopInput`, `closedLoopH3_nonneg_of_nonneg`,
  `hasDerivWithinAt_closedLoopFlux_Ico`, `closedLoopFlux_sub_eq_integral_input`,
  `closedLoopSigma_sub_eq_neg_integral_flux`, `closedLoopFlux_bounds_of_nonneg`,
  `closedLoopSigma_nonneg_of_nonneg`, `closedLoop_combined_cond_on_Icc`.
* **$\delta_1 = 0$ Zeno boundary counterexample**: `combinedTriggerSet_delta1_zero_eq_Ioi`,
  `csInf_combinedTriggerSet_delta1_zero`.
* **Actuator-CBF Lyapunov dissipation (Sec. IV-B)**: `stefanActuatorLyapunov`,
  `hasDerivAt_stefanActuatorLyapunov`, `stefanActuatorLyapunov_deriv_le`,
  `stefanActuatorLyapunov_deriv_le_of_two_mul`.

## Source correspondence

Equations refer to `tex/{ControlDesign,Analysis}.tex`
(`arXiv:2210.01454v1`): Eq. (23), Eq. (54) (Sec. III); Theorem 1 proof (Sec. IV-A);
Eqs. (72)–(75) (Sec. IV-B).

## Formalization Notes

* Positive dwell time $\tau > 0$ under the combined safety-and-stability trigger requires
  $\delta_1 > 0$; `combinedTriggerSet_delta1_zero_eq_Ioi` and
  `csInf_combinedTriggerSet_delta1_zero` prove $\mathcal{S}(t, 0) = (0, \infty)$ and
  $\inf \mathcal{S}(t, 0) = 0$ at $\delta_1 = 0, h_3(0) = 0, h_2(0) = 1$.
-/

public section

namespace Papers.arxiv_2210_01454

open Filter MeasureTheory PDE Set intervalIntegral
open scoped Topology

/-! ### 1. Global Closed-Loop ZOH Schedule and Actuator Trajectories -/

section GlobalClosedLoopSchedule

/-- Inductive epoch state `(t_j, σ_j, q_j)` of the closed-loop event-triggered ZOH system. -/
@[expose] noncomputable def closedLoopEpochState (c₁ c₂ δ₁ δ₂ σ₀ qc₀ : ℝ) : ℕ → ℝ × ℝ × ℝ
  | 0 => (0, σ₀, qc₀)
  | j + 1 =>
    let p := closedLoopEpochState c₁ c₂ δ₁ δ₂ σ₀ qc₀ j
    let tj_next := sInf (combinedTriggerSet c₁ c₂ δ₁ δ₂
      (zohStepFlux c₁ c₂ p.1 p.2.1 p.2.2)
      (zohStepH3 c₁ c₂ p.1 p.2.1 p.2.2)
      (zohStepUStar c₁ c₂ p.1 p.2.1 p.2.2) p.1)
    (tj_next, zohStepSigma c₁ c₂ p.1 p.2.1 p.2.2 tj_next,
      zohStepFlux c₁ c₂ p.1 p.2.1 p.2.2 tj_next)

/-- Global closed-loop event-triggering time sequence $t_0, t_1, t_2, \dots$ generated inductively
from $(\sigma_0, q_{\mathrm{c}, 0})$. -/
@[expose] noncomputable def closedLoopSchedule (c₁ c₂ δ₁ δ₂ σ₀ qc₀ : ℝ) (j : ℕ) : ℝ :=
  (closedLoopEpochState c₁ c₂ δ₁ δ₂ σ₀ qc₀ j).1
theorem closedLoopSchedule_def (c₁ c₂ δ₁ δ₂ σ₀ qc₀ : ℝ) (j : ℕ) :
    closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ j = (closedLoopEpochState c₁ c₂ δ₁ δ₂ σ₀ qc₀ j).1 := rfl
/-- Sampled energy deficit $\sigma(t_j)$ at discrete event index $j \in \mathbb{N}$. -/
@[expose] noncomputable def closedLoopEpochSigma (c₁ c₂ δ₁ δ₂ σ₀ qc₀ : ℝ) (j : ℕ) : ℝ :=
  (closedLoopEpochState c₁ c₂ δ₁ δ₂ σ₀ qc₀ j).2.1
theorem closedLoopEpochSigma_def (c₁ c₂ δ₁ δ₂ σ₀ qc₀ : ℝ) (j : ℕ) :
    closedLoopEpochSigma c₁ c₂ δ₁ δ₂ σ₀ qc₀ j =
      (closedLoopEpochState c₁ c₂ δ₁ δ₂ σ₀ qc₀ j).2.1 := rfl
/-- Sampled boundary heat flux $q_{\mathrm{c}}(t_j)$ at discrete event index $j \in \mathbb{N}$. -/
@[expose] noncomputable def closedLoopEpochFlux (c₁ c₂ δ₁ δ₂ σ₀ qc₀ : ℝ) (j : ℕ) : ℝ :=
  (closedLoopEpochState c₁ c₂ δ₁ δ₂ σ₀ qc₀ j).2.2
theorem closedLoopEpochFlux_def (c₁ c₂ δ₁ δ₂ σ₀ qc₀ : ℝ) (j : ℕ) :
    closedLoopEpochFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ j =
      (closedLoopEpochState c₁ c₂ δ₁ δ₂ σ₀ qc₀ j).2.2 := rfl
@[simp, grind =] theorem closedLoopSchedule_zero (c₁ c₂ δ₁ δ₂ σ₀ qc₀ : ℝ) :
    closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ 0 = 0 := rfl
@[simp, grind =] theorem closedLoopEpochSigma_zero (c₁ c₂ δ₁ δ₂ σ₀ qc₀ : ℝ) :
    closedLoopEpochSigma c₁ c₂ δ₁ δ₂ σ₀ qc₀ 0 = σ₀ := rfl
@[simp, grind =] theorem closedLoopEpochFlux_zero (c₁ c₂ δ₁ δ₂ σ₀ qc₀ : ℝ) :
    closedLoopEpochFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ 0 = qc₀ := rfl
/-- One-step recurrence $t_{j+1} = \inf \mathcal{S}(t_j)$ for `closedLoopSchedule`. -/
theorem closedLoopSchedule_succ (c₁ c₂ δ₁ δ₂ σ₀ qc₀ : ℝ) (j : ℕ) :
    let tj := closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ j
    let σj := closedLoopEpochSigma c₁ c₂ δ₁ δ₂ σ₀ qc₀ j
    let qj := closedLoopEpochFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ j
    closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ (j + 1) = sInf (combinedTriggerSet c₁ c₂ δ₁ δ₂
      (zohStepFlux c₁ c₂ tj σj qj) (zohStepH3 c₁ c₂ tj σj qj) (zohStepUStar c₁ c₂ tj σj qj) tj) :=
  rfl
/-- One-step recurrence for `closedLoopEpochSigma`. -/
theorem closedLoopEpochSigma_succ (c₁ c₂ δ₁ δ₂ σ₀ qc₀ : ℝ) (j : ℕ) :
    closedLoopEpochSigma c₁ c₂ δ₁ δ₂ σ₀ qc₀ (j + 1) = zohStepSigma c₁ c₂
      (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ j) (closedLoopEpochSigma c₁ c₂ δ₁ δ₂ σ₀ qc₀ j)
      (closedLoopEpochFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ j)
      (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ (j + 1)) := rfl
/-- One-step recurrence for `closedLoopEpochFlux`. -/
theorem closedLoopEpochFlux_succ (c₁ c₂ δ₁ δ₂ σ₀ qc₀ : ℝ) (j : ℕ) :
    closedLoopEpochFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ (j + 1) = zohStepFlux c₁ c₂
      (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ j) (closedLoopEpochSigma c₁ c₂ δ₁ δ₂ σ₀ qc₀ j)
      (closedLoopEpochFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ j)
      (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ (j + 1)) := rfl
/-- Global piecewise-linear closed-loop boundary heat flux $q_{\mathrm{c}}(t)$ under ZOH control. -/
@[expose] noncomputable def closedLoopFlux (c₁ c₂ δ₁ δ₂ σ₀ qc₀ t : ℝ) : ℝ :=
  let j := PaperLib.Dynamics.activeEpoch (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀) t
  zohStepFlux c₁ c₂ (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ j)
    (closedLoopEpochSigma c₁ c₂ δ₁ δ₂ σ₀ qc₀ j) (closedLoopEpochFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ j) t
theorem closedLoopFlux_def (c₁ c₂ δ₁ δ₂ σ₀ qc₀ : ℝ) : closedLoopFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ = fun t ↦
    let j := PaperLib.Dynamics.activeEpoch (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀) t
    zohStepFlux c₁ c₂ (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ j)
      (closedLoopEpochSigma c₁ c₂ δ₁ δ₂ σ₀ qc₀ j) (closedLoopEpochFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ j) t :=
  rfl
@[simp, grind =] theorem closedLoopFlux_apply (c₁ c₂ δ₁ δ₂ σ₀ qc₀ t : ℝ) :
    closedLoopFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ t = zohStepFlux c₁ c₂
      (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀
        (PaperLib.Dynamics.activeEpoch (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀) t))
      (closedLoopEpochSigma c₁ c₂ δ₁ δ₂ σ₀ qc₀
        (PaperLib.Dynamics.activeEpoch (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀) t))
      (closedLoopEpochFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀
        (PaperLib.Dynamics.activeEpoch (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀) t)) t := rfl
/-- Global piecewise-quadratic closed-loop energy deficit $\sigma(t)$ under ZOH control. -/
@[expose] noncomputable def closedLoopSigma (c₁ c₂ δ₁ δ₂ σ₀ qc₀ t : ℝ) : ℝ :=
  let j := PaperLib.Dynamics.activeEpoch (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀) t
  zohStepSigma c₁ c₂ (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ j)
    (closedLoopEpochSigma c₁ c₂ δ₁ δ₂ σ₀ qc₀ j) (closedLoopEpochFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ j) t
theorem closedLoopSigma_def (c₁ c₂ δ₁ δ₂ σ₀ qc₀ : ℝ) : closedLoopSigma c₁ c₂ δ₁ δ₂ σ₀ qc₀ = fun t ↦
    let j := PaperLib.Dynamics.activeEpoch (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀) t
    zohStepSigma c₁ c₂ (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ j)
      (closedLoopEpochSigma c₁ c₂ δ₁ δ₂ σ₀ qc₀ j) (closedLoopEpochFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ j) t :=
  rfl
@[simp, grind =] theorem closedLoopSigma_apply (c₁ c₂ δ₁ δ₂ σ₀ qc₀ t : ℝ) :
    closedLoopSigma c₁ c₂ δ₁ δ₂ σ₀ qc₀ t = zohStepSigma c₁ c₂
      (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀
        (PaperLib.Dynamics.activeEpoch (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀) t))
      (closedLoopEpochSigma c₁ c₂ δ₁ δ₂ σ₀ qc₀
        (PaperLib.Dynamics.activeEpoch (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀) t))
      (closedLoopEpochFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀
        (PaperLib.Dynamics.activeEpoch (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀) t)) t := rfl
/-- Global Zero-Order Hold actuator voltage input $U(t) \equiv U^*(t_j)$ on $[t_j, t_{j+1})$. -/
@[expose] noncomputable def closedLoopInput (c₁ c₂ δ₁ δ₂ σ₀ qc₀ t : ℝ) : ℝ :=
  let j := PaperLib.Dynamics.activeEpoch (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀) t
  nominalControlVal c₁ c₂ (closedLoopEpochFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ j)
    (-closedLoopEpochFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ j + c₁ * closedLoopEpochSigma c₁ c₂ δ₁ δ₂ σ₀ qc₀ j)
theorem closedLoopInput_def (c₁ c₂ δ₁ δ₂ σ₀ qc₀ : ℝ) : closedLoopInput c₁ c₂ δ₁ δ₂ σ₀ qc₀ = fun t ↦
    let j := PaperLib.Dynamics.activeEpoch (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀) t
    nominalControlVal c₁ c₂ (closedLoopEpochFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ j)
      (-closedLoopEpochFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ j +
        c₁ * closedLoopEpochSigma c₁ c₂ δ₁ δ₂ σ₀ qc₀ j) := rfl
@[simp, grind =] theorem closedLoopInput_apply (c₁ c₂ δ₁ δ₂ σ₀ qc₀ t : ℝ) :
    closedLoopInput c₁ c₂ δ₁ δ₂ σ₀ qc₀ t = nominalControlVal c₁ c₂
      (closedLoopEpochFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀
        (PaperLib.Dynamics.activeEpoch (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀) t))
      (-closedLoopEpochFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀
          (PaperLib.Dynamics.activeEpoch (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀) t) +
        c₁ * closedLoopEpochSigma c₁ c₂ δ₁ δ₂ σ₀ qc₀
          (PaperLib.Dynamics.activeEpoch (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀) t)) := rfl
private lemma activeEpoch_eq_of_mem_Ico {τ : ℕ → ℝ} (hτ : PaperLib.Dynamics.IsEventSchedule τ)
    {j : ℕ} {t : ℝ} (ht : t ∈ Set.Ico (τ j) (τ (j + 1))) :
    PaperLib.Dynamics.activeEpoch τ t = j := by
  classical
  have hex : ∃ k : ℕ, t < τ (k + 1) := ⟨j, ht.2⟩
  have heq : PaperLib.Dynamics.activeEpoch τ t = Nat.find hex := by
    simp [PaperLib.Dynamics.activeEpoch, hex]
  rw [heq]
  refine le_antisymm (Nat.find_min' hex ht.2) ?_
  by_contra hlt; push Not at hlt
  linarith [hτ.monotone hlt, Nat.find_spec hex, ht.1]
private lemma glued_eq_on_Icc {τ : ℕ → ℝ} {τ_d : ℝ} (hdw : PaperLib.Dynamics.HasDwellTime τ τ_d)
    {g : ℕ → ℝ → ℝ} (hmatch : ∀ j : ℕ, g j (τ (j + 1)) = g (j + 1) (τ (j + 1))) (j : ℕ)
    {t : ℝ} (ht : t ∈ Set.Icc (τ j) (τ (j + 1))) :
    g (PaperLib.Dynamics.activeEpoch τ t) t = g j t := by
  rcases lt_or_eq_of_le ht.2 with hlt | rfl
  · rw [activeEpoch_eq_of_mem_Ico hdw.isEventSchedule ⟨ht.1, hlt⟩]
  · have hlt_next : τ (j + 1) < τ (j + 2) := by linarith [hdw.step_ge (j + 1), hdw.pos]
    rw [activeEpoch_eq_of_mem_Ico hdw.isEventSchedule ⟨le_rfl, hlt_next⟩, hmatch j]
private lemma continuousOn_glued_of_dwell {τ : ℕ → ℝ} {τ_d : ℝ}
    (hdw : PaperLib.Dynamics.HasDwellTime τ τ_d)
    {g : ℕ → ℝ → ℝ} (hcont : ∀ j : ℕ, Continuous (g j))
    (hmatch : ∀ j : ℕ, g j (τ (j + 1)) = g (j + 1) (τ (j + 1))) :
    ContinuousOn (fun t ↦ g (PaperLib.Dynamics.activeEpoch τ t) t) (Set.Ici 0) := by
  intro t₀ ht₀
  have hdiv := hdw.tendsto_atTop; set j := PaperLib.Dynamics.activeEpoch τ t₀
  have hlo : τ j ≤ t₀ := PaperLib.Dynamics.tau_activeEpoch_le hdw.isEventSchedule hdiv ht₀
  have hhi : t₀ < τ (j + 1) := PaperLib.Dynamics.lt_tau_activeEpoch_succ hdw.isEventSchedule hdiv t₀
  have hlt_step : ∀ k : ℕ, τ k < τ (k + 1) := fun k ↦ by linarith [hdw.step_ge k, hdw.pos]
  rcases lt_or_eq_of_le hlo with hgt | heq
  · have hev : (fun t ↦ g (PaperLib.Dynamics.activeEpoch τ t) t) =ᶠ[𝓝 t₀] g j := by
      filter_upwards [Ioo_mem_nhds hgt hhi] with t ht
      exact glued_eq_on_Icc hdw hmatch j ⟨ht.1.le, ht.2.le⟩
    exact ((hcont j).continuousAt.congr hev.symm).continuousWithinAt
  · cases hj : j with
    | zero =>
      have ht₀_eq : t₀ = 0 := by
        have hz : τ j = 0 := by rw [hj, hdw.isEventSchedule.zero_eq]
        linarith [mem_Ici.mp ht₀]
      rw [ht₀_eq]; have h01 : 0 < τ 1 := hdw.isEventSchedule.zero_eq ▸ hlt_step 0
      have hmem : Set.Icc 0 (τ 1) ∈ nhdsWithin (0 : ℝ) (Set.Ici 0) :=
        mem_nhdsWithin.mpr ⟨Set.Iio (τ 1), isOpen_Iio, h01, fun s ⟨hs1, hs0⟩ ↦ ⟨hs0, hs1.le⟩⟩
      have hc0 : ContinuousOn (fun t ↦ g (PaperLib.Dynamics.activeEpoch τ t) t) (Set.Icc 0 (τ 1)) :=
        (hcont 0).continuousOn.congr fun t ht ↦
          glued_eq_on_Icc hdw hmatch 0 ⟨hdw.isEventSchedule.zero_eq.trans_le ht.1, ht.2⟩
      exact (hc0 0 ⟨le_rfl, h01.le⟩).mono_of_mem_nhdsWithin hmem
    | succ m =>
      have heqm : τ (m + 1) = t₀ := by rw [← hj]; exact heq
      rw [← heqm]
      have hc_l : ContinuousWithinAt (fun t ↦ g (PaperLib.Dynamics.activeEpoch τ t) t)
          (Set.Icc (τ m) (τ (m + 1))) (τ (m + 1)) := ((hcont m).continuousWithinAt).congr
        (fun t ht ↦ glued_eq_on_Icc hdw hmatch m ht)
        (glued_eq_on_Icc hdw hmatch m ⟨(hlt_step m).le, le_rfl⟩)
      have hc_r : ContinuousWithinAt (fun t ↦ g (PaperLib.Dynamics.activeEpoch τ t) t)
          (Set.Icc (τ (m + 1)) (τ (m + 2))) (τ (m + 1)) :=
        ((hcont (m + 1)).continuousWithinAt).congr
          (fun t ht ↦ glued_eq_on_Icc hdw hmatch (m + 1) ht)
          (glued_eq_on_Icc hdw hmatch (m + 1) ⟨le_rfl, (hlt_step (m + 1)).le⟩)
      have hunion := hc_l.union hc_r
      rw [Set.Icc_union_Icc_eq_Icc (hlt_step m).le (hlt_step (m + 1)).le] at hunion
      exact ((hunion.continuousAt
        (Icc_mem_nhds (hlt_step m) (hlt_step (m + 1)))).continuousWithinAt).mono_of_mem_nhdsWithin
        (nhdsWithin_le_nhds Filter.univ_mem)
private lemma integral_telescoping_of_dwell {τ : ℕ → ℝ} {τ_d : ℝ}
    (hdw : PaperLib.Dynamics.HasDwellTime τ τ_d) {G dG : ℝ → ℝ}
    (hdG : IsPiecewiseContinuousOnIci dG)
    (hstep : ∀ k : ℕ, ∀ b ∈ Set.Icc (τ k) (τ (k + 1)), (∫ s in (τ k)..b, dG s) = G b - G (τ k))
    {t : ℝ} (ht : 0 ≤ t) : (∫ s in (0 : ℝ)..t, dG s) = G t - G 0 := by
  have hτ := hdw.isEventSchedule
  have hprefix : ∀ j : ℕ, (∫ s in (0 : ℝ)..(τ j), dG s) = G (τ j) - G 0 := fun j ↦ by
    induction j with
    | zero => rw [hτ.zero_eq, intervalIntegral.integral_same, sub_self]
    | succ k ih =>
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hdG.intervalIntegrable le_rfl (hτ.nonneg k))
        (hdG.intervalIntegrable (hτ.nonneg k) (hτ.monotone (Nat.le_succ k)))
      rw [← hadj, ih, hstep k (τ (k + 1)) ⟨hτ.monotone (Nat.le_succ k), le_rfl⟩]; ring
  set j := PaperLib.Dynamics.activeEpoch τ t
  have hmem := PaperLib.Dynamics.mem_eventTimeDomain_activeEpoch hτ hdw.tendsto_atTop ht
  rw [PaperLib.Dynamics.mem_eventTimeDomain_iff] at hmem
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hdG.intervalIntegrable le_rfl (hτ.nonneg j)) (hdG.intervalIntegrable (hτ.nonneg j) hmem.1)
  rw [← hadj, hprefix j, hstep j t hmem]; ring
section ClosedLoopProperties
variable {c₁ c₂ δ₁ δ₂ σ₀ qc₀ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hδ₁ : 0 < δ₁)
  (hδ₂ : δ₂ ∈ Set.Ioo 0 1) (hσ₀ : 0 < σ₀) (hqc₀ : 0 ≤ qc₀) (hgain : qc₀ / σ₀ ≤ c₁)
include hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain
private lemma closedLoopEpoch_invariant (j : ℕ) :
    let σj := closedLoopEpochSigma c₁ c₂ δ₁ δ₂ σ₀ qc₀ j
    let qj := closedLoopEpochFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ j
    0 ≤ qj ∧ 0 ≤ -qj + c₁ * σj ∧ 0 < qj + (-qj + c₁ * σj) := by
  induction j with
  | zero =>
    simp only [closedLoopEpochSigma_zero, closedLoopEpochFlux_zero]
    exact ⟨hqc₀, (c1_gain_cond_iff hσ₀).mp hgain, by linarith [mul_pos hc₁ hσ₀]⟩
  | succ k ih =>
    rcases ih with ⟨hqk, hh3k, hsumk⟩
    let tk := closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ k
    let σk := closedLoopEpochSigma c₁ c₂ δ₁ δ₂ σ₀ qc₀ k
    let qk := closedLoopEpochFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ k
    have hstep := zohStep_margins_and_barriers_nonneg_on_Icc hc₁ hc₂ hδ₁ hδ₂ tk hqk hh3k hsumk
    have hdwell := zohStepNextTime_sub_ge hc₁ hc₂ hδ₁ hδ₂ tk hqk hh3k hsumk
    have hτ_pos := minDwellTau_pos hc₁ hc₂ hδ₁ hδ₂
    have htk_lt : tk < sInf (combinedTriggerSet c₁ c₂ δ₁ δ₂ (zohStepFlux c₁ c₂ tk σk qk)
        (zohStepH3 c₁ c₂ tk σk qk) (zohStepUStar c₁ c₂ tk σk qk) tk) := by linarith
    have hmem_end : closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ (k + 1) ∈
        Set.Icc tk (sInf (combinedTriggerSet c₁ c₂ δ₁ δ₂ (zohStepFlux c₁ c₂ tk σk qk)
          (zohStepH3 c₁ c₂ tk σk qk) (zohStepUStar c₁ c₂ tk σk qk) tk)) :=
      ⟨(closedLoopSchedule_succ c₁ c₂ δ₁ δ₂ σ₀ qc₀ k).symm ▸ htk_lt.le,
        (closedLoopSchedule_succ c₁ c₂ δ₁ δ₂ σ₀ qc₀ k).le⟩
    have hmain_end := hstep.1 (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ (k + 1)) hmem_end
    rw [closedLoopEpochFlux_succ, closedLoopEpochSigma_succ]
    exact ⟨hmain_end.2.2.2.2.1,
      by simpa only [zohStepH3_apply, closedLoopSchedule_succ] using hmain_end.2.2.2.2.2,
      by simpa only [zohStepH3_apply, closedLoopSchedule_succ] using hstep.2⟩
/-- Uniform inter-event dwell-time bound `minDwellTau c₁ c₂ δ₁ δ₂ ≤ t_{j+1} - t_j` for all
$j \in \mathbb{N}$. -/
theorem closedLoopSchedule_sub_ge (j : ℕ) : minDwellTau c₁ c₂ δ₁ δ₂ ≤
    closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ (j + 1) - closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ j := by
  obtain ⟨hqj, hh3j, hsumj⟩ := closedLoopEpoch_invariant hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain j
  rw [closedLoopSchedule_succ]; exact zohStepNextTime_sub_ge hc₁ hc₂ hδ₁ hδ₂ _ hqj hh3j hsumj
/-- `closedLoopSchedule` is a monotone event schedule anchored at $t_0 = 0$. -/
theorem isEventSchedule_closedLoopSchedule :
    PaperLib.Dynamics.IsEventSchedule (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀) := by
  have hτ_pos := minDwellTau_pos hc₁ hc₂ hδ₁ hδ₂
  refine ⟨closedLoopSchedule_zero c₁ c₂ δ₁ δ₂ σ₀ qc₀, monotone_nat_of_le_succ fun j ↦ ?_⟩
  linarith [closedLoopSchedule_sub_ge hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain j]
/-- `closedLoopSchedule` satisfies `PaperLib.Dynamics.HasDwellTime` with dwell constant
`minDwellTau c₁ c₂ δ₁ δ₂ > 0`. -/
theorem hasDwellTime_closedLoopSchedule : PaperLib.Dynamics.HasDwellTime
    (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀) (minDwellTau c₁ c₂ δ₁ δ₂) :=
  ⟨isEventSchedule_closedLoopSchedule hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain,
    minDwellTau_pos hc₁ hc₂ hδ₁ hδ₂, closedLoopSchedule_sub_ge hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain⟩
/-- Exclusion of Zeno behavior for `closedLoopSchedule`. -/
theorem not_isZenoSchedule_closedLoopSchedule :
    ¬ PaperLib.Dynamics.IsZenoSchedule (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀) :=
  (hasDwellTime_closedLoopSchedule hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain).not_isZenoSchedule
/-- Divergence $t_j \to +\infty$ as $j \to \infty$ for `closedLoopSchedule`. -/
theorem tendsto_closedLoopSchedule_atTop :
    Filter.Tendsto (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀) Filter.atTop Filter.atTop :=
  (hasDwellTime_closedLoopSchedule hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain).tendsto_atTop
/-- Agreement of `closedLoopFlux` with `zohStepFlux` across $[t_j, t_{j+1}]$. -/
theorem closedLoopFlux_eq_zohStep_on_Icc (j : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ j)
      (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ (j + 1))) :
    closedLoopFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ t = zohStepFlux c₁ c₂
      (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ j) (closedLoopEpochSigma c₁ c₂ δ₁ δ₂ σ₀ qc₀ j)
      (closedLoopEpochFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ j) t :=
  glued_eq_on_Icc (hasDwellTime_closedLoopSchedule hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain)
    (g := fun k s ↦ zohStepFlux c₁ c₂ (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ k)
      (closedLoopEpochSigma c₁ c₂ δ₁ δ₂ σ₀ qc₀ k) (closedLoopEpochFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ k) s)
    (fun k ↦ by rw [← closedLoopEpochFlux_succ]; simp) j ht
/-- Agreement of `closedLoopSigma` with `zohStepSigma` across $[t_j, t_{j+1}]$. -/
theorem closedLoopSigma_eq_zohStep_on_Icc (j : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ j)
      (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ (j + 1))) :
    closedLoopSigma c₁ c₂ δ₁ δ₂ σ₀ qc₀ t = zohStepSigma c₁ c₂
      (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ j) (closedLoopEpochSigma c₁ c₂ δ₁ δ₂ σ₀ qc₀ j)
      (closedLoopEpochFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ j) t :=
  glued_eq_on_Icc (hasDwellTime_closedLoopSchedule hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain)
    (g := fun k s ↦ zohStepSigma c₁ c₂ (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ k)
      (closedLoopEpochSigma c₁ c₂ δ₁ δ₂ σ₀ qc₀ k) (closedLoopEpochFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ k) s)
    (fun k ↦ by rw [← closedLoopEpochSigma_succ]; simp) j ht
/-- Evaluation of `closedLoopFlux` at event instant $t_j$ equals `closedLoopEpochFlux`. -/
theorem closedLoopFlux_schedule (j : ℕ) :
    closedLoopFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ j) =
      closedLoopEpochFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ j := by
  have hdw := hasDwellTime_closedLoopSchedule hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain
  rw [closedLoopFlux_eq_zohStep_on_Icc hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain j
    ⟨le_rfl, hdw.isEventSchedule.monotone (Nat.le_succ j)⟩]; simp
/-- Evaluation of `closedLoopSigma` at event instant $t_j$ equals `closedLoopEpochSigma`. -/
theorem closedLoopSigma_schedule (j : ℕ) :
    closedLoopSigma c₁ c₂ δ₁ δ₂ σ₀ qc₀ (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ j) =
      closedLoopEpochSigma c₁ c₂ δ₁ δ₂ σ₀ qc₀ j := by
  have hdw := hasDwellTime_closedLoopSchedule hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain
  rw [closedLoopSigma_eq_zohStep_on_Icc hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain j
    ⟨le_rfl, hdw.isEventSchedule.monotone (Nat.le_succ j)⟩]; simp
/-- Initial condition $q_{\mathrm{c}}(0) = q_{\mathrm{c}, 0}$ for `closedLoopFlux`. -/
theorem closedLoopFlux_zero : closedLoopFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ 0 = qc₀ := by
  simpa using closedLoopFlux_schedule hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain 0
/-- Initial condition $\sigma(0) = \sigma_0$ for `closedLoopSigma`. -/
theorem closedLoopSigma_zero : closedLoopSigma c₁ c₂ δ₁ δ₂ σ₀ qc₀ 0 = σ₀ := by
  simpa using closedLoopSigma_schedule hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain 0
/-- Global continuity of `closedLoopFlux` on $[0, \infty)$. -/
theorem continuousOn_closedLoopFlux :
    ContinuousOn (closedLoopFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀) (Set.Ici 0) :=
  continuousOn_glued_of_dwell (hasDwellTime_closedLoopSchedule hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain)
    (g := fun k t ↦ zohStepFlux c₁ c₂ (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ k)
      (closedLoopEpochSigma c₁ c₂ δ₁ δ₂ σ₀ qc₀ k) (closedLoopEpochFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ k) t)
    (fun k ↦ continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))
    (fun k ↦ by rw [← closedLoopEpochFlux_succ]; simp)
/-- Global continuity of `closedLoopSigma` on $[0, \infty)$. -/
theorem continuousOn_closedLoopSigma :
    ContinuousOn (closedLoopSigma c₁ c₂ δ₁ δ₂ σ₀ qc₀) (Set.Ici 0) :=
  continuousOn_glued_of_dwell (hasDwellTime_closedLoopSchedule hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain)
    (g := fun k t ↦ zohStepSigma c₁ c₂ (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ k)
      (closedLoopEpochSigma c₁ c₂ δ₁ δ₂ σ₀ qc₀ k) (closedLoopEpochFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ k) t)
    (fun k ↦ (continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const))).sub
      (continuous_const.mul ((continuous_id.sub continuous_const).pow 2)))
    (fun k ↦ by rw [← closedLoopEpochSigma_succ]; simp)
/-- On $[t_j, t_{j+1})$, `closedLoopInput` is constant equal to $U^*(t_j)$. -/
theorem closedLoopInput_eq_on_Ico (j : ℕ) {t : ℝ}
    (ht : t ∈ Set.Ico (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ j)
      (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ (j + 1))) :
    closedLoopInput c₁ c₂ δ₁ δ₂ σ₀ qc₀ t = nominalControlVal c₁ c₂
      (closedLoopEpochFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ j)
      (-closedLoopEpochFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ j +
        c₁ * closedLoopEpochSigma c₁ c₂ δ₁ δ₂ σ₀ qc₀ j) := by
  have hsched := isEventSchedule_closedLoopSchedule hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain
  rw [closedLoopInput_apply, activeEpoch_eq_of_mem_Ico hsched ht]
/-- Piecewise continuity of `closedLoopInput` on $[0, \infty)$. -/
theorem isPiecewiseContinuousOnIci_closedLoopInput :
    IsPiecewiseContinuousOnIci (closedLoopInput c₁ c₂ δ₁ δ₂ σ₀ qc₀) :=
  IsPiecewiseContinuousOnIci.of_eventSchedule_zoh
    (isEventSchedule_closedLoopSchedule hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain)
    (tendsto_closedLoopSchedule_atTop hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain)
    fun j _ ht ↦ closedLoopInput_eq_on_Ico hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain j ht
private lemma closedLoop_step_bounds {t : ℝ} (ht : 0 ≤ t) :
    let j := PaperLib.Dynamics.activeEpoch (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀) t
    let tj := closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ j
    let σj := closedLoopEpochSigma c₁ c₂ δ₁ δ₂ σ₀ qc₀ j
    let qj := closedLoopEpochFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ j
    0 ≤ closedLoopFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ t ∧
      0 ≤ -closedLoopFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ t + c₁ * closedLoopSigma c₁ c₂ δ₁ δ₂ σ₀ qc₀ t ∧
      0 ≤ triggerMarginM1 c₁ c₂ δ₁ δ₂ (zohStepFlux c₁ c₂ tj σj qj) (zohStepH3 c₁ c₂ tj σj qj)
            (zohStepUStar c₁ c₂ tj σj qj) tj t ∧
      0 ≤ triggerMarginM2 c₂ δ₂ (zohStepH3 c₁ c₂ tj σj qj) (zohStepUStar c₁ c₂ tj σj qj) tj t := by
  have hdw := hasDwellTime_closedLoopSchedule hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain
  set j := PaperLib.Dynamics.activeEpoch (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀) t
  have hmem :=
    PaperLib.Dynamics.mem_eventTimeDomain_activeEpoch hdw.isEventSchedule hdw.tendsto_atTop ht
  rw [PaperLib.Dynamics.mem_eventTimeDomain_iff] at hmem
  obtain ⟨hqj, hh3j, hsumj⟩ := closedLoopEpoch_invariant hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain j
  have hstep := zohStep_margins_and_barriers_nonneg_on_Icc hc₁ hc₂ hδ₁ hδ₂
    (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ j) hqj hh3j hsumj
  have ht_Icc : t ∈ Set.Icc (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ j)
      (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ (j + 1)) := hmem
  have hpt := hstep.1 t (by simpa only [← closedLoopSchedule_succ] using ht_Icc)
  rw [closedLoopFlux_eq_zohStep_on_Icc hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain j ht_Icc,
    closedLoopSigma_eq_zohStep_on_Icc hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain j ht_Icc]
  exact ⟨hpt.2.2.2.2.1, by simpa only [zohStepH3_apply] using hpt.2.2.2.2.2, hpt.1, hpt.2.1⟩
/-- Nonnegativity $0 \le -q_{\mathrm{c}}(t) + c_1 \sigma(t)$ ($h_3(t) \ge 0$) for all $t \ge 0$
along `closedLoopFlux` and `closedLoopSigma`. -/
theorem closedLoopH3_nonneg_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ -closedLoopFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ t + c₁ * closedLoopSigma c₁ c₂ δ₁ δ₂ σ₀ qc₀ t :=
  (closedLoop_step_bounds hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain ht).2.1
/-- Relative derivative $\dot q_{\mathrm{c}}(t) = U(t)$ on $[t_j, t_{j+1})$ for
`closedLoopFlux`. -/
theorem hasDerivWithinAt_closedLoopFlux_Ico (j : ℕ) {t : ℝ}
    (ht : t ∈ Set.Ico (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ j)
      (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ (j + 1))) :
    HasDerivWithinAt (closedLoopFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀)
      (closedLoopInput c₁ c₂ δ₁ δ₂ σ₀ qc₀ t) (Set.Ico (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ j)
        (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ (j + 1))) t := by
  have hd : HasDerivWithinAt (zohStepFlux c₁ c₂ (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ j)
      (closedLoopEpochSigma c₁ c₂ δ₁ δ₂ σ₀ qc₀ j) (closedLoopEpochFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ j))
      (nominalControlVal c₁ c₂ (closedLoopEpochFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ j)
        (-closedLoopEpochFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ j +
          c₁ * closedLoopEpochSigma c₁ c₂ δ₁ δ₂ σ₀ qc₀ j))
      (Set.Ico (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ j)
        (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ (j + 1))) t :=
    (hasDerivAt_zohStepFlux c₁ c₂ (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ j)
      (closedLoopEpochSigma c₁ c₂ δ₁ δ₂ σ₀ qc₀ j)
      (closedLoopEpochFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ j) t).hasDerivWithinAt
  rw [← closedLoopInput_eq_on_Ico hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain j ht] at hd
  exact hd.congr (fun τ hτ ↦ closedLoopFlux_eq_zohStep_on_Icc hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain j
    ⟨hτ.1, hτ.2.le⟩) (closedLoopFlux_eq_zohStep_on_Icc hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain j
      ⟨ht.1, ht.2.le⟩)
/-- Fundamental integral relation $q_{\mathrm{c}}(t) - q_{\mathrm{c}}(0) = \int_0^t U(\tau)\,
\mathrm{d}\tau$ for all $t \ge 0$. -/
theorem closedLoopFlux_sub_eq_integral_input {t : ℝ} (ht : 0 ≤ t) :
    closedLoopFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ t - qc₀ =
      ∫ τ in (0 : ℝ)..t, closedLoopInput c₁ c₂ δ₁ δ₂ σ₀ qc₀ τ := by
  have hdw := hasDwellTime_closedLoopSchedule hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain
  have hstep : ∀ k : ℕ, ∀ b ∈ Set.Icc (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ k)
      (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ (k + 1)),
      (∫ τ in (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ k)..b,
        closedLoopInput c₁ c₂ δ₁ δ₂ σ₀ qc₀ τ) = closedLoopFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ b -
          closedLoopFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ k) := by
    intro k b hb
    let uk := nominalControlVal c₁ c₂ (closedLoopEpochFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ k)
      (-closedLoopEpochFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ k +
        c₁ * closedLoopEpochSigma c₁ c₂ δ₁ δ₂ σ₀ qc₀ k)
    have hcongr : (∫ τ in (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ k)..b,
        closedLoopInput c₁ c₂ δ₁ δ₂ σ₀ qc₀ τ) =
        ∫ τ in (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ k)..b, uk := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ τ ∂volume, τ ≠ b := ae_iff.mpr (by simp)
      filter_upwards [hne] with τ hτ_ne hτ
      rw [Set.uIoc_of_le hb.1] at hτ
      have hlt_next : τ < closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ (k + 1) :=
        lt_of_le_of_ne (hτ.2.trans hb.2) fun heq ↦ hτ_ne (le_antisymm hτ.2 (heq ▸ hb.2))
      exact closedLoopInput_eq_on_Ico hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain k ⟨hτ.1.le, hlt_next⟩
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul,
      closedLoopFlux_eq_zohStep_on_Icc hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain k hb,
      closedLoopFlux_schedule hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain k, zohStepFlux_apply]
    dsimp [uk]; ring
  rw [integral_telescoping_of_dwell hdw
    (isPiecewiseContinuousOnIci_closedLoopInput hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain) hstep ht,
    closedLoopFlux_zero hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain]
/-- Fundamental integral relation $\sigma(t) - \sigma_0 = -\int_0^t q_{\mathrm{c}}(\tau)\,
\mathrm{d}\tau$ for all $t \ge 0$. -/
theorem closedLoopSigma_sub_eq_neg_integral_flux {t : ℝ} (ht : 0 ≤ t) :
    closedLoopSigma c₁ c₂ δ₁ δ₂ σ₀ qc₀ t - σ₀ =
      -∫ τ in (0 : ℝ)..t, closedLoopFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ τ := by
  have hdw := hasDwellTime_closedLoopSchedule hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain
  have hpc : IsPiecewiseContinuousOnIci (fun τ ↦ -closedLoopFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ τ) :=
    (IsPiecewiseContinuousOnIci.of_continuousOn
      (continuousOn_closedLoopFlux hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain)).neg
  have hstep : ∀ k : ℕ, ∀ b ∈ Set.Icc (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ k)
      (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ (k + 1)),
      (∫ τ in (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ k)..b,
        -closedLoopFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ τ) = closedLoopSigma c₁ c₂ δ₁ δ₂ σ₀ qc₀ b -
          closedLoopSigma c₁ c₂ δ₁ δ₂ σ₀ qc₀ (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ k) := by
    intro k b hb
    have hcongr : (∫ τ in (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ k)..b,
        -closedLoopFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ τ) =
        ∫ τ in (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ k)..b,
          -zohStepFlux c₁ c₂ (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ k)
            (closedLoopEpochSigma c₁ c₂ δ₁ δ₂ σ₀ qc₀ k)
            (closedLoopEpochFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ k) τ := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_; rw [Set.uIcc_of_le hb.1] at hτ
      rw [closedLoopFlux_eq_zohStep_on_Icc hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain k ⟨hτ.1, hτ.2.trans hb.2⟩]
    have hcont_zoh : Continuous (fun τ ↦ -zohStepFlux c₁ c₂
        (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ k) (closedLoopEpochSigma c₁ c₂ δ₁ δ₂ σ₀ qc₀ k)
        (closedLoopEpochFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ k) τ) :=
      (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).neg
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ ↦ hasDerivAt_zohStepSigma c₁ c₂ _ _ _ τ) (hcont_zoh.intervalIntegrable _ _)]
    rw [closedLoopSigma_eq_zohStep_on_Icc hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain k hb,
      closedLoopSigma_schedule hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain k]; simp
  have htel := integral_telescoping_of_dwell hdw hpc hstep ht
  rw [intervalIntegral.integral_neg, closedLoopSigma_zero hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain] at htel
  linarith
/-- Monotone energy-deficit nonnegativity $0 \le \sigma(t)$ and flux bounds $0 \le q_{\mathrm{c}}(t)
\le c_1 \sigma_0$ for all $t \ge 0$. -/
theorem closedLoopSigma_and_flux_bounds_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ closedLoopSigma c₁ c₂ δ₁ δ₂ σ₀ qc₀ t ∧
      0 ≤ closedLoopFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ t ∧ closedLoopFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ t ≤ c₁ * σ₀ := by
  have hq_nn : ∀ τ ≥ 0, 0 ≤ closedLoopFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ τ := fun τ hτ ↦
    (closedLoop_step_bounds hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain hτ).1
  have hint_nn : 0 ≤ ∫ τ in (0 : ℝ)..t, closedLoopFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ τ :=
    intervalIntegral.integral_nonneg ht fun τ hτ ↦ hq_nn τ hτ.1
  have hsig_le : closedLoopSigma c₁ c₂ δ₁ δ₂ σ₀ qc₀ t ≤ σ₀ := by
    linarith [closedLoopSigma_sub_eq_neg_integral_flux hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain ht]
  have hh3 := closedLoopH3_nonneg_of_nonneg hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain ht
  have hq_le : closedLoopFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ t ≤ c₁ * σ₀ := by
    have hm := mul_le_mul_of_nonneg_left hsig_le hc₁.le; linarith
  have hsig_nn : 0 ≤ closedLoopSigma c₁ c₂ δ₁ δ₂ σ₀ qc₀ t :=
    (mul_nonneg_iff_of_pos_left hc₁).mp (by linarith [hq_nn t ht])
  exact ⟨hsig_nn, hq_nn t ht, hq_le⟩
/-- Combined flux bounds $0 \le q_{\mathrm{c}}(t) \le c_1 \sigma_0$ for all $t \ge 0$. -/
theorem closedLoopFlux_bounds_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ closedLoopFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ t ∧ closedLoopFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ t ≤ c₁ * σ₀ :=
  (closedLoopSigma_and_flux_bounds_of_nonneg hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain ht).2
/-- Nonnegativity $0 \le \sigma(t)$ for all $t \ge 0$. -/
theorem closedLoopSigma_nonneg_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ closedLoopSigma c₁ c₂ δ₁ δ₂ σ₀ qc₀ t :=
  (closedLoopSigma_and_flux_bounds_of_nonneg hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain ht).1
/-- Along every closed inter-event interval $[t_j, t_{j+1}]$, the combined ZOH triggering
inequalities hold for `closedLoopFlux` and `closedLoopSigma`. -/
theorem closedLoop_combined_cond_on_Icc (j : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ j)
      (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ (j + 1))) :
    -δ₂ * c₂ * (-closedLoopFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ t +
        c₁ * closedLoopSigma c₁ c₂ δ₁ δ₂ σ₀ qc₀ t) ≤
      nominalControlVal c₁ c₂ (closedLoopFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ t)
          (-closedLoopFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ t + c₁ * closedLoopSigma c₁ c₂ δ₁ δ₂ σ₀ qc₀ t) -
        nominalControlVal c₁ c₂ (closedLoopEpochFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ j)
          (-closedLoopEpochFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ j +
            c₁ * closedLoopEpochSigma c₁ c₂ δ₁ δ₂ σ₀ qc₀ j) ∧
    nominalControlVal c₁ c₂ (closedLoopFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ t)
          (-closedLoopFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ t + c₁ * closedLoopSigma c₁ c₂ δ₁ δ₂ σ₀ qc₀ t) -
        nominalControlVal c₁ c₂ (closedLoopEpochFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ j)
          (-closedLoopEpochFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ j +
            c₁ * closedLoopEpochSigma c₁ c₂ δ₁ δ₂ σ₀ qc₀ j) ≤
      combinedMu1 c₁ c₂ δ₁ δ₂ * closedLoopFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ t +
        δ₂ * c₂ * (-closedLoopFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ t +
          c₁ * closedLoopSigma c₁ c₂ δ₁ δ₂ σ₀ qc₀ t) := by
  obtain ⟨hqj, hh3j, hsumj⟩ := closedLoopEpoch_invariant hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain j
  have hstep := zohStep_margins_and_barriers_nonneg_on_Icc hc₁ hc₂ hδ₁ hδ₂
    (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ j) hqj hh3j hsumj
  have ht_Icc : t ∈ Set.Icc (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ j)
      (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ (j + 1)) := ht
  have hpt := hstep.1 t (by simpa only [← closedLoopSchedule_succ] using ht_Icc)
  have hm1 := hpt.1; have hm2 := hpt.2.1
  rw [closedLoopFlux_eq_zohStep_on_Icc hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain j ht_Icc,
    closedLoopSigma_eq_zohStep_on_Icc hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain j ht_Icc]
  rw [triggerMarginM1_apply, zohInputError_apply, zohStepUStar_apply, zohStepUStar_apply] at hm1
  rw [triggerMarginM2_apply, zohInputError_apply, zohStepUStar_apply, zohStepUStar_apply] at hm2
  have hfq : zohStepFlux c₁ c₂ (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ j)
      (closedLoopEpochSigma c₁ c₂ δ₁ δ₂ σ₀ qc₀ j) (closedLoopEpochFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ j)
      (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ j) = closedLoopEpochFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ j := by
    simp
  have hfh3 : zohStepH3 c₁ c₂ (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ j)
      (closedLoopEpochSigma c₁ c₂ δ₁ δ₂ σ₀ qc₀ j) (closedLoopEpochFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ j)
      (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ j) =
      -closedLoopEpochFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ j +
        c₁ * closedLoopEpochSigma c₁ c₂ δ₁ δ₂ σ₀ qc₀ j := by simp
  rw [hfq, hfh3, zohStepH3_apply] at hm1 hm2
  exact ⟨by linarith, by linarith⟩
end ClosedLoopProperties
/-- $\delta_1 = 0$ Zeno counterexample: at $c_1 = 1, c_2 = 1, \delta_1 = 0, \delta_2 = 1 / 2,
\sigma_0 = 1, q_{\mathrm{c}, 0} = 1$ (where $h_2(0) = 1$ and $h_3(0) = 0$), the combined
trigger set at $t_0 = 0$ equals $(0, \infty)$ so immediate triggering $\inf S_0 = 0$ occurs. -/
theorem combinedTriggerSet_delta1_zero_eq_Ioi :
    combinedTriggerSet 1 1 0 (1 / 2) (zohStepFlux 1 1 0 1 1) (zohStepH3 1 1 0 1 1)
      (zohStepUStar 1 1 0 1 1) 0 = Set.Ioi 0 := by
  ext t; rw [mem_combinedTriggerSet_iff_margins, Set.mem_Ioi]
  refine ⟨fun h ↦ h.1, fun ht ↦ ⟨ht, Or.inr ?_⟩⟩
  rw [triggerMarginM1_zohStep_quad, combinedMu1_eq_zero_of_delta1_zero 1 (by norm_num)]
  have hsimp : -((1 - (1 / 2 : ℝ)) * 1 * 1 / 2) * (1 * 1 - 1 * (-1 + 1 * 1)) * (t - 0) ^ 2 -
        (1 * (0 + 1) * 1 - (0 + 1 + (1 - 1 / 2) * 1) * 1 * (-1 + 1 * 1)) * (t - 0) +
        0 * 1 + (1 / 2) * 1 * (-1 + 1 * 1) = -(1 / 4) * t ^ 2 - t := by ring
  rw [hsimp]; nlinarith [sq_nonneg t]
/-- Immediate Zeno infimum $\inf S_0 = 0$ in the $\delta_1 = 0$ boundary case. -/
theorem csInf_combinedTriggerSet_delta1_zero :
    sInf (combinedTriggerSet 1 1 0 (1 / 2) (zohStepFlux 1 1 0 1 1) (zohStepH3 1 1 0 1 1)
      (zohStepUStar 1 1 0 1 1) 0) = 0 := by
  rw [combinedTriggerSet_delta1_zero_eq_Ioi, csInf_Ioi]

end GlobalClosedLoopSchedule

/-! ### 2. Actuator-CBF Lyapunov Function and Dissipation Inequality -/
section ActuatorLyapunov
/-- Auxiliary actuator-CBF Lyapunov functional $V_h = \frac{1}{2} h_3^2 + \frac{q}{2} h_1^2$. -/
@[expose] noncomputable def stefanActuatorLyapunov (q h₁ h₃ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * h₃ ^ 2 + (q / 2 : ℝ) * h₁ ^ 2
theorem stefanActuatorLyapunov_def (q h₁ h₃ : ℝ) :
    stefanActuatorLyapunov q h₁ h₃ = (1 / 2 : ℝ) * h₃ ^ 2 + (q / 2 : ℝ) * h₁ ^ 2 := rfl
@[simp, grind =] theorem stefanActuatorLyapunov_apply (q h₁ h₃ : ℝ) :
    stefanActuatorLyapunov q h₁ h₃ = (1 / 2 : ℝ) * h₃ ^ 2 + (q / 2 : ℝ) * h₁ ^ 2 := rfl
/-- Exact time derivative $\dot V_h = -c_2 h_3^2 + h_3 \tilde{U}^* + q(-c_1 h_1^2 + h_1 h_3)$
along differentiable trajectories solving $\dot h_1 = -c_1 h_1 + h_3$ and $\dot h_3 = -c_2 h_3 +
\tilde{U}^*$. -/
theorem hasDerivAt_stefanActuatorLyapunov {c₁ c₂ q uTil t : ℝ} {h₁ h₃ : ℝ → ℝ}
    (hd₁ : HasDerivAt h₁ (-c₁ * h₁ t + h₃ t) t) (hd₃ : HasDerivAt h₃ (-c₂ * h₃ t + uTil) t) :
    HasDerivAt (fun τ ↦ stefanActuatorLyapunov q (h₁ τ) (h₃ τ))
      (-c₂ * h₃ t ^ 2 + h₃ t * uTil + q * (-c₁ * h₁ t ^ 2 + h₁ t * h₃ t)) t := by
  have h1sq : HasDerivAt (fun τ ↦ (q / 2 : ℝ) * h₁ τ ^ 2) (q * h₁ t * (-c₁ * h₁ t + h₃ t)) t :=
    ((hd₁.mul hd₁).const_mul (q / 2 : ℝ) |>.congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ by dsimp only [Pi.mul_apply]; ring)).congr_deriv (by ring)
  have h3sq : HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * h₃ τ ^ 2) (h₃ t * (-c₂ * h₃ t + uTil)) t :=
    ((hd₃.mul hd₃).const_mul (1 / 2 : ℝ) |>.congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ by dsimp only [Pi.mul_apply]; ring)).congr_deriv (by ring)
  exact ((h3sq.add h1sq).congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by
    simp [stefanActuatorLyapunov_apply])).congr_deriv (by ring)
/-- Young-inequality Lyapunov dissipation bound
$\dot V_h \le -\bigl(c_2(1 - \delta_2) + \frac{\mu_1}{2} - \frac{q}{2 c_1}\bigr) h_3^2 -
\frac{c_1}{2}(q - c_1 \mu_1) h_1^2$ under the combined triggering bound. -/
theorem stefanActuatorLyapunov_deriv_le {c₁ c₂ δ₂ μ₁ q h₁ h₃ uTil : ℝ}
    (hc₁ : 0 < c₁) (hμ₁ : 0 ≤ μ₁) (hq : 0 < q) (hh₃ : 0 ≤ h₃)
    (hu : uTil ≤ μ₁ * (-h₃ + c₁ * h₁) + δ₂ * c₂ * h₃) :
    -c₂ * h₃ ^ 2 + h₃ * uTil + q * (-c₁ * h₁ ^ 2 + h₁ * h₃) ≤
      -(c₂ * (1 - δ₂) + μ₁ / 2 - q / (2 * c₁)) * h₃ ^ 2 - (c₁ / 2) * (q - c₁ * μ₁) * h₁ ^ 2 := by
  have hy1 : 2 * (h₃ * (c₁ * h₁)) ≤ c₁ ^ 2 * h₁ ^ 2 + h₃ ^ 2 := by
    nlinarith [sq_nonneg (c₁ * h₁ - h₃)]
  have hy2 : h₁ * h₃ ≤ (c₁ / 2) * h₁ ^ 2 + (1 / (2 * c₁)) * h₃ ^ 2 := by
    have hsq : 0 ≤ (Real.sqrt c₁ * h₁ - h₃ / Real.sqrt c₁) ^ 2 := sq_nonneg _
    have hsqrt_pos : 0 < Real.sqrt c₁ := Real.sqrt_pos.mpr hc₁
    have hsq_eq : (Real.sqrt c₁ * h₁ - h₃ / Real.sqrt c₁) ^ 2 =
        c₁ * h₁ ^ 2 - 2 * h₁ * h₃ + h₃ ^ 2 / c₁ := by
      have hroot : Real.sqrt c₁ ^ 2 = c₁ := Real.sq_sqrt hc₁.le
      field_simp [hsqrt_pos.ne']; rw [hroot]; ring
    have hle : 2 * h₁ * h₃ ≤ c₁ * h₁ ^ 2 + h₃ ^ 2 / c₁ := by linarith
    have hdiv : h₃ ^ 2 / c₁ = 2 * ((1 / (2 * c₁)) * h₃ ^ 2) := by field_simp [hc₁.ne']
    linarith
  have h1 : h₃ * uTil ≤ μ₁ * h₃ * (-h₃ + c₁ * h₁) + δ₂ * c₂ * h₃ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hu hh₃
    linarith [show h₃ * (μ₁ * (-h₃ + c₁ * h₁) + δ₂ * c₂ * h₃) =
      μ₁ * h₃ * (-h₃ + c₁ * h₁) + δ₂ * c₂ * h₃ ^ 2 by ring]
  have h2 : μ₁ * (h₃ * (c₁ * h₁)) ≤ μ₁ / 2 * (c₁ ^ 2 * h₁ ^ 2 + h₃ ^ 2) := by
    have hm := mul_le_mul_of_nonneg_left hy1 (by positivity : 0 ≤ μ₁ / 2); linarith
  have h3 : q * (h₁ * h₃) ≤ q * ((c₁ / 2) * h₁ ^ 2 + (1 / (2 * c₁)) * h₃ ^ 2) :=
    mul_le_mul_of_nonneg_left hy2 hq.le
  have hquad : μ₁ * h₃ * (-h₃ + c₁ * h₁) = -μ₁ * h₃ ^ 2 + μ₁ * (h₃ * (c₁ * h₁)) := by ring
  have hq_exp : q * ((c₁ / 2) * h₁ ^ 2 + (1 / (2 * c₁)) * h₃ ^ 2) =
      (q * c₁ / 2) * h₁ ^ 2 + (q / (2 * c₁)) * h₃ ^ 2 := by ring
  linarith
/-- Specialized actuator-CBF dissipation bound at $q = 2 c_1 \mu_1$ ($\mu_1 > 0, c_1 > 0$). -/
theorem stefanActuatorLyapunov_deriv_le_of_two_mul {c₁ c₂ δ₂ μ₁ h₁ h₃ uTil : ℝ}
    (hc₁ : 0 < c₁) (hμ₁ : 0 < μ₁) (hh₃ : 0 ≤ h₃)
    (hu : uTil ≤ μ₁ * (-h₃ + c₁ * h₁) + δ₂ * c₂ * h₃) :
    -c₂ * h₃ ^ 2 + h₃ * uTil + (2 * c₁ * μ₁) * (-c₁ * h₁ ^ 2 + h₁ * h₃) ≤
      -(c₂ * (1 - δ₂) - μ₁ / 2) * h₃ ^ 2 - (c₁ ^ 2 * μ₁ / 2) * h₁ ^ 2 := by
  have hgen := stefanActuatorLyapunov_deriv_le hc₁ hμ₁.le (by positivity : 0 < 2 * c₁ * μ₁) hh₃ hu
  have hq1 : (2 * c₁ * μ₁) / (2 * c₁) = μ₁ := by field_simp [hc₁.ne']
  rw [hq1] at hgen; linarith
end ActuatorLyapunov
end Papers.arxiv_2210_01454
