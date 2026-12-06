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

public import Papers.arxiv_2210_01454.LyapunovEquivalence
public import Papers.arxiv_2210_01454.TargetLyapunov

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Global Exponential Stability of the Event-Triggered Closed-Loop Stefan PDE-Actuator System

Completes the closed-loop Lyapunov stability analysis from Section IV-B and
connects it to the Section V zinc solidification benchmark of Koga, Demir, and Krstic
(`arXiv:2210.01454v1`), on the genuine one-phase Stefan free-boundary PDE:

1. **Combined target-PDE and actuator-CBF Lyapunov functional (`\eqref{eq:Vbar-def}`)**:
   `stefanCombinedLyapunov` defines $\bar V(t) = V(t) + p V_h(t)$, with nonnegativity, continuity
   on $[0, \infty)$, inter-event differentiability of $h_3(t)$ (`\eqref{tar_h3}`) and $V_h(t)$
   (`\eqref{eq:Vh-der}`–`\eqref{eq:Vh-der-ineq2}`), inter-event dissipation
   $\dot{\bar V}(t) \le -\bar b \bar V(t) + a \dot s(t) \bar V(t)$ (`\eqref{eq:Vbar-der}`), and
   global piecewise-smooth exponential decay $\bar V(t) \le e^{a s_r} \bar V(0) e^{-\bar b t}$
   across all event epochs.
2. **Global exponential stability and boundary/benchmark theorems**:
   `stefanClosedLoopCouplingEps`, `stefanClosedLoopDecayRate`, and `stefanClosedLoopOvershootConst`
   furnish explicit positive constants $M > 0$ and $b > 0$ **independent of initial conditions**
   $(s_0, T_0, q_{\mathrm{c}, 0})$ such that $\Phi(t) \le M \Phi(0) e^{-b t}$ for all $t \ge 0$
   (`theorem_two_exponential_stability_explicit`, `theorem_two_exponential_stability`), together
   with asymptotic convergence to equilibrium (`closedLoop_tendsto_equilibrium`), unified
   closed-loop well-posedness + safety + non-Zeno + stability
   (`exists_closedLoop_safe_zeno_free_and_exponentially_stable`), the $\sigma_0 = 0$ single-hold
   adiabatic-relaxation boundary regime
   (`adiabatic_boundary_sigma_zero_safe_and_exponentially_stable`), and the concrete Section V zinc
   solidification closed-loop instantiation
   (`section_five_zinc_closedLoop_safe_and_exponentially_stable`).

## Main declarations

* `stefanCombinedLyapunov`, `stefanCombinedLyapunov_nonneg`,
  `continuousOn_stefanCombinedLyapunov`.
* `hasDerivAt_closedLoop_stefanBarrierH3`,
  `hasDerivAt_closedLoop_stefanActuatorLyapunov_le`,
  `hasDerivAt_closedLoop_stefanCombinedLyapunov_le`,
  `closedLoop_stefanCombinedLyapunov_exp_decay`.
* `stefanClosedLoopCouplingEps`, `stefanClosedLoopDecayRate`,
  `stefanClosedLoopOvershootConst`, `stefanClosedLoopDecayRate_pos`,
  `stefanClosedLoopOvershootConst_pos`.
* `theorem_two_exponential_stability_explicit`, `theorem_two_exponential_stability`,
  `closedLoop_tendsto_equilibrium`,
  `exists_closedLoop_safe_zeno_free_and_exponentially_stable`,
  `adiabatic_boundary_sigma_zero_safe_and_exponentially_stable`,
  `section_five_zinc_closedLoop_safe_and_exponentially_stable`.

## Source correspondence

Labels refer to `tex/{ControlDesign,Analysis,Simulations}.tex` (`arXiv:2210.01454v1`):
`\label{tar_h3}` (`ControlDesign.tex`, line 164); `\label{thm:nonover}`,
`\label{eq:Vh-def}`–`\label{eq:Vbar-der}` (`Analysis.tex`, lines 87–141);
Section V zinc simulation (`Simulations.tex`, line 2).

## Formalization Notes

* Uses the repaired positive combined decay rate
  $\bar b = \min\bigl\{b, \frac{1}{2} c_2(1 - \delta_2), \frac{1}{2} c_1\bigr\}$
  (`stefanCombinedDecayBarB`) and $\delta_1 > 0$ documented in `LyapunovEquivalence.lean` and
  `SafetyAndZeno.lean`; the existential stability bound $\Phi(t) \le M \Phi(0) e^{-b t}$ of
  `\label{thm:nonover}` holds with uniform constants $M, b > 0$ across both $\sigma_0 > 0$ and the
  single-hold boundary $\sigma_0 = 0$.
-/

@[expose] public section

namespace Papers.arxiv_2210_01454

open Filter MeasureTheory PDE Set intervalIntegral
open scoped Topology

/-! ### 1. Combined Lyapunov Functional and Inter-Event Dissipation Along Closed-Loop Solutions -/

section CombinedLyapunov

/-- Combined PDE-backstepping and actuator-CBF Lyapunov functional
$\bar V(t) = V(t) + p V_h(t)$ (`\eqref{eq:Vbar-def}`) with weights $q = 2 c_1 \mu_1$ and
$p = \frac{8 s_r}{c_2 k^2 (1 - \delta_2)}$. -/
noncomputable def stefanCombinedLyapunov
    (α β k Tm sr c₁ c₂ δ₁ δ₂ ε : ℝ) (T : ℝ → ℝ → ℝ) (s qc : ℝ → ℝ) (t : ℝ) : ℝ :=
  let q := stefanLyapunovWeightQ c₁ (combinedMu1 c₁ c₂ δ₁ δ₂)
  let p := stefanLyapunovWeightP k sr c₂ δ₂
  stefanTargetLyapunov α β Tm sr c₁ ε T s t +
    p * stefanActuatorLyapunov q (stefanBarrierH1 α β k Tm sr T s t)
      (stefanBarrierH3 α β k Tm sr c₁ T s qc t)

theorem stefanCombinedLyapunov_def
    (α β k Tm sr c₁ c₂ δ₁ δ₂ ε : ℝ) (T : ℝ → ℝ → ℝ) (s qc : ℝ → ℝ) :
    stefanCombinedLyapunov α β k Tm sr c₁ c₂ δ₁ δ₂ ε T s qc = fun t ↦
      stefanTargetLyapunov α β Tm sr c₁ ε T s t +
        stefanLyapunovWeightP k sr c₂ δ₂ *
          stefanActuatorLyapunov (stefanLyapunovWeightQ c₁ (combinedMu1 c₁ c₂ δ₁ δ₂))
            (stefanBarrierH1 α β k Tm sr T s t)
            (stefanBarrierH3 α β k Tm sr c₁ T s qc t) := rfl

@[simp, grind =] theorem stefanCombinedLyapunov_apply
    (α β k Tm sr c₁ c₂ δ₁ δ₂ ε : ℝ) (T : ℝ → ℝ → ℝ) (s qc : ℝ → ℝ) (t : ℝ) :
    stefanCombinedLyapunov α β k Tm sr c₁ c₂ δ₁ δ₂ ε T s qc t =
      stefanTargetLyapunov α β Tm sr c₁ ε T s t +
        stefanLyapunovWeightP k sr c₂ δ₂ *
          stefanActuatorLyapunov (stefanLyapunovWeightQ c₁ (combinedMu1 c₁ c₂ δ₁ δ₂))
            (stefanBarrierH1 α β k Tm sr T s t)
            (stefanBarrierH3 α β k Tm sr c₁ T s qc t) := rfl

/-- Nonnegativity $\bar V(t) \ge 0$ of `stefanCombinedLyapunov` for $\alpha, \beta, k, s_r, c_1,
c_2, \delta_1 > 0$, $\delta_2 < 1$, $\varepsilon \ge 0$, and $s(t) \ge 0$. -/
theorem stefanCombinedLyapunov_nonneg
    {α β k : ℝ} (Tm : ℝ) {sr c₁ c₂ δ₁ δ₂ ε : ℝ} (T : ℝ → ℝ → ℝ) {s : ℝ → ℝ} (qc : ℝ → ℝ)
    {t : ℝ} (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k) (hsr : 0 < sr)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hδ₁ : 0 < δ₁) (hδ₂ : δ₂ < 1)
    (hε : 0 ≤ ε) (hs : 0 ≤ s t) :
    0 ≤ stefanCombinedLyapunov α β k Tm sr c₁ c₂ δ₁ δ₂ ε T s qc t := by
  rw [stefanCombinedLyapunov_apply, stefanActuatorLyapunov_apply]
  have hV := stefanTargetLyapunov_nonneg Tm sr c₁ T hα hβ hε hs
  have hp := stefanLyapunovWeightP_pos hk hsr hc₂ hδ₂
  have hq := stefanLyapunovWeightQ_pos hc₁ (combinedMu1_pos hc₁ hc₂ hδ₁ hδ₂)
  positivity

/-- Continuity of $t \mapsto \bar V(t)$ on $[0, \infty)$ along any classical one-phase Stefan
solution $(T, s)$ with continuous boundary flux $q_{\mathrm{c}}$ on $[0, \infty)$. -/
theorem continuousOn_stefanCombinedLyapunov
    {α β k Tm s₀ sr c₁ c₂ δ₁ δ₂ ε : ℝ} {T₀ qc : ℝ → ℝ} {T : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ qc T s)
    (hqc_cont : ContinuousOn qc (Set.Ici 0)) :
    ContinuousOn (stefanCombinedLyapunov α β k Tm sr c₁ c₂ δ₁ δ₂ ε T s qc) (Set.Ici 0) := by
  have hV_cont : ContinuousOn (stefanTargetLyapunov α β Tm sr c₁ ε T s) (Set.Ici 0) :=
    continuousOn_stefanTargetLyapunov hsol
  have hh1_eq : stefanBarrierH1 α β k Tm sr T s =
      fun τ ↦ (k / β) * sr - stefanTotalEnthalpy α β k Tm T s τ := by
    ext τ; rw [stefanBarrierH1_apply, stefanEnergyDeficit_eq_sub_enthalpy]
  have hh1_cont : ContinuousOn (stefanBarrierH1 α β k Tm sr T s) (Set.Ici 0) := by
    rw [hh1_eq]; exact continuousOn_const.sub hsol.continuousOn_stefanTotalEnthalpy
  have hh3_cont : ContinuousOn (stefanBarrierH3 α β k Tm sr c₁ T s qc) (Set.Ici 0) := by
    have hh3_eq : stefanBarrierH3 α β k Tm sr c₁ T s qc =
        fun τ ↦ -qc τ + c₁ * stefanBarrierH1 α β k Tm sr T s τ := by ext τ; simp
    rw [hh3_eq]; exact hqc_cont.neg.add (hh1_cont.const_mul c₁)
  have hVh_cont : ContinuousOn
      (fun τ ↦ stefanActuatorLyapunov (stefanLyapunovWeightQ c₁ (combinedMu1 c₁ c₂ δ₁ δ₂))
        (stefanBarrierH1 α β k Tm sr T s τ) (stefanBarrierH3 α β k Tm sr c₁ T s qc τ))
      (Set.Ici 0) := by
    have heq : (fun τ ↦ stefanActuatorLyapunov
        (stefanLyapunovWeightQ c₁ (combinedMu1 c₁ c₂ δ₁ δ₂))
        (stefanBarrierH1 α β k Tm sr T s τ) (stefanBarrierH3 α β k Tm sr c₁ T s qc τ)) =
      fun τ ↦ (1 / 2 : ℝ) * stefanBarrierH3 α β k Tm sr c₁ T s qc τ ^ 2 +
        (stefanLyapunovWeightQ c₁ (combinedMu1 c₁ c₂ δ₁ δ₂) / 2) *
          stefanBarrierH1 α β k Tm sr T s τ ^ 2 := by ext τ; simp
    rw [heq]
    exact ((hh3_cont.pow 2).const_mul _).add ((hh1_cont.pow 2).const_mul _)
  rw [stefanCombinedLyapunov_def]
  exact hV_cont.add (hVh_cont.const_mul _)

/-- Exact inter-event time derivative $\dot h_3(t) = -c_2 h_3(t) + \tilde U^*(t)$ (`\eqref{tar_h3}`)
on $(t_j, t_{j+1})$ along any solution of `IsClosedLoopEventTriggeredStefan`. -/
theorem hasDerivAt_closedLoop_stefanBarrierH3
    {α β k Tm sr s₀ qc₀ c₁ c₂ δ₁ δ₂ : ℝ} {T₀ : ℝ → ℝ}
    {T : ℝ → ℝ → ℝ} {s qc U : ℝ → ℝ} {tSeq : ℕ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k)
    (hcl : IsClosedLoopEventTriggeredStefan α β k Tm sr s₀ qc₀ c₁ c₂ δ₁ δ₂ T₀ T s qc U tSeq)
    (j : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (tSeq j) (tSeq (j + 1))) :
    HasDerivAt (stefanBarrierH3 α β k Tm sr c₁ T s qc)
      (-c₂ * stefanBarrierH3 α β k Tm sr c₁ T s qc t +
        zohInputError (nominalSafeControl α β k Tm sr c₁ c₂ T s qc) (tSeq j) t) t := by
  obtain ⟨hsol, _, hqc_cont, _, hstep_act, _⟩ :=
    isClosedLoopEventTriggeredStefan_iff.mp hcl
  have ht_pos : 0 < t := (isClosedLoopEventTriggeredStefan_tSeq_nonneg hcl j).trans_lt ht.1
  obtain ⟨hUt, hqc_within⟩ := hstep_act j t ⟨ht.1.le, ht.2⟩
  have hqc_der : HasDerivAt qc (nominalSafeControl α β k Tm sr c₁ c₂ T s qc (tSeq j)) t := by
    rw [← hUt]; exact hqc_within.hasDerivAt (Ico_mem_nhds ht.1 ht.2)
  have hh1_der :=
    (hasDerivAt_stefanBarrierH1_of_continuousOn c₁ hα hβ hk hqc_cont hsol (sr := sr) ht_pos).2
  have hh3_eq : stefanBarrierH3 α β k Tm sr c₁ T s qc =
      fun τ ↦ -qc τ + c₁ * stefanBarrierH1 α β k Tm sr T s τ := by ext τ; simp
  rw [hh3_eq]
  refine (hqc_der.neg.add (hh1_der.const_mul c₁)).congr_deriv ?_
  simp only [zohInputError_apply, nominalSafeControl_apply, stefanBarrierH2_apply,
    stefanBarrierH3_apply, stefanBarrierH1_apply]
  ring

/-- Inter-event actuator-CBF Lyapunov dissipation (`\eqref{eq:Vh-der}`–`\eqref{eq:Vh-der-ineq2}`)
on $(t_j, t_{j+1})$ along any closed-loop event-triggered Stefan trajectory. -/
theorem hasDerivAt_closedLoop_stefanActuatorLyapunov_le
    {α β k Tm sr s₀ qc₀ c₁ c₂ δ₁ δ₂ : ℝ} {T₀ : ℝ → ℝ}
    {T : ℝ → ℝ → ℝ} {s qc U : ℝ → ℝ} {tSeq : ℕ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hδ₁ : 0 < δ₁) (hδ₂ : δ₂ ∈ Set.Ioo 0 1)
    (hqc₀ : 0 ≤ qc₀) (hσ₀ : 0 < stefanInitEnergyDeficit α β k Tm s₀ sr T₀)
    (hgain : qc₀ / stefanInitEnergyDeficit α β k Tm s₀ sr T₀ ≤ c₁)
    (hcl : IsClosedLoopEventTriggeredStefan α β k Tm sr s₀ qc₀ c₁ c₂ δ₁ δ₂ T₀ T s qc U tSeq)
    (j : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (tSeq j) (tSeq (j + 1)))
    (hh3_nn : 0 ≤ stefanBarrierH3 α β k Tm sr c₁ T s qc t) :
    let μ₁ := combinedMu1 c₁ c₂ δ₁ δ₂
    let q := stefanLyapunovWeightQ c₁ μ₁
    ∃ dVh : ℝ,
      HasDerivAt (fun τ ↦ stefanActuatorLyapunov q (stefanBarrierH1 α β k Tm sr T s τ)
        (stefanBarrierH3 α β k Tm sr c₁ T s qc τ)) dVh t ∧
      dVh ≤ -(c₂ * (1 - δ₂) - μ₁ / 2) * stefanBarrierH3 α β k Tm sr c₁ T s qc t ^ 2 -
        (c₁ ^ 2 * μ₁ / 2) * stefanBarrierH1 α β k Tm sr T s t ^ 2 := by
  intro μ₁ q
  obtain ⟨hsol, _, hqc_cont, _, _, _⟩ := isClosedLoopEventTriggeredStefan_iff.mp hcl
  have ht_pos : 0 < t := (isClosedLoopEventTriggeredStefan_tSeq_nonneg hcl j).trans_lt ht.1
  have hd₁ :=
    (hasDerivAt_stefanBarrierH1_of_continuousOn c₁ hα hβ hk hqc_cont hsol (sr := sr) ht_pos).1
  have hd₃ := hasDerivAt_closedLoop_stefanBarrierH3 hα hβ hk hcl j ht
  refine ⟨_, hasDerivAt_stefanActuatorLyapunov (q := q) hd₁ hd₃, ?_⟩
  have hcomb := (isClosedLoopEventTriggeredStefan_combined_cond_on_Icc hα hβ hk hc₁ hc₂ hδ₁ hδ₂
    hqc₀ hσ₀ hgain hcl j ⟨ht.1.le, ht.2.le⟩).2
  rw [stefanBarrierH2_eq_neg_h3_add α β k Tm sr c₁ T s qc t] at hcomb
  have hμ₁_pos : 0 < μ₁ := combinedMu1_pos hc₁ hc₂ hδ₁ hδ₂.2
  simpa only [q, stefanLyapunovWeightQ_apply] using
    stefanActuatorLyapunov_deriv_le_of_two_mul hc₁ hμ₁_pos hh3_nn hcomb

/-- Inter-event combined Lyapunov dissipation (`\eqref{eq:Vbar-der}`) on $(t_j, t_{j+1})$:
for $\varepsilon \in (0, \varepsilon^*)$, $\bar V$ is differentiable at every
$t \in (t_j, t_{j+1})$ and satisfies
$\dot{\bar V}(t) \le -\bar b \bar V(t) + a \dot s(t) \bar V(t)$. -/
theorem hasDerivAt_closedLoop_stefanCombinedLyapunov_le
    {α β k L Tm sr s₀ qc₀ c₁ c₂ δ₁ δ₂ ε : ℝ} {T₀ : ℝ → ℝ}
    {T : ℝ → ℝ → ℝ} {s qc U : ℝ → ℝ} {tSeq : ℕ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k)
    (hass1 : IsInitialStefanAssum L Tm s₀ T₀)
    (hqc₀ : 0 ≤ qc₀) (hass_sr : IsSetpointAssum α β L Tm s₀ sr T₀)
    (hσ₀ : 0 < stefanInitEnergyDeficit α β k Tm s₀ sr T₀)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hδ₁ : 0 < δ₁) (hδ₂ : δ₂ ∈ Set.Ioo 0 1)
    (hgain : qc₀ / stefanInitEnergyDeficit α β k Tm s₀ sr T₀ ≤ c₁)
    (hε : ε ∈ Set.Ioo 0 (stefanTargetEpsStar α β c₁ sr))
    (hcl : IsClosedLoopEventTriggeredStefan α β k Tm sr s₀ qc₀ c₁ c₂ δ₁ δ₂ T₀ T s qc U tSeq)
    (j : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (tSeq j) (tSeq (j + 1))) :
    let b := stefanTargetDecayB α c₁ sr
    let barB := stefanCombinedDecayBarB b c₁ c₂ δ₂
    let a := stefanTargetGrowthA α β c₁ sr ε
    ∃ dVbar : ℝ,
      HasDerivAt (stefanCombinedLyapunov α β k Tm sr c₁ c₂ δ₁ δ₂ ε T s qc) dVbar t ∧
      dVbar ≤ -barB * stefanCombinedLyapunov α β k Tm sr c₁ c₂ δ₁ δ₂ ε T s qc t +
        a * deriv s t * stefanCombinedLyapunov α β k Tm sr c₁ c₂ δ₁ δ₂ ε T s qc t := by
  intro b barB a
  obtain ⟨hsol, _, hqc_cont, _, _, _⟩ := isClosedLoopEventTriggeredStefan_iff.mp hcl
  obtain ⟨_, _, _, hT₀_ge, _⟩ := isInitialStefanAssum_iff.mp hass1
  have hthm1 := theorem_one_zeno_free_and_safe_with_minDwellTau hc₁ hc₂ hδ₁ hδ₂ hα hβ hk
    hass1 hqc₀ hass_sr hσ₀ hgain hcl
  have ht_pos : 0 < t := (isClosedLoopEventTriggeredStefan_tSeq_nonneg hcl j).trans_lt ht.1
  have hs_bounds := hthm1.2.2.2.2 t ht_pos.le
  have hsr_pos : 0 < sr := hs_bounds.1.trans_le (hs_bounds.2.1.trans hs_bounds.2.2.1)
  have hqc_nn : ∀ τ ≥ 0, 0 ≤ qc τ := fun τ hτ ↦ by
    simpa only [stefanBarrierH2_apply] using (hthm1.2.2.1 τ hτ).2.1
  have hh3_nn : 0 ≤ stefanBarrierH3 α β k Tm sr c₁ T s qc t := (hthm1.2.2.1 t ht_pos.le).2.2
  obtain ⟨dV, hdV, hdV_le⟩ := hasDerivAt_stefanTargetLyapunov_le hα hβ hk hc₁ hsr_pos hε hsol
    hqc_cont hT₀_ge hqc_nn ht_pos hs_bounds.2.2.1
  obtain ⟨dVh, hdVh, hdVh_le⟩ := hasDerivAt_closedLoop_stefanActuatorLyapunov_le hα hβ hk hc₁ hc₂
    hδ₁ hδ₂ hqc₀ hσ₀ hgain hcl j ht hh3_nn
  set p := stefanLyapunovWeightP k sr c₂ δ₂
  refine ⟨dV + p * dVh, ?_, ?_⟩
  · rw [stefanCombinedLyapunov_def]
    exact hdV.add (hdVh.const_mul p)
  · have ha_nn : 0 ≤ a := (stefanTargetGrowthA_pos c₁ sr hα hβ hε.1).le
    have hs'_nn : 0 ≤ deriv s t := hsol.deriv_s_nonneg hα hβ hk hT₀_ge
      (IsPiecewiseContinuousOnIci.of_continuousOn hqc_cont) hqc_nn ht_pos
    have hV_nn : 0 ≤ stefanTargetLyapunov α β Tm sr c₁ ε T s t :=
      stefanTargetLyapunov_nonneg Tm sr c₁ T hα hβ hε.1.le (hsol.s_nonneg ht_pos.le)
    have hμ₁_pos : 0 < combinedMu1 c₁ c₂ δ₁ δ₂ := combinedMu1_pos hc₁ hc₂ hδ₁ hδ₂.2
    have hμ₁_le : combinedMu1 c₁ c₂ δ₁ δ₂ ≤ (1 - δ₂) * c₂ := min_le_right _ _
    have hcomb := combined_lyapunov_dissipation_le b hk hsr_pos hc₁ hc₂ hμ₁_pos hμ₁_le hδ₂.2
      ha_nn hs'_nn hV_nn hdV_le hdVh_le
    simpa only [stefanCombinedLyapunov_apply, barB, p] using hcomb

/-- Global exponential decay $\bar V(t) \le e^{a s_r} \bar V(0) e^{-\bar b t}$ (`Analysis.tex`,
line 138) across all event epochs for $\varepsilon \in (0, \varepsilon^*)$ and $t \ge 0$. -/
theorem closedLoop_stefanCombinedLyapunov_exp_decay
    {α β k L Tm sr s₀ qc₀ c₁ c₂ δ₁ δ₂ ε : ℝ} {T₀ : ℝ → ℝ}
    {T : ℝ → ℝ → ℝ} {s qc U : ℝ → ℝ} {tSeq : ℕ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k)
    (hass1 : IsInitialStefanAssum L Tm s₀ T₀)
    (hqc₀ : 0 ≤ qc₀) (hass_sr : IsSetpointAssum α β L Tm s₀ sr T₀)
    (hσ₀ : 0 < stefanInitEnergyDeficit α β k Tm s₀ sr T₀)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hδ₁ : 0 < δ₁) (hδ₂ : δ₂ ∈ Set.Ioo 0 1)
    (hgain : qc₀ / stefanInitEnergyDeficit α β k Tm s₀ sr T₀ ≤ c₁)
    (hε : ε ∈ Set.Ioo 0 (stefanTargetEpsStar α β c₁ sr))
    (hcl : IsClosedLoopEventTriggeredStefan α β k Tm sr s₀ qc₀ c₁ c₂ δ₁ δ₂ T₀ T s qc U tSeq)
    {t : ℝ} (ht : 0 ≤ t) :
    let b := stefanTargetDecayB α c₁ sr
    let barB := stefanCombinedDecayBarB b c₁ c₂ δ₂
    let a := stefanTargetGrowthA α β c₁ sr ε
    stefanCombinedLyapunov α β k Tm sr c₁ c₂ δ₁ δ₂ ε T s qc t ≤
      Real.exp (a * sr) * stefanCombinedLyapunov α β k Tm sr c₁ c₂ δ₁ δ₂ ε T s qc 0 *
        Real.exp (-barB * t) := by
  intro b barB a
  obtain ⟨hsol, _, hqc_cont, _, _, _⟩ := isClosedLoopEventTriggeredStefan_iff.mp hcl
  obtain ⟨_, hsched, hdiv, _⟩ := isClosedLoopEventTriggeredStefan_schedule_props hα hβ hk
    hc₁ hc₂ hδ₁ hδ₂ hqc₀ hσ₀ hgain hcl
  have hthm1 := theorem_one_zeno_free_and_safe_with_minDwellTau hc₁ hc₂ hδ₁ hδ₂ hα hβ hk
    hass1 hqc₀ hass_sr hσ₀ hgain hcl
  have hs0_bounds := hthm1.2.2.2.2 0 le_rfl
  have hsr_pos : 0 < sr := hs0_bounds.1.trans_le (hs0_bounds.2.1.trans hs0_bounds.2.2.1)
  have hVbar_cont := continuousOn_stefanCombinedLyapunov (sr := sr) (c₁ := c₁) (c₂ := c₂)
    (δ₁ := δ₁) (δ₂ := δ₂) (ε := ε) hsol hqc_cont
  have hVbar0_nn := stefanCombinedLyapunov_nonneg Tm T qc hα hβ hk hsr_pos hc₁ hc₂ hδ₁ hδ₂.2
    hε.1.le (hsol.s_nonneg le_rfl)
  refine exp_decay_of_piecewise_deriv_le_on_schedule_of_le hsched hdiv hVbar_cont
    hsol.continuousOn_s (fun j τ hτ ↦ ?_) (stefanTargetGrowthA_pos c₁ sr hα hβ hε.1).le
    (hsol.s_nonneg le_rfl) hVbar0_nn ht (hthm1.2.2.2.2 t ht).2.2.1
  have hτ_pos : 0 < τ := (hsched.nonneg j).trans_lt hτ.1
  obtain ⟨dVbar, hdVbar, hle⟩ := hasDerivAt_closedLoop_stefanCombinedLyapunov_le hα hβ hk hass1
    hqc₀ hass_sr hσ₀ hc₁ hc₂ hδ₁ hδ₂ hgain hε hcl j hτ
  exact ⟨dVbar, deriv s τ, hdVbar, hsol.deriv_s_eq hτ_pos ▸ hsol.hasDerivAt_s hτ_pos, hle⟩

end CombinedLyapunov

/-! ### 2. Global Exponential Stability, Adiabatic Boundary Regime, and Zinc Benchmark -/

section TheoremTwoAndBenchmark

/-- Canonical closed-loop backstepping coupling parameter
$\varepsilon = \frac{1}{2}\varepsilon^*(\alpha, \beta, c_1, s_r)$, depending solely on
$(\alpha, \beta, c_1, s_r)$ and independent of all initial conditions. -/
noncomputable def stefanClosedLoopCouplingEps (α β c₁ sr : ℝ) : ℝ :=
  stefanTargetEpsStar α β c₁ sr / 2

theorem stefanClosedLoopCouplingEps_def (α β c₁ sr : ℝ) :
    stefanClosedLoopCouplingEps α β c₁ sr = stefanTargetEpsStar α β c₁ sr / 2 := rfl

@[simp, grind =] theorem stefanClosedLoopCouplingEps_apply (α β c₁ sr : ℝ) :
    stefanClosedLoopCouplingEps α β c₁ sr = stefanTargetEpsStar α β c₁ sr / 2 := rfl

/-- Membership $\varepsilon \in (0, \varepsilon^*)$ and underdamped gain bound
$\varepsilon < 2\sqrt{\alpha c_1} / \beta$ for `stefanClosedLoopCouplingEps`. -/
theorem stefanClosedLoopCouplingEps_mem_and_lt {α β c₁ sr : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc₁ : 0 < c₁) (hsr : 0 < sr) :
    stefanClosedLoopCouplingEps α β c₁ sr ∈ Set.Ioo 0 (stefanTargetEpsStar α β c₁ sr) ∧
      stefanClosedLoopCouplingEps α β c₁ sr < 2 * Real.sqrt (α * c₁) / β := by
  have hpos := stefanTargetEpsStar_pos hα hβ hc₁ hsr
  have hmem : stefanClosedLoopCouplingEps α β c₁ sr ∈
      Set.Ioo 0 (stefanTargetEpsStar α β c₁ sr) := by
    rw [stefanClosedLoopCouplingEps_apply]
    exact ⟨half_pos hpos, half_lt_self hpos⟩
  have hlt : stefanClosedLoopCouplingEps α β c₁ sr < 2 * Real.sqrt (α * c₁) / β :=
    (hmem.2.trans_le (stefanTargetEpsStar_le_sqrt_div α β c₁ sr)).trans
      (div_lt_div_of_pos_right (by linarith [Real.sqrt_pos.mpr (mul_pos hα hc₁)]) hβ)
  exact ⟨hmem, hlt⟩

/-- Closed-loop state squared-norm exponential decay rate
$b_{\mathrm{cl}} = \bar b = \min\bigl\{\frac{1}{8}\min\{\alpha / s_r^2, c_1\},
\frac{1}{2} c_2(1 - \delta_2), \frac{1}{2} c_1\bigr\}$, independent of initial conditions. -/
noncomputable def stefanClosedLoopDecayRate (α c₁ c₂ δ₂ sr : ℝ) : ℝ :=
  stefanCombinedDecayBarB (stefanTargetDecayB α c₁ sr) c₁ c₂ δ₂

theorem stefanClosedLoopDecayRate_def (α c₁ c₂ δ₂ sr : ℝ) :
    stefanClosedLoopDecayRate α c₁ c₂ δ₂ sr =
      stefanCombinedDecayBarB (stefanTargetDecayB α c₁ sr) c₁ c₂ δ₂ := rfl

@[simp, grind =] theorem stefanClosedLoopDecayRate_apply (α c₁ c₂ δ₂ sr : ℝ) :
    stefanClosedLoopDecayRate α c₁ c₂ δ₂ sr =
      stefanCombinedDecayBarB (stefanTargetDecayB α c₁ sr) c₁ c₂ δ₂ := rfl

/-- Strict positivity $b_{\mathrm{cl}} > 0$ of `stefanClosedLoopDecayRate` for
$\alpha, c_1, c_2, s_r > 0$ and $\delta_2 < 1$. -/
theorem stefanClosedLoopDecayRate_pos {α c₁ c₂ δ₂ sr : ℝ}
    (hα : 0 < α) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hδ₂ : δ₂ < 1) (hsr : 0 < sr) :
    0 < stefanClosedLoopDecayRate α c₁ c₂ δ₂ sr :=
  stefanCombinedDecayBarB_pos (stefanTargetDecayB_pos hα hc₁ hsr) hc₁ hc₂ hδ₂

/-- Explicit initial-condition-independent closed-loop norm overshoot factor
$M = C_{\mathrm{lower}} e^{a s_r} C_{\mathrm{upper}} > 0$ in
$\Phi(t) \le M \Phi(0) e^{-b_{\mathrm{cl}} t}$. -/
noncomputable def stefanClosedLoopOvershootConst (α β k sr c₁ c₂ δ₁ δ₂ : ℝ) : ℝ :=
  let ε := stefanClosedLoopCouplingEps α β c₁ sr
  let q := stefanLyapunovWeightQ c₁ (combinedMu1 c₁ c₂ δ₁ δ₂)
  let p := stefanLyapunovWeightP k sr c₂ δ₂
  stefanCombinedLowerConst α β sr c₁ ε p q *
    Real.exp (stefanTargetGrowthA α β c₁ sr ε * sr) *
    stefanCombinedUpperConst α β k sr c₁ ε p q

theorem stefanClosedLoopOvershootConst_def (α β k sr c₁ c₂ δ₁ δ₂ : ℝ) :
    stefanClosedLoopOvershootConst α β k sr c₁ c₂ δ₁ δ₂ =
      let ε := stefanClosedLoopCouplingEps α β c₁ sr
      let q := stefanLyapunovWeightQ c₁ (combinedMu1 c₁ c₂ δ₁ δ₂)
      let p := stefanLyapunovWeightP k sr c₂ δ₂
      stefanCombinedLowerConst α β sr c₁ ε p q *
        Real.exp (stefanTargetGrowthA α β c₁ sr ε * sr) *
        stefanCombinedUpperConst α β k sr c₁ ε p q := rfl

@[simp, grind =] theorem stefanClosedLoopOvershootConst_apply (α β k sr c₁ c₂ δ₁ δ₂ : ℝ) :
    stefanClosedLoopOvershootConst α β k sr c₁ c₂ δ₁ δ₂ =
      let ε := stefanClosedLoopCouplingEps α β c₁ sr
      let q := stefanLyapunovWeightQ c₁ (combinedMu1 c₁ c₂ δ₁ δ₂)
      let p := stefanLyapunovWeightP k sr c₂ δ₂
      stefanCombinedLowerConst α β sr c₁ ε p q *
        Real.exp (stefanTargetGrowthA α β c₁ sr ε * sr) *
        stefanCombinedUpperConst α β k sr c₁ ε p q := rfl

/-- Strict positivity $M > 0$ of `stefanClosedLoopOvershootConst` for
$\alpha, \beta, k, s_r, c_1, c_2, \delta_1 > 0$ and $\delta_2 < 1$. -/
theorem stefanClosedLoopOvershootConst_pos {α β k sr c₁ c₂ δ₁ δ₂ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k) (hsr : 0 < sr)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hδ₁ : 0 < δ₁) (hδ₂ : δ₂ < 1) :
    0 < stefanClosedLoopOvershootConst α β k sr c₁ c₂ δ₁ δ₂ := by
  have hε := (stefanClosedLoopCouplingEps_mem_and_lt hα hβ hc₁ hsr).1.1
  have hq := stefanLyapunovWeightQ_pos hc₁ (combinedMu1_pos hc₁ hc₂ hδ₁ hδ₂)
  have hp := stefanLyapunovWeightP_pos hk hsr hc₂ hδ₂
  have hlo := stefanCombinedLowerConst_pos c₁ hα hβ hsr.le hε hp hq
  have hup := stefanCombinedUpperConst_pos k c₁ hα hβ hsr.le hε.le hp.le hq.le
  rw [stefanClosedLoopOvershootConst_apply]
  exact mul_pos (mul_pos hlo (Real.exp_pos _)) hup

private lemma stateNormSq_exp_bound_of_combinedLyapunov_decay
    {α β k Tm s₀ sr c₁ c₂ δ₁ δ₂ : ℝ} {T₀ qc : ℝ → ℝ} {T : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k) (hsr : 0 < sr)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hδ₁ : 0 < δ₁) (hδ₂ : δ₂ ∈ Set.Ioo 0 1)
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ qc T s)
    (hs0_sr : s 0 ≤ sr) {t : ℝ} (ht : 0 ≤ t) (hst_sr : s t ≤ sr)
    (hdec : stefanCombinedLyapunov α β k Tm sr c₁ c₂ δ₁ δ₂
        (stefanClosedLoopCouplingEps α β c₁ sr) T s qc t ≤
      Real.exp (stefanTargetGrowthA α β c₁ sr (stefanClosedLoopCouplingEps α β c₁ sr) * sr) *
        stefanCombinedLyapunov α β k Tm sr c₁ c₂ δ₁ δ₂
          (stefanClosedLoopCouplingEps α β c₁ sr) T s qc 0 *
        Real.exp (-stefanClosedLoopDecayRate α c₁ c₂ δ₂ sr * t)) :
    stefanStateNormSq Tm sr T s qc t ≤
      stefanClosedLoopOvershootConst α β k sr c₁ c₂ δ₁ δ₂ *
        stefanStateNormSq Tm sr T s qc 0 *
        Real.exp (-stefanClosedLoopDecayRate α c₁ c₂ δ₂ sr * t) := by
  set ε := stefanClosedLoopCouplingEps α β c₁ sr
  set q := stefanLyapunovWeightQ c₁ (combinedMu1 c₁ c₂ δ₁ δ₂)
  set p := stefanLyapunovWeightP k sr c₂ δ₂
  obtain ⟨hε_mem, hε_lt⟩ := stefanClosedLoopCouplingEps_mem_and_lt hα hβ hc₁ hsr
  have hq_pos : 0 < q := stefanLyapunovWeightQ_pos hc₁ (combinedMu1_pos hc₁ hc₂ hδ₁ hδ₂.2)
  have hp_pos : 0 < p := stefanLyapunovWeightP_pos hk hsr hc₂ hδ₂.2
  have hT_slice : ∀ τ ≥ 0, ContinuousOn (fun x ↦ T x τ) (Set.Icc 0 (s τ)) := fun τ hτ ↦
    hsol.continuousOn_T.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hτ, hx⟩
  have hlo' : stefanStateNormSq Tm sr T s qc t ≤ stefanCombinedLowerConst α β sr c₁ ε p q *
      stefanCombinedLyapunov α β k Tm sr c₁ c₂ δ₁ δ₂ ε T s qc t := by
    simpa only [stefanCombinedLyapunov_apply, stefanTargetLyapunov_apply, stefanTargetW_apply,
      ε, q, p] using stefanStateNormSq_le_combined_energy k Tm (qc := qc) hα hβ hc₁ hε_mem.1
      hp_pos hq_pos hε_lt (hsol.s_nonneg ht) hst_sr (hT_slice t ht)
  have hup' : stefanCombinedLyapunov α β k Tm sr c₁ c₂ δ₁ δ₂ ε T s qc 0 ≤
      stefanCombinedUpperConst α β k sr c₁ ε p q * stefanStateNormSq Tm sr T s qc 0 := by
    simpa only [stefanCombinedLyapunov_apply, stefanTargetLyapunov_apply, stefanTargetW_apply,
      ε, q, p] using combined_energy_le_stefanStateNormSq k Tm (qc := qc) hα hβ hc₁.le
      hε_mem.1.le hp_pos.le hq_pos.le (hsol.s_nonneg le_rfl) hs0_sr (hT_slice 0 le_rfl)
  have hClo_nn : 0 ≤ stefanCombinedLowerConst α β sr c₁ ε p q :=
    (stefanCombinedLowerConst_pos c₁ hα hβ hsr.le hε_mem.1 hp_pos hq_pos).le
  calc stefanStateNormSq Tm sr T s qc t
      ≤ stefanCombinedLowerConst α β sr c₁ ε p q *
          stefanCombinedLyapunov α β k Tm sr c₁ c₂ δ₁ δ₂ ε T s qc t := hlo'
    _ ≤ stefanCombinedLowerConst α β sr c₁ ε p q *
          (Real.exp (stefanTargetGrowthA α β c₁ sr ε * sr) *
            stefanCombinedLyapunov α β k Tm sr c₁ c₂ δ₁ δ₂ ε T s qc 0 *
            Real.exp (-stefanClosedLoopDecayRate α c₁ c₂ δ₂ sr * t)) :=
        mul_le_mul_of_nonneg_left hdec hClo_nn
    _ ≤ stefanCombinedLowerConst α β sr c₁ ε p q *
          (Real.exp (stefanTargetGrowthA α β c₁ sr ε * sr) *
            (stefanCombinedUpperConst α β k sr c₁ ε p q * stefanStateNormSq Tm sr T s qc 0) *
            Real.exp (-stefanClosedLoopDecayRate α c₁ c₂ δ₂ sr * t)) := by gcongr
    _ = stefanClosedLoopOvershootConst α β k sr c₁ c₂ δ₁ δ₂ *
          stefanStateNormSq Tm sr T s qc 0 *
          Real.exp (-stefanClosedLoopDecayRate α c₁ c₂ δ₂ sr * t) := by
        rw [stefanClosedLoopOvershootConst_apply]; dsimp only [ε, q, p]; ring

/-- **Global exponential stability (explicit constants)** (`\label{thm:nonover}`, `Analysis.tex`,
lines 87–96): under the standing initial/setpoint assumptions, $\sigma_0 > 0$,
$q_{\mathrm{c}, 0} / \sigma_0 \le c_1$, $c_1, c_2, \delta_1 > 0$, and $\delta_2 \in (0, 1)$,
every closed-loop trajectory satisfies $\Phi(t) \le M \Phi(0) e^{-b_{\mathrm{cl}} t}$ for all
$t \ge 0$, with $M > 0$ and $b_{\mathrm{cl}} > 0$ depending only on
$(\alpha, \beta, k, s_r, c_1, c_2, \delta_1, \delta_2)$ and uniform across all safe initial
conditions $(s_0, T_0, q_{\mathrm{c}, 0})$. -/
theorem theorem_two_exponential_stability_explicit
    {α β k L Tm sr s₀ qc₀ c₁ c₂ δ₁ δ₂ : ℝ} {T₀ : ℝ → ℝ}
    {T : ℝ → ℝ → ℝ} {s qc U : ℝ → ℝ} {tSeq : ℕ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k)
    (hass1 : IsInitialStefanAssum L Tm s₀ T₀)
    (hqc₀ : 0 ≤ qc₀) (hass_sr : IsSetpointAssum α β L Tm s₀ sr T₀)
    (hσ₀ : 0 < stefanInitEnergyDeficit α β k Tm s₀ sr T₀)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hδ₁ : 0 < δ₁) (hδ₂ : δ₂ ∈ Set.Ioo 0 1)
    (hgain : qc₀ / stefanInitEnergyDeficit α β k Tm s₀ sr T₀ ≤ c₁)
    (hcl : IsClosedLoopEventTriggeredStefan α β k Tm sr s₀ qc₀ c₁ c₂ δ₁ δ₂ T₀ T s qc U tSeq)
    {t : ℝ} (ht : 0 ≤ t) :
    stefanStateNormSq Tm sr T s qc t ≤
      stefanClosedLoopOvershootConst α β k sr c₁ c₂ δ₁ δ₂ *
        stefanStateNormSq Tm sr T s qc 0 *
        Real.exp (-stefanClosedLoopDecayRate α c₁ c₂ δ₂ sr * t) := by
  have hsol := (isClosedLoopEventTriggeredStefan_iff.mp hcl).1
  have hthm1 := theorem_one_zeno_free_and_safe_with_minDwellTau hc₁ hc₂ hδ₁ hδ₂ hα hβ hk
    hass1 hqc₀ hass_sr hσ₀ hgain hcl
  have hs_t := hthm1.2.2.2.2 t ht
  have hs_0 := hthm1.2.2.2.2 0 le_rfl
  have hsr_pos : 0 < sr := hs_0.1.trans_le (hs_0.2.1.trans hs_0.2.2.1)
  exact stateNormSq_exp_bound_of_combinedLyapunov_decay hα hβ hk hsr_pos hc₁ hc₂ hδ₁ hδ₂ hsol
    hs_0.2.2.1 ht hs_t.2.2.1 (closedLoop_stefanCombinedLyapunov_exp_decay hα hβ hk hass1 hqc₀
      hass_sr hσ₀ hc₁ hc₂ hδ₁ hδ₂ hgain
      (stefanClosedLoopCouplingEps_mem_and_lt hα hβ hc₁ hsr_pos).1 hcl ht)

/-- **Global exponential stability** (`\label{thm:nonover}`, `Analysis.tex`, lines 87–96): for any
plant parameters $\alpha, \beta, k > 0$, domain length $L$, melting temperature $T_{\mathrm{m}}$,
setpoint $s_r > 0$, and controller gains $c_1, c_2, \delta_1 > 0$, $\delta_2 \in (0, 1)$, there
exist positive constants $M > 0$ and $b > 0$ **uniform over all initial conditions** $(s_0, T_0,
q_{\mathrm{c}, 0})$ in the safe set such that every closed-loop solution satisfies
$\Phi(t) \le M \Phi(0) e^{-b t}$ for all $t \ge 0$. -/
theorem theorem_two_exponential_stability
    {α β k : ℝ} (L Tm : ℝ) {sr c₁ c₂ δ₁ δ₂ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k) (hsr : 0 < sr)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hδ₁ : 0 < δ₁) (hδ₂ : δ₂ ∈ Set.Ioo 0 1) :
    ∃ M > 0, ∃ b > 0,
      ∀ {s₀ qc₀ : ℝ} {T₀ : ℝ → ℝ} {T : ℝ → ℝ → ℝ} {s qc U : ℝ → ℝ} {tSeq : ℕ → ℝ},
        IsInitialStefanAssum L Tm s₀ T₀ →
        0 ≤ qc₀ →
        IsSetpointAssum α β L Tm s₀ sr T₀ →
        0 < stefanInitEnergyDeficit α β k Tm s₀ sr T₀ →
        qc₀ / stefanInitEnergyDeficit α β k Tm s₀ sr T₀ ≤ c₁ →
        IsClosedLoopEventTriggeredStefan α β k Tm sr s₀ qc₀ c₁ c₂ δ₁ δ₂ T₀ T s qc U tSeq →
        ∀ t ≥ 0,
          stefanStateNormSq Tm sr T s qc t ≤
            M * stefanStateNormSq Tm sr T s qc 0 * Real.exp (-b * t) :=
  ⟨stefanClosedLoopOvershootConst α β k sr c₁ c₂ δ₁ δ₂,
    stefanClosedLoopOvershootConst_pos hα hβ hk hsr hc₁ hc₂ hδ₁ hδ₂.2,
    stefanClosedLoopDecayRate α c₁ c₂ δ₂ sr,
    stefanClosedLoopDecayRate_pos hα hc₁ hc₂ hδ₂.2 hsr,
    fun hass1 hqc₀ hass_sr hσ₀ hgain hcl _ ht ↦
      theorem_two_exponential_stability_explicit hα hβ hk hass1 hqc₀ hass_sr hσ₀
        hc₁ hc₂ hδ₁ hδ₂ hgain hcl ht⟩

private lemma tendsto_equilibrium_of_stateNormSq_exp_bound
    {Tm sr M b : ℝ} {T : ℝ → ℝ → ℝ} {s qc : ℝ → ℝ}
    (hb : 0 < b) (hs_nn : ∀ t ≥ 0, 0 ≤ s t)
    (hbound : ∀ t ≥ 0, stefanStateNormSq Tm sr T s qc t ≤
      M * stefanStateNormSq Tm sr T s qc 0 * Real.exp (-b * t)) :
    Filter.Tendsto (stefanStateNormSq Tm sr T s qc) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun t ↦ ∫ x in (0 : ℝ)..(s t), (T x t - Tm) ^ 2) Filter.atTop (nhds 0) ∧
    Filter.Tendsto s Filter.atTop (nhds sr) ∧
    Filter.Tendsto qc Filter.atTop (nhds 0) := by
  have hexp_zero : Filter.Tendsto (fun t : ℝ ↦ M * stefanStateNormSq Tm sr T s qc 0 *
      Real.exp (-b * t)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun t : ℝ ↦ -b * t) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos hb) Filter.tendsto_id
    simpa only [mul_zero, Function.comp_apply] using
      (Real.tendsto_exp_atBot.comp h1).const_mul (M * stefanStateNormSq Tm sr T s qc 0)
  have hΦ_tend : Filter.Tendsto (stefanStateNormSq Tm sr T s qc) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
      exact stefanStateNormSq_nonneg Tm sr T qc (hs_nn t ht)
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
      exact hbound t ht
  have hint_tend : Filter.Tendsto (fun t ↦ ∫ x in (0 : ℝ)..(s t), (T x t - Tm) ^ 2)
      Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hΦ_tend ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
      exact intervalIntegral.integral_nonneg (hs_nn t ht) fun _ _ ↦ sq_nonneg _
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t _
      rw [stefanStateNormSq_apply]
      linarith [sq_nonneg (s t - sr), sq_nonneg (qc t)]
  have hs_sq_tend : Filter.Tendsto (fun t ↦ (s t - sr) ^ 2) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hΦ_tend
      (Eventually.of_forall fun t ↦ sq_nonneg _) ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    rw [stefanStateNormSq_apply]
    linarith [intervalIntegral.integral_nonneg (μ := volume) (hs_nn t ht)
      fun x _ ↦ sq_nonneg (T x t - Tm), sq_nonneg (qc t)]
  have hqc_sq_tend : Filter.Tendsto (fun t ↦ qc t ^ 2) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hΦ_tend
      (Eventually.of_forall fun t ↦ sq_nonneg _) ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    rw [stefanStateNormSq_apply]
    linarith [intervalIntegral.integral_nonneg (μ := volume) (hs_nn t ht)
      fun x _ ↦ sq_nonneg (T x t - Tm), sq_nonneg (s t - sr)]
  have hs_sub : Filter.Tendsto (fun t ↦ s t - sr) Filter.atTop (nhds 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hs_sq_tend
    rw [Real.sqrt_zero] at hsqrt
    have habs : Filter.Tendsto (fun t ↦ |s t - sr|) Filter.atTop (nhds 0) :=
      hsqrt.congr fun t ↦ Real.sqrt_sq_eq_abs (s t - sr)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (habs.congr fun t ↦ (Real.norm_eq_abs _).symm)
  have hs_tend : Filter.Tendsto s Filter.atTop (nhds sr) := by
    simpa only [zero_add, sub_add_cancel] using hs_sub.add_const sr
  have hqc_tend : Filter.Tendsto qc Filter.atTop (nhds 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hqc_sq_tend
    rw [Real.sqrt_zero] at hsqrt
    have habs : Filter.Tendsto (fun t ↦ |qc t|) Filter.atTop (nhds 0) :=
      hsqrt.congr fun t ↦ Real.sqrt_sq_eq_abs (qc t)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (habs.congr fun t ↦ (Real.norm_eq_abs _).symm)
  exact ⟨hΦ_tend, hint_tend, hs_tend, hqc_tend⟩

/-- Asymptotic convergence to the melting-setpoint equilibrium $(T \equiv T_{\mathrm{m}}, s = s_r,
q_{\mathrm{c}} = 0)$ as $t \to +\infty$ along any closed-loop trajectory: $\Phi(t) \to 0$,
$\int_0^{s(t)} (T(x, t) - T_{\mathrm{m}})^2\,\mathrm{d}x \to 0$, $s(t) \to s_r$, and
$q_{\mathrm{c}}(t) \to 0$. -/
theorem closedLoop_tendsto_equilibrium
    {α β k L Tm sr s₀ qc₀ c₁ c₂ δ₁ δ₂ : ℝ} {T₀ : ℝ → ℝ}
    {T : ℝ → ℝ → ℝ} {s qc U : ℝ → ℝ} {tSeq : ℕ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k)
    (hass1 : IsInitialStefanAssum L Tm s₀ T₀)
    (hqc₀ : 0 ≤ qc₀) (hass_sr : IsSetpointAssum α β L Tm s₀ sr T₀)
    (hσ₀ : 0 < stefanInitEnergyDeficit α β k Tm s₀ sr T₀)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hδ₁ : 0 < δ₁) (hδ₂ : δ₂ ∈ Set.Ioo 0 1)
    (hgain : qc₀ / stefanInitEnergyDeficit α β k Tm s₀ sr T₀ ≤ c₁)
    (hcl : IsClosedLoopEventTriggeredStefan α β k Tm sr s₀ qc₀ c₁ c₂ δ₁ δ₂ T₀ T s qc U tSeq) :
    Filter.Tendsto (stefanStateNormSq Tm sr T s qc) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun t ↦ ∫ x in (0 : ℝ)..(s t), (T x t - Tm) ^ 2) Filter.atTop (nhds 0) ∧
    Filter.Tendsto s Filter.atTop (nhds sr) ∧
    Filter.Tendsto qc Filter.atTop (nhds 0) := by
  have hsol := (isClosedLoopEventTriggeredStefan_iff.mp hcl).1
  have hthm1 := theorem_one_zeno_free_and_safe_with_minDwellTau hc₁ hc₂ hδ₁ hδ₂ hα hβ hk
    hass1 hqc₀ hass_sr hσ₀ hgain hcl
  have hs0 := hthm1.2.2.2.2 0 le_rfl
  have hsr_pos : 0 < sr := hs0.1.trans_le (hs0.2.1.trans hs0.2.2.1)
  exact tendsto_equilibrium_of_stateNormSq_exp_bound
    (stefanClosedLoopDecayRate_pos hα hc₁ hc₂ hδ₂.2 hsr_pos)
    (fun t ht ↦ hsol.s_nonneg ht)
    (fun t ht ↦ theorem_two_exponential_stability_explicit hα hβ hk hass1 hqc₀ hass_sr hσ₀
      hc₁ hc₂ hδ₁ hδ₂ hgain hcl ht)

/-- **Unified closed-loop well-posedness, safety, non-Zeno dwell-time, and global exponential
stability**: under the standing initial/setpoint assumptions, $\sigma_0 > 0$,
$q_{\mathrm{c}, 0} / \sigma_0 \le c_1$, $c_1, c_2, \delta_1 > 0$, and $\delta_2 \in (0, 1)$, there
exists a unique global closed-loop classical Stefan PDE-actuator trajectory $(T, s, q_{\mathrm{c}},
U, t_{\mathrm{seq}})$ satisfying uniform dwell time $\tau > 0$, non-Zeno divergence, CBF
nonnegativity, liquid superheating, non-overshooting domain validity, and global exponential decay
$\Phi(t) \le M \Phi(0) e^{-b_{\mathrm{cl}} t} \to 0$. -/
theorem exists_closedLoop_safe_zeno_free_and_exponentially_stable
    {α β k L Tm sr s₀ qc₀ c₁ c₂ δ₁ δ₂ : ℝ} {T₀ : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k)
    (hass1 : IsInitialStefanAssum L Tm s₀ T₀)
    (hqc₀ : 0 ≤ qc₀) (hass_sr : IsSetpointAssum α β L Tm s₀ sr T₀)
    (hσ₀ : 0 < stefanInitEnergyDeficit α β k Tm s₀ sr T₀)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hδ₁ : 0 < δ₁) (hδ₂ : δ₂ ∈ Set.Ioo 0 1)
    (hgain : qc₀ / stefanInitEnergyDeficit α β k Tm s₀ sr T₀ ≤ c₁) :
    ∃ (T : ℝ → ℝ → ℝ) (s qc U : ℝ → ℝ) (tSeq : ℕ → ℝ),
      IsClosedLoopEventTriggeredStefan α β k Tm sr s₀ qc₀ c₁ c₂ δ₁ δ₂ T₀ T s qc U tSeq ∧
      (∀ (T' : ℝ → ℝ → ℝ) (s' qc' U' : ℝ → ℝ) (tSeq' : ℕ → ℝ),
        IsClosedLoopEventTriggeredStefan α β k Tm sr s₀ qc₀ c₁ c₂ δ₁ δ₂ T₀ T' s' qc' U' tSeq' →
        tSeq' = tSeq ∧ Set.EqOn qc' qc (Set.Ici 0) ∧ Set.EqOn U' U (Set.Ici 0) ∧
          Set.EqOn s' s (Set.Ici 0) ∧
          ∀ t ≥ 0, Set.EqOn (fun x ↦ T' x t) (fun x ↦ T x t) (Set.Icc 0 (s t))) ∧
      (∀ j : ℕ, minDwellTau c₁ c₂ δ₁ δ₂ ≤ tSeq (j + 1) - tSeq j) ∧
      ¬ PaperLib.Dynamics.IsZenoSchedule tSeq ∧
      (∀ t ≥ 0, 0 ≤ stefanBarrierH1 α β k Tm sr T s t ∧
        0 ≤ stefanBarrierH2 qc t ∧ 0 ≤ stefanBarrierH3 α β k Tm sr c₁ T s qc t) ∧
      (∀ t ≥ 0, ∀ x ∈ Set.Ioo 0 (s t), 0 ≤ stefanTempOffset Tm T x t) ∧
      (∀ t ≥ 0, 0 < s₀ ∧ s₀ ≤ s t ∧ s t ≤ sr ∧ s t < L) ∧
      (∀ t ≥ 0, stefanStateNormSq Tm sr T s qc t ≤
        stefanClosedLoopOvershootConst α β k sr c₁ c₂ δ₁ δ₂ *
          stefanStateNormSq Tm sr T s qc 0 *
          Real.exp (-stefanClosedLoopDecayRate α c₁ c₂ δ₂ sr * t)) ∧
      Filter.Tendsto (stefanStateNormSq Tm sr T s qc) Filter.atTop (nhds 0) ∧
      Filter.Tendsto s Filter.atTop (nhds sr) ∧
      Filter.Tendsto qc Filter.atTop (nhds 0) := by
  obtain ⟨T, s, qc, U, tSeq, hcl, hdwell, hnzeno, hbar, htemp, hs_dom⟩ :=
    exists_closedLoop_zeno_free_and_safe hα hβ hk hass1 hqc₀ hass_sr hσ₀ hc₁ hc₂ hδ₁ hδ₂ hgain
  have hconv := closedLoop_tendsto_equilibrium hα hβ hk hass1 hqc₀ hass_sr hσ₀
    hc₁ hc₂ hδ₁ hδ₂ hgain hcl
  refine ⟨T, s, qc, U, tSeq, hcl, fun T' s' qc' U' tSeq' hcl' ↦ ?_, hdwell, hnzeno, hbar, htemp,
    hs_dom, fun t ht ↦ theorem_two_exponential_stability_explicit hα hβ hk hass1 hqc₀ hass_sr hσ₀
      hc₁ hc₂ hδ₁ hδ₂ hgain hcl ht, hconv.1, hconv.2.2.1, hconv.2.2.2⟩
  obtain ⟨ht_eq, hqc_eq, hU_eq, hs_eq, hT_eq⟩ := isClosedLoopEventTriggeredStefan_unique
    hα hβ hk hass1 hqc₀ hσ₀ hc₁ hc₂ hδ₁ hδ₂ hgain hcl hcl'
  exact ⟨ht_eq.symm, hqc_eq.symm, hU_eq.symm, hs_eq.symm, fun t ht ↦ (hT_eq t ht).symm⟩

/-- **Adiabatic single-hold boundary regime ($\sigma_0 = 0$)**: at the boundary of `IsSetpointAssum`
where $\sigma_0 = 0$ and the division-free initial barrier condition
$h_3(0) = -q_{\mathrm{c}, 0} + c_1 \sigma_0 \ge 0$ holds, $q_{\mathrm{c}, 0} = 0$, the triggering
violation set $\mathcal{S}(0)$ is empty (so $U(t) \equiv U^*(0) = 0$ and $q_{\mathrm{c}}(t) \equiv
0$ hold forever on $[0, \infty)$ without generating any further event), and the unique classical
Stefan PDE solution $(T, s)$ with insulated left boundary $q_{\mathrm{c}} \equiv 0$ satisfies all
safety constraints and the **exact same** global exponential stability bound
$\Phi(t) \le M \Phi(0) e^{-b_{\mathrm{cl}} t} \to 0$. -/
theorem adiabatic_boundary_sigma_zero_safe_and_exponentially_stable
    {α β k L Tm sr s₀ qc₀ c₁ c₂ δ₁ δ₂ : ℝ} {T₀ : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k)
    (hass1 : IsInitialStefanAssum L Tm s₀ T₀)
    (hqc₀ : 0 ≤ qc₀) (hass_sr : IsSetpointAssum α β L Tm s₀ sr T₀)
    (hσ₀_zero : stefanInitEnergyDeficit α β k Tm s₀ sr T₀ = 0)
    (hh3₀ : 0 ≤ -qc₀ + c₁ * stefanInitEnergyDeficit α β k Tm s₀ sr T₀)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hδ₁ : 0 < δ₁) (hδ₂ : δ₂ ∈ Set.Ioo 0 1) :
    qc₀ = 0 ∧
    combinedTriggerSet c₁ c₂ δ₁ δ₂ (zohStepFlux c₁ c₂ 0 0 0) (zohStepH3 c₁ c₂ 0 0 0)
      (zohStepUStar c₁ c₂ 0 0 0) 0 = ∅ ∧
    ∃ (T : ℝ → ℝ → ℝ) (s : ℝ → ℝ),
      IsOnePhaseStefanSolution α β k Tm s₀ T₀ (fun _ ↦ 0) T s ∧
      (∀ t ≥ 0, stefanBarrierH1 α β k Tm sr T s t = 0 ∧
        stefanBarrierH3 α β k Tm sr c₁ T s (fun _ ↦ 0) t = 0 ∧
        nominalSafeControl α β k Tm sr c₁ c₂ T s (fun _ ↦ 0) t = 0) ∧
      (∀ t ≥ 0, ∀ x ∈ Set.Ioo 0 (s t), 0 ≤ stefanTempOffset Tm T x t) ∧
      (∀ t ≥ 0, 0 < s₀ ∧ s₀ ≤ s t ∧ s t ≤ sr ∧ s t < L) ∧
      (∀ t ≥ 0, stefanStateNormSq Tm sr T s (fun _ ↦ 0) t ≤
        stefanClosedLoopOvershootConst α β k sr c₁ c₂ δ₁ δ₂ *
          stefanStateNormSq Tm sr T s (fun _ ↦ 0) 0 *
          Real.exp (-stefanClosedLoopDecayRate α c₁ c₂ δ₂ sr * t)) ∧
      Filter.Tendsto (stefanStateNormSq Tm sr T s (fun _ ↦ 0)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto s Filter.atTop (nhds sr) := by
  have hqc₀_eq : qc₀ = 0 := by rw [hσ₀_zero, mul_zero, add_zero] at hh3₀; linarith
  have htrig_empty : combinedTriggerSet c₁ c₂ δ₁ δ₂ (zohStepFlux c₁ c₂ 0 0 0)
      (zohStepH3 c₁ c₂ 0 0 0) (zohStepUStar c₁ c₂ 0 0 0) 0 = ∅ := by
    ext t
    simp [mem_combinedTriggerSet_iff, zohInputError_apply, zohStepUStar_apply, zohStepH3_apply,
      zohStepFlux_apply, zohStepSigma_apply, nominalControlVal_apply]
  obtain ⟨hs₀, _, hT₀_reg, hT₀_ge, hT₀_bc⟩ := isInitialStefanAssum_iff.mp hass1
  have hsrL : sr < L := (isSetpointAssum_iff.mp hass_sr).2
  obtain ⟨T, s, hsol, _, _, _, _, _, _, _⟩ :=
    exists_isOnePhaseStefanSolution_of_continuousOn (Q := 0) (q := fun _ ↦ 0)
      hα hβ hk hs₀ hT₀_reg hT₀_ge hT₀_bc continuousOn_const (fun _ _ ↦ ⟨le_rfl, le_rfl⟩)
  have hh1_zero : ∀ t ≥ 0, stefanBarrierH1 α β k Tm sr T s t = 0 := fun t ht ↦ by
    have hbal := stefanBarrierH1_sub_zero_eq_neg_integral hα hβ hk (sr := sr)
      (isPiecewiseContinuousOnIci_const 0) hsol ht
    rw [hσ₀_zero, sub_zero, intervalIntegral.integral_zero, neg_zero] at hbal
    exact hbal
  have hh3_zero : ∀ t ≥ 0, stefanBarrierH3 α β k Tm sr c₁ T s (fun _ ↦ 0) t = 0 := fun t ht ↦ by
    rw [stefanBarrierH3_apply, ← stefanBarrierH1_apply, hh1_zero t ht]; ring
  have hnom_zero : ∀ t ≥ 0, nominalSafeControl α β k Tm sr c₁ c₂ T s (fun _ ↦ 0) t = 0 :=
    fun t ht ↦ by rw [nominalSafeControl_apply, stefanBarrierH2_apply, hh3_zero t ht]; ring
  have hL2 := lemma_two_overshoot_barriers hα hβ hk hass1 (isPiecewiseContinuousOnIci_const 0)
    hsol (fun t ht ↦ (hh1_zero t ht).ge) (fun _ _ ↦ le_rfl)
  have hs_dom : ∀ t ≥ 0, 0 < s₀ ∧ s₀ ≤ s t ∧ s t ≤ sr ∧ s t < L := fun t ht ↦
    ⟨(hL2.2.2 t ht).1, (hL2.2.2 t ht).2.1, (hL2.2.2 t ht).2.2, (hL2.2.2 t ht).2.2.trans_lt hsrL⟩
  have hsr_pos : 0 < sr := hs₀.trans_le ((hs_dom 0 le_rfl).2.1.trans (hs_dom 0 le_rfl).2.2.1)
  set ε := stefanClosedLoopCouplingEps α β c₁ sr
  set q := stefanLyapunovWeightQ c₁ (combinedMu1 c₁ c₂ δ₁ δ₂)
  set p := stefanLyapunovWeightP k sr c₂ δ₂
  obtain ⟨hε_mem, hε_lt⟩ := stefanClosedLoopCouplingEps_mem_and_lt hα hβ hc₁ hsr_pos
  have hq_pos : 0 < q := stefanLyapunovWeightQ_pos hc₁ (combinedMu1_pos hc₁ hc₂ hδ₁ hδ₂.2)
  have hp_pos : 0 < p := stefanLyapunovWeightP_pos hk hsr_pos hc₂ hδ₂.2
  have hV_eq_Vbar : ∀ t ≥ 0, stefanCombinedLyapunov α β k Tm sr c₁ c₂ δ₁ δ₂ ε T s
      (fun _ ↦ 0) t = stefanTargetLyapunov α β Tm sr c₁ ε T s t := fun t ht ↦ by
    rw [stefanCombinedLyapunov_apply, stefanActuatorLyapunov_apply, hh1_zero t ht, hh3_zero t ht]
    ring
  have hV_dec : ∀ t ≥ 0, stefanCombinedLyapunov α β k Tm sr c₁ c₂ δ₁ δ₂ ε T s (fun _ ↦ 0) t ≤
      Real.exp (stefanTargetGrowthA α β c₁ sr ε * sr) *
        stefanCombinedLyapunov α β k Tm sr c₁ c₂ δ₁ δ₂ ε T s (fun _ ↦ 0) 0 *
        Real.exp (-stefanClosedLoopDecayRate α c₁ c₂ δ₂ sr * t) := fun t ht ↦ by
    rw [hV_eq_Vbar t ht, hV_eq_Vbar 0 le_rfl]
    refine exp_decay_of_deriv_le_on_Ioi_of_le (continuousOn_stefanTargetLyapunov hsol)
      hsol.continuousOn_s (fun τ hτ ↦ ?_) (stefanTargetGrowthA_pos c₁ sr hα hβ hε_mem.1).le
      (hsol.s_nonneg le_rfl) (stefanTargetLyapunov_nonneg Tm sr c₁ T hα hβ hε_mem.1.le
        (hsol.s_nonneg le_rfl)) ht (hs_dom t ht).2.2.1
    obtain ⟨dV, hdV, hdV_le⟩ := hasDerivAt_stefanTargetLyapunov_le hα hβ hk hc₁ hsr_pos hε_mem
      hsol continuousOn_const hT₀_ge (fun _ _ ↦ le_rfl) hτ (hs_dom τ hτ.le).2.2.1
    rw [hh3_zero τ hτ.le] at hdV_le
    have hbarB_le : stefanClosedLoopDecayRate α c₁ c₂ δ₂ sr ≤ stefanTargetDecayB α c₁ sr := by
      rw [stefanClosedLoopDecayRate_apply, stefanCombinedDecayBarB_apply]; exact min_le_left _ _
    have hV_nn := stefanTargetLyapunov_nonneg Tm sr c₁ T hα hβ hε_mem.1.le (hsol.s_nonneg hτ.le)
    refine ⟨dV, deriv s τ, hdV, hsol.deriv_s_eq hτ ▸ hsol.hasDerivAt_s hτ, ?_⟩
    nlinarith
  have hΦ_bound : ∀ t ≥ 0, stefanStateNormSq Tm sr T s (fun _ ↦ 0) t ≤
      stefanClosedLoopOvershootConst α β k sr c₁ c₂ δ₁ δ₂ *
        stefanStateNormSq Tm sr T s (fun _ ↦ 0) 0 *
        Real.exp (-stefanClosedLoopDecayRate α c₁ c₂ δ₂ sr * t) := fun t ht ↦
    stateNormSq_exp_bound_of_combinedLyapunov_decay hα hβ hk hsr_pos hc₁ hc₂ hδ₁ hδ₂ hsol
      (hs_dom 0 le_rfl).2.2.1 ht (hs_dom t ht).2.2.1 (hV_dec t ht)
  have hconv := tendsto_equilibrium_of_stateNormSq_exp_bound
    (stefanClosedLoopDecayRate_pos hα hc₁ hc₂ hδ₂.2 hsr_pos)
    (fun t ht ↦ hsol.s_nonneg ht) hΦ_bound
  exact ⟨hqc₀_eq, htrig_empty, T, s, hsol, fun t ht ↦ ⟨hh1_zero t ht, hh3_zero t ht,
    hnom_zero t ht⟩, hL2.1, hs_dom, hΦ_bound, hconv.1, hconv.2.2.1⟩

/-- **Concrete intended-domain closed-loop instantiation on the zinc solidification benchmark**
($s_0 = 5$, $\bar T = 1$, $T_{\mathrm{m}} = 420$, $s_r = 30$, $L = 50$, $\delta_1 = 10$,
$c_1 = 3.2 \times 10^{-3}$, $c_2 = 5 \times 10^{-3}$, $q_{\mathrm{c}, 0} = 0$, and both gain
choices $\delta_2 \in \{0.3, 0.7\}$): for any $\alpha, \beta, k > 0$ with $\beta < 10 \alpha$, a
unique non-degenerate ($\Phi(0) > 0$) global closed-loop classical Stefan PDE-actuator solution
exists and satisfies uniform dwell time $\tau > 0$, non-Zeno divergence, CBF nonnegativity,
liquid superheating $T(x, t) \ge 420$, non-overshooting $5 \le s(t) \le 30 < 50$, and exponential
convergence $\Phi(t) \to 0$, $s(t) \to 30$, $q_{\mathrm{c}}(t) \to 0$. -/
theorem section_five_zinc_closedLoop_safe_and_exponentially_stable
    {α β k δ₂ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k) (hβα : β < 10 * α)
    (hδ₂_choice : δ₂ = 3 / 10 ∨ δ₂ = 7 / 10) :
    let T₀ := stefanLinearInitTemp 1 420 5
    ∃ (τ M b : ℝ) (T : ℝ → ℝ → ℝ) (s qc U : ℝ → ℝ) (tSeq : ℕ → ℝ),
      0 < τ ∧ 0 < M ∧ 0 < b ∧
      IsClosedLoopEventTriggeredStefan α β k 420 30 5 0 (32 / 10000) (5 / 1000) 10 δ₂
        T₀ T s qc U tSeq ∧
      0 < stefanStateNormSq 420 30 T s qc 0 ∧
      (∀ j : ℕ, τ ≤ tSeq (j + 1) - tSeq j) ∧
      ¬ PaperLib.Dynamics.IsZenoSchedule tSeq ∧
      (∀ t ≥ 0, 0 ≤ stefanBarrierH1 α β k 420 30 T s t ∧
        0 ≤ stefanBarrierH2 qc t ∧ 0 ≤ stefanBarrierH3 α β k 420 30 (32 / 10000) T s qc t) ∧
      (∀ t ≥ 0, ∀ x ∈ Set.Ioo 0 (s t), 420 ≤ T x t) ∧
      (∀ t ≥ 0, 5 ≤ s t ∧ s t ≤ 30 ∧ s t < 50) ∧
      (∀ t ≥ 0, stefanStateNormSq 420 30 T s qc t ≤
        M * stefanStateNormSq 420 30 T s qc 0 * Real.exp (-b * t)) ∧
      Filter.Tendsto (stefanStateNormSq 420 30 T s qc) Filter.atTop (nhds 0) ∧
      Filter.Tendsto s Filter.atTop (nhds 30) ∧
      Filter.Tendsto qc Filter.atTop (nhds 0) := by
  intro T₀
  obtain ⟨hass1, _, hass_sr, hσ₀, hgain, h3, h7, hΦ0_pos⟩ :=
    section_five_zinc_simulation_assumptions hα hβ hk hβα
  have hδ₂ : δ₂ ∈ Set.Ioo 0 1 := by rcases hδ₂_choice with rfl | rfl <;> assumption
  have hc₁ : (0 : ℝ) < 32 / 10000 := by norm_num
  have hc₂ : (0 : ℝ) < 5 / 1000 := by norm_num
  have hδ₁ : (0 : ℝ) < 10 := by norm_num
  have hsr : (0 : ℝ) < 30 := by norm_num
  obtain ⟨T, s, qc, U, tSeq, hcl, _, hdwell, hnzeno, hbar, htemp, hs_dom, hexp, hΦ_t, hs_t,
      hqc_t⟩ :=
    exists_closedLoop_safe_zeno_free_and_exponentially_stable hα hβ hk hass1 le_rfl hass_sr hσ₀
      hc₁ hc₂ hδ₁ hδ₂ hgain
  have hsol_iff := isClosedLoopEventTriggeredStefan_iff.mp hcl
  have hΦ0_eq := stefanStateNormSq_zero_eq (sr := 30) hsol_iff.1 hsol_iff.2.1
  refine ⟨minDwellTau (32 / 10000) (5 / 1000) 10 δ₂,
    stefanClosedLoopOvershootConst α β k 30 (32 / 10000) (5 / 1000) 10 δ₂,
    stefanClosedLoopDecayRate α (32 / 10000) (5 / 1000) δ₂ 30,
    T, s, qc, U, tSeq,
    minDwellTau_pos hc₁ hc₂ hδ₁ hδ₂,
    stefanClosedLoopOvershootConst_pos hα hβ hk hsr hc₁ hc₂ hδ₁ hδ₂.2,
    stefanClosedLoopDecayRate_pos hα hc₁ hc₂ hδ₂.2 hsr,
    hcl, hΦ0_eq.symm ▸ hΦ0_pos, hdwell, hnzeno, hbar,
    fun t ht x hx ↦ sub_nonneg.mp (htemp t ht x hx),
    fun t ht ↦ ⟨(hs_dom t ht).2.1, (hs_dom t ht).2.2.1, (hs_dom t ht).2.2.2⟩,
    hexp, hΦ_t, hs_t, hqc_t⟩

end TheoremTwoAndBenchmark

end Papers.arxiv_2210_01454
