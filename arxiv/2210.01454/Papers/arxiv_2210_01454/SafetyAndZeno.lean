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
public import PaperLib.Analysis.PDE.OnePhaseStefan.MaximumPrinciple
public import PaperLib.Analysis.PDE.OnePhaseStefan.WellPosedness
public import Papers.arxiv_2210_01454.ClosedLoopSchedule

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Closed-Loop Safety, Positivity, Global Well-Posedness, and Non-Zeno Dwell Time

Formalizes the PDE-coupled safety and non-Zeno analysis from Sections II, III-A/B, and IV-A of
Koga, Demir, and Krstic (`arXiv:2210.01454v1`) on the genuine one-phase Stefan free-boundary PDE:

1. **Section II Lemma 1 (`lemma_one_stefan_wellPosed`)**: Global classical existence and
   physical-domain uniqueness for bounded piecewise continuous nonnegative fluxes $q_{\mathrm{c}}$,
   with liquid superheating $T(x, t) \ge T_{\mathrm{m}}$ (`\eqref{temp-valid}`) and nonnegative
   interface velocity $\dot s(t) \ge 0$ (`\eqref{eq:sdot-pos}`).
2. **Section II Lemma 2 (`lemma_two_overshoot_barriers`, `lemma_two_interface_valid`)**: Nonnegative
   CBFs $h_1(t) \ge 0$ and $h_2(t) \ge 0$ imply superheating $h(x, t) \ge 0$ (`\eqref{eq:hxt-pos}`),
   non-overshooting bounds $0 < s_0 \le s(t) \le s_r$ (`\eqref{eq:s-ineq}`), and domain validity
   $0 < s(t) < L$ (`\eqref{int-valid}`).
3. **PDE-coupled CBF identity (`\eqref{eq:doth1-h3}`)**: Integral and differential energy-deficit
   identities $\dot h_1(t) = -c_1 h_1(t) + h_3(t) = -h_2(t)$ along classical Stefan solutions, plus
   forward invariance of $h_1 \ge 0$ from $h_3 \ge 0$.
4. **Closed-loop event-triggered Stefan PDE-actuator system (`IsClosedLoopEventTriggeredStefan`)**:
   Causal Zero-Order Hold (ZOH) coupled PDE-actuator-triggering predicate, agreement of true PDE
   barriers with `zohStep*` on every $[t_j, t_{j+1}]$, satisfaction of `\eqref{eq:cond-safe-stable}`
   by the actual PDE barriers, global closed-loop existence
   (`exists_isClosedLoopEventTriggeredStefan`), and trajectory uniqueness
   (`isClosedLoopEventTriggeredStefan_unique`).
5. **Section IV-A Theorem 1 (`theorem_one_zeno_free_and_safe`) and $\delta_1 = 0$ PDE witness**:
   Initial-condition-independent uniform dwell-time bound $\tau > 0$, non-Zeno divergence, CBF
   nonnegativity $h_1, h_2, h_3 \ge 0$, liquid superheating, and non-overshooting interface bounds
   (`theorem_one_zeno_free_and_safe`, `theorem_one_zeno_free_and_safe_with_minDwellTau`,
   `exists_closedLoop_zeno_free_and_safe`), paired with the genuine-PDE $\delta_1 = 0$ immediate
   triggering counterexample (`theorem_one_counterexample_delta1_zero`).

## Main declarations

* `lemma_one_stefan_wellPosed`, `lemma_two_overshoot_barriers`, `lemma_two_interface_valid`.
* `stefanBarrierH1_sub_zero_eq_neg_integral`, `hasDerivWithinAt_stefanBarrierH1_of_continuousOn`,
  `hasDerivAt_stefanBarrierH1_of_continuousOn`, `stefanBarrierH1_nonneg_of_h3_nonneg`.
* `IsClosedLoopEventTriggeredStefan`, `isClosedLoopEventTriggeredStefan_def`,
  `isClosedLoopEventTriggeredStefan_iff`, `isClosedLoopEventTriggeredStefan_tSeq_nonneg`,
  `isClosedLoopEventTriggeredStefan_agree_zohStep_on_Icc`,
  `isClosedLoopEventTriggeredStefan_schedule_props`,
  `isClosedLoopEventTriggeredStefan_combined_cond_on_Icc`,
  `exists_isClosedLoopEventTriggeredStefan`, `isClosedLoopEventTriggeredStefan_unique`.
* `theorem_one_zeno_free_and_safe_with_minDwellTau`, `theorem_one_zeno_free_and_safe`,
  `exists_closedLoop_zeno_free_and_safe`, `theorem_one_counterexample_delta1_zero`.

## Source correspondence

Labels refer to `tex/{ProblemStatement,ControlDesign,Analysis}.tex`
(`arXiv:2210.01454v1`): `\label{lem1}`,
`\label{eq:doth1-h3}` (`ProblemStatement.tex`); `\label{eq:digital}`,
`\label{eq:triggering-safe-stable}` (`ControlDesign.tex`); Theorem 1 (`Analysis.tex`, lines 10–14).

## Formalization Notes

* As noted in `ControlAndTriggering.lean`, positive dwell time $\tau > 0$ under combined triggering
  requires $\delta_1 > 0$; `theorem_one_counterexample_delta1_zero` exhibits immediate triggering
  $\inf S_0 = 0$ on a genuine Stefan PDE solution when $\delta_1 = 0$.
-/

@[expose] public section

namespace Papers.arxiv_2210_01454

open Filter MeasureTheory PDE Set intervalIntegral
open scoped Topology

/-! ### 1. Section II Lemma 1, Lemma 2, and PDE-Coupled CBF Differential Identity -/

section StefanLemmas

/-- **Section II Lemma 1**: under `IsInitialStefanAssum` and a bounded piecewise
continuous nonnegative boundary heat flux $q_{\mathrm{c}}$ on $[0, \infty)$, there exists a global
classical one-phase Stefan solution, unique on $[0, \infty)$ and $\overline{\Omega}_s$, and every
classical solution satisfies liquid superheating (`\eqref{temp-valid}`) and nonnegative interface
velocity (`\eqref{eq:sdot-pos}`). -/
theorem lemma_one_stefan_wellPosed
    {α β k L Tm s₀ : ℝ} {T₀ qc : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k)
    (hass1 : IsInitialStefanAssum L Tm s₀ T₀)
    (hqc_pc : IsPiecewiseContinuousOnIci qc)
    (hqc_nn : ∀ t ≥ 0, 0 ≤ qc t)
    (hqc_bdd : ∃ B : ℝ, ∀ t ≥ 0, qc t ≤ B) :
    (∃ (T : ℝ → ℝ → ℝ) (s : ℝ → ℝ), IsOnePhaseStefanSolution α β k Tm s₀ T₀ qc T s) ∧
    (∀ (T₁ : ℝ → ℝ → ℝ) (s₁ : ℝ → ℝ) (T₂ : ℝ → ℝ → ℝ) (s₂ : ℝ → ℝ),
      IsOnePhaseStefanSolution α β k Tm s₀ T₀ qc T₁ s₁ →
      IsOnePhaseStefanSolution α β k Tm s₀ T₀ qc T₂ s₂ →
      Set.EqOn s₁ s₂ (Set.Ici 0) ∧
        ∀ t ≥ 0, Set.EqOn (fun x ↦ T₁ x t) (fun x ↦ T₂ x t) (Set.Icc 0 (s₁ t))) ∧
    (∀ (T : ℝ → ℝ → ℝ) (s : ℝ → ℝ), IsOnePhaseStefanSolution α β k Tm s₀ T₀ qc T s →
      (∀ t > 0, ∀ x ∈ Set.Ioo 0 (s t), Tm ≤ T x t) ∧
      (∀ t ≥ 0, ∀ x ∈ Set.Icc 0 (s t), Tm ≤ T x t) ∧
      (∀ t ≥ 0, 0 ≤ derivWithin s (Set.Ici 0) t) ∧
      (∀ t > 0, 0 ≤ deriv s t)) := by
  obtain ⟨hs₀, _, hT₀_reg, hT₀_ge, hT₀_bc⟩ := isInitialStefanAssum_iff.mp hass1
  refine ⟨exists_isOnePhaseStefanSolution hα hβ hk hs₀ hT₀_reg hT₀_ge hT₀_bc hqc_pc hqc_nn hqc_bdd,
    fun T₁ s₁ T₂ s₂ h1 h2 ↦ isOnePhaseStefanSolution_unique hα hβ hk hs₀ hT₀_reg hT₀_ge hT₀_bc
      hqc_pc hqc_nn hqc_bdd h1 h2,
    fun T s hsol ↦ ?_⟩
  have hT_ge := hsol.le_temp_of_nonneg_flux hα hk hT₀_ge hqc_pc hqc_nn
  exact ⟨fun t ht x hx ↦ hT_ge t ht.le x (Set.Ioo_subset_Icc_self hx), hT_ge,
    fun t ht ↦ hsol.derivWithin_s_nonneg hα hβ hk hT₀_ge hqc_pc hqc_nn ht,
    fun t ht ↦ hsol.deriv_s_nonneg hα hβ hk hT₀_ge hqc_pc hqc_nn ht⟩

/-- **Section II Lemma 2**: under `IsInitialStefanAssum` and any classical
solution $(T, s)$ with piecewise continuous flux $q_{\mathrm{c}}$, if the CBFs $h_1(t) \ge 0$ and
$h_2(t) \ge 0$ hold for all $t \ge 0$, then liquid superheating $h(x, t) \ge 0$
(`\eqref{eq:hxt-pos}`) and non-overshooting bounds $0 < s_0 \le s(t) \le s_r$ (`\eqref{eq:s-ineq}`)
hold for all $t \ge 0$. -/
theorem lemma_two_overshoot_barriers
    {α β k L Tm s₀ sr : ℝ} {T₀ qc : ℝ → ℝ} {T : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k)
    (hass1 : IsInitialStefanAssum L Tm s₀ T₀)
    (hqc_pc : IsPiecewiseContinuousOnIci qc)
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ qc T s)
    (hh1 : ∀ t ≥ 0, 0 ≤ stefanBarrierH1 α β k Tm sr T s t)
    (hh2 : ∀ t ≥ 0, 0 ≤ stefanBarrierH2 qc t) :
    (∀ t ≥ 0, ∀ x ∈ Set.Ioo 0 (s t), 0 ≤ stefanTempOffset Tm T x t) ∧
    (∀ t ≥ 0, ∀ x ∈ Set.Icc 0 (s t), 0 ≤ stefanTempOffset Tm T x t) ∧
    (∀ t ≥ 0, 0 < s₀ ∧ s₀ ≤ s t ∧ s t ≤ sr) := by
  obtain ⟨hs₀, _, _, hT₀_ge, _⟩ := isInitialStefanAssum_iff.mp hass1
  have hqc_nn : ∀ t ≥ 0, 0 ≤ qc t := fun t ht ↦ by simpa [stefanBarrierH2_apply] using hh2 t ht
  have hT_ge := hsol.le_temp_of_nonneg_flux hα hk hT₀_ge hqc_pc hqc_nn
  have hs_ge : ∀ t ≥ 0, s₀ ≤ s t := fun t ht ↦ hsol.le_s hα hβ hk hT₀_ge hqc_pc hqc_nn ht
  have hs_le : ∀ t ≥ 0, s t ≤ sr := fun t ht ↦ by
    have h1 : 0 ≤ stefanEnergyDeficit α β k Tm sr T s t := by
      simpa [stefanBarrierH1_apply] using hh1 t ht
    rw [stefanEnergyDeficit_apply] at h1
    have hint_nn : 0 ≤ ∫ x in (0 : ℝ)..(s t), (T x t - Tm) := intervalIntegral.integral_nonneg
      (hsol.s_nonneg ht) fun x hx ↦ sub_nonneg.mpr (hT_ge t ht x hx)
    have hka_nn : 0 ≤ (k / α) * ∫ x in (0 : ℝ)..(s t), (T x t - Tm) :=
      mul_nonneg (div_pos hk hα).le hint_nn
    have hkb_pos : 0 < k / β := div_pos hk hβ
    have hks : (k / β) * (s t - sr) ≤ 0 := by linarith
    nlinarith
  exact ⟨fun t ht x hx ↦ sub_nonneg.mpr (hT_ge t ht x (Set.Ioo_subset_Icc_self hx)),
    fun t ht x hx ↦ sub_nonneg.mpr (hT_ge t ht x hx),
    fun t ht ↦ ⟨hs₀, hs_ge t ht, hs_le t ht⟩⟩

/-- Physical domain validity (`\eqref{int-valid}`) $0 < s(t) < L$ from
`lemma_two_overshoot_barriers` when $s_r < L$. -/
theorem lemma_two_interface_valid
    {α β k L Tm s₀ sr : ℝ} {T₀ qc : ℝ → ℝ} {T : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k)
    (hass1 : IsInitialStefanAssum L Tm s₀ T₀)
    (hsrL : sr < L)
    (hqc_pc : IsPiecewiseContinuousOnIci qc)
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ qc T s)
    (hh1 : ∀ t ≥ 0, 0 ≤ stefanBarrierH1 α β k Tm sr T s t)
    (hh2 : ∀ t ≥ 0, 0 ≤ stefanBarrierH2 qc t) :
    ∀ t ≥ 0, 0 < s t ∧ s t < L := by
  have hL2 := (lemma_two_overshoot_barriers hα hβ hk hass1 hqc_pc hsol hh1 hh2).2.2
  intro t ht
  obtain ⟨hs₀, hst_ge, hst_le⟩ := hL2 t ht
  exact ⟨hs₀.trans_le hst_ge, hst_le.trans_lt hsrL⟩

/-- Integral energy-deficit identity $h_1(t) - \sigma_0 = -\int_0^t q_{\mathrm{c}}(\tau)\,
\mathrm{d}\tau$ along any classical one-phase Stefan solution with piecewise continuous flux. -/
theorem stefanBarrierH1_sub_zero_eq_neg_integral
    {α β k Tm s₀ sr : ℝ} {T₀ qc : ℝ → ℝ} {T : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k)
    (hqc_pc : IsPiecewiseContinuousOnIci qc)
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ qc T s) {t : ℝ} (ht : 0 ≤ t) :
    stefanBarrierH1 α β k Tm sr T s t - stefanInitEnergyDeficit α β k Tm s₀ sr T₀ =
      -∫ τ in (0 : ℝ)..t, qc τ := by
  have hbal := hsol.stefanTotalEnthalpy_sub_zero_eq_integral hα hβ hk hqc_pc ht
  have h0 : stefanEnergyDeficit α β k Tm sr T s 0 = stefanInitEnergyDeficit α β k Tm s₀ sr T₀ :=
    stefanEnergyDeficit_zero_eq α β k Tm sr hsol.s₀_pos.le hsol.s_zero
      (fun x hx ↦ hsol.init_eq hx)
  rw [stefanBarrierH1_apply, ← h0, stefanEnergyDeficit_eq_sub_enthalpy,
    stefanEnergyDeficit_eq_sub_enthalpy]
  linarith

/-- Differential CBF identity `\eqref{eq:doth1-h3}` within $[0, \infty)$: for continuous flux
$q_{\mathrm{c}}$ on $[0, \infty)$, $\dot h_1(t) = -c_1 h_1(t) + h_3(t) = -h_2(t)$ at every
$t \ge 0$. -/
theorem hasDerivWithinAt_stefanBarrierH1_of_continuousOn
    {α β k Tm s₀ sr : ℝ} (c₁ : ℝ) {T₀ qc : ℝ → ℝ} {T : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k)
    (hqc_cont : ContinuousOn qc (Set.Ici 0))
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ qc T s) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (stefanBarrierH1 α β k Tm sr T s)
        (-c₁ * stefanBarrierH1 α β k Tm sr T s t + stefanBarrierH3 α β k Tm sr c₁ T s qc t)
        (Set.Ici 0) t ∧
      HasDerivWithinAt (stefanBarrierH1 α β k Tm sr T s) (-stefanBarrierH2 qc t) (Set.Ici 0) t := by
  have hH := hsol.hasDerivWithinAt_stefanTotalEnthalpy hα hβ hk hqc_cont ht
  have hd : HasDerivWithinAt (fun τ ↦ (k / β) * sr - stefanTotalEnthalpy α β k Tm T s τ)
      (-qc t) (Set.Ici 0) t := by simpa using hH.const_sub ((k / β) * sr)
  have heq : stefanBarrierH1 α β k Tm sr T s =
      fun τ ↦ (k / β) * sr - stefanTotalEnthalpy α β k Tm T s τ := by
    ext τ; rw [stefanBarrierH1_apply, stefanEnergyDeficit_eq_sub_enthalpy]
  rw [heq]
  have h1 : -c₁ * ((k / β) * sr - stefanTotalEnthalpy α β k Tm T s t) +
      stefanBarrierH3 α β k Tm sr c₁ T s qc t = -qc t := by
    rw [stefanBarrierH3_apply, stefanEnergyDeficit_eq_sub_enthalpy]; ring
  exact ⟨h1 ▸ hd, by simpa [stefanBarrierH2_apply] using hd⟩

/-- Two-sided differential CBF identity `\eqref{eq:doth1-h3}` at strictly positive times $t > 0$.
-/
theorem hasDerivAt_stefanBarrierH1_of_continuousOn
    {α β k Tm s₀ sr : ℝ} (c₁ : ℝ) {T₀ qc : ℝ → ℝ} {T : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k)
    (hqc_cont : ContinuousOn qc (Set.Ici 0))
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ qc T s) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (stefanBarrierH1 α β k Tm sr T s)
        (-c₁ * stefanBarrierH1 α β k Tm sr T s t + stefanBarrierH3 α β k Tm sr c₁ T s qc t) t ∧
      HasDerivAt (stefanBarrierH1 α β k Tm sr T s) (-stefanBarrierH2 qc t) t :=
  let ⟨h1, h2⟩ := hasDerivWithinAt_stefanBarrierH1_of_continuousOn c₁ hα hβ hk hqc_cont hsol ht.le
  ⟨h1.hasDerivAt (Ici_mem_nhds ht), h2.hasDerivAt (Ici_mem_nhds ht)⟩

/-- Positivity propagation via `\eqref{eq:doth1-h3}`: if $\sigma_0 \ge 0$, $q_{\mathrm{c}}$ is
continuous on $[0, \infty)$, and $h_3(\tau) \ge 0$ on $[0, t]$, then $h_1(t) \ge 0$. -/
theorem stefanBarrierH1_nonneg_of_h3_nonneg
    {α β k Tm s₀ sr c₁ : ℝ} {T₀ qc : ℝ → ℝ} {T : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k)
    (hqc_cont : ContinuousOn qc (Set.Ici 0))
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ qc T s)
    (hσ₀ : 0 ≤ stefanInitEnergyDeficit α β k Tm s₀ sr T₀)
    {t : ℝ} (ht : 0 ≤ t)
    (hh3 : ∀ τ ∈ Set.Icc 0 t, 0 ≤ stefanBarrierH3 α β k Tm sr c₁ T s qc τ) :
    0 ≤ stefanBarrierH1 α β k Tm sr T s t := by
  let g : ℝ → ℝ := fun τ ↦ Real.exp (c₁ * τ) * stefanBarrierH1 α β k Tm sr T s τ
  have hdg : ∀ τ ∈ Set.Icc 0 t, HasDerivWithinAt g
      (Real.exp (c₁ * τ) * stefanBarrierH3 α β k Tm sr c₁ T s qc τ) (Set.Icc 0 t) τ :=
    fun τ hτ ↦ by
      have h1 := (hasDerivWithinAt_stefanBarrierH1_of_continuousOn c₁ hα hβ hk hqc_cont hsol
        (sr := sr) hτ.1).1
      have hexp : HasDerivAt (fun u ↦ Real.exp (c₁ * u)) (Real.exp (c₁ * τ) * c₁) τ := by
        simpa [mul_one] using ((hasDerivAt_id τ).const_mul c₁).exp
      exact (hexp.hasDerivWithinAt.mul (h1.mono Set.Icc_subset_Ici_self)).congr_deriv (by ring)
  have hg_cont : ContinuousOn g (Set.Icc 0 t) :=
    fun τ hτ ↦ (hdg τ hτ).continuousWithinAt
  have hg_mono : MonotoneOn g (Set.Icc 0 t) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t) hg_cont
      (fun τ hτ ↦ (hdg τ (interior_subset hτ)).mono interior_subset)
      (fun τ hτ ↦ mul_nonneg (Real.exp_pos _).le (hh3 τ (interior_subset hτ)))
  have hle := hg_mono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have h0 : stefanBarrierH1 α β k Tm sr T s 0 = stefanInitEnergyDeficit α β k Tm s₀ sr T₀ := by
    rw [stefanBarrierH1_apply]
    exact stefanEnergyDeficit_zero_eq α β k Tm sr hsol.s₀_pos.le hsol.s_zero
      (fun x hx ↦ hsol.init_eq hx)
  have hle' : stefanInitEnergyDeficit α β k Tm s₀ sr T₀ ≤
      Real.exp (c₁ * t) * stefanBarrierH1 α β k Tm sr T s t := by
    change g 0 ≤ g t at hle
    dsimp only [g] at hle
    rwa [mul_zero, Real.exp_zero, one_mul, h0] at hle
  exact nonneg_of_mul_nonneg_right (hσ₀.trans hle') (Real.exp_pos _)

end StefanLemmas

/-! ### 2. Closed-Loop Event-Triggered Stefan PDE-Actuator System: Existence & Uniqueness -/

section ClosedLoopSystem

/-- Closed-loop event-triggered Zero-Order Hold (ZOH) coupled Stefan PDE-actuator system:
$(T, s, q_{\mathrm{c}}, U, t_{\mathrm{seq}})$ satisfies `IsOnePhaseStefanSolution` with flux
$q_{\mathrm{c}}$, initial condition $q_{\mathrm{c}}(0) = q_{\mathrm{c}, 0}$, continuous flux
$q_{\mathrm{c}}$ on $[0, \infty)$, initial event time $t_0 = 0$, actuator dynamics
$\dot q_{\mathrm{c}}(t) = U(t) = U^*(t_j)$ on every half-open inter-event interval
$[t_j, t_{j+1})$, and causal ZOH combined event-triggering recurrence $t_{j+1} = \inf S_j$. -/
def IsClosedLoopEventTriggeredStefan
    (α β k Tm sr s₀ qc₀ c₁ c₂ δ₁ δ₂ : ℝ) (T₀ : ℝ → ℝ)
    (T : ℝ → ℝ → ℝ) (s qc U : ℝ → ℝ) (tSeq : ℕ → ℝ) : Prop :=
  IsOnePhaseStefanSolution α β k Tm s₀ T₀ qc T s ∧
  qc 0 = qc₀ ∧
  ContinuousOn qc (Set.Ici 0) ∧
  tSeq 0 = 0 ∧
  (∀ j : ℕ, ∀ t ∈ Set.Ico (tSeq j) (tSeq (j + 1)),
    U t = nominalSafeControl α β k Tm sr c₁ c₂ T s qc (tSeq j) ∧
    HasDerivWithinAt qc (U t) (Set.Ico (tSeq j) (tSeq (j + 1))) t) ∧
  (∀ j : ℕ,
    let σj := stefanEnergyDeficit α β k Tm sr T s (tSeq j)
    let qj := qc (tSeq j)
    let S := combinedTriggerSet c₁ c₂ δ₁ δ₂
      (zohStepFlux c₁ c₂ (tSeq j) σj qj)
      (zohStepH3 c₁ c₂ (tSeq j) σj qj)
      (zohStepUStar c₁ c₂ (tSeq j) σj qj) (tSeq j)
    tSeq (j + 1) = sInf S)

theorem isClosedLoopEventTriggeredStefan_def
    (α β k Tm sr s₀ qc₀ c₁ c₂ δ₁ δ₂ : ℝ) (T₀ : ℝ → ℝ)
    (T : ℝ → ℝ → ℝ) (s qc U : ℝ → ℝ) (tSeq : ℕ → ℝ) :
    IsClosedLoopEventTriggeredStefan α β k Tm sr s₀ qc₀ c₁ c₂ δ₁ δ₂ T₀ T s qc U tSeq =
      (IsOnePhaseStefanSolution α β k Tm s₀ T₀ qc T s ∧
      qc 0 = qc₀ ∧ ContinuousOn qc (Set.Ici 0) ∧ tSeq 0 = 0 ∧
      (∀ j : ℕ, ∀ t ∈ Set.Ico (tSeq j) (tSeq (j + 1)),
        U t = nominalSafeControl α β k Tm sr c₁ c₂ T s qc (tSeq j) ∧
        HasDerivWithinAt qc (U t) (Set.Ico (tSeq j) (tSeq (j + 1))) t) ∧
      (∀ j : ℕ,
        let σj := stefanEnergyDeficit α β k Tm sr T s (tSeq j)
        let qj := qc (tSeq j)
        let S := combinedTriggerSet c₁ c₂ δ₁ δ₂
          (zohStepFlux c₁ c₂ (tSeq j) σj qj)
          (zohStepH3 c₁ c₂ (tSeq j) σj qj)
          (zohStepUStar c₁ c₂ (tSeq j) σj qj) (tSeq j)
        tSeq (j + 1) = sInf S)) := rfl

@[simp, grind =] theorem isClosedLoopEventTriggeredStefan_iff
    {α β k Tm sr s₀ qc₀ c₁ c₂ δ₁ δ₂ : ℝ} {T₀ : ℝ → ℝ}
    {T : ℝ → ℝ → ℝ} {s qc U : ℝ → ℝ} {tSeq : ℕ → ℝ} :
    IsClosedLoopEventTriggeredStefan α β k Tm sr s₀ qc₀ c₁ c₂ δ₁ δ₂ T₀ T s qc U tSeq ↔
      IsOnePhaseStefanSolution α β k Tm s₀ T₀ qc T s ∧
      qc 0 = qc₀ ∧ ContinuousOn qc (Set.Ici 0) ∧ tSeq 0 = 0 ∧
      (∀ j : ℕ, ∀ t ∈ Set.Ico (tSeq j) (tSeq (j + 1)),
        U t = nominalSafeControl α β k Tm sr c₁ c₂ T s qc (tSeq j) ∧
        HasDerivWithinAt qc (U t) (Set.Ico (tSeq j) (tSeq (j + 1))) t) ∧
      (∀ j : ℕ,
        let σj := stefanEnergyDeficit α β k Tm sr T s (tSeq j)
        let qj := qc (tSeq j)
        let S := combinedTriggerSet c₁ c₂ δ₁ δ₂
          (zohStepFlux c₁ c₂ (tSeq j) σj qj)
          (zohStepH3 c₁ c₂ (tSeq j) σj qj)
          (zohStepUStar c₁ c₂ (tSeq j) σj qj) (tSeq j)
        tSeq (j + 1) = sInf S) := Iff.rfl

/-- Every event time $t_j \ge 0$ along any `IsClosedLoopEventTriggeredStefan` execution. -/
theorem isClosedLoopEventTriggeredStefan_tSeq_nonneg
    {α β k Tm sr s₀ qc₀ c₁ c₂ δ₁ δ₂ : ℝ} {T₀ : ℝ → ℝ}
    {T : ℝ → ℝ → ℝ} {s qc U : ℝ → ℝ} {tSeq : ℕ → ℝ}
    (hcl : IsClosedLoopEventTriggeredStefan α β k Tm sr s₀ qc₀ c₁ c₂ δ₁ δ₂ T₀ T s qc U tSeq)
    (j : ℕ) : 0 ≤ tSeq j := by
  obtain ⟨_, _, _, ht0, _, htrig⟩ := isClosedLoopEventTriggeredStefan_iff.mp hcl
  induction j with
  | zero => exact ht0.ge
  | succ m ih =>
    rw [htrig m]
    exact Real.sInf_nonneg fun t ht ↦ ih.trans (mem_combinedTriggerSet_iff.mp ht).1.le

private lemma eq_const_on_Icc_of_deriv_zero {g : ℝ → ℝ} {a b : ℝ}
    (hg_cont : ContinuousOn g (Set.Icc a b))
    (hg_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt g 0 t) :
    ∀ t ∈ Set.Icc a b, g t = g a := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · rfl
  · have hsub : Set.Icc a t ⊆ Set.Icc a b := Set.Icc_subset_Icc_right ht.2
    have hint_sub : interior (Set.Icc a t) ⊆ Set.Ioo a b := by
      rw [interior_Icc]; exact Set.Ioo_subset_Ioo_right ht.2
    have hmono1 := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a t) (hg_cont.mono hsub)
      (fun τ hτ ↦ (hg_deriv τ (hint_sub hτ)).hasDerivWithinAt) (fun _ _ ↦ le_rfl)
    have hmono2 := antitoneOn_of_deriv_nonpos (convex_Icc a t) (hg_cont.mono hsub)
      (fun τ hτ ↦ (hg_deriv τ (hint_sub hτ)).differentiableAt.differentiableWithinAt)
      (fun τ hτ ↦ by rw [(hg_deriv τ (hint_sub hτ)).deriv])
    exact le_antisymm (hmono2 ⟨le_rfl, hat.le⟩ ⟨hat.le, le_rfl⟩ hat.le)
      (hmono1 ⟨le_rfl, hat.le⟩ ⟨hat.le, le_rfl⟩ hat.le)

/-- Along any solution $(T, s, q_{\mathrm{c}}, U, t_{\mathrm{seq}})$ of
`IsClosedLoopEventTriggeredStefan`, on every closed inter-event interval $[t_j, t_{j+1}]$ the PDE
flux $q_{\mathrm{c}}$, energy deficit $\sigma$, barrier $h_3$, and nominal control $U^*$ agree
identically with the single-step ZOH profiles `zohStepFlux`, `zohStepSigma`, `zohStepH3`, and
`zohStepUStar`. -/
theorem isClosedLoopEventTriggeredStefan_agree_zohStep_on_Icc
    {α β k Tm sr s₀ qc₀ c₁ c₂ δ₁ δ₂ : ℝ} {T₀ : ℝ → ℝ}
    {T : ℝ → ℝ → ℝ} {s qc U : ℝ → ℝ} {tSeq : ℕ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k)
    (hcl : IsClosedLoopEventTriggeredStefan α β k Tm sr s₀ qc₀ c₁ c₂ δ₁ δ₂ T₀ T s qc U tSeq)
    (j : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (tSeq j) (tSeq (j + 1))) :
    let σj := stefanEnergyDeficit α β k Tm sr T s (tSeq j)
    let qj := qc (tSeq j)
    qc t = zohStepFlux c₁ c₂ (tSeq j) σj qj t ∧
      stefanEnergyDeficit α β k Tm sr T s t = zohStepSigma c₁ c₂ (tSeq j) σj qj t ∧
      stefanBarrierH3 α β k Tm sr c₁ T s qc t = zohStepH3 c₁ c₂ (tSeq j) σj qj t ∧
      nominalSafeControl α β k Tm sr c₁ c₂ T s qc t = zohStepUStar c₁ c₂ (tSeq j) σj qj t := by
  obtain ⟨hsol, _, hqc_cont, _, hstep_act, _⟩ :=
    isClosedLoopEventTriggeredStefan_iff.mp hcl
  set tj := tSeq j
  set tj1 := tSeq (j + 1)
  set σj := stefanEnergyDeficit α β k Tm sr T s tj
  set qj := qc tj
  have htj_nn : 0 ≤ tj := isClosedLoopEventTriggeredStefan_tSeq_nonneg hcl j
  have hqc_Icc : ContinuousOn qc (Set.Icc tj tj1) :=
    hqc_cont.mono fun τ hτ ↦ htj_nn.trans hτ.1
  have hu_eq : nominalSafeControl α β k Tm sr c₁ c₂ T s qc tj =
      nominalControlVal c₁ c₂ qj (-qj + c₁ * σj) := by
    rw [nominalSafeControl_apply, stefanBarrierH2_apply, stefanBarrierH3_apply,
      nominalControlVal_apply]
  have hqc_eq : ∀ τ ∈ Set.Icc tj tj1, qc τ = zohStepFlux c₁ c₂ tj σj qj τ := by
    let g : ℝ → ℝ := fun τ ↦ qc τ - zohStepFlux c₁ c₂ tj σj qj τ
    have hg_cont : ContinuousOn g (Set.Icc tj tj1) :=
      hqc_Icc.sub (continuous_const.add (continuous_const.mul
        (continuous_id.sub continuous_const))).continuousOn
    have hg_deriv : ∀ τ ∈ Set.Ioo tj tj1, HasDerivAt g 0 τ := fun τ hτ ↦ by
      obtain ⟨hUt, hdt⟩ := hstep_act j τ ⟨hτ.1.le, hτ.2⟩
      have hqt : HasDerivAt qc (nominalSafeControl α β k Tm sr c₁ c₂ T s qc tj) τ := by
        rw [← hUt]; exact hdt.hasDerivAt (Ico_mem_nhds hτ.1 hτ.2)
      have hz := hasDerivAt_zohStepFlux c₁ c₂ tj σj qj τ
      rw [← hu_eq] at hz
      exact ((hqt.sub hz).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (sub_self _)
    intro τ hτ
    have h0 := eq_const_on_Icc_of_deriv_zero hg_cont hg_deriv τ hτ
    have hga : g tj = 0 := by dsimp [g, qj]; simp
    linarith
  have hsig_eq : ∀ τ ∈ Set.Icc tj tj1,
      stefanEnergyDeficit α β k Tm sr T s τ = zohStepSigma c₁ c₂ tj σj qj τ := by
    let g : ℝ → ℝ := fun τ ↦ stefanEnergyDeficit α β k Tm sr T s τ - zohStepSigma c₁ c₂ tj σj qj τ
    have hsig_cont : ContinuousOn (stefanEnergyDeficit α β k Tm sr T s) (Set.Ici 0) := by
      have heq : stefanEnergyDeficit α β k Tm sr T s =
          fun τ ↦ (k / β) * sr - stefanTotalEnthalpy α β k Tm T s τ := by
        ext τ; exact stefanEnergyDeficit_eq_sub_enthalpy α β k Tm sr T s τ
      rw [heq]
      exact continuousOn_const.sub hsol.continuousOn_stefanTotalEnthalpy
    have hg_cont : ContinuousOn g (Set.Icc tj tj1) :=
      (hsig_cont.mono fun τ (hτ : τ ∈ Set.Icc tj tj1) ↦ htj_nn.trans hτ.1).sub
        ((continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const))).sub
          (continuous_const.mul ((continuous_id.sub continuous_const).pow 2))).continuousOn
    have hg_deriv : ∀ τ ∈ Set.Ioo tj tj1, HasDerivAt g 0 τ := fun τ hτ ↦ by
      have hd_h1 := (hasDerivAt_stefanBarrierH1_of_continuousOn c₁ hα hβ hk hqc_cont hsol
        (sr := sr) (htj_nn.trans_lt hτ.1)).2
      have hd_z := hasDerivAt_zohStepSigma c₁ c₂ tj σj qj τ
      have hqc_τ := hqc_eq τ ⟨hτ.1.le, hτ.2.le⟩
      have heq_f : stefanBarrierH1 α β k Tm sr T s = stefanEnergyDeficit α β k Tm sr T s := rfl
      rw [heq_f, stefanBarrierH2_apply, hqc_τ] at hd_h1
      exact ((hd_h1.sub hd_z).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (sub_self _)
    intro τ hτ
    have h0 := eq_const_on_Icc_of_deriv_zero hg_cont hg_deriv τ hτ
    have hga : g tj = 0 := by dsimp [g, σj]; simp
    linarith
  have hqc_t := hqc_eq t ht
  have hsig_t := hsig_eq t ht
  have hh3_t : stefanBarrierH3 α β k Tm sr c₁ T s qc t = zohStepH3 c₁ c₂ tj σj qj t := by
    rw [stefanBarrierH3_apply, zohStepH3_apply, hqc_t, hsig_t]
  have hu_t : nominalSafeControl α β k Tm sr c₁ c₂ T s qc t = zohStepUStar c₁ c₂ tj σj qj t := by
    rw [nominalSafeControl_apply, stefanBarrierH2_apply, zohStepUStar_apply,
      nominalControlVal_apply, hqc_t, hh3_t]
  exact ⟨hqc_t, hsig_t, hh3_t, hu_t⟩

/-- Along any solution of `IsClosedLoopEventTriggeredStefan` with $0 < \alpha, \beta, k$,
$0 < c_1, c_2, \delta_1$, and $\delta_2 \in (0, 1)$, starting from $q_{\mathrm{c}, 0} \ge 0$,
$\sigma_0 > 0$, $q_{\mathrm{c}, 0} / \sigma_0 \le c_1$, every inter-event epoch agrees with
`closedLoopSchedule`, `closedLoopEpochSigma`, and `closedLoopEpochFlux` and preserves
$0 \le q_j$, $0 \le h_{3,j}$, and $0 < q_j + h_{3,j}$. -/
private lemma isClosedLoopEventTriggeredStefan_induction
    {α β k Tm sr s₀ qc₀ c₁ c₂ δ₁ δ₂ : ℝ} {T₀ : ℝ → ℝ}
    {T : ℝ → ℝ → ℝ} {s qc U : ℝ → ℝ} {tSeq : ℕ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hδ₁ : 0 < δ₁) (hδ₂ : δ₂ ∈ Set.Ioo 0 1)
    (hqc₀ : 0 ≤ qc₀)
    (hσ₀ : 0 < stefanInitEnergyDeficit α β k Tm s₀ sr T₀)
    (hgain : qc₀ / stefanInitEnergyDeficit α β k Tm s₀ sr T₀ ≤ c₁)
    (hcl : IsClosedLoopEventTriggeredStefan α β k Tm sr s₀ qc₀ c₁ c₂ δ₁ δ₂ T₀ T s qc U tSeq) :
    ∀ j : ℕ,
      let σ₀ := stefanInitEnergyDeficit α β k Tm s₀ sr T₀
      tSeq j = closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ j ∧
      stefanEnergyDeficit α β k Tm sr T s (tSeq j) =
        closedLoopEpochSigma c₁ c₂ δ₁ δ₂ σ₀ qc₀ j ∧
      qc (tSeq j) = closedLoopEpochFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ j ∧
      0 ≤ qc (tSeq j) ∧
      0 ≤ -qc (tSeq j) + c₁ * stefanEnergyDeficit α β k Tm sr T s (tSeq j) ∧
      0 < qc (tSeq j) + (-qc (tSeq j) + c₁ * stefanEnergyDeficit α β k Tm sr T s (tSeq j)) := by
  obtain ⟨hsol, hqc_zero, _, ht0, _, htrig⟩ :=
    isClosedLoopEventTriggeredStefan_iff.mp hcl
  set σ₀ := stefanInitEnergyDeficit α β k Tm s₀ sr T₀
  have hsched_cl := isEventSchedule_closedLoopSchedule hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain
  have hsig0 : stefanEnergyDeficit α β k Tm sr T s 0 = σ₀ :=
    stefanEnergyDeficit_zero_eq α β k Tm sr hsol.s₀_pos.le hsol.s_zero
      (fun x hx ↦ hsol.init_eq hx)
  intro j
  induction j with
  | zero =>
    dsimp only
    rw [ht0, closedLoopSchedule_zero, closedLoopEpochSigma_zero,
      closedLoopEpochFlux_zero, hsig0, hqc_zero]
    have hh30 : 0 ≤ -qc₀ + c₁ * σ₀ := (c1_gain_cond_iff hσ₀).mp hgain
    exact ⟨rfl, rfl, rfl, hqc₀, hh30, by linarith [mul_pos hc₁ hσ₀]⟩
  | succ m ih =>
    obtain ⟨ht_m, hσ_m, hq_m, hq_nn, hh3_nn, hsum_pos⟩ := ih
    dsimp only at ht_m hσ_m hq_m ⊢
    have htrig_m := htrig m
    dsimp only at htrig_m
    have ht_succ : tSeq (m + 1) = closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ (m + 1) := by
      rw [htrig_m, closedLoopSchedule_succ, hσ_m, hq_m, ht_m]
    have hle_m : tSeq m ≤ tSeq (m + 1) := by
      rw [ht_m, ht_succ]; exact hsched_cl.monotone (Nat.le_succ m)
    have hagree := isClosedLoopEventTriggeredStefan_agree_zohStep_on_Icc hα hβ hk hcl m
      ⟨hle_m, le_rfl⟩
    have hσ_succ : stefanEnergyDeficit α β k Tm sr T s (tSeq (m + 1)) =
        closedLoopEpochSigma c₁ c₂ δ₁ δ₂ σ₀ qc₀ (m + 1) := by
      have h1 := hagree.2.1
      rw [show (tSeq m.succ) = tSeq (m + 1) from rfl] at h1
      rw [hσ_m, hq_m, ht_m] at h1
      conv at h1 => rhs; rw [ht_succ]
      exact h1.trans (closedLoopEpochSigma_succ c₁ c₂ δ₁ δ₂ σ₀ qc₀ m).symm
    have hq_succ : qc (tSeq (m + 1)) = closedLoopEpochFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ (m + 1) := by
      have h1 := hagree.1
      rw [show (tSeq m.succ) = tSeq (m + 1) from rfl] at h1
      rw [hσ_m, hq_m, ht_m] at h1
      conv at h1 => rhs; rw [ht_succ]
      exact h1.trans (closedLoopEpochFlux_succ c₁ c₂ δ₁ δ₂ σ₀ qc₀ m).symm
    have hstep := zohStep_margins_and_barriers_nonneg_on_Icc hc₁ hc₂ hδ₁ hδ₂
      (tSeq m) hq_nn hh3_nn hsum_pos
    have hmem_end : tSeq (m + 1) ∈ Set.Icc (tSeq m) (sInf (combinedTriggerSet c₁ c₂ δ₁ δ₂
        (zohStepFlux c₁ c₂ (tSeq m) (stefanEnergyDeficit α β k Tm sr T s (tSeq m)) (qc (tSeq m)))
        (zohStepH3 c₁ c₂ (tSeq m) (stefanEnergyDeficit α β k Tm sr T s (tSeq m)) (qc (tSeq m)))
        (zohStepUStar c₁ c₂ (tSeq m) (stefanEnergyDeficit α β k Tm sr T s (tSeq m)) (qc (tSeq m)))
        (tSeq m))) :=
      ⟨hle_m, htrig_m.le⟩
    have hpt := hstep.1 (tSeq (m + 1)) hmem_end
    refine ⟨ht_succ, hσ_succ, hq_succ, hagree.1.symm ▸ hpt.2.2.2.2.1, ?_, ?_⟩
    · rw [hagree.1, hagree.2.1]
      simpa only [zohStepH3_apply] using hpt.2.2.2.2.2
    · rw [hagree.1, hagree.2.1, htrig_m]
      simpa only [zohStepH3_apply] using hstep.2

/-- Under the standing gain and initial-barrier hypotheses, any `IsClosedLoopEventTriggeredStefan`
execution has `tSeq = closedLoopSchedule`, hence `PaperLib.Dynamics.IsEventSchedule tSeq`, non-Zeno
divergence `Filter.Tendsto tSeq Filter.atTop Filter.atTop`, and nonempty trigger sets at every
epoch. -/
theorem isClosedLoopEventTriggeredStefan_schedule_props
    {α β k Tm sr s₀ qc₀ c₁ c₂ δ₁ δ₂ : ℝ} {T₀ : ℝ → ℝ}
    {T : ℝ → ℝ → ℝ} {s qc U : ℝ → ℝ} {tSeq : ℕ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hδ₁ : 0 < δ₁) (hδ₂ : δ₂ ∈ Set.Ioo 0 1)
    (hqc₀ : 0 ≤ qc₀)
    (hσ₀ : 0 < stefanInitEnergyDeficit α β k Tm s₀ sr T₀)
    (hgain : qc₀ / stefanInitEnergyDeficit α β k Tm s₀ sr T₀ ≤ c₁)
    (hcl : IsClosedLoopEventTriggeredStefan α β k Tm sr s₀ qc₀ c₁ c₂ δ₁ δ₂ T₀ T s qc U tSeq) :
    tSeq = closedLoopSchedule c₁ c₂ δ₁ δ₂ (stefanInitEnergyDeficit α β k Tm s₀ sr T₀) qc₀ ∧
    PaperLib.Dynamics.IsEventSchedule tSeq ∧
    Filter.Tendsto tSeq Filter.atTop Filter.atTop ∧
    (∀ j : ℕ,
      let σj := stefanEnergyDeficit α β k Tm sr T s (tSeq j)
      let qj := qc (tSeq j)
      (combinedTriggerSet c₁ c₂ δ₁ δ₂
        (zohStepFlux c₁ c₂ (tSeq j) σj qj)
        (zohStepH3 c₁ c₂ (tSeq j) σj qj)
        (zohStepUStar c₁ c₂ (tSeq j) σj qj) (tSeq j)).Nonempty) := by
  set σ₀ := stefanInitEnergyDeficit α β k Tm s₀ sr T₀
  have hind := isClosedLoopEventTriggeredStefan_induction hα hβ hk hc₁ hc₂ hδ₁ hδ₂ hqc₀ hσ₀
    hgain hcl
  have heq : tSeq = closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ := funext fun j ↦ (hind j).1
  refine ⟨heq, heq ▸ isEventSchedule_closedLoopSchedule hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain,
    heq ▸ tendsto_closedLoopSchedule_atTop hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain, fun j ↦ ?_⟩
  exact zohStepTriggerSet_nonempty hc₁ hc₂ hδ₂ (tSeq j) (hind j).2.2.2.1 (hind j).2.2.2.2.1
    (hind j).2.2.2.2.2

/-- Actual PDE barriers satisfy `\eqref{eq:cond-safe-stable}` along every closed inter-event
interval $[t_j, t_{j+1}]$ of `IsClosedLoopEventTriggeredStefan`. -/
theorem isClosedLoopEventTriggeredStefan_combined_cond_on_Icc
    {α β k Tm sr s₀ qc₀ c₁ c₂ δ₁ δ₂ : ℝ} {T₀ : ℝ → ℝ}
    {T : ℝ → ℝ → ℝ} {s qc U : ℝ → ℝ} {tSeq : ℕ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hδ₁ : 0 < δ₁) (hδ₂ : δ₂ ∈ Set.Ioo 0 1)
    (hqc₀ : 0 ≤ qc₀)
    (hσ₀ : 0 < stefanInitEnergyDeficit α β k Tm s₀ sr T₀)
    (hgain : qc₀ / stefanInitEnergyDeficit α β k Tm s₀ sr T₀ ≤ c₁)
    (hcl : IsClosedLoopEventTriggeredStefan α β k Tm sr s₀ qc₀ c₁ c₂ δ₁ δ₂ T₀ T s qc U tSeq)
    (j : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (tSeq j) (tSeq (j + 1))) :
    -δ₂ * c₂ * stefanBarrierH3 α β k Tm sr c₁ T s qc t ≤
        zohInputError (nominalSafeControl α β k Tm sr c₁ c₂ T s qc) (tSeq j) t ∧
      zohInputError (nominalSafeControl α β k Tm sr c₁ c₂ T s qc) (tSeq j) t ≤
        combinedMu1 c₁ c₂ δ₁ δ₂ * stefanBarrierH2 qc t +
          δ₂ * c₂ * stefanBarrierH3 α β k Tm sr c₁ T s qc t := by
  have hind := isClosedLoopEventTriggeredStefan_induction hα hβ hk hc₁ hc₂ hδ₁ hδ₂ hqc₀ hσ₀
    hgain hcl j
  obtain ⟨_, _, _, hq_nn, hh3_nn, hsum_pos⟩ := hind
  obtain ⟨_, hsched, _, _⟩ := isClosedLoopEventTriggeredStefan_schedule_props hα hβ hk hc₁ hc₂
    hδ₁ hδ₂ hqc₀ hσ₀ hgain hcl
  have htrig := hcl.2.2.2.2.2 j
  dsimp only at htrig
  have hstep := zohStep_margins_and_barriers_nonneg_on_Icc hc₁ hc₂ hδ₁ hδ₂
    (tSeq j) hq_nn hh3_nn hsum_pos
  have ht' : t ∈ Set.Icc (tSeq j) (sInf (combinedTriggerSet c₁ c₂ δ₁ δ₂
      (zohStepFlux c₁ c₂ (tSeq j) (stefanEnergyDeficit α β k Tm sr T s (tSeq j)) (qc (tSeq j)))
      (zohStepH3 c₁ c₂ (tSeq j) (stefanEnergyDeficit α β k Tm sr T s (tSeq j)) (qc (tSeq j)))
      (zohStepUStar c₁ c₂ (tSeq j) (stefanEnergyDeficit α β k Tm sr T s (tSeq j)) (qc (tSeq j)))
      (tSeq j))) := by rwa [← htrig]
  have hpt := hstep.1 t ht'
  have hagree_t := isClosedLoopEventTriggeredStefan_agree_zohStep_on_Icc hα hβ hk hcl j ht
  have hagree_j := isClosedLoopEventTriggeredStefan_agree_zohStep_on_Icc hα hβ hk hcl j
    ⟨le_rfl, hsched.monotone (Nat.le_succ j)⟩
  have hm1 := hpt.1
  have hm2 := hpt.2.1
  rw [triggerMarginM1_apply, zohInputError_apply] at hm1
  rw [triggerMarginM2_apply, zohInputError_apply] at hm2
  rw [zohInputError_apply, stefanBarrierH2_apply, hagree_t.1, hagree_t.2.2.1, hagree_t.2.2.2,
    hagree_j.2.2.2]
  exact ⟨by linarith, by linarith⟩

/-- **Global closed-loop existence** for the coupled Stefan PDE + actuator + ZOH event-triggered
control system: constructs the classical PDE solution `(T, s)` driven by `closedLoopFlux` and proves
`IsClosedLoopEventTriggeredStefan`. -/
theorem exists_isClosedLoopEventTriggeredStefan
    {α β k L Tm sr s₀ qc₀ c₁ c₂ δ₁ δ₂ : ℝ} {T₀ : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k)
    (hass1 : IsInitialStefanAssum L Tm s₀ T₀)
    (hqc₀ : 0 ≤ qc₀)
    (hσ₀ : 0 < stefanInitEnergyDeficit α β k Tm s₀ sr T₀)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hδ₁ : 0 < δ₁) (hδ₂ : δ₂ ∈ Set.Ioo 0 1)
    (hgain : qc₀ / stefanInitEnergyDeficit α β k Tm s₀ sr T₀ ≤ c₁) :
    let σ₀ := stefanInitEnergyDeficit α β k Tm s₀ sr T₀
    ∃ (T : ℝ → ℝ → ℝ) (s : ℝ → ℝ),
      IsClosedLoopEventTriggeredStefan α β k Tm sr s₀ qc₀ c₁ c₂ δ₁ δ₂ T₀ T s
        (closedLoopFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀)
        (closedLoopInput c₁ c₂ δ₁ δ₂ σ₀ qc₀)
        (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀) ∧
      (∀ t ≥ 0, stefanEnergyDeficit α β k Tm sr T s t = closedLoopSigma c₁ c₂ δ₁ δ₂ σ₀ qc₀ t) := by
  intro σ₀
  obtain ⟨hs₀, _, hT₀_reg, hT₀_ge, hT₀_bc⟩ := isInitialStefanAssum_iff.mp hass1
  have hqc_cont := continuousOn_closedLoopFlux hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain
  have hqc_bounds : ∀ t ≥ 0, 0 ≤ closedLoopFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ t ∧
      closedLoopFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ t ≤ c₁ * σ₀ :=
    fun t ht ↦ closedLoopFlux_bounds_of_nonneg hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain ht
  obtain ⟨T, s, hsol, _, _, _, _, _, _, _⟩ :=
    exists_isOnePhaseStefanSolution_of_continuousOn hα hβ hk hs₀ hT₀_reg hT₀_ge hT₀_bc
      hqc_cont hqc_bounds
  have hsig_eq : ∀ t ≥ 0,
      stefanEnergyDeficit α β k Tm sr T s t = closedLoopSigma c₁ c₂ δ₁ δ₂ σ₀ qc₀ t := by
    intro t ht
    have h1 := stefanBarrierH1_sub_zero_eq_neg_integral hα hβ hk (sr := sr)
      (IsPiecewiseContinuousOnIci.of_continuousOn hqc_cont) hsol ht
    have h2 := closedLoopSigma_sub_eq_neg_integral_flux hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain ht
    rw [stefanBarrierH1_apply] at h1
    linarith
  have hsched := isEventSchedule_closedLoopSchedule hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain
  refine ⟨T, s, ⟨hsol, closedLoopFlux_zero hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain, hqc_cont,
    closedLoopSchedule_zero c₁ c₂ δ₁ δ₂ σ₀ qc₀, ?_, ?_⟩, hsig_eq⟩
  · intro j t ht
    have htj_nn : 0 ≤ closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ j := hsched.nonneg j
    have hU := closedLoopInput_eq_on_Ico hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain j ht
    have hU_nom : closedLoopInput c₁ c₂ δ₁ δ₂ σ₀ qc₀ t =
        nominalSafeControl α β k Tm sr c₁ c₂ T s (closedLoopFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀)
          (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ j) := by
      rw [hU, nominalSafeControl_apply, stefanBarrierH2_apply, stefanBarrierH3_apply,
        nominalControlVal_apply, closedLoopFlux_schedule hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain j,
        hsig_eq _ htj_nn, closedLoopSigma_schedule hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain j]
    exact ⟨hU_nom, hasDerivWithinAt_closedLoopFlux_Ico hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain j ht⟩
  · intro j
    have htj_nn : 0 ≤ closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ j := hsched.nonneg j
    have hq_eq : closedLoopFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ j) =
        closedLoopEpochFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ j :=
      closedLoopFlux_schedule hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain j
    have hsig_j : stefanEnergyDeficit α β k Tm sr T s
        (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ j) =
        closedLoopEpochSigma c₁ c₂ δ₁ δ₂ σ₀ qc₀ j := by
      rw [hsig_eq _ htj_nn, closedLoopSigma_schedule hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain j]
    dsimp only
    rw [hq_eq, hsig_j, closedLoopSchedule_succ]

/-- **Global closed-loop uniqueness**: any solution `(T, s, qc, U, tSeq)` of
`IsClosedLoopEventTriggeredStefan` agrees with `closedLoopSchedule`, `closedLoopFlux`, and
`closedLoopInput`, and `(T, s)` is uniquely determined on $[0, \infty)$ and $\overline{\Omega}_s$.
-/
theorem isClosedLoopEventTriggeredStefan_unique
    {α β k L Tm sr s₀ qc₀ c₁ c₂ δ₁ δ₂ : ℝ} {T₀ : ℝ → ℝ}
    {T₁ T₂ : ℝ → ℝ → ℝ} {s₁ s₂ qc₁ qc₂ U₁ U₂ : ℝ → ℝ} {tSeq₁ tSeq₂ : ℕ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k)
    (hass1 : IsInitialStefanAssum L Tm s₀ T₀)
    (hqc₀ : 0 ≤ qc₀)
    (hσ₀ : 0 < stefanInitEnergyDeficit α β k Tm s₀ sr T₀)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hδ₁ : 0 < δ₁) (hδ₂ : δ₂ ∈ Set.Ioo 0 1)
    (hgain : qc₀ / stefanInitEnergyDeficit α β k Tm s₀ sr T₀ ≤ c₁)
    (hcl₁ : IsClosedLoopEventTriggeredStefan α β k Tm sr s₀ qc₀ c₁ c₂ δ₁ δ₂ T₀ T₁ s₁ qc₁ U₁ tSeq₁)
    (hcl₂ : IsClosedLoopEventTriggeredStefan α β k Tm sr s₀ qc₀ c₁ c₂ δ₁ δ₂ T₀ T₂ s₂ qc₂ U₂ tSeq₂) :
    tSeq₁ = tSeq₂ ∧
    Set.EqOn qc₁ qc₂ (Set.Ici 0) ∧
    Set.EqOn U₁ U₂ (Set.Ici 0) ∧
    Set.EqOn s₁ s₂ (Set.Ici 0) ∧
    (∀ t ≥ 0, Set.EqOn (fun x ↦ T₁ x t) (fun x ↦ T₂ x t) (Set.Icc 0 (s₁ t))) := by
  set σ₀ := stefanInitEnergyDeficit α β k Tm s₀ sr T₀
  have hi₁ := isClosedLoopEventTriggeredStefan_induction hα hβ hk hc₁ hc₂ hδ₁ hδ₂ hqc₀ hσ₀
    hgain hcl₁
  have hi₂ := isClosedLoopEventTriggeredStefan_induction hα hβ hk hc₁ hc₂ hδ₁ hδ₂ hqc₀ hσ₀
    hgain hcl₂
  have ht_eq : tSeq₁ = tSeq₂ := funext fun j ↦ (hi₁ j).1.trans (hi₂ j).1.symm
  have hqc_cl : ∀ (T : ℝ → ℝ → ℝ) (s qc U : ℝ → ℝ) (tSeq : ℕ → ℝ),
      IsClosedLoopEventTriggeredStefan α β k Tm sr s₀ qc₀ c₁ c₂ δ₁ δ₂ T₀ T s qc U tSeq →
      (∀ t ≥ 0, qc t = closedLoopFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ t ∧
        U t = closedLoopInput c₁ c₂ δ₁ δ₂ σ₀ qc₀ t) := by
    intro T s qc U tSeq hcl t ht
    have hhi := isClosedLoopEventTriggeredStefan_induction hα hβ hk hc₁ hc₂ hδ₁ hδ₂ hqc₀ hσ₀
      hgain hcl
    have hdw := hasDwellTime_closedLoopSchedule hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain
    set j := PaperLib.Dynamics.activeEpoch (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀) t
    have hmem :=
      PaperLib.Dynamics.mem_eventTimeDomain_activeEpoch hdw.isEventSchedule hdw.tendsto_atTop ht
    rw [PaperLib.Dynamics.mem_eventTimeDomain_iff] at hmem
    have ht_eq_j : tSeq j = closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ j := (hhi j).1
    have ht_eq_j1 : tSeq (j + 1) = closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ (j + 1) := (hhi (j + 1)).1
    have ht_Icc : t ∈ Set.Icc (tSeq j) (tSeq (j + 1)) := by
      exact ⟨ht_eq_j.symm ▸ hmem.1, ht_eq_j1.symm ▸ hmem.2⟩
    have hagree := isClosedLoopEventTriggeredStefan_agree_zohStep_on_Icc hα hβ hk hcl j ht_Icc
    have hqc_t : qc t = closedLoopFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ t := by
      have h1 := hagree.1
      change qc t = zohStepFlux c₁ c₂ (tSeq j) (stefanEnergyDeficit α β k Tm sr T s (tSeq j))
        (qc (tSeq j)) t at h1
      rw [(hhi j).2.1, (hhi j).2.2.1, ht_eq_j] at h1
      exact h1.trans (closedLoopFlux_eq_zohStep_on_Icc hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain j hmem).symm
    have hlt_j1 : t < closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ (j + 1) :=
      PaperLib.Dynamics.lt_tau_activeEpoch_succ hdw.isEventSchedule hdw.tendsto_atTop t
    have hlo_j : closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ j ≤ t :=
      PaperLib.Dynamics.tau_activeEpoch_le hdw.isEventSchedule hdw.tendsto_atTop ht
    have hU_t : U t = closedLoopInput c₁ c₂ δ₁ δ₂ σ₀ qc₀ t := by
      have hU_step := (hcl.2.2.2.2.1 j t ⟨ht_eq_j.symm ▸ hlo_j, ht_eq_j1.symm ▸ hlt_j1⟩).1
      rw [hU_step, nominalSafeControl_apply, stefanBarrierH2_apply, stefanBarrierH3_apply,
        (hhi j).2.1, (hhi j).2.2.1,
        closedLoopInput_eq_on_Ico hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain j ⟨hlo_j, hlt_j1⟩,
        nominalControlVal_apply]
    exact ⟨hqc_t, hU_t⟩
  have hqc₁ := hqc_cl T₁ s₁ qc₁ U₁ tSeq₁ hcl₁
  have hqc₂ := hqc_cl T₂ s₂ qc₂ U₂ tSeq₂ hcl₂
  have hqc_eq : Set.EqOn qc₁ qc₂ (Set.Ici 0) := fun t ht ↦ (hqc₁ t ht).1.trans (hqc₂ t ht).1.symm
  have hU_eq : Set.EqOn U₁ U₂ (Set.Ici 0) := fun t ht ↦ (hqc₁ t ht).2.trans (hqc₂ t ht).2.symm
  have hsol₂' : IsOnePhaseStefanSolution α β k Tm s₀ T₀ qc₁ T₂ s₂ :=
    hcl₂.1.congr_data (fun _ _ ↦ rfl) hqc_eq.symm
  obtain ⟨hs₀, _, hT₀_reg, hT₀_ge, hT₀_bc⟩ := isInitialStefanAssum_iff.mp hass1
  have hpc₁ : IsPiecewiseContinuousOnIci qc₁ :=
    IsPiecewiseContinuousOnIci.of_continuousOn hcl₁.2.2.1
  have hnn₁ : ∀ t ≥ 0, 0 ≤ qc₁ t := fun t ht ↦ by
    rw [(hqc₁ t ht).1]
    exact (closedLoopFlux_bounds_of_nonneg hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain ht).1
  have hbdd₁ : ∃ B : ℝ, ∀ t ≥ 0, qc₁ t ≤ B := ⟨c₁ * σ₀, fun t ht ↦ by
    rw [(hqc₁ t ht).1]
    exact (closedLoopFlux_bounds_of_nonneg hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain ht).2⟩
  obtain ⟨hs_eq, hT_eq⟩ := isOnePhaseStefanSolution_unique hα hβ hk hs₀ hT₀_reg hT₀_ge hT₀_bc
    hpc₁ hnn₁ hbdd₁ hcl₁.1 hsol₂'
  exact ⟨ht_eq, hqc_eq, hU_eq, hs_eq, hT_eq⟩

end ClosedLoopSystem

/-! ### 3. Section IV-A Theorem 1 (Non-Zeno Dwell Time & Safety) and `δ₁ = 0` Witness -/

section TheoremOneAndCounterexample

/-- **Section IV-A Theorem 1** (explicit dwell-time constant `τ = minDwellTau c₁ c₂ δ₁ δ₂`):
for any controller gains $c_1, c_2, \delta_1 > 0$ and $\delta_2 \in (0, 1)$, every closed-loop
event-triggered Stefan solution satisfies the uniform inter-event dwell-time bound
$t_{j+1} - t_j \ge \tau$, excludes Zeno behavior, keeps all CBFs $h_1, h_2, h_3 \ge 0$, preserves
liquid superheating $h(x, t) \ge 0$, and maintains $0 < s_0 \le s(t) \le s_r < L$. -/
theorem theorem_one_zeno_free_and_safe_with_minDwellTau
    {c₁ c₂ δ₁ δ₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hδ₁ : 0 < δ₁) (hδ₂ : δ₂ ∈ Set.Ioo 0 1)
    {α β k L Tm sr s₀ qc₀ : ℝ} {T₀ : ℝ → ℝ}
    {T : ℝ → ℝ → ℝ} {s qc U : ℝ → ℝ} {tSeq : ℕ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k)
    (hass1 : IsInitialStefanAssum L Tm s₀ T₀)
    (hqc₀ : 0 ≤ qc₀)
    (hass_sr : IsSetpointAssum α β L Tm s₀ sr T₀)
    (hσ₀ : 0 < stefanInitEnergyDeficit α β k Tm s₀ sr T₀)
    (hgain : qc₀ / stefanInitEnergyDeficit α β k Tm s₀ sr T₀ ≤ c₁)
    (hcl : IsClosedLoopEventTriggeredStefan α β k Tm sr s₀ qc₀ c₁ c₂ δ₁ δ₂ T₀ T s qc U tSeq) :
    (∀ j : ℕ, minDwellTau c₁ c₂ δ₁ δ₂ ≤ tSeq (j + 1) - tSeq j) ∧
    ¬ PaperLib.Dynamics.IsZenoSchedule tSeq ∧
    (∀ t ≥ 0, 0 ≤ stefanBarrierH1 α β k Tm sr T s t ∧
      0 ≤ stefanBarrierH2 qc t ∧ 0 ≤ stefanBarrierH3 α β k Tm sr c₁ T s qc t) ∧
    (∀ t ≥ 0, ∀ x ∈ Set.Ioo 0 (s t), 0 ≤ stefanTempOffset Tm T x t) ∧
    (∀ t ≥ 0, 0 < s₀ ∧ s₀ ≤ s t ∧ s t ≤ sr ∧ s t < L) := by
  set σ₀ := stefanInitEnergyDeficit α β k Tm s₀ sr T₀
  have hhi := isClosedLoopEventTriggeredStefan_induction hα hβ hk hc₁ hc₂ hδ₁ hδ₂ hqc₀ hσ₀
    hgain hcl
  have hsched_eq : tSeq = closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀ :=
    funext fun j ↦ (hhi j).1
  have hdwell : ∀ j : ℕ, minDwellTau c₁ c₂ δ₁ δ₂ ≤ tSeq (j + 1) - tSeq j := fun j ↦ by
    rw [hsched_eq]
    exact closedLoopSchedule_sub_ge hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain j
  have hnzeno : ¬ PaperLib.Dynamics.IsZenoSchedule tSeq := by
    rw [hsched_eq]
    exact not_isZenoSchedule_closedLoopSchedule hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain
  have hdw := hasDwellTime_closedLoopSchedule hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain
  have hbar : ∀ t ≥ 0, 0 ≤ stefanBarrierH1 α β k Tm sr T s t ∧
      0 ≤ stefanBarrierH2 qc t ∧ 0 ≤ stefanBarrierH3 α β k Tm sr c₁ T s qc t := by
    intro t ht
    set j := PaperLib.Dynamics.activeEpoch (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀) t
    have hmem :=
      PaperLib.Dynamics.mem_eventTimeDomain_activeEpoch hdw.isEventSchedule hdw.tendsto_atTop ht
    rw [PaperLib.Dynamics.mem_eventTimeDomain_iff] at hmem
    have hmem_t : t ∈ Set.Icc (tSeq j) (tSeq (j + 1)) :=
      ⟨(hhi j).1.symm ▸ hmem.1, (hhi (j + 1)).1.symm ▸ hmem.2⟩
    have hagree := isClosedLoopEventTriggeredStefan_agree_zohStep_on_Icc hα hβ hk hcl j hmem_t
    have hstep := zohStep_margins_and_barriers_nonneg_on_Icc hc₁ hc₂ hδ₁ hδ₂
      (tSeq j) (hhi j).2.2.2.1 (hhi j).2.2.2.2.1 (hhi j).2.2.2.2.2
    have htrig_j := hcl.2.2.2.2.2 j
    have hmem' : t ∈ Set.Icc (tSeq j) (sInf (combinedTriggerSet c₁ c₂ δ₁ δ₂
        (zohStepFlux c₁ c₂ (tSeq j) (stefanEnergyDeficit α β k Tm sr T s (tSeq j)) (qc (tSeq j)))
        (zohStepH3 c₁ c₂ (tSeq j) (stefanEnergyDeficit α β k Tm sr T s (tSeq j)) (qc (tSeq j)))
        (zohStepUStar c₁ c₂ (tSeq j) (stefanEnergyDeficit α β k Tm sr T s (tSeq j)) (qc (tSeq j)))
        (tSeq j))) := ⟨hmem_t.1, htrig_j ▸ hmem_t.2⟩
    have hpt := hstep.1 t hmem'
    have h2_nn : 0 ≤ stefanBarrierH2 qc t := by
      rw [stefanBarrierH2_apply, hagree.1]; exact hpt.2.2.2.2.1
    have h3_nn : 0 ≤ stefanBarrierH3 α β k Tm sr c₁ T s qc t := by
      rw [hagree.2.2.1]; exact hpt.2.2.2.2.2
    have h1_nn : 0 ≤ stefanBarrierH1 α β k Tm sr T s t := by
      have hbal := stefanBarrierH1_sub_zero_eq_neg_integral hα hβ hk (sr := sr)
        (IsPiecewiseContinuousOnIci.of_continuousOn hcl.2.2.1) hcl.1 ht
      have hsub := closedLoopSigma_sub_eq_neg_integral_flux hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain ht
      have hqc_eq_cl : ∀ τ ≥ 0, qc τ = closedLoopFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ τ := fun τ hτ ↦ by
        set jτ := PaperLib.Dynamics.activeEpoch (closedLoopSchedule c₁ c₂ δ₁ δ₂ σ₀ qc₀) τ
        have hmemτ :=
          PaperLib.Dynamics.mem_eventTimeDomain_activeEpoch hdw.isEventSchedule hdw.tendsto_atTop hτ
        rw [PaperLib.Dynamics.mem_eventTimeDomain_iff] at hmemτ
        have hmemτ' : τ ∈ Set.Icc (tSeq jτ) (tSeq (jτ + 1)) :=
          ⟨(hhi jτ).1.symm ▸ hmemτ.1, (hhi (jτ + 1)).1.symm ▸ hmemτ.2⟩
        have hagreeτ :=
          isClosedLoopEventTriggeredStefan_agree_zohStep_on_Icc hα hβ hk hcl jτ hmemτ'
        have h1 := hagreeτ.1
        change qc τ = zohStepFlux c₁ c₂ (tSeq jτ) (stefanEnergyDeficit α β k Tm sr T s (tSeq jτ))
          (qc (tSeq jτ)) τ at h1
        rw [(hhi jτ).2.1, (hhi jτ).2.2.1, (hhi jτ).1] at h1
        exact h1.trans
          (closedLoopFlux_eq_zohStep_on_Icc hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain jτ hmemτ).symm
      have hint_eq : (∫ τ in (0 : ℝ)..t, qc τ) =
          ∫ τ in (0 : ℝ)..t, closedLoopFlux c₁ c₂ δ₁ δ₂ σ₀ qc₀ τ := by
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        rw [Set.uIcc_of_le ht] at hτ; exact hqc_eq_cl τ hτ.1
      have hsig_eq : stefanBarrierH1 α β k Tm sr T s t =
          closedLoopSigma c₁ c₂ δ₁ δ₂ σ₀ qc₀ t := by linarith
      rw [hsig_eq]
      exact closedLoopSigma_nonneg_of_nonneg hc₁ hc₂ hδ₁ hδ₂ hσ₀ hqc₀ hgain ht
    exact ⟨h1_nn, h2_nn, h3_nn⟩
  have hqc_pc : IsPiecewiseContinuousOnIci qc :=
    IsPiecewiseContinuousOnIci.of_continuousOn hcl.2.2.1
  have hL2 := lemma_two_overshoot_barriers hα hβ hk hass1 hqc_pc hcl.1
    (fun t ht ↦ (hbar t ht).1) (fun t ht ↦ (hbar t ht).2.1)
  have hsrL : sr < L := (isSetpointAssum_iff.mp hass_sr).2
  exact ⟨hdwell, hnzeno, hbar, hL2.1, fun t ht ↦
    ⟨(hL2.2.2 t ht).1, (hL2.2.2 t ht).2.1, (hL2.2.2 t ht).2.2, (hL2.2.2 t ht).2.2.trans_lt hsrL⟩⟩

/-- **Section IV-A Theorem 1** (`Analysis.tex`, lines 10–14): for any $c_1, c_2, \delta_1 > 0$ and
$\delta_2 \in (0, 1)$, there exists a positive dwell-time constant $\tau > 0$ **independent of all
PDE parameters and initial conditions** $(\alpha, \beta, k, L, T_{\mathrm{m}}, s_r, s_0,
q_{\mathrm{c}, 0}, T_0)$ such that every closed-loop solution is Zeno-free
($t_{j+1} - t_j \ge \tau$), preserves $h_1, h_2, h_3 \ge 0$, maintains liquid superheating
$h(x, t) \ge 0$, and avoids interface overshoot and domain exit ($0 < s_0 \le s(t) \le s_r < L$).
-/
theorem theorem_one_zeno_free_and_safe
    {c₁ c₂ δ₁ δ₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hδ₁ : 0 < δ₁) (hδ₂ : δ₂ ∈ Set.Ioo 0 1) :
    ∃ τ > 0, ∀ {α β k L Tm sr s₀ qc₀ : ℝ} {T₀ : ℝ → ℝ}
      {T : ℝ → ℝ → ℝ} {s qc U : ℝ → ℝ} {tSeq : ℕ → ℝ},
      0 < α → 0 < β → 0 < k →
      IsInitialStefanAssum L Tm s₀ T₀ →
      0 ≤ qc₀ →
      IsSetpointAssum α β L Tm s₀ sr T₀ →
      0 < stefanInitEnergyDeficit α β k Tm s₀ sr T₀ →
      qc₀ / stefanInitEnergyDeficit α β k Tm s₀ sr T₀ ≤ c₁ →
      IsClosedLoopEventTriggeredStefan α β k Tm sr s₀ qc₀ c₁ c₂ δ₁ δ₂ T₀ T s qc U tSeq →
      ((∀ j : ℕ, τ ≤ tSeq (j + 1) - tSeq j) ∧ ¬ PaperLib.Dynamics.IsZenoSchedule tSeq) ∧
      (∀ t ≥ 0, 0 ≤ stefanBarrierH1 α β k Tm sr T s t ∧
        0 ≤ stefanBarrierH2 qc t ∧ 0 ≤ stefanBarrierH3 α β k Tm sr c₁ T s qc t) ∧
      (∀ t ≥ 0, ∀ x ∈ Set.Ioo 0 (s t), 0 ≤ stefanTempOffset Tm T x t) ∧
      (∀ t ≥ 0, 0 < s₀ ∧ s₀ ≤ s t ∧ s t ≤ sr ∧ s t < L) := by
  refine ⟨minDwellTau c₁ c₂ δ₁ δ₂, minDwellTau_pos hc₁ hc₂ hδ₁ hδ₂, ?_⟩
  intro α β k L Tm sr s₀ qc₀ T₀ T s qc U tSeq hα hβ hk hass1 hqc₀ hass_sr hσ₀ hgain hcl
  have hmain := theorem_one_zeno_free_and_safe_with_minDwellTau hc₁ hc₂ hδ₁ hδ₂ hα hβ hk hass1
    hqc₀ hass_sr hσ₀ hgain hcl
  exact ⟨⟨hmain.1, hmain.2.1⟩, hmain.2.2.1, hmain.2.2.2.1, hmain.2.2.2.2⟩

/-- **Combined global closed-loop existence, uniqueness, and Theorem 1 safety/non-Zeno package**:
guarantees that a unique global classical closed-loop solution $(T, s, q_{\mathrm{c}}, U,
t_{\mathrm{seq}})$ exists and satisfies all conclusions of Theorem 1. -/
theorem exists_closedLoop_zeno_free_and_safe
    {α β k L Tm sr s₀ qc₀ c₁ c₂ δ₁ δ₂ : ℝ} {T₀ : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k)
    (hass1 : IsInitialStefanAssum L Tm s₀ T₀)
    (hqc₀ : 0 ≤ qc₀)
    (hass_sr : IsSetpointAssum α β L Tm s₀ sr T₀)
    (hσ₀ : 0 < stefanInitEnergyDeficit α β k Tm s₀ sr T₀)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hδ₁ : 0 < δ₁) (hδ₂ : δ₂ ∈ Set.Ioo 0 1)
    (hgain : qc₀ / stefanInitEnergyDeficit α β k Tm s₀ sr T₀ ≤ c₁) :
    ∃ (T : ℝ → ℝ → ℝ) (s qc U : ℝ → ℝ) (tSeq : ℕ → ℝ),
      IsClosedLoopEventTriggeredStefan α β k Tm sr s₀ qc₀ c₁ c₂ δ₁ δ₂ T₀ T s qc U tSeq ∧
      (∀ j : ℕ, minDwellTau c₁ c₂ δ₁ δ₂ ≤ tSeq (j + 1) - tSeq j) ∧
      ¬ PaperLib.Dynamics.IsZenoSchedule tSeq ∧
      (∀ t ≥ 0, 0 ≤ stefanBarrierH1 α β k Tm sr T s t ∧
        0 ≤ stefanBarrierH2 qc t ∧ 0 ≤ stefanBarrierH3 α β k Tm sr c₁ T s qc t) ∧
      (∀ t ≥ 0, ∀ x ∈ Set.Ioo 0 (s t), 0 ≤ stefanTempOffset Tm T x t) ∧
      (∀ t ≥ 0, 0 < s₀ ∧ s₀ ≤ s t ∧ s t ≤ sr ∧ s t < L) := by
  obtain ⟨T, s, hcl, _⟩ := exists_isClosedLoopEventTriggeredStefan hα hβ hk hass1 hqc₀ hσ₀
    hc₁ hc₂ hδ₁ hδ₂ hgain
  have hthm1 := theorem_one_zeno_free_and_safe_with_minDwellTau hc₁ hc₂ hδ₁ hδ₂ hα hβ hk hass1
    hqc₀ hass_sr hσ₀ hgain hcl
  exact ⟨T, s, _, _, _, hcl, hthm1⟩

/-- **Genuine-PDE $\delta_1 = 0$ Zeno counterexample**: on $\alpha = 1, \beta = 1, k = 1, L = 3,
T_{\mathrm{m}} = 0, s_0 = 1, s_r = 2, T_0 \equiv 0, q_{\mathrm{c}, 0} = 1, c_1 = 1, c_2 = 1,
\delta_1 = 0, \delta_2 = 1 / 2$ with truncated ZOH flux $q_{\mathrm{zoh}}(t) = \max(0, 1 - t)$, all
standing assumptions hold, there exists a genuine classical Stefan PDE solution $(T, s)$ satisfying
the held ZOH dynamics on $[0, 1]$, and both the causal ZOH triggering set and the PDE-trajectory
triggering set on $(0, 1)$ have infimum $0$ (precluding any positive dwell time). -/
theorem theorem_one_counterexample_delta1_zero :
    let q_zoh : ℝ → ℝ := fun t ↦ max 0 (1 - t)
    IsInitialStefanAssum 3 0 1 (fun _ ↦ 0) ∧
    0 ≤ (1 : ℝ) ∧
    IsSetpointAssum 1 1 3 0 1 2 (fun _ ↦ 0) ∧
    0 < stefanInitEnergyDeficit 1 1 1 0 1 2 (fun _ ↦ 0) ∧
    1 / stefanInitEnergyDeficit 1 1 1 0 1 2 (fun _ ↦ 0) ≤ (1 : ℝ) ∧
    ∃ (T : ℝ → ℝ → ℝ) (s : ℝ → ℝ),
      IsOnePhaseStefanSolution 1 1 1 0 1 (fun _ ↦ 0) q_zoh T s ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        q_zoh t = 1 + nominalSafeControl 1 1 1 0 2 1 1 T s q_zoh 0 * t) ∧
      (let σ₀ := stefanEnergyDeficit 1 1 1 0 2 T s 0
       let q₀ := q_zoh 0
       let S_zoh := combinedTriggerSet 1 1 0 (1 / 2)
         (zohStepFlux 1 1 0 σ₀ q₀) (zohStepH3 1 1 0 σ₀ q₀) (zohStepUStar 1 1 0 σ₀ q₀) 0
       let S_pde := {t ∈ Set.Ioo (0 : ℝ) 1 |
         - (1 / 2 : ℝ) * 1 * stefanBarrierH3 1 1 1 0 2 1 T s q_zoh t >
             zohInputError (nominalSafeControl 1 1 1 0 2 1 1 T s q_zoh) 0 t ∨
           zohInputError (nominalSafeControl 1 1 1 0 2 1 1 T s q_zoh) 0 t >
             combinedMu1 1 1 0 (1 / 2) * stefanBarrierH2 q_zoh t +
               (1 / 2 : ℝ) * 1 * stefanBarrierH3 1 1 1 0 2 1 T s q_zoh t}
       S_zoh = Set.Ioi 0 ∧ sInf S_zoh = 0 ∧ S_pde = Set.Ioo 0 1 ∧ sInf S_pde = 0 ∧
         ¬ ∃ τ > 0, ∀ t ∈ S_zoh, τ ≤ t - 0) := by
  intro q_zoh
  have hass1 : IsInitialStefanAssum 3 0 1 (fun _ ↦ 0) :=
    ⟨by norm_num, by norm_num, contDiffOn_const, fun _ _ ↦ le_rfl, rfl⟩
  have hass_sr : IsSetpointAssum 1 1 3 0 1 2 (fun _ ↦ 0) := by
    rw [isSetpointAssum_iff]; norm_num
  have hσ0_val : stefanInitEnergyDeficit 1 1 1 0 1 2 (fun _ ↦ 0) = 1 := by
    rw [stefanInitEnergyDeficit_apply]; norm_num
  refine ⟨hass1, by norm_num, hass_sr, by rw [hσ0_val]; norm_num, by rw [hσ0_val]; norm_num, ?_⟩
  have hq_cont : ContinuousOn q_zoh (Set.Ici 0) :=
    (continuous_const.max (continuous_const.sub continuous_id)).continuousOn
  have hq_bounds : ∀ t ≥ 0, 0 ≤ q_zoh t ∧ q_zoh t ≤ 1 := fun t _ ↦
    ⟨le_max_left _ _, max_le (by norm_num) (by linarith)⟩
  obtain ⟨T, s, hsol, _, _, _, _, _, _, _⟩ :=
    exists_isOnePhaseStefanSolution_of_continuousOn (α := 1) (β := 1) (k := 1) (Tm := 0)
      (s₀ := 1) (Q := 1) (T₀ := fun _ ↦ 0) (q := q_zoh)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) contDiffOn_const
      (fun _ _ ↦ le_rfl) rfl hq_cont hq_bounds
  have hq0 : q_zoh 0 = 1 := by norm_num [q_zoh]
  have hsig0 : stefanEnergyDeficit 1 1 1 0 2 T s 0 = 1 := by
    rw [stefanEnergyDeficit_zero_eq 1 1 1 0 2 (by norm_num) hsol.s_zero
      (fun x hx ↦ hsol.init_eq hx), hσ0_val]
  have hnom0 : nominalSafeControl 1 1 1 0 2 1 1 T s q_zoh 0 = -1 := by
    rw [nominalSafeControl_apply, stefanBarrierH2_apply, stefanBarrierH3_apply, hq0, hsig0]
    norm_num
  refine ⟨T, s, hsol, fun t ht ↦ ?_, ?_⟩
  · have hmax : max (0 : ℝ) (1 - t) = 1 - t := max_eq_right (by linarith [ht.2])
    dsimp only [q_zoh]; rw [hmax, hnom0]; ring
  · have hsig_Icc : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        stefanEnergyDeficit 1 1 1 0 2 T s t = 1 - t + (1 / 2 : ℝ) * t ^ 2 := fun t ht ↦ by
      have hbal := stefanBarrierH1_sub_zero_eq_neg_integral (α := 1) (β := 1) (k := 1)
        (Tm := 0) (s₀ := 1) (sr := 2) (by norm_num) (by norm_num) (by norm_num)
        (IsPiecewiseContinuousOnIci.of_continuousOn hq_cont) hsol ht.1
      rw [stefanBarrierH1_apply, hσ0_val] at hbal
      have hint : (∫ τ in (0 : ℝ)..t, q_zoh τ) = t - (1 / 2 : ℝ) * t ^ 2 := by
        have hcongr : (∫ τ in (0 : ℝ)..t, q_zoh τ) = ∫ τ in (0 : ℝ)..t, (1 - τ) := by
          refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
          rw [Set.uIcc_of_le ht.1] at hτ
          exact max_eq_right (by linarith [hτ.2, ht.2])
        have hder : ∀ τ : ℝ, HasDerivAt (fun x : ℝ ↦ x - (1 / 2 : ℝ) * x ^ 2) (1 - τ) τ :=
          fun τ ↦ by
            have hp := ((hasDerivAt_id τ).mul (hasDerivAt_id τ)).const_mul (1 / 2 : ℝ)
            have hp' : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) τ τ :=
              (hp.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
                dsimp only [Pi.mul_apply, id_eq]; ring)).congr_deriv (by
                dsimp only [id_eq]; ring)
            exact ((hasDerivAt_id τ).sub hp').congr_of_eventuallyEq
              (Eventually.of_forall fun _ ↦ rfl)
        rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hder τ)
          (continuous_const.sub continuous_id).continuousOn.intervalIntegrable]
        ring
      linarith
    have hSzoh : combinedTriggerSet 1 1 0 (1 / 2)
        (zohStepFlux 1 1 0 (stefanEnergyDeficit 1 1 1 0 2 T s 0) (q_zoh 0))
        (zohStepH3 1 1 0 (stefanEnergyDeficit 1 1 1 0 2 T s 0) (q_zoh 0))
        (zohStepUStar 1 1 0 (stefanEnergyDeficit 1 1 1 0 2 T s 0) (q_zoh 0)) 0 = Set.Ioi 0 := by
      rw [hsig0, hq0]
      exact combinedTriggerSet_delta1_zero_eq_Ioi
    have hSpde : {t ∈ Set.Ioo (0 : ℝ) 1 |
        -(1 / 2 : ℝ) * 1 * stefanBarrierH3 1 1 1 0 2 1 T s q_zoh t >
            zohInputError (nominalSafeControl 1 1 1 0 2 1 1 T s q_zoh) 0 t ∨
          zohInputError (nominalSafeControl 1 1 1 0 2 1 1 T s q_zoh) 0 t >
            combinedMu1 1 1 0 (1 / 2) * stefanBarrierH2 q_zoh t +
              (1 / 2 : ℝ) * 1 * stefanBarrierH3 1 1 1 0 2 1 T s q_zoh t} = Set.Ioo 0 1 := by
      ext t
      refine ⟨fun h ↦ h.1, fun ht ↦ ⟨ht, Or.inr ?_⟩⟩
      have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
      have hqt : q_zoh t = 1 - t := max_eq_right (by linarith [ht.2])
      have hsigt : stefanEnergyDeficit 1 1 1 0 2 T s t = 1 - t + (1 / 2 : ℝ) * t ^ 2 :=
        hsig_Icc t ht_Icc
      have hμ0 : combinedMu1 1 1 0 (1 / 2) = 0 :=
        combinedMu1_eq_zero_of_delta1_zero 1 (by norm_num)
      rw [zohInputError_apply, nominalSafeControl_apply, hnom0, stefanBarrierH2_apply,
        stefanBarrierH3_apply, hμ0, hqt, hsigt]
      nlinarith [ht.1, sq_nonneg t]
    have hinf_zoh : sInf (combinedTriggerSet 1 1 0 (1 / 2)
        (zohStepFlux 1 1 0 (stefanEnergyDeficit 1 1 1 0 2 T s 0) (q_zoh 0))
        (zohStepH3 1 1 0 (stefanEnergyDeficit 1 1 1 0 2 T s 0) (q_zoh 0))
        (zohStepUStar 1 1 0 (stefanEnergyDeficit 1 1 1 0 2 T s 0) (q_zoh 0)) 0) = 0 := by
      rw [hSzoh, csInf_Ioi]
    have hinf_pde : sInf (Set.Ioo (0 : ℝ) 1) = 0 := by
      refine le_antisymm ?_ (le_csInf ⟨1 / 2, by norm_num⟩ fun x hx ↦ hx.1.le)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hmem : min (ε / 2) (1 / 2) ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_min (half_pos hε) (by norm_num),
          (min_le_right _ _).trans_lt (by norm_num)⟩
      have hle := csInf_le ⟨0, fun _ (hx : _ ∈ Set.Ioo (0 : ℝ) 1) ↦ hx.1.le⟩ hmem
      linarith [min_le_left (ε / 2) (1 / 2)]
    refine ⟨hSzoh, hinf_zoh, hSpde, by rw [hSpde, hinf_pde], ?_⟩
    rintro ⟨τ, hτ_pos, hτ⟩
    have hmem : min (τ / 2) 1 ∈ combinedTriggerSet 1 1 0 (1 / 2)
        (zohStepFlux 1 1 0 (stefanEnergyDeficit 1 1 1 0 2 T s 0) (q_zoh 0))
        (zohStepH3 1 1 0 (stefanEnergyDeficit 1 1 1 0 2 T s 0) (q_zoh 0))
        (zohStepUStar 1 1 0 (stefanEnergyDeficit 1 1 1 0 2 T s 0) (q_zoh 0)) 0 := by
      rw [hSzoh, Set.mem_Ioi]; exact lt_min (half_pos hτ_pos) zero_lt_one
    have hle := hτ _ hmem
    linarith [min_le_left (τ / 2) 1]

end TheoremOneAndCounterexample

end Papers.arxiv_2210_01454
