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

public import Papers.arxiv_2210_01454.BacksteppingKernels
public import Papers.arxiv_2210_01454.SafetyAndZeno

import PaperLib.MeasureTheory.Integral.MovingBoundaryWedge
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Closed-Loop State Norm Equivalence, Combined Lyapunov Decay, PDE Disproofs, and Zinc Benchmark

Formalizes the closed-loop state norm $\Phi(t)$, two-sided norm equivalence between $\Phi(t)$ and
the combined target-PDE/actuator Lyapunov functional $\bar V(t) = V(t) + p V_h(t)$, the repaired
combined Lyapunov dissipation rate $\bar b$ and piecewise-smooth exponential decay across unbounded
event schedules, genuine-PDE counterexamples for two algebraic statement discrepancies in Section IV
of Koga, Demir, and Krstic (`arXiv:2210.01454v1`), and the Section V linear-temperature-profile
zinc solidification benchmark, under standard Lean axioms.

## Main declarations

* **Closed-loop state squared norm (`\eqref{eq:Phi-def}`)**: `stefanStateNormSq`,
  `stefanStateNormSq_nonneg`, `stefanStateNormSq_zero_eq`, `stefanStateNormSq_eq_zero_iff`,
  `stefanStateNormSq_eq_zero_iff_of_isOnePhaseStefanSolution`, `continuousOn_stefanStateNormSq`.
* **Combined Lyapunov weights, decay rate, and event-schedule decay (`\eqref{eq:Vbar-def}`–
  `\eqref{eq:Vbar-der}`)**: `stefanLyapunovWeightQ`, `stefanLyapunovWeightQ_pos`,
  `stefanLyapunovWeightP`, `stefanLyapunovWeightP_pos`, `stefanCombinedDecayBarB`,
  `stefanCombinedDecayBarB_pos`, `stefanCombinedDecayBarB_eq_min`,
  `combined_lyapunov_dissipation_le`, `exp_decay_of_deriv_le_on_Ioi`,
  `exp_decay_of_deriv_le_on_Ioi_of_le`, `exp_decay_of_piecewise_deriv_le_on_schedule`,
  `exp_decay_of_piecewise_deriv_le_on_schedule_of_le`.
* **Two-sided norm equivalence between $\bar V(t)$ and $\Phi(t)$**: `stefanCombinedUpperConst`,
  `stefanCombinedUpperConst_pos`, `stefanCombinedLowerConst`, `stefanCombinedLowerConst_pos`,
  `stefanBarrierH1_sq_le`, `combined_energy_le_stefanStateNormSq`,
  `stefanStateNormSq_le_combined_energy`.
* **Genuine-PDE statement-discrepancy witnesses and Section V benchmark**:
  `m1_paper_formula_pde_counterexample`, `closedLoop_barrierH3_exp_lower_bound`,
  `combined_lyapunov_paper_barB_pde_counterexample`, `stefanLinearInitTemp`,
  `stefanInitEnergyDeficit_linearInitTemp`, `section_five_zinc_simulation_assumptions`.

## Source correspondence

Labels refer to `tex/{Analysis,Simulations}.tex`
(`arXiv:2210.01454v1`):
* `\label{eq:Phi-def}` (`Analysis.tex`, line 90): `stefanStateNormSq`, `stefanStateNormSq_nonneg`,
  `stefanStateNormSq_zero_eq`, `stefanStateNormSq_eq_zero_iff`, `continuousOn_stefanStateNormSq`,
  `combined_energy_le_stefanStateNormSq`, `stefanStateNormSq_le_combined_energy`.
* `\label{eq:Vbar-def}` and `\label{eq:Vbar-der}` (`Analysis.tex`, lines 129–139):
  `stefanLyapunovWeightQ`, `stefanLyapunovWeightP`, `stefanCombinedDecayBarB`,
  `combined_lyapunov_dissipation_le`, `exp_decay_of_piecewise_deriv_le_on_schedule`,
  `exp_decay_of_piecewise_deriv_le_on_schedule_of_le`.
* `\label{eq:m1-sol}` (`Analysis.tex`, line 47): `m1_paper_formula_pde_counterexample`.
* `Simulations.tex` (line 2): `stefanLinearInitTemp`, `stefanInitEnergyDeficit_linearInitTemp`,
  `section_five_zinc_simulation_assumptions`.

## Formalization Notes

* In `\eqref{eq:m1-sol}` (`tex/Analysis.tex`, line 47), the linear $h_3(t_j)$ coefficient is printed
  as $c_2(c_1 + c_2(1 - \delta_2))$ rather than $(\mu_1 + c_1 + (1 - \delta_2)c_2)c_2$;
  `m1_paper_formula_pde_counterexample` exhibits a genuine closed-loop Stefan PDE trajectory on
  which the actual margin $m_1(t)$ strictly differs from the printed quadratic throughout
  $(t_0, t_1)$.
* In `\eqref{eq:Vbar-der}` (`tex/Analysis.tex`, line 135), combining
  $\dot V + p \dot V_h \le -b V - \frac{2 s_r}{k^2} h_3^2 - \frac{p c_1^2 \mu_1}{2} h_1^2 +
  a \dot s V$ with $\bar V = V + p\bigl(\frac{1}{2} h_3^2 + c_1 \mu_1 h_1^2\bigr)$ at
  $p = \frac{8 s_r}{c_2 k^2 (1 - \delta_2)}$ yields the decay rate
  $\bar b = \min\{b, \frac{1}{2} c_2(1 - \delta_2), \frac{1}{2} c_1\}$ (`stefanCombinedDecayBarB`)
  rather than the unscaled $\min\{b, 2 s_r / k^2\}$;
  `combined_lyapunov_paper_barB_pde_counterexample` constructs a genuine closed-loop Stefan PDE
  trajectory satisfying all standing assumptions on which the bound
  $\bar V(t) \le e^{a s_r} \bar V(0) e^{-\bar b_{\mathrm{paper}} t}$ (`Analysis.tex`, line 138)
  fails for every $\varepsilon > 0$.
-/

@[expose] public section

namespace Papers.arxiv_2210_01454

open Filter MeasureTheory PDE Set intervalIntegral
open scoped Topology

/-! ### 1. Closed-Loop State Squared Norm $\Phi(t)$ -/
section StateNorm
/-- Closed-loop state squared norm functional
$\Phi(t) = \int_0^{s(t)} (T(x, t) - T_{\mathrm{m}})^2\,\mathrm{d}x + (s(t) - s_r)^2 +
q_{\mathrm{c}}(t)^2$ measuring distance from the melting-setpoint equilibrium
$(T \equiv T_{\mathrm{m}}, s = s_r, q_{\mathrm{c}} = 0)$. -/
noncomputable def stefanStateNormSq (Tm sr : ℝ) (T : ℝ → ℝ → ℝ) (s qc : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..(s t), (T x t - Tm) ^ 2) + (s t - sr) ^ 2 + qc t ^ 2
theorem stefanStateNormSq_def (Tm sr : ℝ) (T : ℝ → ℝ → ℝ) (s qc : ℝ → ℝ) :
    stefanStateNormSq Tm sr T s qc =
      fun t ↦ (∫ x in (0 : ℝ)..(s t), (T x t - Tm) ^ 2) + (s t - sr) ^ 2 + qc t ^ 2 := rfl
@[simp, grind =] theorem stefanStateNormSq_apply (Tm sr : ℝ) (T : ℝ → ℝ → ℝ) (s qc : ℝ → ℝ)
    (t : ℝ) : stefanStateNormSq Tm sr T s qc t =
      (∫ x in (0 : ℝ)..(s t), (T x t - Tm) ^ 2) + (s t - sr) ^ 2 + qc t ^ 2 := rfl
/-- Nonnegativity $0 \le \Phi(t)$ whenever $0 \le s(t)$. -/
theorem stefanStateNormSq_nonneg (Tm sr : ℝ) (T : ℝ → ℝ → ℝ) {s : ℝ → ℝ} (qc : ℝ → ℝ) {t : ℝ}
    (hs : 0 ≤ s t) : 0 ≤ stefanStateNormSq Tm sr T s qc t := by
  rw [stefanStateNormSq_apply]
  have hint := intervalIntegral.integral_nonneg (μ := volume) hs fun x _ ↦ sq_nonneg (T x t - Tm)
  positivity
/-- Initial evaluation of `stefanStateNormSq` at $t = 0$ along any classical one-phase Stefan
solution $(T, s)$ with $q_{\mathrm{c}}(0) = q_{\mathrm{c}, 0}$. -/
theorem stefanStateNormSq_zero_eq {α β k Tm s₀ sr qc₀ : ℝ} {T₀ qc : ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    {s : ℝ → ℝ} (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ qc T s) (hqc0 : qc 0 = qc₀) :
    stefanStateNormSq Tm sr T s qc 0 =
      (∫ x in (0 : ℝ)..s₀, (T₀ x - Tm) ^ 2) + (s₀ - sr) ^ 2 + qc₀ ^ 2 := by
  rw [stefanStateNormSq_apply, hsol.s_zero, hqc0]; congr 2
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le hsol.s₀_pos.le] at hx; rw [hsol.init_eq hx]

private lemma eq_zero_on_Icc_of_integral_sq_eq_zero {f : ℝ → ℝ} {b : ℝ}
    (hb : 0 < b) (hf : ContinuousOn f (Set.Icc 0 b))
    (hint : (∫ x in (0 : ℝ)..b, f x ^ 2) = 0) : ∀ x ∈ Set.Icc 0 b, f x = 0 := by
  intro x₀ hx₀; by_contra hne
  have hpos : 0 < f x₀ ^ 2 := sq_pos_of_ne_zero hne
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousWithinAt_iff.mp ((hf.pow 2) x₀ hx₀) (f x₀ ^ 2 / 2) (half_pos hpos)
  set u := max 0 (x₀ - δ / 2); set v := min b (x₀ + δ / 2)
  have hu0 : 0 ≤ u := le_max_left _ _; have hvb : v ≤ b := min_le_left _ _
  have huv : u < v := max_lt (lt_min hb (by linarith [hx₀.1]))
    (lt_min (by linarith [hx₀.2]) (by linarith))
  have hint_sub : ∀ c d : ℝ, c ∈ Set.Icc 0 b → d ∈ Set.Icc 0 b →
      IntervalIntegrable (fun x ↦ f x ^ 2) volume c d := fun c d hc hd ↦
    ((hf.pow 2).mono (Set.uIcc_subset_Icc hc hd)).intervalIntegrable
  have hu_mem : u ∈ Set.Icc 0 b := ⟨hu0, huv.le.trans hvb⟩
  have hv_mem : v ∈ Set.Icc 0 b := ⟨hu0.trans huv.le, hvb⟩
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hint_sub 0 u ⟨le_rfl, hb.le⟩ hu_mem) (hint_sub u b hu_mem ⟨hb.le, le_rfl⟩)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hint_sub u v hu_mem hv_mem) (hint_sub v b hv_mem ⟨hb.le, le_rfl⟩)
  have hnn1 : 0 ≤ ∫ x in (0 : ℝ)..u, f x ^ 2 :=
    intervalIntegral.integral_nonneg hu0 fun _ _ ↦ sq_nonneg _
  have hnn3 : 0 ≤ ∫ x in v..b, f x ^ 2 :=
    intervalIntegral.integral_nonneg hvb fun _ _ ↦ sq_nonneg _
  have hmid : (v - u) * (f x₀ ^ 2 / 2) ≤ ∫ x in u..v, f x ^ 2 := by
    have hm := intervalIntegral.integral_mono_on huv.le
      (intervalIntegrable_const (c := f x₀ ^ 2 / 2)) (hint_sub u v hu_mem hv_mem) fun x hx ↦ by
        have hdist : dist x x₀ < δ := by
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith [le_max_right (0 : ℝ) (x₀ - δ / 2), hx.1],
            by linarith [min_le_right b (x₀ + δ / 2), hx.2]⟩
        have hlt : |f x ^ 2 - f x₀ ^ 2| < f x₀ ^ 2 / 2 := by
          simpa [Real.dist_eq, Pi.pow_apply] using hδ ⟨hu0.trans hx.1, hx.2.trans hvb⟩ hdist
        linarith [(abs_lt.mp hlt).1]
    rwa [intervalIntegral.integral_const, smul_eq_mul] at hm
  linarith [mul_pos (sub_pos.mpr huv) (half_pos hpos)]

/-- Equilibrium definiteness: for $0 < s(t)$ and continuous spatial temperature slice
$x \mapsto T(x, t)$ on $[0, s(t)]$, $\Phi(t) = 0$ holds if and only if $T(\cdot, t) \equiv
T_{\mathrm{m}}$ on $[0, s(t)]$, $s(t) = s_r$, and $q_{\mathrm{c}}(t) = 0$. -/
theorem stefanStateNormSq_eq_zero_iff {Tm sr : ℝ} {T : ℝ → ℝ → ℝ} {s qc : ℝ → ℝ} {t : ℝ}
    (hs : 0 < s t) (hT : ContinuousOn (fun x ↦ T x t) (Set.Icc 0 (s t))) :
    stefanStateNormSq Tm sr T s qc t = 0 ↔
      (∀ x ∈ Set.Icc 0 (s t), T x t = Tm) ∧ s t = sr ∧ qc t = 0 := by
  rw [stefanStateNormSq_apply]; constructor
  · intro h0
    have hint_nn : 0 ≤ ∫ x in (0 : ℝ)..(s t), (T x t - Tm) ^ 2 :=
      intervalIntegral.integral_nonneg hs.le fun _ _ ↦ sq_nonneg _
    have hint0 : (∫ x in (0 : ℝ)..(s t), (T x t - Tm) ^ 2) = 0 :=
      by linarith [sq_nonneg (s t - sr), sq_nonneg (qc t)]
    have hs0 : (s t - sr) ^ 2 = 0 := by linarith [sq_nonneg (s t - sr), sq_nonneg (qc t)]
    have hq0 : qc t ^ 2 = 0 := by linarith [sq_nonneg (s t - sr), sq_nonneg (qc t)]
    have hf0 := eq_zero_on_Icc_of_integral_sq_eq_zero hs (hT.sub continuousOn_const) hint0
    exact ⟨fun x hx ↦ sub_eq_zero.mp (hf0 x hx),
      sub_eq_zero.mp (sq_eq_zero_iff.mp hs0), sq_eq_zero_iff.mp hq0⟩
  · rintro ⟨hTx, hst, hqct⟩
    have hint0 : (∫ x in (0 : ℝ)..(s t), (T x t - Tm) ^ 2) = 0 := by
      refine (intervalIntegral.integral_congr fun x hx ↦ ?_).trans intervalIntegral.integral_zero
      rw [Set.uIcc_of_le hs.le] at hx; simp [hTx x hx]
    rw [hint0, hst, sub_self, hqct]; ring

/-- Equilibrium definiteness of `stefanStateNormSq` along any classical one-phase Stefan solution
at $t \ge 0$. -/
theorem stefanStateNormSq_eq_zero_iff_of_isOnePhaseStefanSolution
    {α β k Tm s₀ sr : ℝ} {T₀ qc : ℝ → ℝ} {T : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ qc T s) {t : ℝ} (ht : 0 ≤ t) :
    stefanStateNormSq Tm sr T s qc t = 0 ↔
      (∀ x ∈ Set.Icc 0 (s t), T x t = Tm) ∧ s t = sr ∧ qc t = 0 :=
  stefanStateNormSq_eq_zero_iff (hsol.s_pos ht) (hsol.continuousOn_T_slice ht)

/-- Continuity of $t \mapsto \Phi(t)$ on $[0, \infty)$ along any classical one-phase Stefan
solution with continuous boundary heat flux $q_{\mathrm{c}}$ on $[0, \infty)$. -/
theorem continuousOn_stefanStateNormSq {α β k Tm s₀ : ℝ} (sr : ℝ) {T₀ qc : ℝ → ℝ}
    {T : ℝ → ℝ → ℝ} {s : ℝ → ℝ} (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ qc T s)
    (hqc : ContinuousOn qc (Set.Ici 0)) :
    ContinuousOn (stefanStateNormSq Tm sr T s qc) (Set.Ici 0) := by
  intro t₀ ht₀; set b : ℝ := t₀ + 1
  have hb_pos : 0 < b := by dsimp [b]; linarith [mem_Ici.mp ht₀]
  have ht₀_lt : t₀ < b := by dsimp [b]; linarith
  have hs_Icc : ContinuousOn s (Set.Icc 0 b) := hsol.continuousOn_s.mono Set.Icc_subset_Ici_self
  obtain ⟨tmax, htmax_mem, htmax_le⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hb_pos.le⟩ hs_Icc
  set B : ℝ := s tmax
  have h0B : (0 : ℝ) ∈ Set.Icc 0 B := ⟨le_rfl, (hsol.s_pos htmax_mem.1).le⟩
  have hs_maps : MapsTo s (Set.Icc 0 b) (Set.Icc 0 B) :=
    fun t ht ↦ ⟨hsol.s_nonneg ht.1, isMaxOn_iff.mp htmax_le t ht⟩
  let F : ℝ → ℝ → ℝ := fun x t ↦ (T (max 0 (min x (s t))) t - Tm) ^ 2
  have hs_snd : ContinuousOn (fun p : ℝ × ℝ ↦ s p.2) (Set.Icc 0 B ×ˢ Set.Icc 0 b) :=
    hs_Icc.comp continuousOn_snd mapsTo_snd_prod
  have hclamp_cont : ContinuousOn (fun p : ℝ × ℝ ↦ (max 0 (min p.1 (s p.2)), p.2))
      (Set.Icc 0 B ×ˢ Set.Icc 0 b) :=
    (continuousOn_const.sup (continuousOn_fst.inf hs_snd)).prodMk continuousOn_snd
  have hclamp_maps : MapsTo (fun p : ℝ × ℝ ↦ (max 0 (min p.1 (s p.2)), p.2))
      (Set.Icc 0 B ×ˢ Set.Icc 0 b) (stefanClosedDomain s) :=
    fun p hp ↦ ⟨hp.2.1, le_max_left _ _, max_le (hsol.s_nonneg hp.2.1) (min_le_right _ _)⟩
  have hF_cont : ContinuousOn (Function.uncurry F) (Set.Icc 0 B ×ˢ Set.Icc 0 b) :=
    ((hsol.continuousOn_T.comp hclamp_cont hclamp_maps).sub continuousOn_const).pow 2
  have hint_cont :
      ContinuousOn (fun t ↦ ∫ x in (0 : ℝ)..(s t), (T x t - Tm) ^ 2) (Set.Icc 0 b) := by
    refine (intervalIntegral.continuousOn_integral_upper_of_continuousOn
      hF_cont h0B hs_Icc hs_maps).congr fun t ht ↦
      intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (hsol.s_nonneg ht.1)] at hx; dsimp [F]
    rw [min_eq_left hx.2, max_eq_right hx.1]
  have hPhi_Icc : ContinuousOn (stefanStateNormSq Tm sr T s qc) (Set.Icc 0 b) :=
    (hint_cont.add ((hs_Icc.sub continuousOn_const).pow 2)).add
      ((hqc.mono Set.Icc_subset_Ici_self).pow 2)
  exact (hPhi_Icc t₀ ⟨ht₀, ht₀_lt.le⟩).mono_of_mem_nhdsWithin
    (mem_nhdsWithin.mpr ⟨Set.Iio b, isOpen_Iio, ht₀_lt, fun _ ⟨hτb, hτ0⟩ ↦ ⟨hτ0, hτb.le⟩⟩)
end StateNorm

/-! ### 2. Combined Lyapunov Weights, Repaired Decay Rate, and Piecewise Event-Schedule Decay -/
section CombinedDissipationAndScheduleDecay

/-- Auxiliary $h_1$-CBF weight $q = 2 c_1 \mu_1$ inside `stefanActuatorLyapunov`. -/
def stefanLyapunovWeightQ (c₁ μ₁ : ℝ) : ℝ := 2 * c₁ * μ₁
theorem stefanLyapunovWeightQ_def (c₁ μ₁ : ℝ) : stefanLyapunovWeightQ c₁ μ₁ = 2 * c₁ * μ₁ := rfl
@[simp, grind =] theorem stefanLyapunovWeightQ_apply (c₁ μ₁ : ℝ) :
    stefanLyapunovWeightQ c₁ μ₁ = 2 * c₁ * μ₁ := rfl
/-- Strict positivity $q > 0$ when $c_1 > 0$ and $\mu_1 > 0$. -/
theorem stefanLyapunovWeightQ_pos {c₁ μ₁ : ℝ} (hc₁ : 0 < c₁) (hμ₁ : 0 < μ₁) :
    0 < stefanLyapunovWeightQ c₁ μ₁ := by rw [stefanLyapunovWeightQ_apply]; positivity

/-- Combined Lyapunov coupling weight $p = \frac{8 s_r}{c_2 k^2 (1 - \delta_2)}$ scaling
`stefanActuatorLyapunov` in $\bar V = V + p V_h$. -/
noncomputable def stefanLyapunovWeightP (k sr c₂ δ₂ : ℝ) : ℝ := 8 * sr / (c₂ * k ^ 2 * (1 - δ₂))
theorem stefanLyapunovWeightP_def (k sr c₂ δ₂ : ℝ) :
    stefanLyapunovWeightP k sr c₂ δ₂ = 8 * sr / (c₂ * k ^ 2 * (1 - δ₂)) := rfl
@[simp, grind =] theorem stefanLyapunovWeightP_apply (k sr c₂ δ₂ : ℝ) :
    stefanLyapunovWeightP k sr c₂ δ₂ = 8 * sr / (c₂ * k ^ 2 * (1 - δ₂)) := rfl
/-- Strict positivity $p > 0$ when $k > 0$, $s_r > 0$, $c_2 > 0$, and $\delta_2 < 1$. -/
theorem stefanLyapunovWeightP_pos {k sr c₂ δ₂ : ℝ}
    (hk : 0 < k) (hsr : 0 < sr) (hc₂ : 0 < c₂) (hδ₂ : δ₂ < 1) :
    0 < stefanLyapunovWeightP k sr c₂ δ₂ := by
  rw [stefanLyapunovWeightP_apply]; have : 0 < 1 - δ₂ := sub_pos.mpr hδ₂; positivity

/-- Combined Lyapunov exponential decay rate
$\bar b = \min\bigl\{b, \min\bigl\{\frac{c_2(1 - \delta_2)}{2}, \frac{c_1}{2}\bigr\}\bigr\}$ for
$\bar V = V + p V_h$. -/
noncomputable def stefanCombinedDecayBarB (b c₁ c₂ δ₂ : ℝ) : ℝ :=
  min b (min (c₂ * (1 - δ₂) / 2) (c₁ / 2))
theorem stefanCombinedDecayBarB_def (b c₁ c₂ δ₂ : ℝ) :
    stefanCombinedDecayBarB b c₁ c₂ δ₂ = min b (min (c₂ * (1 - δ₂) / 2) (c₁ / 2)) := rfl
@[simp, grind =] theorem stefanCombinedDecayBarB_apply (b c₁ c₂ δ₂ : ℝ) :
    stefanCombinedDecayBarB b c₁ c₂ δ₂ = min b (min (c₂ * (1 - δ₂) / 2) (c₁ / 2)) := rfl
/-- Strict positivity $\bar b > 0$ when $b > 0$, $c_1 > 0$, $c_2 > 0$, and $\delta_2 < 1$. -/
theorem stefanCombinedDecayBarB_pos {b c₁ c₂ δ₂ : ℝ}
    (hb : 0 < b) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hδ₂ : δ₂ < 1) :
    0 < stefanCombinedDecayBarB b c₁ c₂ δ₂ := by
  rw [stefanCombinedDecayBarB_apply]; have : 0 < 1 - δ₂ := sub_pos.mpr hδ₂
  exact lt_min hb (lt_min (by positivity) (by positivity))
/-- Whenever $b \le c_1 / 2$, `stefanCombinedDecayBarB b c₁ c₂ δ₂` simplifies to
$\min\{b, c_2(1 - \delta_2) / 2\}$. -/
theorem stefanCombinedDecayBarB_eq_min {b c₁ : ℝ} (c₂ δ₂ : ℝ) (hb : b ≤ c₁ / 2) :
    stefanCombinedDecayBarB b c₁ c₂ δ₂ = min b (c₂ * (1 - δ₂) / 2) := by
  rw [stefanCombinedDecayBarB_apply, min_comm (c₂ * (1 - δ₂) / 2) (c₁ / 2), ← min_assoc,
    min_eq_left hb]

/-- Combined Lyapunov dissipation inequality: when $q = 2 c_1 \mu_1$,
$p = \frac{8 s_r}{c_2 k^2 (1 - \delta_2)}$, and $0 < \mu_1 \le (1 - \delta_2) c_2$, combining
$\dot V \le -b V + \frac{2 s_r}{k^2} h_3^2 + a \dot s V$ with
$\dot V_h \le -(c_2(1 - \delta_2) - \frac{\mu_1}{2}) h_3^2 - \frac{c_1^2 \mu_1}{2} h_1^2$ yields
$\dot V + p \dot V_h \le -\bar b (V + p V_h) + a \dot s (V + p V_h)$. -/
theorem combined_lyapunov_dissipation_le
    {k sr c₁ c₂ μ₁ δ₂ : ℝ} (b : ℝ) {a s' V h₁ h₃ dV dVh : ℝ}
    (hk : 0 < k) (hsr : 0 < sr) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hμ₁ : 0 < μ₁) (hμ₁_le : μ₁ ≤ (1 - δ₂) * c₂) (hδ₂ : δ₂ < 1)
    (ha : 0 ≤ a) (hs' : 0 ≤ s') (hV : 0 ≤ V)
    (hdV : dV ≤ -b * V + (2 * sr / k ^ 2) * h₃ ^ 2 + a * s' * V)
    (hdVh : dVh ≤ -(c₂ * (1 - δ₂) - μ₁ / 2) * h₃ ^ 2 - (c₁ ^ 2 * μ₁ / 2) * h₁ ^ 2) :
    let q := stefanLyapunovWeightQ c₁ μ₁
    let p := stefanLyapunovWeightP k sr c₂ δ₂
    dV + p * dVh ≤
      -stefanCombinedDecayBarB b c₁ c₂ δ₂ * (V + p * stefanActuatorLyapunov q h₁ h₃) +
        a * s' * (V + p * stefanActuatorLyapunov q h₁ h₃) := by
  intro q p; set barB := stefanCombinedDecayBarB b c₁ c₂ δ₂
  have h1δ₂ : 0 < 1 - δ₂ := sub_pos.mpr hδ₂
  have hp_pos : 0 < p := stefanLyapunovWeightP_pos hk hsr hc₂ hδ₂
  have hq_pos : 0 < q := stefanLyapunovWeightQ_pos hc₁ hμ₁
  have hp_dVh : p * dVh ≤ -p * (c₂ * (1 - δ₂) - μ₁ / 2) * h₃ ^ 2 -
      p * (c₁ ^ 2 * μ₁ / 2) * h₁ ^ 2 := by linarith [mul_le_mul_of_nonneg_left hdVh hp_pos.le]
  have hcoeff_h3 : p * (c₂ * (1 - δ₂) / 2) ≤ p * (c₂ * (1 - δ₂) - μ₁ / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hp_pos.le
  have hp_cancel : p * (c₂ * (1 - δ₂) / 2) = 4 * sr / k ^ 2 := by
    dsimp only [p]; rw [stefanLyapunovWeightP_apply]; field_simp [hc₂.ne', hk.ne', h1δ₂.ne']; ring
  have hh3_dissip : (2 * sr / k ^ 2) * h₃ ^ 2 - p * (c₂ * (1 - δ₂) - μ₁ / 2) * h₃ ^ 2 ≤
      -(2 * sr / k ^ 2) * h₃ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_right hcoeff_h3 (sq_nonneg h₃); rw [hp_cancel] at hm
    linarith [show (4 * sr / k ^ 2) * h₃ ^ 2 = 2 * ((2 * sr / k ^ 2) * h₃ ^ 2) by ring]
  have hb_V : -b * V ≤ -barB * V := by
    have hle : barB ≤ b := by
      dsimp only [barB]; rw [stefanCombinedDecayBarB_apply]; exact min_le_left _ _
    nlinarith
  have hb_h3 : -(2 * sr / k ^ 2) * h₃ ^ 2 ≤ -barB * ((p / 2) * h₃ ^ 2) := by
    have hle : barB ≤ c₂ * (1 - δ₂) / 2 := by
      dsimp only [barB]; rw [stefanCombinedDecayBarB_apply]
      exact (min_le_right _ _).trans (min_le_left _ _)
    have hm := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ p / 2)
    have hval : (c₂ * (1 - δ₂) / 2) * (p / 2) = 2 * sr / k ^ 2 := by
      linear_combination (1 / 2 : ℝ) * hp_cancel
    linarith [mul_le_mul_of_nonneg_right (hm.trans_eq hval) (sq_nonneg h₃)]
  have hb_h1 : -p * (c₁ ^ 2 * μ₁ / 2) * h₁ ^ 2 ≤ -barB * ((p * q / 2) * h₁ ^ 2) := by
    have hle : barB ≤ c₁ / 2 := by
      dsimp only [barB]; rw [stefanCombinedDecayBarB_apply]
      exact (min_le_right _ _).trans (min_le_right _ _)
    have hm := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ p * q / 2)
    have hval : (c₁ / 2) * (p * q / 2) = p * (c₁ ^ 2 * μ₁ / 2) := by
      dsimp only [q]; rw [stefanLyapunovWeightQ_apply]; ring
    linarith [mul_le_mul_of_nonneg_right (hm.trans_eq hval) (sq_nonneg h₁)]
  have has_nn : 0 ≤ a * s' * (p * stefanActuatorLyapunov q h₁ h₃) :=
    mul_nonneg (mul_nonneg ha hs') (by rw [stefanActuatorLyapunov_apply]; positivity)
  have hexp_Vh : p * stefanActuatorLyapunov q h₁ h₃ = (p / 2) * h₃ ^ 2 + (p * q / 2) * h₁ ^ 2 := by
    rw [stefanActuatorLyapunov_apply]; ring
  rw [hexp_Vh] at has_nn ⊢; linarith

private lemma antitoneOn_exp_mul_of_deriv_le {Vbar s : ℝ → ℝ} {a b_bar u v : ℝ}
    (hV_cont : ContinuousOn Vbar (Set.Icc u v)) (hs_cont : ContinuousOn s (Set.Icc u v))
    (hderiv : ∀ t ∈ Set.Ioo u v, ∃ dV ds : ℝ,
      HasDerivAt Vbar dV t ∧ HasDerivAt s ds t ∧ dV ≤ -b_bar * Vbar t + a * ds * Vbar t) :
    AntitoneOn (fun τ ↦ Real.exp (b_bar * τ - a * s τ) * Vbar τ) (Set.Icc u v) := by
  let W : ℝ → ℝ := fun τ ↦ Real.exp (b_bar * τ - a * s τ) * Vbar τ
  have hW_cont : ContinuousOn W (Set.Icc u v) :=
    (Real.continuous_exp.comp_continuousOn
      ((continuousOn_const.mul continuousOn_id).sub (continuousOn_const.mul hs_cont))).mul hV_cont
  have hW_der : ∀ τ ∈ Set.Ioo u v, ∃ dW : ℝ, dW ≤ 0 ∧ HasDerivAt W dW τ := fun τ hτ ↦ by
    obtain ⟨dV, ds, hdV, hds, hle⟩ := hderiv τ hτ
    have hlin : HasDerivAt (fun x ↦ b_bar * x - a * s x) (b_bar - a * ds) τ :=
      ((((hasDerivAt_id τ).const_mul b_bar).sub (hds.const_mul a)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    refine ⟨Real.exp (b_bar * τ - a * s τ) * (dV + (b_bar - a * ds) * Vbar τ),
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith),
      (hlin.exp.mul hdV).congr_deriv (by ring)⟩
  refine antitoneOn_of_deriv_nonpos (convex_Icc u v) hW_cont (fun τ hτ ↦ ?_) (fun τ hτ ↦ ?_)
  · rw [interior_Icc] at hτ; obtain ⟨_, _, hd⟩ := hW_der τ hτ
    exact hd.differentiableAt.differentiableWithinAt
  · rw [interior_Icc] at hτ; obtain ⟨_, hdW_le, hd⟩ := hW_der τ hτ; rwa [hd.deriv]

private lemma vbar_le_of_exp_mul_le {Vbar s : ℝ → ℝ} {a b_bar t : ℝ}
    (hle : Real.exp (b_bar * t - a * s t) * Vbar t ≤ Real.exp (b_bar * 0 - a * s 0) * Vbar 0) :
    Vbar t ≤ Real.exp (a * (s t - s 0)) * Vbar 0 * Real.exp (-b_bar * t) := by
  have hm := mul_le_mul_of_nonneg_left hle (Real.exp_pos (a * s t - b_bar * t)).le
  have hlhs : Real.exp (a * s t - b_bar * t) * (Real.exp (b_bar * t - a * s t) * Vbar t) =
      Vbar t := by
    rw [← mul_assoc, ← Real.exp_add, show (a * s t - b_bar * t) + (b_bar * t - a * s t) = 0 by
      ring, Real.exp_zero, one_mul]
  have hrhs : Real.exp (a * s t - b_bar * t) * (Real.exp (b_bar * 0 - a * s 0) * Vbar 0) =
      Real.exp (a * (s t - s 0)) * Vbar 0 * Real.exp (-b_bar * t) := by
    rw [← mul_assoc, ← Real.exp_add,
      show (a * s t - b_bar * t) + (b_bar * 0 - a * s 0) = a * (s t - s 0) + (-b_bar * t) by ring,
      Real.exp_add]; ring
  rwa [hlhs, hrhs] at hm

/-- Single-interval exponential decay on $[0, \infty)$: if `Vbar` and `s` are continuous on
$[0, \infty)$ and satisfy $\dot{\bar V}(t) \le -\bar b \bar V(t) + a \dot s(t) \bar V(t)$ on
$(0, \infty)$, then $\bar V(t) \le e^{a(s(t) - s(0))} \bar V(0) e^{-\bar b t}$ for all $t \ge 0$. -/
theorem exp_decay_of_deriv_le_on_Ioi {Vbar s : ℝ → ℝ} {a b_bar : ℝ}
    (hV_cont : ContinuousOn Vbar (Set.Ici 0)) (hs_cont : ContinuousOn s (Set.Ici 0))
    (hderiv : ∀ t > 0, ∃ dV ds : ℝ,
      HasDerivAt Vbar dV t ∧ HasDerivAt s ds t ∧ dV ≤ -b_bar * Vbar t + a * ds * Vbar t)
    {t : ℝ} (ht : 0 ≤ t) :
    Vbar t ≤ Real.exp (a * (s t - s 0)) * Vbar 0 * Real.exp (-b_bar * t) :=
  vbar_le_of_exp_mul_le (antitoneOn_exp_mul_of_deriv_le (u := 0) (v := t)
    (hV_cont.mono Set.Icc_subset_Ici_self) (hs_cont.mono Set.Icc_subset_Ici_self)
    (fun τ hτ ↦ hderiv τ hτ.1) ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht)

/-- Single-interval exponential decay with uniform interface bound $0 \le s(0)$ and
$s(t) \le s_r$: implies $\bar V(t) \le e^{a s_r} \bar V(0) e^{-\bar b t}$ for $t \ge 0$. -/
theorem exp_decay_of_deriv_le_on_Ioi_of_le {Vbar s : ℝ → ℝ} {a b_bar sr : ℝ}
    (hV_cont : ContinuousOn Vbar (Set.Ici 0)) (hs_cont : ContinuousOn s (Set.Ici 0))
    (hderiv : ∀ t > 0, ∃ dV ds : ℝ,
      HasDerivAt Vbar dV t ∧ HasDerivAt s ds t ∧ dV ≤ -b_bar * Vbar t + a * ds * Vbar t)
    (ha : 0 ≤ a) (hs0 : 0 ≤ s 0) (hV0 : 0 ≤ Vbar 0) {t : ℝ} (ht : 0 ≤ t) (hsr : s t ≤ sr) :
    Vbar t ≤ Real.exp (a * sr) * Vbar 0 * Real.exp (-b_bar * t) := by
  refine (exp_decay_of_deriv_le_on_Ioi hV_cont hs_cont hderiv ht).trans ?_
  have hexp : Real.exp (a * (s t - s 0)) ≤ Real.exp (a * sr) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) ha)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp hV0) (Real.exp_pos _).le

/-- Piecewise-smooth exponential decay across an unbounded event schedule `tSeq`: if `Vbar` and `s`
are continuous on $[0, \infty)$ and satisfy
$\dot{\bar V}(t) \le -\bar b \bar V(t) + a \dot s(t) \bar V(t)$ on every open inter-event interval
$(t_j, t_{j+1})$, then $\bar V(t) \le e^{a(s(t) - s(0))} \bar V(0) e^{-\bar b t}$ for all
$t \ge 0$. -/
theorem exp_decay_of_piecewise_deriv_le_on_schedule
    {tSeq : ℕ → ℝ} {Vbar s : ℝ → ℝ} {a b_bar : ℝ}
    (hsched : PaperLib.Dynamics.IsEventSchedule tSeq)
    (hdiv : Filter.Tendsto tSeq Filter.atTop Filter.atTop)
    (hV_cont : ContinuousOn Vbar (Set.Ici 0)) (hs_cont : ContinuousOn s (Set.Ici 0))
    (hderiv : ∀ j : ℕ, ∀ t ∈ Set.Ioo (tSeq j) (tSeq (j + 1)), ∃ dV ds : ℝ,
      HasDerivAt Vbar dV t ∧ HasDerivAt s ds t ∧ dV ≤ -b_bar * Vbar t + a * ds * Vbar t)
    {t : ℝ} (ht : 0 ≤ t) :
    Vbar t ≤ Real.exp (a * (s t - s 0)) * Vbar 0 * Real.exp (-b_bar * t) := by
  let W : ℝ → ℝ := fun τ ↦ Real.exp (b_bar * τ - a * s τ) * Vbar τ
  have hant_step : ∀ j : ℕ, AntitoneOn W (Set.Icc (tSeq j) (tSeq (j + 1))) := fun j ↦
    antitoneOn_exp_mul_of_deriv_le (hV_cont.mono fun τ hτ ↦ (hsched.nonneg j).trans hτ.1)
      (hs_cont.mono fun τ hτ ↦ (hsched.nonneg j).trans hτ.1) (hderiv j)
  have hepoch_le : ∀ j : ℕ, W (tSeq j) ≤ W 0 := fun j ↦ by
    induction j with
    | zero => rw [hsched.zero_eq]
    | succ k ih =>
      have hstep := hsched.monotone (Nat.le_succ k)
      exact (hant_step k ⟨le_rfl, hstep⟩ ⟨hstep, le_rfl⟩ hstep).trans ih
  set j := PaperLib.Dynamics.activeEpoch tSeq t
  have hmem := PaperLib.Dynamics.mem_eventTimeDomain_activeEpoch hsched hdiv ht
  rw [PaperLib.Dynamics.mem_eventTimeDomain_iff] at hmem
  exact vbar_le_of_exp_mul_le
    ((hant_step j ⟨le_rfl, hmem.1.trans hmem.2⟩ hmem hmem.1).trans (hepoch_le j))

/-- Piecewise-smooth exponential decay across an unbounded event schedule under $0 \le a$,
$0 \le s(0)$, $s(t) \le s_r$, and $0 \le \bar V(0)$: yields
$\bar V(t) \le e^{a s_r} \bar V(0) e^{-\bar b t}$ for all $t \ge 0$. -/
theorem exp_decay_of_piecewise_deriv_le_on_schedule_of_le
    {tSeq : ℕ → ℝ} {Vbar s : ℝ → ℝ} {a b_bar sr : ℝ}
    (hsched : PaperLib.Dynamics.IsEventSchedule tSeq)
    (hdiv : Filter.Tendsto tSeq Filter.atTop Filter.atTop)
    (hV_cont : ContinuousOn Vbar (Set.Ici 0)) (hs_cont : ContinuousOn s (Set.Ici 0))
    (hderiv : ∀ j : ℕ, ∀ t ∈ Set.Ioo (tSeq j) (tSeq (j + 1)), ∃ dV ds : ℝ,
      HasDerivAt Vbar dV t ∧ HasDerivAt s ds t ∧ dV ≤ -b_bar * Vbar t + a * ds * Vbar t)
    (ha : 0 ≤ a) (hs0 : 0 ≤ s 0) (hV0 : 0 ≤ Vbar 0) {t : ℝ} (ht : 0 ≤ t) (hsr : s t ≤ sr) :
    Vbar t ≤ Real.exp (a * sr) * Vbar 0 * Real.exp (-b_bar * t) := by
  refine (exp_decay_of_piecewise_deriv_le_on_schedule
    hsched hdiv hV_cont hs_cont hderiv ht).trans ?_
  have hexp : Real.exp (a * (s t - s 0)) ≤ Real.exp (a * sr) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) ha)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp hV0) (Real.exp_pos _).le
end CombinedDissipationAndScheduleDecay

/-! ### 3. Two-Sided Norm Equivalence Between Combined Energy $\bar V(t)$ and $\Phi(t)$ -/
section NormEquivalence

/-- Explicit initial-condition-independent positive upper norm-equivalence constant bounding the
combined backstepping-actuator Lyapunov functional $\bar V(t)$ by `stefanStateNormSq`. -/
noncomputable def stefanCombinedUpperConst (α β k sr c₁ ε p q : ℝ) : ℝ :=
  (1 / (2 * α) + ε / (2 * β)) * stefanBackstepFwdL2Const α β c₁ ε sr +
    p * (1 + (c₁ ^ 2 + q / 2) * (2 * k ^ 2 * sr / α ^ 2 + 2 * k ^ 2 / β ^ 2))
theorem stefanCombinedUpperConst_def (α β k sr c₁ ε p q : ℝ) : stefanCombinedUpperConst α β k sr
    c₁ ε p q = (1 / (2 * α) + ε / (2 * β)) * stefanBackstepFwdL2Const α β c₁ ε sr +
      p * (1 + (c₁ ^ 2 + q / 2) * (2 * k ^ 2 * sr / α ^ 2 + 2 * k ^ 2 / β ^ 2)) := rfl
@[simp, grind =] theorem stefanCombinedUpperConst_apply (α β k sr c₁ ε p q : ℝ) :
    stefanCombinedUpperConst α β k sr c₁ ε p q =
      (1 / (2 * α) + ε / (2 * β)) * stefanBackstepFwdL2Const α β c₁ ε sr +
        p * (1 + (c₁ ^ 2 + q / 2) * (2 * k ^ 2 * sr / α ^ 2 + 2 * k ^ 2 / β ^ 2)) := rfl
/-- Strict positivity of `stefanCombinedUpperConst` for $\alpha, \beta > 0$ and $s_r, \varepsilon,
p, q \ge 0$. -/
theorem stefanCombinedUpperConst_pos {α β : ℝ} (k : ℝ) {sr : ℝ} (c₁ : ℝ) {ε p q : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hsr : 0 ≤ sr) (hε : 0 ≤ ε) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    0 < stefanCombinedUpperConst α β k sr c₁ ε p q := by
  rw [stefanCombinedUpperConst_apply]
  have h1 : 0 < 1 / (2 * α) + ε / (2 * β) :=
    add_pos_of_pos_of_nonneg (by positivity) (by positivity)
  have h3 : 0 ≤ p * (1 + (c₁ ^ 2 + q / 2) * (2 * k ^ 2 * sr / α ^ 2 + 2 * k ^ 2 / β ^ 2)) := by
    positivity
  linarith [mul_pos h1 (stefanBackstepFwdL2Const_pos α β c₁ ε hsr)]
/-- Explicit initial-condition-independent positive lower norm-equivalence constant bounding
`stefanStateNormSq` by the combined backstepping-actuator Lyapunov functional $\bar V(t)$. -/
noncomputable def stefanCombinedLowerConst (α β sr c₁ ε p q : ℝ) : ℝ :=
  (2 * α + 2 * β / ε) * stefanBackstepInvL2Const α β c₁ ε sr + (4 / p + 4 * c₁ ^ 2 / (p * q))
theorem stefanCombinedLowerConst_def (α β sr c₁ ε p q : ℝ) : stefanCombinedLowerConst α β sr c₁ ε
    p q = (2 * α + 2 * β / ε) * stefanBackstepInvL2Const α β c₁ ε sr +
      (4 / p + 4 * c₁ ^ 2 / (p * q)) := rfl
@[simp, grind =] theorem stefanCombinedLowerConst_apply (α β sr c₁ ε p q : ℝ) :
    stefanCombinedLowerConst α β sr c₁ ε p q =
      (2 * α + 2 * β / ε) * stefanBackstepInvL2Const α β c₁ ε sr +
        (4 / p + 4 * c₁ ^ 2 / (p * q)) := rfl
/-- Strict positivity of `stefanCombinedLowerConst` for $\alpha, \beta, \varepsilon, p, q > 0$ and
$s_r \ge 0$. -/
theorem stefanCombinedLowerConst_pos {α β sr : ℝ} (c₁ : ℝ) {ε p q : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hsr : 0 ≤ sr) (hε : 0 < ε) (hp : 0 < p) (hq : 0 < q) :
    0 < stefanCombinedLowerConst α β sr c₁ ε p q := by
  rw [stefanCombinedLowerConst_apply]
  have h1 : 0 < 2 * α + 2 * β / ε := by positivity
  have h3 : 0 < 4 / p + 4 * c₁ ^ 2 / (p * q) :=
    add_pos_of_pos_of_nonneg (by positivity) (by positivity)
  linarith [mul_pos h1 (stefanBackstepInvL2Const_pos α β c₁ ε hsr)]

/-- Cauchy--Schwarz bound on the squared enthalpy CBF $h_1(t)^2$: for $\alpha > 0$, $\beta > 0$,
$0 \le s(t) \le s_r$, and continuous $x \mapsto T(x, t)$ on $[0, s(t)]$,
$h_1(t)^2 \le \frac{2 k^2 s_r}{\alpha^2}\int_0^{s(t)} (T(x, t) - T_{\mathrm{m}})^2\,\mathrm{d}x +
\frac{2 k^2}{\beta^2}(s(t) - s_r)^2$. -/
theorem stefanBarrierH1_sq_le {α β : ℝ} (k Tm : ℝ) {sr : ℝ} {T : ℝ → ℝ → ℝ} {s : ℝ → ℝ} {t : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hs : 0 ≤ s t) (hsr : s t ≤ sr)
    (hT : ContinuousOn (fun x ↦ T x t) (Set.Icc 0 (s t))) :
    stefanBarrierH1 α β k Tm sr T s t ^ 2 ≤
      (2 * k ^ 2 * sr / α ^ 2) * (∫ x in (0 : ℝ)..(s t), (T x t - Tm) ^ 2) +
        (2 * k ^ 2 / β ^ 2) * (s t - sr) ^ 2 := by
  rw [stefanBarrierH1_apply, stefanEnergyDeficit_apply]
  set I := ∫ x in (0 : ℝ)..(s t), (T x t - Tm)
  set U := ∫ x in (0 : ℝ)..(s t), (T x t - Tm) ^ 2; set X := s t - sr
  have hsub : ContinuousOn (fun x ↦ T x t - Tm) (Set.Icc 0 (s t)) := hT.sub continuousOn_const
  have hcs : I ^ 2 ≤ s t * U := intervalIntegral.sq_integral_zero_le_mul_integral_sq hs
    (hsub.intervalIntegrable_of_Icc hs) ((hsub.pow 2).intervalIntegrable_of_Icc hs)
  have hU_nn : 0 ≤ U := intervalIntegral.integral_nonneg hs fun _ _ ↦ sq_nonneg _
  have hI_le : I ^ 2 ≤ sr * U := hcs.trans (mul_le_mul_of_nonneg_right hsr hU_nn)
  have hquad : (-((k / α) * I + (k / β) * X)) ^ 2 ≤
      (2 * k ^ 2 / α ^ 2) * I ^ 2 + (2 * k ^ 2 / β ^ 2) * X ^ 2 := by
    have hid : (-((k / α) * I + (k / β) * X)) ^ 2 + ((k / α) * I - (k / β) * X) ^ 2 =
        (2 * k ^ 2 / α ^ 2) * I ^ 2 + (2 * k ^ 2 / β ^ 2) * X ^ 2 := by
      field_simp [hα.ne', hβ.ne']; ring
    linarith [sq_nonneg ((k / α) * I - (k / β) * X)]
  have hmul : (2 * k ^ 2 / α ^ 2) * I ^ 2 ≤ (2 * k ^ 2 * sr / α ^ 2) * U :=
    (mul_le_mul_of_nonneg_left hI_le (by positivity : 0 ≤ 2 * k ^ 2 / α ^ 2)).trans_eq (by ring)
  linarith

/-- Upper norm-equivalence bound: for $\alpha > 0$, $\beta > 0$, $c_1, \varepsilon, p, q \ge 0$,
$0 \le s(t) \le s_r$, and continuous $x \mapsto T(x, t)$ on $[0, s(t)]$, the combined target-PDE
and actuator Lyapunov functional $\bar V(t)$ is bounded above by
`stefanCombinedUpperConst α β k sr c₁ ε p q * stefanStateNormSq Tm sr T s qc t`. -/
theorem combined_energy_le_stefanStateNormSq
    {α β : ℝ} (k Tm : ℝ) {sr c₁ ε p q : ℝ} {T : ℝ → ℝ → ℝ} {s qc : ℝ → ℝ} {t : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc₁ : 0 ≤ c₁) (hε : 0 ≤ ε) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hs : 0 ≤ s t) (hsr : s t ≤ sr) (hT : ContinuousOn (fun x ↦ T x t) (Set.Icc 0 (s t))) :
    (1 / (2 * α)) * (∫ x in (0 : ℝ)..(s t),
        stefanBackstepFwd α β c₁ ε (s t) (fun y ↦ stefanTempOffset Tm T y t)
          (stefanRefError sr s t) x ^ 2) +
      (ε / (2 * β)) * stefanRefError sr s t ^ 2 +
      p * stefanActuatorLyapunov q (stefanBarrierH1 α β k Tm sr T s t)
        (stefanBarrierH3 α β k Tm sr c₁ T s qc t) ≤
    stefanCombinedUpperConst α β k sr c₁ ε p q * stefanStateNormSq Tm sr T s qc t := by
  set h : ℝ → ℝ := fun y ↦ stefanTempOffset Tm T y t; set X : ℝ := stefanRefError sr s t
  set Uw : ℝ := ∫ x in (0 : ℝ)..(s t), stefanBackstepFwd α β c₁ ε (s t) h X x ^ 2
  set Uh : ℝ := ∫ x in (0 : ℝ)..(s t), (T x t - Tm) ^ 2
  set h₁ : ℝ := stefanBarrierH1 α β k Tm sr T s t
  set h₃ : ℝ := stefanBarrierH3 α β k Tm sr c₁ T s qc t
  set Φ : ℝ := stefanStateNormSq Tm sr T s qc t
  have hh_cont : ContinuousOn h (Set.Icc 0 (s t)) :=
    (hT.sub continuousOn_const).congr fun y _ ↦ stefanTempOffset_apply Tm T y t
  have hUh_eq : (∫ x in (0 : ℝ)..(s t), h x ^ 2) = Uh :=
    intervalIntegral.integral_congr fun y _ ↦ by dsimp only [h]; rw [stefanTempOffset_apply]
  have hX_eq : X = s t - sr := stefanRefError_apply sr s t
  have hUw_nn : 0 ≤ Uw := intervalIntegral.integral_nonneg hs fun _ _ ↦ sq_nonneg _
  have hUh_nn : 0 ≤ Uh := intervalIntegral.integral_nonneg hs fun _ _ ↦ sq_nonneg _
  have hΦ_eq : Φ = Uh + X ^ 2 + qc t ^ 2 := by
    dsimp only [Φ]; rw [stefanStateNormSq_apply, ← hX_eq]
  have hUX_le_Φ : Uh + X ^ 2 ≤ Φ := by rw [hΦ_eq]; linarith [sq_nonneg (qc t)]
  have hq_le_Φ : qc t ^ 2 ≤ Φ := by rw [hΦ_eq]; linarith [sq_nonneg X]
  have hV_w : (1 / (2 * α)) * Uw + (ε / (2 * β)) * X ^ 2 ≤
      (1 / (2 * α) + ε / (2 * β)) * (Uw + X ^ 2) := by
    linarith [show 0 ≤ (ε / (2 * β)) * Uw from mul_nonneg (by positivity) hUw_nn,
      show 0 ≤ (1 / (2 * α)) * X ^ 2 from mul_nonneg (by positivity) (sq_nonneg X)]
  have hfwd := integral_stefanBackstepFwd_sq_add_sq_le α hβ hc₁ hε hs hsr hh_cont X
  rw [hUh_eq] at hfwd
  have hL2_pos : 0 ≤ stefanBackstepFwdL2Const α β c₁ ε sr :=
    (stefanBackstepFwdL2Const_pos α β c₁ ε (hs.trans hsr)).le
  have hV_bound : (1 / (2 * α)) * Uw + (ε / (2 * β)) * X ^ 2 ≤
      (1 / (2 * α) + ε / (2 * β)) * stefanBackstepFwdL2Const α β c₁ ε sr * Φ := by
    have hm1 := mul_le_mul_of_nonneg_left hfwd (by positivity : 0 ≤ 1 / (2 * α) + ε / (2 * β))
    have hm2 := mul_le_mul_of_nonneg_left hUX_le_Φ
      (mul_nonneg (by positivity) hL2_pos :
        0 ≤ (1 / (2 * α) + ε / (2 * β)) * stefanBackstepFwdL2Const α β c₁ ε sr)
    linarith
  have hh1_sq : h₁ ^ 2 ≤ (2 * k ^ 2 * sr / α ^ 2 + 2 * k ^ 2 / β ^ 2) * Φ := by
    have hb1 := stefanBarrierH1_sq_le k Tm (sr := sr) hα hβ hs hsr hT; rw [← hX_eq] at hb1
    have hsr_nn : 0 ≤ sr := hs.trans hsr
    have hstep1 : (2 * k ^ 2 * sr / α ^ 2) * Uh + (2 * k ^ 2 / β ^ 2) * X ^ 2 ≤
        (2 * k ^ 2 * sr / α ^ 2 + 2 * k ^ 2 / β ^ 2) * (Uh + X ^ 2) := by
      nlinarith [sq_nonneg X, show 0 ≤ 2 * k ^ 2 * sr / α ^ 2 by positivity,
        show 0 ≤ 2 * k ^ 2 / β ^ 2 by positivity]
    exact hb1.trans (hstep1.trans (mul_le_mul_of_nonneg_left hUX_le_Φ (by positivity)))
  have hh3_sq : h₃ ^ 2 ≤ 2 * qc t ^ 2 + 2 * c₁ ^ 2 * h₁ ^ 2 := by
    have hh3_def : h₃ = -qc t + c₁ * h₁ := by
      dsimp only [h₃, h₁]; rw [stefanBarrierH3_apply, stefanBarrierH1_apply]
    rw [hh3_def]; nlinarith [sq_nonneg (qc t + c₁ * h₁)]
  have hVh_le : stefanActuatorLyapunov q h₁ h₃ ≤
      (1 + (c₁ ^ 2 + q / 2) * (2 * k ^ 2 * sr / α ^ 2 + 2 * k ^ 2 / β ^ 2)) * Φ := by
    rw [stefanActuatorLyapunov_apply]
    linarith [mul_le_mul_of_nonneg_left hh1_sq (by positivity : 0 ≤ c₁ ^ 2 + q / 2)]
  rw [stefanCombinedUpperConst_apply]; linarith [mul_le_mul_of_nonneg_left hVh_le hp]

/-- Lower norm-equivalence bound: in the underdamped backstepping gain regime
$0 < \varepsilon < 2\sqrt{\alpha c_1} / \beta$ with $\alpha, \beta, c_1, p, q > 0$,
$0 \le s(t) \le s_r$, and continuous $x \mapsto T(x, t)$ on $[0, s(t)]$, `stefanStateNormSq` is
bounded above by `stefanCombinedLowerConst α β sr c₁ ε p q` times $\bar V(t)$. -/
theorem stefanStateNormSq_le_combined_energy
    {α β : ℝ} (k Tm : ℝ) {sr c₁ ε p q : ℝ} {T : ℝ → ℝ → ℝ} {s qc : ℝ → ℝ} {t : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc₁ : 0 < c₁) (hε : 0 < ε) (hp : 0 < p) (hq : 0 < q)
    (hε_lt : ε < 2 * Real.sqrt (α * c₁) / β)
    (hs : 0 ≤ s t) (hsr : s t ≤ sr) (hT : ContinuousOn (fun x ↦ T x t) (Set.Icc 0 (s t))) :
    stefanStateNormSq Tm sr T s qc t ≤ stefanCombinedLowerConst α β sr c₁ ε p q *
      ((1 / (2 * α)) * (∫ x in (0 : ℝ)..(s t), stefanBackstepFwd α β c₁ ε (s t)
          (fun y ↦ stefanTempOffset Tm T y t) (stefanRefError sr s t) x ^ 2) +
        (ε / (2 * β)) * stefanRefError sr s t ^ 2 +
        p * stefanActuatorLyapunov q (stefanBarrierH1 α β k Tm sr T s t)
          (stefanBarrierH3 α β k Tm sr c₁ T s qc t)) := by
  set h : ℝ → ℝ := fun y ↦ stefanTempOffset Tm T y t; set X : ℝ := stefanRefError sr s t
  set Uw : ℝ := ∫ x in (0 : ℝ)..(s t), stefanBackstepFwd α β c₁ ε (s t) h X x ^ 2
  set Uh : ℝ := ∫ x in (0 : ℝ)..(s t), (T x t - Tm) ^ 2
  set h₁ : ℝ := stefanBarrierH1 α β k Tm sr T s t; set h₃ := stefanBarrierH3 α β k Tm sr c₁ T s qc t
  set V : ℝ := (1 / (2 * α)) * Uw + (ε / (2 * β)) * X ^ 2; set Vh := stefanActuatorLyapunov q h₁ h₃
  have hh_cont : ContinuousOn h (Set.Icc 0 (s t)) :=
    (hT.sub continuousOn_const).congr fun y _ ↦ stefanTempOffset_apply Tm T y t
  have hUh_eq : (∫ x in (0 : ℝ)..(s t), h x ^ 2) = Uh :=
    intervalIntegral.integral_congr fun y _ ↦ by dsimp only [h]; rw [stefanTempOffset_apply]
  have hX_eq : X = s t - sr := stefanRefError_apply sr s t
  have hUw_nn : 0 ≤ Uw := intervalIntegral.integral_nonneg hs fun _ _ ↦ sq_nonneg _
  have hV_nn : 0 ≤ V := by dsimp only [V]; positivity
  have hpVh_nn : 0 ≤ p * Vh := by dsimp only [Vh]; rw [stefanActuatorLyapunov_apply]; positivity
  have hinv := integral_sq_add_sq_le_stefanBackstepFwd hα hβ hc₁ hε hε_lt hs hsr hh_cont X
  rw [hUh_eq] at hinv
  have hUwX_le : Uw + X ^ 2 ≤ (2 * α + 2 * β / ε) * V := by
    have hid : Uw + X ^ 2 = (2 * α) * ((1 / (2 * α)) * Uw) +
        (2 * β / ε) * ((ε / (2 * β)) * X ^ 2) := by field_simp [hα.ne', hβ.ne', hε.ne']
    dsimp only [V]; linarith [show 0 ≤ (2 * β / ε) * ((1 / (2 * α)) * Uw) by positivity,
      show 0 ≤ (2 * α) * ((ε / (2 * β)) * X ^ 2) by positivity]
  have hL2_pos : 0 ≤ stefanBackstepInvL2Const α β c₁ ε sr :=
    (stefanBackstepInvL2Const_pos α β c₁ ε (hs.trans hsr)).le
  have hUhX_le : Uh + X ^ 2 ≤
      (2 * α + 2 * β / ε) * stefanBackstepInvL2Const α β c₁ ε sr * (V + p * Vh) := by
    linarith [mul_le_mul_of_nonneg_left hUwX_le hL2_pos,
      mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2 * α + 2 * β / ε) hL2_pos) hpVh_nn]
  have hqc_eq : qc t = -h₃ + c₁ * h₁ := by
    simpa only [stefanBarrierH2_apply] using stefanBarrierH2_eq_neg_h3_add α β k Tm sr c₁ T s qc t
  have hqc_sq : qc t ^ 2 ≤ (4 / p + 4 * c₁ ^ 2 / (p * q)) * (V + p * Vh) := by
    have hq2 : qc t ^ 2 ≤ 2 * h₃ ^ 2 + 2 * c₁ ^ 2 * h₁ ^ 2 := by
      rw [hqc_eq]; nlinarith [sq_nonneg (h₃ + c₁ * h₁)]
    have hid : 2 * h₃ ^ 2 + 2 * c₁ ^ 2 * h₁ ^ 2 = (4 / p) * (p * ((1 / 2) * h₃ ^ 2)) +
        (4 * c₁ ^ 2 / (p * q)) * (p * ((q / 2) * h₁ ^ 2)) := by field_simp [hp.ne', hq.ne']; ring
    have hexp : (4 / p + 4 * c₁ ^ 2 / (p * q)) * (V + p * Vh) =
        (4 / p + 4 * c₁ ^ 2 / (p * q)) * V + (4 / p) * (p * ((1 / 2) * h₃ ^ 2)) +
          (4 * c₁ ^ 2 / (p * q)) * (p * ((q / 2) * h₁ ^ 2)) +
          (4 * c₁ ^ 2 / (p * q)) * (p * ((1 / 2) * h₃ ^ 2)) +
          (4 / p) * (p * ((q / 2) * h₁ ^ 2)) := by
      dsimp only [Vh]; rw [stefanActuatorLyapunov_apply]; ring
    linarith [show 0 ≤ (4 * c₁ ^ 2 / (p * q)) * (p * ((1 / 2) * h₃ ^ 2)) by positivity,
      show 0 ≤ (4 / p) * (p * ((q / 2) * h₁ ^ 2)) by positivity,
      mul_nonneg (by positivity : 0 ≤ 4 / p + 4 * c₁ ^ 2 / (p * q)) hV_nn]
  rw [stefanStateNormSq_apply, ← hX_eq, stefanCombinedLowerConst_apply]; linarith
end NormEquivalence

/-! ### 4. Genuine-PDE Disproofs of Algebraic Typos & Section V Zinc Simulation Benchmark -/
section PDEDisproofsAndBenchmark

/-- Genuine-PDE counterexample for the printed quadratic formula of $m_1(t)$: on
$\alpha = \beta = k = 1, L = 3, T_{\mathrm{m}} = 0, s_0 = 1, s_r = 2, T_0 \equiv 0,
q_{\mathrm{c}, 0} = 0, c_1 = c_2 = \delta_1 = 1, \delta_2 = 1 / 2$, all standing assumptions hold,
there exists a genuine closed-loop Stefan PDE trajectory
$(T, s, q_{\mathrm{c}}, U, t_{\mathrm{seq}})$ with $t_0 = 0 < t_1$, and on $(t_0, t_1)$ the actual
PDE margin $m_1(t)$ strictly differs from the printed polynomial missing the
$\mu_1 c_2 h_3(t_0)(t - t_0)$ term. -/
theorem m1_paper_formula_pde_counterexample :
    IsInitialStefanAssum 3 0 1 (fun _ ↦ 0) ∧ IsInitialFluxAssum (fun _ ↦ (0 : ℝ)) ∧
    IsSetpointAssum 1 1 3 0 1 2 (fun _ ↦ 0) ∧
    0 < stefanInitEnergyDeficit 1 1 1 0 1 2 (fun _ ↦ 0) ∧
    0 / stefanInitEnergyDeficit 1 1 1 0 1 2 (fun _ ↦ 0) ≤ (1 : ℝ) ∧
    ∃ (T : ℝ → ℝ → ℝ) (s qc U : ℝ → ℝ) (tSeq : ℕ → ℝ),
      IsClosedLoopEventTriggeredStefan 1 1 1 0 2 1 0 1 1 1 (1 / 2) (fun _ ↦ 0) T s qc U tSeq ∧
      tSeq 0 = 0 ∧ ∃ t ∈ Set.Ioo (tSeq 0) (tSeq 1),
        let μ₁ := combinedMu1 1 1 1 (1 / 2); let h₂0 := stefanBarrierH2 qc (tSeq 0)
        let h₃0 := stefanBarrierH3 1 1 1 0 2 1 T s qc (tSeq 0)
        triggerMarginM1 1 1 1 (1 / 2) (stefanBarrierH2 qc)
            (stefanBarrierH3 1 1 1 0 2 1 T s qc)
            (nominalSafeControl 1 1 1 0 2 1 1 T s qc) (tSeq 0) t ≠
          -((1 - (1 / 2 : ℝ)) * 1 * 1 / 2) * (1 * h₂0 - 1 * h₃0) * (t - tSeq 0) ^ 2 -
            (1 * (μ₁ + 1) * h₂0 - 1 * (1 + 1 * (1 - (1 / 2 : ℝ))) * h₃0) * (t - tSeq 0) +
            μ₁ * h₂0 + (1 / 2 : ℝ) * 1 * h₃0 := by
  have hass1 : IsInitialStefanAssum 3 0 1 (fun _ ↦ 0) :=
    isInitialStefanAssum_iff.mpr ⟨by norm_num, by norm_num, contDiffOn_const, fun _ _ ↦ le_rfl, rfl⟩
  have hass_sr : IsSetpointAssum 1 1 3 0 1 2 (fun _ ↦ 0) := by rw [isSetpointAssum_iff]; norm_num
  have hσ₀_val : stefanInitEnergyDeficit 1 1 1 0 1 2 (fun _ ↦ 0) = 1 := by
    rw [stefanInitEnergyDeficit_apply]; norm_num
  have hσ₀ : 0 < stefanInitEnergyDeficit 1 1 1 0 1 2 (fun _ ↦ 0) := by rw [hσ₀_val]; norm_num
  have hgain : 0 / stefanInitEnergyDeficit 1 1 1 0 1 2 (fun _ ↦ 0) ≤ (1 : ℝ) := by
    rw [hσ₀_val]; norm_num
  refine ⟨hass1, isInitialFluxAssum_iff.mpr le_rfl, hass_sr, hσ₀, hgain, ?_⟩
  have hδ₂ : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨T, s, qc, U, tSeq, hcl, hdwell, _, _, _, _⟩ :=
    exists_closedLoop_zeno_free_and_safe (c₁ := 1) (c₂ := 1) (δ₁ := 1)
      (by norm_num) (by norm_num) (by norm_num)
      hass1 le_rfl hass_sr hσ₀ (by norm_num) (by norm_num) (by norm_num) hδ₂ hgain
  have ht0 : tSeq 0 = 0 := (isClosedLoopEventTriggeredStefan_iff.mp hcl).2.2.2.1
  have ht01 : tSeq 0 < tSeq 1 := by
    linarith [hdwell 0, minDwellTau_pos (c₁ := 1) (c₂ := 1) (δ₁ := 1)
      (by norm_num) (by norm_num) (by norm_num) hδ₂]
  set t : ℝ := (tSeq 0 + tSeq 1) / 2
  have ht_mem : t ∈ Set.Ioo (tSeq 0) (tSeq 1) := ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
  refine ⟨T, s, qc, U, tSeq, hcl, ht0, t, ht_mem, ?_⟩
  have hcl_iff := isClosedLoopEventTriggeredStefan_iff.mp hcl
  have hqc0 : qc (tSeq 0) = 0 := by rw [ht0, hcl_iff.2.1]
  have hsig0 : stefanEnergyDeficit 1 1 1 0 2 T s (tSeq 0) = 1 := by
    rw [ht0, stefanEnergyDeficit_zero_eq 1 1 1 0 2 (by norm_num) hcl_iff.1.s_zero
      (fun x hx ↦ hcl_iff.1.init_eq hx), hσ₀_val]
  have hagree_t := isClosedLoopEventTriggeredStefan_agree_zohStep_on_Icc
    (by norm_num) (by norm_num) (by norm_num) hcl 0 ⟨ht_mem.1.le, ht_mem.2.le⟩
  have hagree_0 := isClosedLoopEventTriggeredStefan_agree_zohStep_on_Icc
    (by norm_num) (by norm_num) (by norm_num) hcl 0 ⟨le_rfl, ht01.le⟩
  have hm1_eq : triggerMarginM1 1 1 1 (1 / 2) (stefanBarrierH2 qc)
      (stefanBarrierH3 1 1 1 0 2 1 T s qc)
      (nominalSafeControl 1 1 1 0 2 1 1 T s qc) (tSeq 0) t =
      triggerMarginM1 1 1 1 (1 / 2) (zohStepFlux 1 1 (tSeq 0) 1 0)
        (zohStepH3 1 1 (tSeq 0) 1 0) (zohStepUStar 1 1 (tSeq 0) 1 0) (tSeq 0) t := by
    rw [triggerMarginM1_apply, triggerMarginM1_apply, zohInputError_apply, zohInputError_apply,
      stefanBarrierH2_apply, hagree_t.1, hagree_t.2.2.1, hagree_t.2.2.2, hagree_0.2.2.2,
      hqc0, hsig0]
  have hμ_val : combinedMu1 1 1 1 (1 / 2) = 1 / 2 := by rw [combinedMu1_apply]; norm_num
  dsimp only; rw [hm1_eq, triggerMarginM1_zohStep_quad 1 1 1 (1 / 2) (tSeq 0) 1 0 t,
    stefanBarrierH2_apply, stefanBarrierH3_apply, hqc0, hsig0, hμ_val, ht0]
  intro heq; linarith [ht_mem.1, ht0]

/-- Global exponential lower bound $e^{-\bar c_2 t}(-q_{\mathrm{c}, 0} + c_1 \sigma_0) \le h_3(t)$
for all $t \ge 0$ along any closed-loop event-triggered Stefan solution under standing gain and
initial-barrier assumptions. -/
theorem closedLoop_barrierH3_exp_lower_bound
    {α β k Tm sr s₀ qc₀ c₁ c₂ δ₁ δ₂ : ℝ} {T₀ : ℝ → ℝ} {T : ℝ → ℝ → ℝ} {s qc U : ℝ → ℝ}
    {tSeq : ℕ → ℝ} (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hδ₁ : 0 < δ₁) (hδ₂ : δ₂ ∈ Set.Ioo 0 1) (hqc₀ : 0 ≤ qc₀)
    (hσ₀ : 0 < stefanInitEnergyDeficit α β k Tm s₀ sr T₀)
    (hgain : qc₀ / stefanInitEnergyDeficit α β k Tm s₀ sr T₀ ≤ c₁)
    (hcl : IsClosedLoopEventTriggeredStefan α β k Tm sr s₀ qc₀ c₁ c₂ δ₁ δ₂ T₀ T s qc U tSeq)
    {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-safetyBarC2 c₂ δ₂ * t) * (-qc₀ + c₁ * stefanInitEnergyDeficit α β k Tm s₀ sr T₀) ≤
      stefanBarrierH3 α β k Tm sr c₁ T s qc t := by
  obtain ⟨hsol, hqc_zero, _, ht0, _, htrig⟩ := isClosedLoopEventTriggeredStefan_iff.mp hcl
  obtain ⟨_, hsched, hdiv, _⟩ := isClosedLoopEventTriggeredStefan_schedule_props hα hβ hk
    hc₁ hc₂ hδ₁ hδ₂ hqc₀ hσ₀ hgain hcl
  set σ₀ := stefanInitEnergyDeficit α β k Tm s₀ sr T₀; set bc₂ := safetyBarC2 c₂ δ₂
  have hsig0 : stefanEnergyDeficit α β k Tm sr T s 0 = σ₀ :=
    stefanEnergyDeficit_zero_eq α β k Tm sr hsol.s₀_pos.le hsol.s_zero (fun x hx ↦ hsol.init_eq hx)
  have hepoch : ∀ j : ℕ, 0 ≤ qc (tSeq j) ∧
      0 ≤ -qc (tSeq j) + c₁ * stefanEnergyDeficit α β k Tm sr T s (tSeq j) ∧
      0 < qc (tSeq j) + (-qc (tSeq j) + c₁ * stefanEnergyDeficit α β k Tm sr T s (tSeq j)) ∧
      Real.exp (-bc₂ * tSeq j) * (-qc₀ + c₁ * σ₀) ≤
        -qc (tSeq j) + c₁ * stefanEnergyDeficit α β k Tm sr T s (tSeq j) := fun j ↦ by
    induction j with
    | zero =>
      rw [ht0, hqc_zero, hsig0, mul_zero, Real.exp_zero, one_mul]
      exact ⟨hqc₀, (c1_gain_cond_iff hσ₀).mp hgain, by linarith [mul_pos hc₁ hσ₀], le_rfl⟩
    | succ m ih =>
      obtain ⟨hq_m, hh3_m, hsum_m, hexp_m⟩ := ih
      have htrig_m := htrig m; dsimp only at htrig_m
      set σm := stefanEnergyDeficit α β k Tm sr T s (tSeq m); set qm := qc (tSeq m)
      have hstep := zohStep_margins_and_barriers_nonneg_on_Icc hc₁ hc₂ hδ₁ hδ₂
        (tSeq m) hq_m hh3_m hsum_m
      have hpt := hstep.1 (tSeq (m + 1)) ⟨htrig_m ▸ hsched.monotone (Nat.le_succ m), htrig_m.le⟩
      have hagree := isClosedLoopEventTriggeredStefan_agree_zohStep_on_Icc hα hβ hk hcl m
        ⟨hsched.monotone (Nat.le_succ m), le_rfl⟩
      have hq_succ : qc (tSeq (m + 1)) = zohStepFlux c₁ c₂ (tSeq m) σm qm (tSeq (m + 1)) :=
        hagree.1
      have hh3_succ :
          -qc (tSeq (m + 1)) + c₁ * stefanEnergyDeficit α β k Tm sr T s (tSeq (m + 1)) =
            zohStepH3 c₁ c₂ (tSeq m) σm qm (tSeq (m + 1)) :=
        (stefanBarrierH3_apply α β k Tm sr c₁ T s qc (tSeq (m + 1))).symm.trans hagree.2.2.1
      refine ⟨hq_succ.symm ▸ hpt.2.2.2.2.1, hh3_succ.symm ▸ hpt.2.2.2.2.2, ?_, ?_⟩
      · rw [hh3_succ, hq_succ, htrig_m]; exact hstep.2
      · rw [hh3_succ]
        have hm := mul_le_mul_of_nonneg_left hexp_m
          (Real.exp_pos (-bc₂ * (tSeq (m + 1) - tSeq m))).le
        have hmul_exp : Real.exp (-bc₂ * (tSeq (m + 1) - tSeq m)) *
            (Real.exp (-bc₂ * tSeq m) * (-qc₀ + c₁ * σ₀)) =
            Real.exp (-bc₂ * tSeq (m + 1)) * (-qc₀ + c₁ * σ₀) := by
          rw [← mul_assoc, ← Real.exp_add,
            show -bc₂ * (tSeq (m + 1) - tSeq m) + -bc₂ * tSeq m = -bc₂ * tSeq (m + 1) by ring]
        exact (hmul_exp ▸ hm).trans hpt.2.2.2.1
  set j := PaperLib.Dynamics.activeEpoch tSeq t
  have hmem := PaperLib.Dynamics.mem_eventTimeDomain_activeEpoch hsched hdiv ht
  rw [PaperLib.Dynamics.mem_eventTimeDomain_iff] at hmem
  obtain ⟨hq_j, hh3_j, hsum_j, hexp_j⟩ := hepoch j
  have htrig_j := htrig j; dsimp only at htrig_j
  have hpt := (zohStep_margins_and_barriers_nonneg_on_Icc hc₁ hc₂ hδ₁ hδ₂
    (tSeq j) hq_j hh3_j hsum_j).1 t ⟨hmem.1, htrig_j ▸ hmem.2⟩
  rw [(isClosedLoopEventTriggeredStefan_agree_zohStep_on_Icc hα hβ hk hcl j hmem).2.2.1]
  have hm := mul_le_mul_of_nonneg_left hexp_j (Real.exp_pos (-bc₂ * (t - tSeq j))).le
  have hmul_exp : Real.exp (-bc₂ * (t - tSeq j)) * (Real.exp (-bc₂ * tSeq j) * (-qc₀ + c₁ * σ₀)) =
      Real.exp (-bc₂ * t) * (-qc₀ + c₁ * σ₀) := by
    rw [← mul_assoc, ← Real.exp_add, show -bc₂ * (t - tSeq j) + -bc₂ * tSeq j = -bc₂ * t by ring]
  exact (hmul_exp ▸ hm).trans hpt.2.2.2.1

/-- Genuine-PDE counterexample for the unscaled combined decay rate
$\bar b_{\mathrm{paper}} = \min\{b, 2 s_r / k^2\}$: on $\alpha = 32, \beta = 1, k = 1, L = 3,
T_{\mathrm{m}} = 0, s_0 = 1, s_r = 2, T_0 \equiv 0, q_{\mathrm{c}, 0} = 0, c_1 = 8, c_2 = 1 / 10,
\delta_1 = 1, \delta_2 = 1 / 2$ (where $b = 1$ and $\bar b_{\mathrm{paper}} = \min\{1, 4\} = 1$),
all standing assumptions hold, there exists a genuine closed-loop Stefan PDE trajectory, and for
every $\varepsilon > 0$ there exists $t \ge 0$ at which
$\bar V(t) \le e^{a s_r} \bar V(0) e^{-\bar b_{\mathrm{paper}} t}$ fails. -/
theorem combined_lyapunov_paper_barB_pde_counterexample :
    let b : ℝ := (1 / 8 : ℝ) * min (32 / 2 ^ 2) 8; let b_paper : ℝ := min b (2 * 2 / 1 ^ 2)
    b_paper = 1 ∧ IsInitialStefanAssum 3 0 1 (fun _ ↦ 0) ∧
    IsInitialFluxAssum (fun _ ↦ (0 : ℝ)) ∧ IsSetpointAssum 32 1 3 0 1 2 (fun _ ↦ 0) ∧
    0 < stefanInitEnergyDeficit 32 1 1 0 1 2 (fun _ ↦ 0) ∧
    0 / stefanInitEnergyDeficit 32 1 1 0 1 2 (fun _ ↦ 0) ≤ (8 : ℝ) ∧
    ∃ (T : ℝ → ℝ → ℝ) (s qc U : ℝ → ℝ) (tSeq : ℕ → ℝ),
      IsClosedLoopEventTriggeredStefan 32 1 1 0 2 1 0 8 (1 / 10) 1 (1 / 2)
        (fun _ ↦ 0) T s qc U tSeq ∧
      ∀ ε > 0, ∃ t ≥ 0,
        ¬ ((1 / (2 * 32)) * (∫ x in (0 : ℝ)..(s t), stefanBackstepFwd 32 1 8 ε (s t)
              (fun y ↦ stefanTempOffset 0 T y t) (stefanRefError 2 s t) x ^ 2) +
            (ε / 2) * stefanRefError 2 s t ^ 2 +
            stefanLyapunovWeightP 1 2 (1 / 10) (1 / 2) * stefanActuatorLyapunov
              (stefanLyapunovWeightQ 8 (combinedMu1 8 (1 / 10) 1 (1 / 2)))
              (stefanBarrierH1 32 1 1 0 2 T s t) (stefanBarrierH3 32 1 1 0 2 8 T s qc t) ≤
          Real.exp (((2 * 1 * ε / 32) * max 1 (32 * 8 ^ 2 * 2 / (2 * 1 ^ 3 * ε ^ 3))) * 2) *
            ((1 / (2 * 32)) * (∫ x in (0 : ℝ)..(s 0), stefanBackstepFwd 32 1 8 ε (s 0)
                  (fun y ↦ stefanTempOffset 0 T y 0) (stefanRefError 2 s 0) x ^ 2) +
              (ε / 2) * stefanRefError 2 s 0 ^ 2 +
              stefanLyapunovWeightP 1 2 (1 / 10) (1 / 2) * stefanActuatorLyapunov
                (stefanLyapunovWeightQ 8 (combinedMu1 8 (1 / 10) 1 (1 / 2)))
                (stefanBarrierH1 32 1 1 0 2 T s 0) (stefanBarrierH3 32 1 1 0 2 8 T s qc 0)) *
            Real.exp (-b_paper * t)) := by
  intro b b_paper
  have hb_paper : b_paper = 1 := by dsimp [b_paper, b]; norm_num
  have hass1 : IsInitialStefanAssum 3 0 1 (fun _ ↦ 0) :=
    isInitialStefanAssum_iff.mpr ⟨by norm_num, by norm_num, contDiffOn_const, fun _ _ ↦ le_rfl, rfl⟩
  have hass_sr : IsSetpointAssum 32 1 3 0 1 2 (fun _ ↦ 0) := by rw [isSetpointAssum_iff]; norm_num
  have hσ₀_val : stefanInitEnergyDeficit 32 1 1 0 1 2 (fun _ ↦ 0) = 1 := by
    rw [stefanInitEnergyDeficit_apply]; norm_num
  have hσ₀ : 0 < stefanInitEnergyDeficit 32 1 1 0 1 2 (fun _ ↦ 0) := by rw [hσ₀_val]; norm_num
  have hgain : 0 / stefanInitEnergyDeficit 32 1 1 0 1 2 (fun _ ↦ 0) ≤ (8 : ℝ) := by
    rw [hσ₀_val]; norm_num
  refine ⟨hb_paper, hass1, isInitialFluxAssum_iff.mpr le_rfl, hass_sr, hσ₀, hgain, ?_⟩
  have hδ₂ : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨T, s, hcl, _⟩ := exists_isClosedLoopEventTriggeredStefan (α := 32) (β := 1) (k := 1)
    (c₁ := 8) (c₂ := 1 / 10) (δ₁ := 1) (by norm_num) (by norm_num) (by norm_num)
    hass1 le_rfl hσ₀ (by norm_num) (by norm_num) (by norm_num) hδ₂ hgain
  set qc := closedLoopFlux 8 (1 / 10) 1 (1 / 2)
    (stefanInitEnergyDeficit 32 1 1 0 1 2 (fun _ ↦ 0)) 0
  refine ⟨T, s, qc, _, _, hcl, fun ε hε ↦ ?_⟩
  set p := stefanLyapunovWeightP 1 2 (1 / 10) (1 / 2)
  set q := stefanLyapunovWeightQ 8 (combinedMu1 8 (1 / 10) 1 (1 / 2))
  set C : ℝ := Real.exp (((2 * 1 * ε / 32) * max 1 (32 * 8 ^ 2 * 2 / (2 * 1 ^ 3 * ε ^ 3))) * 2) *
    ((1 / (2 * 32)) * (∫ x in (0 : ℝ)..(s 0), stefanBackstepFwd 32 1 8 ε (s 0)
        (fun y ↦ stefanTempOffset 0 T y 0) (stefanRefError 2 s 0) x ^ 2) +
      (ε / 2) * stefanRefError 2 s 0 ^ 2 + p * stefanActuatorLyapunov q
        (stefanBarrierH1 32 1 1 0 2 T s 0) (stefanBarrierH3 32 1 1 0 2 8 T s qc 0))
  set t : ℝ := (|C| + 1) / 7000
  have ht : 0 ≤ t := by dsimp [t]; positivity
  refine ⟨t, ht, fun hle ↦ ?_⟩
  have hsol := (isClosedLoopEventTriggeredStefan_iff.mp hcl).1
  have hh3_lb := closedLoop_barrierH3_exp_lower_bound (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hδ₂ le_rfl hσ₀ hgain hcl ht
  have hbc2_val : safetyBarC2 (1 / 10) (1 / 2) = 3 / 20 := by rw [safetyBarC2_apply]; norm_num
  rw [hbc2_val, hσ₀_val] at hh3_lb
  have hh3_sq : 64 * Real.exp (-(3 / 10 : ℝ) * t) ≤
      stefanBarrierH3 32 1 1 0 2 8 T s qc t ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity)
      (by linarith : 8 * Real.exp (-(3 / 20 : ℝ) * t) ≤ stefanBarrierH3 32 1 1 0 2 8 T s qc t) 2
    have hid : (8 * Real.exp (-(3 / 20 : ℝ) * t)) ^ 2 = 64 * Real.exp (-(3 / 10 : ℝ) * t) := by
      rw [mul_pow, ← Real.exp_nat_mul]; norm_num; ring_nf
    rwa [hid] at hsq
  have hp_val : p = 320 := by dsimp only [p]; rw [stefanLyapunovWeightP_apply]; norm_num
  have hq_pos : 0 < q := stefanLyapunovWeightQ_pos (by norm_num)
    (combinedMu1_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hint_nn : 0 ≤ ∫ x in (0 : ℝ)..(s t), stefanBackstepFwd 32 1 8 ε (s t)
      (fun y ↦ stefanTempOffset 0 T y t) (stefanRefError 2 s t) x ^ 2 :=
    intervalIntegral.integral_nonneg (hsol.s_nonneg ht) fun _ _ ↦ sq_nonneg _
  have hpVh_lb : 10240 * Real.exp (-(3 / 10 : ℝ) * t) ≤ p * stefanActuatorLyapunov q
      (stefanBarrierH1 32 1 1 0 2 T s t) (stefanBarrierH3 32 1 1 0 2 8 T s qc t) := by
    rw [hp_val, stefanActuatorLyapunov_apply]
    linarith [show 0 ≤ (q / 2) * stefanBarrierH1 32 1 1 0 2 T s t ^ 2 by positivity]
  have hbar_lb : 10240 * Real.exp (-(3 / 10 : ℝ) * t) ≤ C * Real.exp (-1 * t) := by
    rw [hb_paper] at hle
    have h1 : 0 ≤ (1 / (2 * 32 : ℝ)) * ∫ x in (0 : ℝ)..(s t), stefanBackstepFwd 32 1 8 ε (s t)
        (fun y ↦ stefanTempOffset 0 T y t) (stefanRefError 2 s t) x ^ 2 :=
      mul_nonneg (by norm_num) hint_nn
    have hX_nn : 0 ≤ (ε / 2) * stefanRefError 2 s t ^ 2 := by positivity
    dsimp only [C, p, q, qc] at hle ⊢; linarith
  have hm := mul_le_mul_of_nonneg_right hbar_lb (Real.exp_pos t).le
  have hlhs : 10240 * Real.exp (-(3 / 10 : ℝ) * t) * Real.exp t =
      10240 * Real.exp ((7 / 10 : ℝ) * t) := by
    rw [mul_assoc, ← Real.exp_add, show -(3 / 10 : ℝ) * t + t = (7 / 10 : ℝ) * t by ring]
  have hrhs : C * Real.exp (-1 * t) * Real.exp t = C := by
    rw [mul_assoc, ← Real.exp_add, show -1 * t + t = 0 by ring, Real.exp_zero, mul_one]
  rw [hlhs, hrhs] at hm
  have ht_val : 10240 * (1 + (7 / 10 : ℝ) * t) = 10240 + (7168 / 7000 : ℝ) * (|C| + 1) := by
    dsimp only [t]; ring
  linarith [Real.add_one_le_exp ((7 / 10 : ℝ) * t), le_abs_self C, abs_nonneg C]

/-- Linear initial liquid temperature profile $T_0(x) = \bar T (1 - x / s_0) + T_{\mathrm{m}}$
used in the zinc solidification simulation. -/
noncomputable def stefanLinearInitTemp (Tbar Tm s₀ x : ℝ) : ℝ := Tbar * (1 - x / s₀) + Tm
theorem stefanLinearInitTemp_def (Tbar Tm s₀ : ℝ) :
    stefanLinearInitTemp Tbar Tm s₀ = fun x ↦ Tbar * (1 - x / s₀) + Tm := rfl
@[simp, grind =] theorem stefanLinearInitTemp_apply (Tbar Tm s₀ x : ℝ) :
    stefanLinearInitTemp Tbar Tm s₀ x = Tbar * (1 - x / s₀) + Tm := rfl
/-- Closed-form initial energy deficit $\sigma_0 = -\frac{k \bar T s_0}{2 \alpha} -
\frac{k}{\beta}(s_0 - s_r)$ for `stefanLinearInitTemp` when $s_0 > 0$. -/
theorem stefanInitEnergyDeficit_linearInitTemp (α β k Tbar Tm : ℝ) {s₀ : ℝ} (sr : ℝ)
    (hs₀ : 0 < s₀) : stefanInitEnergyDeficit α β k Tm s₀ sr (stefanLinearInitTemp Tbar Tm s₀) =
      -(k * Tbar * s₀ / (2 * α)) - (k / β) * (s₀ - sr) := by
  rw [stefanInitEnergyDeficit_apply]
  have hcongr : (∫ x in (0 : ℝ)..s₀, (stefanLinearInitTemp Tbar Tm s₀ x - Tm)) =
      ∫ x in (0 : ℝ)..s₀, (Tbar - (Tbar / s₀) * x) :=
    intervalIntegral.integral_congr fun x _ ↦ by rw [stefanLinearInitTemp_apply]; ring
  have hder : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ Tbar * y - (Tbar / (2 * s₀)) * y ^ 2)
      (Tbar - (Tbar / s₀) * x) x := fun x ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ Tbar * y) Tbar x := by
      simpa using (hasDerivAt_id x).const_mul Tbar
    have h2 : HasDerivAt (fun y : ℝ ↦ (Tbar / (2 * s₀)) * y ^ 2) ((Tbar / s₀) * x) x := by
      have hp := ((hasDerivAt_id x).mul (hasDerivAt_id x)).const_mul (Tbar / (2 * s₀))
      exact (hp.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
        dsimp only [Pi.mul_apply, id_eq]; ring)).congr_deriv
        (by dsimp only [id_eq]; field_simp [hs₀.ne']; ring)
    exact (h1.sub h2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hint : (∫ x in (0 : ℝ)..s₀, (Tbar - (Tbar / s₀) * x)) = Tbar * s₀ / 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hder x)
      (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn.intervalIntegrable]
    field_simp [hs₀.ne']; ring
  rw [hcongr, hint]; ring
/-- Zinc solidification simulation benchmark (`s₀ = 5, Tbar = 1, Tm = 420, sr = 30, L = 50,
δ₁ = 10, c₁ = 32 / 10000, c₂ = 5 / 1000`, both `δ₂ = 3 / 10` and `δ₂ = 7 / 10`, `qc₀ = 0`): for
every $\alpha, \beta, k > 0$ with $\beta < 10 \alpha$, all standing physical, setpoint,
energy-deficit, and gain conditions hold (while $\beta \le 10 \alpha$ already suffices for
`IsSetpointAssum`), and the initial closed-loop state squared norm is strictly positive. -/
theorem section_five_zinc_simulation_assumptions {α β k : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k) (hβα : β < 10 * α) :
    let T₀ := stefanLinearInitTemp 1 420 5; let σ₀ := stefanInitEnergyDeficit α β k 420 5 30 T₀
    IsInitialStefanAssum 50 420 5 T₀ ∧ IsInitialFluxAssum (fun _ ↦ (0 : ℝ)) ∧
    IsSetpointAssum α β 50 420 5 30 T₀ ∧ 0 < σ₀ ∧ 0 / σ₀ ≤ (32 / 10000 : ℝ) ∧
    (3 / 10 : ℝ) ∈ Set.Ioo 0 1 ∧ (7 / 10 : ℝ) ∈ Set.Ioo 0 1 ∧
    (∫ x in (0 : ℝ)..5, (stefanLinearInitTemp 1 420 5 x - 420) ^ 2) +
      (5 - 30 : ℝ) ^ 2 + (0 : ℝ) ^ 2 > 0 := by
  intro T₀ σ₀
  have hT₀_cd : ContDiff ℝ 1 T₀ := by
    dsimp only [T₀]; rw [stefanLinearInitTemp_def]
    exact (contDiff_const.mul (contDiff_const.sub (contDiff_id.div_const 5))).add contDiff_const
  have hass1 : IsInitialStefanAssum 50 420 5 T₀ := isInitialStefanAssum_iff.mpr
    ⟨by norm_num, by norm_num, hT₀_cd.contDiffOn, fun x hx ↦ by
      dsimp only [T₀]; rw [stefanLinearInitTemp_apply]; linarith [hx.2], by
      dsimp only [T₀]; rw [stefanLinearInitTemp_apply]; norm_num⟩
  have hσ₀_eq : σ₀ = (5 * k / (2 * α * β)) * (10 * α - β) := by
    dsimp only [σ₀, T₀]
    rw [stefanInitEnergyDeficit_linearInitTemp α β k 1 420 (s₀ := 5) 30 (by norm_num)]
    field_simp [hα.ne', hβ.ne']; ring
  have hσ₀_pos : 0 < σ₀ := by rw [hσ₀_eq]; have : 0 < 10 * α - β := sub_pos.mpr hβα; positivity
  have hass_sr : IsSetpointAssum α β 50 420 5 30 T₀ := isSetpointAssum_iff.mpr
    ⟨(setpoint_le_iff_initEnergyDeficit_nonneg α hβ hk 420 5 30 T₀).mpr hσ₀_pos.le, by norm_num⟩
  have hPhi_pos : (∫ x in (0 : ℝ)..5, (stefanLinearInitTemp 1 420 5 x - 420) ^ 2) +
      (5 - 30 : ℝ) ^ 2 + (0 : ℝ) ^ 2 > 0 := by
    linarith [show 0 ≤ ∫ x in (0 : ℝ)..5, (stefanLinearInitTemp 1 420 5 x - 420) ^ 2 from
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _]
  exact ⟨hass1, isInitialFluxAssum_iff.mpr le_rfl, hass_sr, hσ₀_pos,
    by rw [zero_div]; norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, hPhi_pos⟩
end PDEDisproofsAndBenchmark

end Papers.arxiv_2210_01454
