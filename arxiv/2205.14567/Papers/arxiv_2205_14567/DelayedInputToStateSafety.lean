module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamas G. Molnar, Anil Alan,
   Adam K. Kiss, Aaron D. Ames, and Gábor Orosz, "Input-to-State Safety with Input Delay in
   Longitudinal Vehicle Control", arXiv:2205.14567 (v2), https://arxiv.org/abs/2205.14567.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2205_14567.DelayFreeSafety
public import Papers.arxiv_2205_14567.DelaySafety
public import Papers.arxiv_2205_14567.InputToStateSafety
public import Papers.arxiv_2205_14567.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Restrict
import TauCeti.Analysis.Normed.Module.Ball.Retraction

/-!
# Predictor Feedback Input-to-State Safety with Input Delay

Formalization of Section 4.2, Remark 1, and Appendix A of `arXiv:2205.14567v2` (*Input-to-State
Safety with Input Delay in Longitudinal Vehicle Control*):

1. **Disturbed Predictor Semi-Flow $\Psi_d$ (`disturbedPredictorFlow`) and Delayed TISSf
   Safety (`safety_of_delay_tissf_cbf`, `safety_of_delay_tissf_cbfWith`)**:
   well-posedness of $\Psi_d$, trajectory identity
   $x(t + \vartheta) = \Psi_d(\vartheta, t, x(t), u_t)$,
   and forward invariance of $S_\delta$ via time-shifting, completing the square, and scalar
   last-exit comparison, plus the $\tau = 0$ reduction.
2. **Prediction Error Robustness (`safety_of_approx_predictor_tissf_cbf`,
   `safety_of_approx_predictor_lipschitz_error`)**:
   robust safety with effective disturbance bound $\hat{\delta}$ for
   $\hat{d}(t) = d(t) + \hat{u}(t - \tau) - u(t - \tau)$, and quantitative Lipschitz bound.
3. **Appendix A Eq. `(A.4)` Counterexample and Sharp Repair**:
   explicit counterexample showing $\frac{\partial\gamma}{\partial h}(h(x_{\rm p}), \delta)$ can
   vanish even when $\delta > 0$ and $\sigma' < 0$ everywhere
   (`appendix_eq_A4_strict_pos_counterexample`), alongside the sharp nonnegativity proof
   $\frac{\partial\gamma}{\partial h} \ge 0$ and $1 + \frac{\partial\gamma}{\partial h} \ge 1$
   (`appendix_eq_A4_repaired`).

## Main declarations

- `Papers.arxiv_2205_14567.disturbedPredictorFlow`,
  `Papers.arxiv_2205_14567.disturbedPredictorFlow_eq_of_eq`,
  `Papers.arxiv_2205_14567.exists_disturbedPredictorFlow_sol_of_lipschitz`,
  `Papers.arxiv_2205_14567.disturbedPredictorFlow_eq_add_intervalIntegral`,
  `Papers.arxiv_2205_14567.trajectory_eq_disturbedPredictorFlow`.
- `Papers.arxiv_2205_14567.IsDelayTISSfCBFWith`, `Papers.arxiv_2205_14567.IsDelayTISSfCBF`,
  `Papers.arxiv_2205_14567.IsDisturbedDelayedClosedLoopTraj`,
  `Papers.arxiv_2205_14567.safety_of_delay_tissf_cbf`,
  `Papers.arxiv_2205_14567.safety_of_delay_tissf_cbfWith`,
  `Papers.arxiv_2205_14567.isDelayTISSfCBFWith_zero_iff`,
  `Papers.arxiv_2205_14567.isDelayTISSfCBF_zero_iff`,
  `Papers.arxiv_2205_14567.safety_delay_tissf_zero_reduction`.
- `Papers.arxiv_2205_14567.idealInputOfTraj`,
  `Papers.arxiv_2205_14567.effectiveDisturbance`,
  `Papers.arxiv_2205_14567.safety_of_approx_predictor_tissf_cbf`,
  `Papers.arxiv_2205_14567.safety_of_approx_predictor_lipschitz_error`.
- `Papers.arxiv_2205_14567.appendix_eq_A4_strict_pos_counterexample`,
  `Papers.arxiv_2205_14567.appendix_eq_A4_repaired`.

## Source correspondence

- `tds2022.tex`:
  Section 4.2 (Eqs. `(27)–(30)`, Definition 4 `\label{eq:TISSf_CBF_condition_delay}`,
  Theorem 4 `\label{thm:safety_disturbance_delay}`, Eq. `(30)` `\label{eq:TISSf_condition_delay}`,
  Remark 1 `\label{rem:prediction_error}`), and Appendix A.

## Formalization Notes

- Appendix A, unnumbered display Eq. `(A.4)` (`tds2022.tex`, lines 759–764 of `arXiv:2205.14567v2`):
  claims $\frac{\partial \gamma}{\partial h}(h(x_{\rm p}), \delta) > 0$. This fails at $\delta = 0$,
  where $\sigma'(h(x_{\rm p})) = 0$, and at points where $(\alpha^{-1})'$ vanishes even when
  $\delta > 0$ and $\sigma' < 0$ everywhere (`appendix_eq_A4_strict_pos_counterexample`). The
  sharp inequality $\frac{\partial \gamma}{\partial h}(h(x_{\rm p}), \delta) \ge 0$ yields
  $1 + \frac{\partial \gamma}{\partial h} \ge 1 > 0$ (`appendix_eq_A4_repaired`), so all
  downstream steps and theorems hold verbatim.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2205_14567

/-! ## 1. Disturbed Predictor Semi-Flow $\Psi_d$ and Delayed TISSf Safety -/

section DisturbedPredictorFlow

/-- Disturbed predictor semi-flow $\Psi_d(\vartheta, t, x, u_t)$ over $\vartheta \in [0, \tau]$
for the forced ODE $\dot{y}(s) = f(t+s, y(s)) + g(t+s, y(s))(u_t(s-\tau) + d(t+s))$ with
$y(0) = x$. -/
noncomputable def disturbedPredictorFlow {n m : ℕ}
    (f : ℝ → State n → State n) (g : ℝ → State n → (Input m →L[ℝ] State n))
    (d : ℝ → Input m) (τ ϑ t : ℝ) (x : State n) (η : InputHistory τ m) : State n :=
  @dite _ (∃ γ : ℝ → State n, ContinuousOn γ (Icc 0 τ) ∧
      ∀ r ∈ Icc 0 τ, γ r = x + ∫ s in (0 : ℝ)..r,
        (f (t + s) (γ s) + g (t + s) (γ s) (historyEval τ η (s - τ) + d (t + s))))
    (Classical.propDecidable _) (fun h ↦ Classical.choose h ϑ) (fun _ ↦ x)

theorem disturbedPredictorFlow_def {n m : ℕ}
    (f : ℝ → State n → State n) (g : ℝ → State n → (Input m →L[ℝ] State n))
    (d : ℝ → Input m) (τ ϑ t : ℝ) (x : State n) (η : InputHistory τ m) :
    disturbedPredictorFlow f g d τ ϑ t x η =
      @dite _ (∃ γ : ℝ → State n, ContinuousOn γ (Icc 0 τ) ∧
          ∀ r ∈ Icc 0 τ, γ r = x + ∫ s in (0 : ℝ)..r,
            (f (t + s) (γ s) + g (t + s) (γ s) (historyEval τ η (s - τ) + d (t + s))))
        (Classical.propDecidable _) (fun h ↦ Classical.choose h ϑ) (fun _ ↦ x) := by rfl

private lemma dite_exists_congr {α β : Type*} {p q : α → Prop} (hpq : ∀ x, p x ↔ q x)
    (f : α → β) (g : β) :
    @dite β (∃ x, p x) (Classical.propDecidable _)
      (fun h ↦ f (Classical.choose h)) (fun _ ↦ g) =
    @dite β (∃ x, q x) (Classical.propDecidable _)
      (fun h ↦ f (Classical.choose h)) (fun _ ↦ g) := by
  have h : p = q := funext fun x ↦ propext (hpq x)
  cases h
  rfl

/-- When `d = 0`, `disturbedPredictorFlow` coincides with `predictorFlow`. -/
@[simp]
theorem disturbedPredictorFlow_zero_dist {n m : ℕ}
    (f : ℝ → State n → State n) (g : ℝ → State n → (Input m →L[ℝ] State n))
    (τ ϑ t : ℝ) (x : State n) (η : InputHistory τ m) :
    disturbedPredictorFlow f g 0 τ ϑ t x η = predictorFlow f g τ ϑ t x η := by
  rw [disturbedPredictorFlow_def, predictorFlow_def]
  refine dite_exists_congr (fun γ ↦ and_congr_right fun _ ↦ forall₂_congr fun r _ ↦ ?_)
    (fun γ : ℝ → State n ↦ γ ϑ) x
  rw [congrArg (x + ·) (intervalIntegral.integral_congr fun s _ ↦ by
    rw [Pi.zero_apply, add_zero])]

/-- At `τ = 0`, `disturbedPredictorFlow f g d 0 0 t x η` reduces to `x`. -/
@[simp]
theorem disturbedPredictorFlow_zero_delay {n m : ℕ}
    (f : ℝ → State n → State n) (g : ℝ → State n → (Input m →L[ℝ] State n))
    (d : ℝ → Input m) (t : ℝ) (x : State n) (η : InputHistory 0 m) :
    disturbedPredictorFlow f g d 0 0 t x η = x := by
  rw [disturbedPredictorFlow_def]
  by_cases h : ∃ γ : ℝ → State n, ContinuousOn γ (Icc 0 0) ∧
      ∀ r ∈ Icc 0 0, γ r = x + ∫ s in (0 : ℝ)..r,
        (f (t + s) (γ s) + g (t + s) (γ s) (historyEval 0 η (s - 0) + d (t + s)))
  · rw [dite_eq_left h]
    simpa only [intervalIntegral.integral_same, add_zero] using
      (Classical.choose_spec h).2 0 ⟨le_rfl, le_rfl⟩
  · rw [dite_eq_right h]

private lemma aestronglyMeasurable_shift_Icc {E : Type*} [NormedAddCommGroup E]
    {d : ℝ → E} {t τ : ℝ} (ht : 0 ≤ t)
    (hd_meas : AEStronglyMeasurable d (volume.restrict (Ici 0))) :
    AEStronglyMeasurable (fun s : ℝ ↦ d (t + s)) (volume.restrict (Icc 0 τ)) := by
  have hmp : MeasurePreserving (fun s : ℝ ↦ t + s)
      (volume.restrict (Icc 0 τ)) (volume.restrict (Icc t (t + τ))) := by
    have hpre : (fun s : ℝ ↦ t + s) ⁻¹' Icc t (t + τ) = Icc 0 τ := by
      ext s; simp only [mem_preimage, mem_Icc]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    have h1 := (measurePreserving_add_left volume t).restrict_preimage
      (s := Icc t (t + τ)) measurableSet_Icc
    rwa [hpre] at h1
  exact (hd_meas.mono_measure
    (Measure.restrict_mono (fun _ hy ↦ ht.trans (Set.mem_Icc.mp hy).1)
      le_rfl)).comp_measurePreserving hmp

private lemma caratheodory_forced_ode {n m : ℕ}
    {f : ℝ → State n → State n} {g : ℝ → State n → (Input m →L[ℝ] State n)}
    (hf : LocallyLipschitz (uncurry f)) (hg : LocallyLipschitz (uncurry g))
    {τ t : ℝ} (hτ : 0 ≤ τ) {v : ℝ → Input m}
    (hv_meas : AEStronglyMeasurable v (volume.restrict (Icc 0 τ)))
    {Mv : ℝ} (hMv : 0 ≤ Mv) (hv_bd : ∀ s ∈ Icc 0 τ, ‖v s‖ ≤ Mv)
    (φ : State n → State n) (Lf Lg : ℝ≥0)
    (hf_lip : ∀ s ∈ Icc t (t + τ), ∀ y z : State n,
      ‖f s (φ y) - f s (φ z)‖ ≤ (Lf : ℝ) * ‖y - z‖)
    (hg_lip : ∀ s ∈ Icc t (t + τ), ∀ y z : State n,
      ‖g s (φ y) - g s (φ z)‖ ≤ (Lg : ℝ) * ‖y - z‖) :
    ODE.IsCaratheodoryLipschitzOn
      (fun s z ↦ f (t + s) (φ z) + g (t + s) (φ z) (v s))
      0 τ (fun _ ↦ (Lf : ℝ) + (Lg : ℝ) * Mv) := by
  have hK_nn : 0 ≤ (Lf : ℝ) + (Lg : ℝ) * Mv := by positivity
  have hf_cont : ∀ z : State n, ContinuousOn (fun s ↦ f (t + s) (φ z)) (Icc 0 τ) := fun z ↦
    hf.continuous.comp_continuousOn
      ((continuous_const.add continuous_id).continuousOn.prodMk continuousOn_const)
  have hg_cont : ∀ z : State n, ContinuousOn (fun s ↦ g (t + s) (φ z)) (Icc 0 τ) := fun z ↦
    hg.continuous.comp_continuousOn
      ((continuous_const.add continuous_id).continuousOn.prodMk continuousOn_const)
  refine ⟨hτ, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall fun _ ↦ hK_nn, fun z ↦ ?_, ?_, ?_⟩
  · exact ((hf_cont z).aestronglyMeasurable measurableSet_Icc).add
      (((continuous_fst : Continuous fun p : (Input m →L[ℝ] State n) × Input m ↦ p.1).clm_apply
        continuous_snd).comp_aestronglyMeasurable
        (((hg_cont z).aestronglyMeasurable measurableSet_Icc).prodMk hv_meas))
  · obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg_cont 0)
    have hg0_int : IntegrableOn (fun s ↦ g (t + s) (φ 0) (v s)) (Icc 0 τ) := by
      refine IntegrableOn.of_bound measure_Icc_lt_top
        (((continuous_fst : Continuous fun p : (Input m →L[ℝ] State n) × Input m ↦ p.1).clm_apply
          continuous_snd).comp_aestronglyMeasurable
          (((hg_cont 0).aestronglyMeasurable measurableSet_Icc).prodMk hv_meas))
        (max Mg 0 * Mv) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      calc ‖g (t + s) (φ 0) (v s)‖
        _ ≤ ‖g (t + s) (φ 0)‖ * ‖v s‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ max Mg 0 * Mv :=
            mul_le_mul ((hMg s hs).trans (le_max_left _ _)) (hv_bd s hs)
              (norm_nonneg _) (le_max_right _ _)
    exact (hf_cont 0).integrableOn_Icc.add hg0_int
  · rw [ae_restrict_iff' measurableSet_Icc]
    refine Eventually.of_forall fun s hs y z ↦ ?_
    have hts : t + s ∈ Icc t (t + τ) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hdf : ‖f (t + s) (φ y) - f (t + s) (φ z)‖ ≤ (Lf : ℝ) * ‖y - z‖ :=
      hf_lip (t + s) hts y z
    have hdg : ‖(g (t + s) (φ y) - g (t + s) (φ z)) (v s)‖ ≤ (Lg : ℝ) * Mv * ‖y - z‖ :=
      calc ‖(g (t + s) (φ y) - g (t + s) (φ z)) (v s)‖
        _ ≤ ‖g (t + s) (φ y) - g (t + s) (φ z)‖ * ‖v s‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ((Lg : ℝ) * ‖y - z‖) * Mv :=
            mul_le_mul (hg_lip (t + s) hts y z) (hv_bd s hs) (norm_nonneg _)
              (mul_nonneg Lg.coe_nonneg (norm_nonneg _))
        _ = (Lg : ℝ) * Mv * ‖y - z‖ := by ring
    calc ‖(f (t + s) (φ y) + g (t + s) (φ y) (v s)) -
          (f (t + s) (φ z) + g (t + s) (φ z) (v s))‖
      _ = ‖(f (t + s) (φ y) - f (t + s) (φ z)) +
            (g (t + s) (φ y) - g (t + s) (φ z)) (v s)‖ := by
          simp only [sub_apply]; abel_nf
      _ ≤ ‖f (t + s) (φ y) - f (t + s) (φ z)‖ +
          ‖(g (t + s) (φ y) - g (t + s) (φ z)) (v s)‖ := norm_add_le _ _
      _ ≤ (Lf : ℝ) * ‖y - z‖ + (Lg : ℝ) * Mv * ‖y - z‖ := add_le_add hdf hdg
      _ = ((Lf : ℝ) + (Lg : ℝ) * Mv) * ‖y - z‖ := by ring

/-- Uniqueness of continuous solutions to the disturbed predictor integral equation. -/
theorem disturbedPredictorFlow_eqOn_of_eq {n m : ℕ}
    {f : ℝ → State n → State n} {g : ℝ → State n → (Input m →L[ℝ] State n)}
    (hf : LocallyLipschitz (uncurry f)) (hg : LocallyLipschitz (uncurry g))
    {d : ℝ → Input m} (hd_meas : AEStronglyMeasurable d (volume.restrict (Ici 0)))
    {δ : ℝ} (hd_bd : ∀ s ≥ (0 : ℝ), ‖d s‖ ≤ δ)
    {τ t : ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t) {x : State n} {η : InputHistory τ m}
    {γ₁ γ₂ : ℝ → State n} (hγ₁_cont : ContinuousOn γ₁ (Icc 0 τ))
    (hγ₂_cont : ContinuousOn γ₂ (Icc 0 τ))
    (hγ₁_eq : ∀ r ∈ Icc 0 τ, γ₁ r = x + ∫ s in (0 : ℝ)..r,
      (f (t + s) (γ₁ s) + g (t + s) (γ₁ s) (historyEval τ η (s - τ) + d (t + s))))
    (hγ₂_eq : ∀ r ∈ Icc 0 τ, γ₂ r = x + ∫ s in (0 : ℝ)..r,
      (f (t + s) (γ₂ s) + g (t + s) (γ₂ s) (historyEval τ η (s - τ) + d (t + s)))) :
    EqOn γ₁ γ₂ (Icc 0 τ) := by
  obtain ⟨R₁, hR₁⟩ := (isCompact_Icc.image_of_continuousOn hγ₁_cont).isBounded.exists_norm_le
  obtain ⟨R₂, hR₂⟩ := (isCompact_Icc.image_of_continuousOn hγ₂_cont).isBounded.exists_norm_le
  let R : ℝ := max (max R₁ R₂) 0
  have hR_nn : 0 ≤ R := le_max_right _ _
  let Kset : Set (ℝ × State n) := Icc t (t + τ) ×ˢ closedBall (0 : State n) R
  have hK_comp : IsCompact Kset := isCompact_Icc.prod (isCompact_closedBall 0 R)
  obtain ⟨Lf, hLf⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hK_comp
  obtain ⟨Lg, hLg⟩ := hg.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hK_comp
  let v : ℝ → Input m := fun s ↦ historyEval τ η (s - τ) + d (t + s)
  have hv_meas : AEStronglyMeasurable v (volume.restrict (Icc 0 τ)) :=
    ((aestronglyMeasurable_historyEval τ η).comp_measurePreserving
      (measurePreserving_sub_right volume τ) |>.restrict).add
      (aestronglyMeasurable_shift_Icc ht hd_meas)
  let Mv : ℝ := ‖η‖ + max δ 0
  have hMv : 0 ≤ Mv := by positivity
  have hv_bd : ∀ s ∈ Icc 0 τ, ‖v s‖ ≤ Mv := fun s hs ↦
    (norm_add_le _ _).trans (add_le_add (norm_historyEval_le τ η (s - τ))
      ((hd_bd (t + s) (add_nonneg ht hs.1)).trans (le_max_left _ _)))
  have hzc_mem : ∀ z : State n, TauCeti.radialRetraction R z ∈ closedBall (0 : State n) R :=
    fun z ↦ TauCeti.radialRetraction_mem_closedBall hR_nn z
  have hpair : ∀ (s : ℝ) (y z : State n),
      dist (s, TauCeti.radialRetraction R y) (s, TauCeti.radialRetraction R z) ≤ 2 * ‖y - z‖ := by
    intro s y z
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm]
    simpa only [dist_eq_norm, NNReal.coe_ofNat] using
      (TauCeti.lipschitzWith_radialRetraction hR_nn).dist_le_mul y z
  have hF_cara := caratheodory_forced_ode hf hg hτ hv_meas hMv hv_bd
    (TauCeti.radialRetraction R) (2 * Lf) (2 * Lg)
    (fun s hts y z ↦ by
      have hyK : (s, TauCeti.radialRetraction R y) ∈ Kset := ⟨hts, hzc_mem y⟩
      have hzK : (s, TauCeti.radialRetraction R z) ∈ Kset := ⟨hts, hzc_mem z⟩
      have h1 : ‖f s (TauCeti.radialRetraction R y) - f s (TauCeti.radialRetraction R z)‖ ≤
          (Lf : ℝ) * (2 * ‖y - z‖) := by
        simpa only [dist_eq_norm, uncurry_apply_pair] using (hLf.dist_le_mul _ hyK _ hzK).trans
          (mul_le_mul_of_nonneg_left (hpair s y z) Lf.coe_nonneg)
      have hcoe : ((2 * Lf : ℝ≥0) : ℝ) = 2 * (Lf : ℝ) := by push_cast; rfl
      rw [hcoe]
      linarith)
    (fun s hts y z ↦ by
      have hyK : (s, TauCeti.radialRetraction R y) ∈ Kset := ⟨hts, hzc_mem y⟩
      have hzK : (s, TauCeti.radialRetraction R z) ∈ Kset := ⟨hts, hzc_mem z⟩
      have h1 : ‖g s (TauCeti.radialRetraction R y) - g s (TauCeti.radialRetraction R z)‖ ≤
          (Lg : ℝ) * (2 * ‖y - z‖) := by
        simpa only [dist_eq_norm, uncurry_apply_pair] using (hLg.dist_le_mul _ hyK _ hzK).trans
          (mul_le_mul_of_nonneg_left (hpair s y z) Lg.coe_nonneg)
      have hcoe : ((2 * Lg : ℝ≥0) : ℝ) = 2 * (Lg : ℝ) := by push_cast; rfl
      rw [hcoe]
      linarith)
  have hsol_cut : ∀ {γ : ℝ → State n}, (∀ r ∈ Icc 0 τ, ‖γ r‖ ≤ R) →
      (∀ r ∈ Icc 0 τ, γ r = x + ∫ s in (0 : ℝ)..r,
        (f (t + s) (γ s) + g (t + s) (γ s) (v s))) →
      ∀ r ∈ Icc 0 τ, γ r = x + ∫ s in (0 : ℝ)..r,
        (f (t + s) (TauCeti.radialRetraction R (γ s)) +
          g (t + s) (TauCeti.radialRetraction R (γ s)) (v s)) := by
    intro γ hγR hγ_eq r hr
    rw [hγ_eq r hr]
    congr 1
    exact intervalIntegral.integral_congr fun s hs ↦ by
      have hsIcc : s ∈ Icc 0 τ := Icc_subset_Icc_right hr.2 (by rwa [uIcc_of_le hr.1] at hs)
      rw [TauCeti.radialRetraction_of_norm_le (hγR s hsIcc)]
  have heq1 := hF_cara.eqOn_forwardSol_of_eq_add_intervalIntegral hγ₁_cont
    (hsol_cut (fun r hr ↦ (hR₁ _ (mem_image_of_mem _ hr)).trans
      ((le_max_left _ _).trans (le_max_left _ _))) hγ₁_eq)
  have heq2 := hF_cara.eqOn_forwardSol_of_eq_add_intervalIntegral hγ₂_cont
    (hsol_cut (fun r hr ↦ (hR₂ _ (mem_image_of_mem _ hr)).trans
      ((le_max_right _ _).trans (le_max_left _ _))) hγ₂_eq)
  intro r hr
  exact (heq1 hr).trans (heq2 hr).symm

/-- Identification of `disturbedPredictorFlow` with any continuous solution on `Icc 0 τ`. -/
theorem disturbedPredictorFlow_eq_of_eq {n m : ℕ}
    {f : ℝ → State n → State n} {g : ℝ → State n → (Input m →L[ℝ] State n)}
    (hf : LocallyLipschitz (uncurry f)) (hg : LocallyLipschitz (uncurry g))
    {d : ℝ → Input m} (hd_meas : AEStronglyMeasurable d (volume.restrict (Ici 0)))
    {δ : ℝ} (hd_bd : ∀ s ≥ (0 : ℝ), ‖d s‖ ≤ δ)
    {τ t : ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t) {x : State n} {η : InputHistory τ m}
    {γ : ℝ → State n} (hγ_cont : ContinuousOn γ (Icc 0 τ))
    (hγ_eq : ∀ r ∈ Icc 0 τ, γ r = x + ∫ s in (0 : ℝ)..r,
      (f (t + s) (γ s) + g (t + s) (γ s) (historyEval τ η (s - τ) + d (t + s))))
    {ϑ : ℝ} (hϑ : ϑ ∈ Icc 0 τ) :
    disturbedPredictorFlow f g d τ ϑ t x η = γ ϑ := by
  have hex : ∃ γ' : ℝ → State n, ContinuousOn γ' (Icc 0 τ) ∧
      ∀ r ∈ Icc 0 τ, γ' r = x + ∫ s in (0 : ℝ)..r,
        (f (t + s) (γ' s) + g (t + s) (γ' s) (historyEval τ η (s - τ) + d (t + s))) :=
    ⟨γ, hγ_cont, hγ_eq⟩
  rw [disturbedPredictorFlow_def, dite_eq_left hex]
  exact disturbedPredictorFlow_eqOn_of_eq hf hg hd_meas hd_bd hτ ht
    (Classical.choose_spec hex).1 hγ_cont (Classical.choose_spec hex).2 hγ_eq hϑ

/-- Existence of a continuous solution on `[0, τ]` to the disturbed predictor ODE when `f` and
`g` are globally Lipschitz in state on `[t, t + τ]`. -/
theorem exists_disturbedPredictorFlow_sol_of_lipschitz {n m : ℕ}
    {f : ℝ → State n → State n} {g : ℝ → State n → (Input m →L[ℝ] State n)}
    (hf : LocallyLipschitz (uncurry f)) (hg : LocallyLipschitz (uncurry g))
    {d : ℝ → Input m} (hd_meas : AEStronglyMeasurable d (volume.restrict (Ici 0)))
    {δ : ℝ} (hd_bd : ∀ s ≥ (0 : ℝ), ‖d s‖ ≤ δ)
    {τ t : ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t) {Lf Lg : ℝ≥0}
    (hf_lip : ∀ s ∈ Icc t (t + τ), LipschitzWith Lf (f s))
    (hg_lip : ∀ s ∈ Icc t (t + τ), LipschitzWith Lg (g s))
    (x : State n) (η : InputHistory τ m) :
    ∃ γ : ℝ → State n, ContinuousOn γ (Icc 0 τ) ∧
      ∀ r ∈ Icc 0 τ, γ r = x + ∫ s in (0 : ℝ)..r,
        (f (t + s) (γ s) + g (t + s) (γ s) (historyEval τ η (s - τ) + d (t + s))) := by
  let v : ℝ → Input m := fun s ↦ historyEval τ η (s - τ) + d (t + s)
  let Mv : ℝ := ‖η‖ + max δ 0
  have hMv : 0 ≤ Mv := by positivity
  have hv_bd : ∀ s ∈ Icc 0 τ, ‖v s‖ ≤ Mv := fun s hs ↦
    (norm_add_le _ _).trans (add_le_add (norm_historyEval_le τ η (s - τ))
      ((hd_bd (t + s) (add_nonneg ht hs.1)).trans (le_max_left _ _)))
  have hv_meas : AEStronglyMeasurable v (volume.restrict (Icc 0 τ)) :=
    ((aestronglyMeasurable_historyEval τ η).comp_measurePreserving
      (measurePreserving_sub_right volume τ) |>.restrict).add
      (aestronglyMeasurable_shift_Icc ht hd_meas)
  have hF_cara := caratheodory_forced_ode hf hg hτ hv_meas hMv hv_bd (fun z ↦ z) Lf Lg
    (fun s hts y z ↦ by simpa only [dist_eq_norm] using (hf_lip s hts).dist_le_mul y z)
    (fun s hts y z ↦ by simpa only [dist_eq_norm] using (hg_lip s hts).dist_le_mul y z)
  exact ⟨hF_cara.forwardSol x, hF_cara.continuousOn_forwardSol x,
    fun r hr ↦ hF_cara.forwardSol_eq_add_intervalIntegral x r hr⟩

/-- Integral equation satisfied by `disturbedPredictorFlow f g d τ · t x η` on `[0, τ]`. -/
theorem disturbedPredictorFlow_eq_add_intervalIntegral {n m : ℕ}
    {f : ℝ → State n → State n} {g : ℝ → State n → (Input m →L[ℝ] State n)}
    (hf : LocallyLipschitz (uncurry f)) (hg : LocallyLipschitz (uncurry g))
    {d : ℝ → Input m} (hd_meas : AEStronglyMeasurable d (volume.restrict (Ici 0)))
    {δ : ℝ} (hd_bd : ∀ s ≥ (0 : ℝ), ‖d s‖ ≤ δ)
    {τ t : ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t) {Lf Lg : ℝ≥0}
    (hf_lip : ∀ s ∈ Icc t (t + τ), LipschitzWith Lf (f s))
    (hg_lip : ∀ s ∈ Icc t (t + τ), LipschitzWith Lg (g s))
    (x : State n) (η : InputHistory τ m) {ϑ : ℝ} (hϑ : ϑ ∈ Icc 0 τ) :
    disturbedPredictorFlow f g d τ ϑ t x η = x + ∫ s in (0 : ℝ)..ϑ,
      (f (t + s) (disturbedPredictorFlow f g d τ s t x η) +
        g (t + s) (disturbedPredictorFlow f g d τ s t x η)
          (historyEval τ η (s - τ) + d (t + s))) := by
  obtain ⟨γ, hγ_cont, hγ_eq⟩ :=
    exists_disturbedPredictorFlow_sol_of_lipschitz hf hg hd_meas hd_bd hτ ht hf_lip hg_lip x η
  rw [disturbedPredictorFlow_eq_of_eq hf hg hd_meas hd_bd hτ ht hγ_cont hγ_eq hϑ, hγ_eq ϑ hϑ]
  congr 1
  exact intervalIntegral.integral_congr fun s hs ↦ by
    have hs' : s ∈ Icc 0 τ := Icc_subset_Icc_right hϑ.2 (by rwa [uIcc_of_le hϑ.1] at hs)
    rw [disturbedPredictorFlow_eq_of_eq hf hg hd_meas hd_bd hτ ht hγ_cont hγ_eq hs']

private lemma integrableOn_delayed_disturbed_rhs {n m : ℕ}
    {f : ℝ → State n → State n} {g : ℝ → State n → (Input m →L[ℝ] State n)}
    (hf : LocallyLipschitz (uncurry f)) (hg : LocallyLipschitz (uncurry g))
    {τ : ℝ} (hτ : 0 < τ) {u d : ℝ → Input m}
    (hu_bd : ∀ T ≥ (0 : ℝ), ∃ C : ℝ, ∀ s ∈ Ico (-τ) T, ‖u s‖ ≤ C)
    (hu_cont : ∀ᵐ s ∂volume.restrict (Ici (-τ)), ContinuousAt u s)
    (hd_meas : AEStronglyMeasurable d (volume.restrict (Ici 0)))
    {δ : ℝ} (hd_bd : ∀ s ≥ (0 : ℝ), ‖d s‖ ≤ δ)
    {x : ℝ → State n} (hx_cont : ContinuousOn x (Ici 0)) {T : ℝ} (hT : 0 ≤ T) :
    IntegrableOn (fun s ↦ f s (x s) + g s (x s) (u (s - τ) + d s)) (Icc 0 T) := by
  have hf_cont : ContinuousOn (fun s ↦ f s (x s)) (Icc 0 T) :=
    hf.continuous.comp_continuousOn (continuousOn_id.prodMk (hx_cont.mono Icc_subset_Ici_self))
  have hg_cont : ContinuousOn (fun s ↦ g s (x s)) (Icc 0 T) :=
    hg.continuous.comp_continuousOn (continuousOn_id.prodMk (hx_cont.mono Icc_subset_Ici_self))
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  obtain ⟨Mu, hMu⟩ := hu_bd (T + 1) (by linarith)
  have hu_meas : AEStronglyMeasurable (fun s ↦ u (s - τ)) (volume.restrict (Icc 0 T)) :=
    aestronglyMeasurable_sub_right_Icc le_rfl hu_cont
  have hd_meas_icc : AEStronglyMeasurable d (volume.restrict (Icc 0 T)) :=
    hd_meas.mono_measure (Measure.restrict_mono Icc_subset_Ici_self le_rfl)
  have hud_meas : AEStronglyMeasurable (fun s ↦ u (s - τ) + d s) (volume.restrict (Icc 0 T)) :=
    hu_meas.add hd_meas_icc
  have hgu_int : IntegrableOn (fun s ↦ g s (x s) (u (s - τ) + d s)) (Icc 0 T) := by
    refine IntegrableOn.of_bound measure_Icc_lt_top
      (((continuous_fst : Continuous fun p : (Input m →L[ℝ] State n) × Input m ↦ p.1).clm_apply
        continuous_snd).comp_aestronglyMeasurable
        ((hg_cont.aestronglyMeasurable measurableSet_Icc).prodMk hud_meas))
      (max Mg 0 * (max Mu 0 + max δ 0)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hsu : s - τ ∈ Ico (-τ) (T + 1) := ⟨by linarith [hs.1], by linarith [hs.2, hτ]⟩
    have hud_le : ‖u (s - τ) + d s‖ ≤ max Mu 0 + max δ 0 :=
      (norm_add_le _ _).trans (add_le_add ((hMu (s - τ) hsu).trans (le_max_left _ _))
        ((hd_bd s hs.1).trans (le_max_left _ _)))
    calc ‖g s (x s) (u (s - τ) + d s)‖
      _ ≤ ‖g s (x s)‖ * ‖u (s - τ) + d s‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ max Mg 0 * (max Mu 0 + max δ 0) :=
          mul_le_mul ((hMg s hs).trans (le_max_left _ _)) hud_le
            (norm_nonneg _) (le_max_right _ _)
  exact hf_cont.integrableOn_Icc.add hgu_int

/-- Along any disturbed delayed trajectory `x` solving
$\dot{x}(t) = f(t, x(t)) + g(t, x(t))(u(t - \tau) + d(t))$ with locally bounded, a.e.-continuous
control `u` and measurable bounded disturbance `d`,
$x(t + \vartheta) = \Psi_d(\vartheta, t, x(t), u_t)$ for all $t \ge 0$ and
$\vartheta \in [0, \tau]$. -/
theorem trajectory_eq_disturbedPredictorFlow {n m : ℕ}
    {f : ℝ → State n → State n} {g : ℝ → State n → (Input m →L[ℝ] State n)}
    (hf : LocallyLipschitz (uncurry f)) (hg : LocallyLipschitz (uncurry g))
    {d : ℝ → Input m} (hd_meas : AEStronglyMeasurable d (volume.restrict (Ici 0)))
    {δ : ℝ} (hd_bd : ∀ s ≥ (0 : ℝ), ‖d s‖ ≤ δ)
    {τ : ℝ} (hτ : 0 < τ) {u : ℝ → Input m}
    (hu_bd : ∀ T ≥ (0 : ℝ), ∃ C : ℝ, ∀ s ∈ Ico (-τ) T, ‖u s‖ ≤ C)
    (hu_cont : ∀ᵐ s ∂volume.restrict (Ici (-τ)), ContinuousAt u s)
    {x : ℝ → State n}
    (hx_sol : IsCaratheodorySol (fun s z ↦ f s z + g s z (u (s - τ) + d s)) x)
    {t : ℝ} (ht : 0 ≤ t) {ϑ : ℝ} (hϑ : ϑ ∈ Icc 0 τ) :
    x (t + ϑ) = disturbedPredictorFlow f g d τ ϑ t (x t) (historyShift τ u t) := by
  have hint : ∀ T ≥ (0 : ℝ), IntegrableOn
      (fun s ↦ f s (x s) + g s (x s) (u (s - τ) + d s)) (Icc 0 T) :=
    fun T hT ↦ integrableOn_delayed_disturbed_rhs hf hg hτ hu_bd hu_cont hd_meas hd_bd
      hx_sol.continuousOn hT
  let γ : ℝ → State n := fun r ↦ x (t + r)
  have hγ_cont : ContinuousOn γ (Icc 0 τ) :=
    hx_sol.continuousOn.comp (continuous_const.add continuous_id).continuousOn
      (fun r hr ↦ add_nonneg ht hr.1)
  have hγ_eq : ∀ r ∈ Icc 0 τ, γ r = x t + ∫ s in (0 : ℝ)..r,
      (f (t + s) (γ s) + g (t + s) (γ s)
        (historyEval τ (historyShift τ u t) (s - τ) + d (t + s))) := by
    intro r hr
    have hshift_sol := hx_sol.shift ht hint
    have h1 := hshift_sol.eq_add_intervalIntegral hr.1
    rw [zero_add, add_comm r t] at h1
    change x (t + r) = _
    rw [h1]
    congr 1
    have hae : ∀ᵐ s, s ∈ uIoc 0 r →
        f (s + t) (x (s + t)) + g (s + t) (x (s + t)) (u (s + t - τ) + d (s + t)) =
        f (t + s) (γ s) + g (t + s) (γ s)
          (historyEval τ (historyShift τ u t) (s - τ) + d (t + s)) := by
      have hne : ∀ᵐ s : ℝ, s ≠ τ := by
        have hset : {s : ℝ | ¬ s ≠ τ} = {τ} := by ext s; simp
        rw [ae_iff, hset, measure_singleton]
      filter_upwards [hne] with s hs_ne hs_uIoc
      rw [uIoc_of_le hr.1] at hs_uIoc
      have hs_ico : s ∈ Ico 0 τ :=
        ⟨hs_uIoc.1.le, lt_of_le_of_ne (hs_uIoc.2.trans hr.2) hs_ne⟩
      rw [add_comm s t, historyEval_historyShift hu_bd hu_cont ht hs_ico]
    exact intervalIntegral.integral_congr_ae hae
  exact (disturbedPredictorFlow_eq_of_eq hf hg hd_meas hd_bd hτ.le ht hγ_cont hγ_eq hϑ).symm

/-- Delay TISSf-CBF condition with explicit extended class-$\mathcal{K}_\infty$ witness `α`. -/
def IsDelayTISSfCBFWith {n m : ℕ} (h : State n → ℝ)
    (f : ℝ → State n → State n) (g : ℝ → State n → (Input m →L[ℝ] State n))
    (d : ℝ → Input m) (τ : ℝ) (σ α : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 σ ∧ (∀ r : ℝ, 0 < σ r) ∧ IsExtendedClassKInf α ∧
    ∀ t ≥ (0 : ℝ), ∀ x : State n, ∀ η : InputHistory τ m,
      let x_p := disturbedPredictorFlow f g d τ τ t x η
      ((-α (h x_p) + σ (h x_p) * ‖lieDerivG h g (t + τ) x_p‖ ^ 2 : ℝ) : EReal) <
        supBarrierDeriv h f g (t + τ) x_p

/-- Function `h : State n → ℝ` is a **tunable input-to-state safe control barrier function
(TISSf-CBF)** for the disturbed time-delay system `(f, g, d, τ)` with gain
`σ : ℝ → ℝ_{>0}` if there exists $\alpha \in \mathcal{K}_{\infty}^{\rm e}$ such that
$\sup_{u \in \mathbb{R}^m} \dot{h}(t + \tau, x_{\rm p}, u) >
-\alpha(h(x_{\rm p})) + \sigma(h(x_{\rm p})) \|L_g h(t + \tau, x_{\rm p})\|^2$
for all $t \ge 0$, $x \in \mathbb{R}^n$, and $u_t \in \mathcal{B}$. -/
def IsDelayTISSfCBF {n m : ℕ} (h : State n → ℝ)
    (f : ℝ → State n → State n) (g : ℝ → State n → (Input m →L[ℝ] State n))
    (d : ℝ → Input m) (τ : ℝ) (σ : ℝ → ℝ) : Prop :=
  ∃ α : ℝ → ℝ, IsDelayTISSfCBFWith h f g d τ σ α

theorem isDelayTISSfCBFWith_def {n m : ℕ} (h : State n → ℝ)
    (f : ℝ → State n → State n) (g : ℝ → State n → (Input m →L[ℝ] State n))
    (d : ℝ → Input m) (τ : ℝ) (σ α : ℝ → ℝ) :
    IsDelayTISSfCBFWith h f g d τ σ α =
      (ContDiff ℝ 1 σ ∧ (∀ r : ℝ, 0 < σ r) ∧ IsExtendedClassKInf α ∧
        ∀ t ≥ (0 : ℝ), ∀ x : State n, ∀ η : InputHistory τ m,
          let x_p := disturbedPredictorFlow f g d τ τ t x η
          ((-α (h x_p) + σ (h x_p) * ‖lieDerivG h g (t + τ) x_p‖ ^ 2 : ℝ) : EReal) <
            supBarrierDeriv h f g (t + τ) x_p) := by rfl

theorem isDelayTISSfCBF_def {n m : ℕ} (h : State n → ℝ)
    (f : ℝ → State n → State n) (g : ℝ → State n → (Input m →L[ℝ] State n))
    (d : ℝ → Input m) (τ : ℝ) (σ : ℝ → ℝ) :
    IsDelayTISSfCBF h f g d τ σ = ∃ α : ℝ → ℝ, IsDelayTISSfCBFWith h f g d τ σ α := by rfl

@[simp, grind =]
theorem isDelayTISSfCBFWith_iff {n m : ℕ} {h : State n → ℝ}
    {f : ℝ → State n → State n} {g : ℝ → State n → (Input m →L[ℝ] State n)}
    {d : ℝ → Input m} {τ : ℝ} {σ α : ℝ → ℝ} :
    IsDelayTISSfCBFWith h f g d τ σ α ↔
      ContDiff ℝ 1 σ ∧ (∀ r : ℝ, 0 < σ r) ∧ IsExtendedClassKInf α ∧
        ∀ t ≥ (0 : ℝ), ∀ x : State n, ∀ η : InputHistory τ m,
          let x_p := disturbedPredictorFlow f g d τ τ t x η
          ((-α (h x_p) + σ (h x_p) * ‖lieDerivG h g (t + τ) x_p‖ ^ 2 : ℝ) : EReal) <
            supBarrierDeriv h f g (t + τ) x_p := by rfl

@[simp, grind =]
theorem isDelayTISSfCBF_iff {n m : ℕ} {h : State n → ℝ}
    {f : ℝ → State n → State n} {g : ℝ → State n → (Input m →L[ℝ] State n)}
    {d : ℝ → Input m} {τ : ℝ} {σ : ℝ → ℝ} :
    IsDelayTISSfCBF h f g d τ σ ↔ ∃ α : ℝ → ℝ, IsDelayTISSfCBFWith h f g d τ σ α := by rfl

/-- Closed-loop trajectory predicate for the disturbed input-delay system
$\dot{x}(t) = f(t, x(t)) + g(t, x(t))(u(t - \tau) + d(t))$ with initial history `u₀` on
$[-\tau, 0)$ and controller $u(t) = k(t, x(t), u_t)$ for $t \ge 0$. -/
def IsDisturbedDelayedClosedLoopTraj {n m : ℕ}
    (f : ℝ → State n → State n) (g : ℝ → State n → (Input m →L[ℝ] State n))
    (d : ℝ → Input m) (τ : ℝ) (u₀ : InputHistory τ m)
    (k : ℝ → State n → InputHistory τ m → Input m)
    (x : ℝ → State n) (u : ℝ → Input m) : Prop :=
  (∀ θ : Ico (-τ) 0, u θ = u₀ θ) ∧
    (∀ T ≥ (0 : ℝ), ∃ C : ℝ, ∀ s ∈ Ico (-τ) T, ‖u s‖ ≤ C) ∧
    (∀ᵐ s ∂volume.restrict (Ici (-τ)), ContinuousAt u s) ∧
    (∀ t ≥ (0 : ℝ), u t = k t (x t) (historyShift τ u t)) ∧
    IsCaratheodorySol (fun t z ↦ f t z + g t z (u (t - τ) + d t)) x

theorem isDisturbedDelayedClosedLoopTraj_def {n m : ℕ}
    (f : ℝ → State n → State n) (g : ℝ → State n → (Input m →L[ℝ] State n))
    (d : ℝ → Input m) (τ : ℝ) (u₀ : InputHistory τ m)
    (k : ℝ → State n → InputHistory τ m → Input m)
    (x : ℝ → State n) (u : ℝ → Input m) :
    IsDisturbedDelayedClosedLoopTraj f g d τ u₀ k x u =
      ((∀ θ : Ico (-τ) 0, u θ = u₀ θ) ∧
        (∀ T ≥ (0 : ℝ), ∃ C : ℝ, ∀ s ∈ Ico (-τ) T, ‖u s‖ ≤ C) ∧
        (∀ᵐ s ∂volume.restrict (Ici (-τ)), ContinuousAt u s) ∧
        (∀ t ≥ (0 : ℝ), u t = k t (x t) (historyShift τ u t)) ∧
        IsCaratheodorySol (fun t z ↦ f t z + g t z (u (t - τ) + d t)) x) := by rfl

@[simp, grind =]
theorem isDisturbedDelayedClosedLoopTraj_iff {n m : ℕ}
    {f : ℝ → State n → State n} {g : ℝ → State n → (Input m →L[ℝ] State n)}
    {d : ℝ → Input m} {τ : ℝ} {u₀ : InputHistory τ m}
    {k : ℝ → State n → InputHistory τ m → Input m}
    {x : ℝ → State n} {u : ℝ → Input m} :
    IsDisturbedDelayedClosedLoopTraj f g d τ u₀ k x u ↔
      (∀ θ : Ico (-τ) 0, u θ = u₀ θ) ∧
        (∀ T ≥ (0 : ℝ), ∃ C : ℝ, ∀ s ∈ Ico (-τ) T, ‖u s‖ ≤ C) ∧
        (∀ᵐ s ∂volume.restrict (Ici (-τ)), ContinuousAt u s) ∧
        (∀ t ≥ (0 : ℝ), u t = k t (x t) (historyShift τ u t)) ∧
        IsCaratheodorySol (fun t z ↦ f t z + g t z (u (t - τ) + d t)) x := by rfl

private lemma measurePreserving_add_right_Icc (T τ : ℝ) :
    MeasurePreserving (fun s : ℝ ↦ s + τ)
      (volume.restrict (Icc 0 T)) (volume.restrict (Icc τ (T + τ))) := by
  have hpre : (fun s : ℝ ↦ s + τ) ⁻¹' Icc τ (T + τ) = Icc 0 T := by
    ext s; simp only [mem_preimage, mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have h1 := (measurePreserving_add_right volume τ).restrict_preimage
    (s := Icc τ (T + τ)) measurableSet_Icc
  rwa [hpre] at h1

private lemma delayed_approx_predictor_invariance_aux {n m : ℕ} {h : State n → ℝ}
    {f : ℝ → State n → State n} {g : ℝ → State n → (Input m →L[ℝ] State n)}
    {d : ℝ → Input m} {τ : ℝ} {σ α : ℝ → ℝ}
    {k khat : ℝ → State n → InputHistory τ m → Input m}
    {u₀ : InputHistory τ m} {δ δhat : ℝ} {x : ℝ → State n} {uhat : ℝ → Input m}
    (hτ : 0 < τ) (hh : ContDiff ℝ 1 h) (hf : LocallyLipschitz (uncurry f))
    (hg : LocallyLipschitz (uncurry g)) (hσ_diff : ContDiff ℝ 1 σ)
    (hσ_pos : ∀ r : ℝ, 0 < σ r) (hσ_deriv : ∀ r : ℝ, deriv σ r ≤ 0)
    (hα : IsExtendedClassKInf α) (hα_inv : ContDiff ℝ 1 hα.invFun)
    (hk_tissf : ∀ t ≥ (0 : ℝ), ∀ z : State n, ∀ η : InputHistory τ m,
      let x_p := disturbedPredictorFlow f g d τ τ t z η;
      -α (h x_p) + σ (h x_p) * ‖lieDerivG h g (t + τ) x_p‖ ^ 2 ≤
        barrierDeriv h f g (t + τ) x_p (k t z η))
    (hd_meas : AEStronglyMeasurable d (volume.restrict (Ici 0)))
    (hd_bd : ∀ t ≥ (0 : ℝ), ‖d t‖ ≤ δ)
    (htraj : IsDisturbedDelayedClosedLoopTraj f g d τ u₀ khat x uhat)
    (hdhat_bd : ∀ t ≥ (0 : ℝ),
      ‖d t + uhat (t - τ) -
        (if t - τ < 0 then historyEval τ u₀ (t - τ)
         else k (t - τ) (x (t - τ)) (historyShift τ uhat (t - τ)))‖ ≤ δhat)
    (hx_init : ∀ t ∈ Icc 0 τ, x t ∈ issfSafeSet h hα σ δhat) :
    ∀ t ≥ (0 : ℝ), x t ∈ issfSafeSet h hα σ δhat := by
  rcases isDisturbedDelayedClosedLoopTraj_iff.mp htraj with
    ⟨_, huhat_bd, huhat_cont, _, hx_sol⟩
  have hint : ∀ T ≥ (0 : ℝ), IntegrableOn
      (fun s ↦ f s (x s) + g s (x s) (uhat (s - τ) + d s)) (Icc 0 T) :=
    fun T hT ↦ integrableOn_delayed_disturbed_rhs hf hg hτ huhat_bd huhat_cont hd_meas hd_bd
      hx_sol.continuousOn hT
  let u : ℝ → Input m := fun s ↦
    if _ : s < 0 then historyEval τ u₀ s else k s (x s) (historyShift τ uhat s)
  let dhat : ℝ → Input m := fun t ↦ d t + uhat (t - τ) - u (t - τ)
  have hshift := hx_sol.shift hτ.le hint
  have hy_sol : IsCaratheodorySol
      (fun r z ↦ f (r + τ) z + g (r + τ) z (u r + dhat (r + τ))) (fun r ↦ x (r + τ)) := by
    refine isCaratheodorySol_iff.mpr ⟨hshift.continuousOn, fun t ht ↦ ?_⟩
    rw [hshift.eq_add_intervalIntegral ht]
    congr 1
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hinput : uhat (s + τ - τ) + d (s + τ) = u s + dhat (s + τ) := by
      dsimp only [dhat]; rw [add_sub_cancel_right]; abel
    rw [hinput]
  have hy_int : ∀ T ≥ (0 : ℝ), IntegrableOn
      (fun r ↦ f (r + τ) (x (r + τ)) + g (r + τ) (x (r + τ)) (u r + dhat (r + τ)))
      (Icc 0 T) := by
    intro T hT
    have hint_shift : IntegrableOn
        (fun s ↦ f (s + τ) (x (s + τ)) + g (s + τ) (x (s + τ)) (uhat (s + τ - τ) + d (s + τ)))
        (Icc 0 T) :=
      (measurePreserving_add_right_Icc T τ).integrable_comp_of_integrable
        ((hint (T + τ) (by linarith)).mono_set (Icc_subset_Icc_left hτ.le))
    refine hint_shift.congr_fun (fun s _ ↦ ?_) measurableSet_Icc
    dsimp only
    have hinput : uhat (s + τ - τ) + d (s + τ) = u s + dhat (s + τ) := by
      dsimp only [dhat]; rw [add_sub_cancel_right]; abel
    rw [hinput]
  have hy_inv : ∀ r ≥ (0 : ℝ), x (r + τ) ∈ issfSafeSet h hα σ δhat :=
    issfSafeSet_invariant_along_shifted hh hα hσ_diff hσ_pos hσ_deriv hα_inv
      hy_sol hy_int (fun r hr ↦ hdhat_bd (r + τ) (add_nonneg hr hτ.le))
      (fun r hr ↦ by
        have hxp : x (r + τ) =
            disturbedPredictorFlow f g d τ τ r (x r) (historyShift τ uhat r) :=
          trajectory_eq_disturbedPredictorFlow hf hg hd_meas hd_bd hτ huhat_bd huhat_cont
            hx_sol hr ⟨hτ.le, le_rfl⟩
        have hk_r := hk_tissf r hr (x r) (historyShift τ uhat r)
        rw [← hxp] at hk_r
        have hur : u r = k r (x r) (historyShift τ uhat r) := dite_eq_right (not_lt.mpr hr)
        rwa [← hur] at hk_r)
      (by simpa only [zero_add] using hx_init τ ⟨hτ.le, le_rfl⟩)
  intro t ht
  rcases le_total t τ with htτ | hτt
  · exact hx_init t ⟨ht, htτ⟩
  · have hsub : t = (t - τ) + τ := (sub_add_cancel t τ).symm
    rw [hsub]
    exact hy_inv (t - τ) (sub_nonneg.mpr hτt)

/-- **Predictor Feedback TISSf Safety Theorem**:
If `h` is a delay TISSf-CBF for `(f, g, d, τ)` (`0 < τ`) with gain `σ : ℝ → ℝ_{>0}` satisfying
$\sigma'(r) \le 0$ for all $r \in \mathbb{R}$, and $\alpha \in \mathcal{K}_{\infty}^{\rm e}$
has continuously differentiable inverse $\alpha^{-1}$, then any controller
$k : \mathbb{R} \times \mathbb{R}^n \times \mathcal{B} \to \mathbb{R}^m$ satisfying
$\dot{h}(t + \tau, x_{\rm p}, k(t, x, u_t)) \ge -\alpha(h(x_{\rm p})) +
\sigma(h(x_{\rm p})) \|L_g h(t + \tau, x_{\rm p})\|^2$ for all $t \ge 0$, $x \in \mathbb{R}^n$,
and $u_t \in \mathcal{B}$ (where $x_{\rm p} = \Psi_d(\tau, t, x, u_t)$) renders $S_\delta$
forward invariant under all measurable disturbances bounded by $\|d(t)\| \le \delta$:
$(\forall t \in [0, \tau], x(t) \in S_\delta) \implies (\forall t \ge 0, x(t) \in S_\delta)$. -/
theorem safety_of_delay_tissf_cbf {n m : ℕ} {h : State n → ℝ}
    {f : ℝ → State n → State n} {g : ℝ → State n → (Input m →L[ℝ] State n)}
    {d : ℝ → Input m} {τ : ℝ} {σ α : ℝ → ℝ}
    {k : ℝ → State n → InputHistory τ m → Input m}
    {u₀ : InputHistory τ m} {δ : ℝ} {x : ℝ → State n} {u : ℝ → Input m}
    (hτ : 0 < τ) (hh : ContDiff ℝ 1 h) (hf : LocallyLipschitz (uncurry f))
    (hg : LocallyLipschitz (uncurry g)) (htissf : IsDelayTISSfCBF h f g d τ σ)
    (hσ_deriv : ∀ r : ℝ, deriv σ r ≤ 0) (hα : IsExtendedClassKInf α)
    (hα_inv : ContDiff ℝ 1 hα.invFun)
    (hk_tissf : ∀ t ≥ (0 : ℝ), ∀ x : State n, ∀ η : InputHistory τ m,
      let x_p := disturbedPredictorFlow f g d τ τ t x η;
      -α (h x_p) + σ (h x_p) * ‖lieDerivG h g (t + τ) x_p‖ ^ 2 ≤
        barrierDeriv h f g (t + τ) x_p (k t x η))
    (hd_meas : AEStronglyMeasurable d (volume.restrict (Ici 0)))
    (hd_bd : ∀ t ≥ (0 : ℝ), ‖d t‖ ≤ δ)
    (htraj : IsDisturbedDelayedClosedLoopTraj f g d τ u₀ k x u)
    (hx_init : ∀ t ∈ Icc 0 τ, x t ∈ issfSafeSet h hα σ δ) :
    ∀ t ≥ (0 : ℝ), x t ∈ issfSafeSet h hα σ δ := by
  obtain ⟨_, htissf_w⟩ := isDelayTISSfCBF_iff.mp htissf
  obtain ⟨hσ_diff, hσ_pos, _, _⟩ := isDelayTISSfCBFWith_iff.mp htissf_w
  refine delayed_approx_predictor_invariance_aux hτ hh hf hg hσ_diff hσ_pos hσ_deriv
    hα hα_inv hk_tissf hd_meas hd_bd htraj (fun t ht ↦ ?_) hx_init
  have htraj' := isDisturbedDelayedClosedLoopTraj_iff.mp htraj
  have hu_eq : u (t - τ) =
      if t - τ < 0 then historyEval τ u₀ (t - τ)
      else k (t - τ) (x (t - τ)) (historyShift τ u (t - τ)) := by
    rcases lt_or_ge t τ with htτ | hτt
    · have hlt0 : t - τ < 0 := sub_neg.mpr htτ
      have hico : t - τ ∈ Ico (-τ) 0 := ⟨by linarith, hlt0⟩
      rw [ite_eq_left hlt0, htraj'.1 ⟨t - τ, hico⟩, historyEval_of_mem u₀ hico]
    · have hnn : 0 ≤ t - τ := sub_nonneg.mpr hτt
      rw [ite_eq_right (not_lt.mpr hnn), htraj'.2.2.2.1 (t - τ) hnn]
  rw [← hu_eq, add_sub_cancel_right]
  exact hd_bd t ht

/-- Same-$\alpha$ variant of `safety_of_delay_tissf_cbf`. -/
theorem safety_of_delay_tissf_cbfWith {n m : ℕ} {h : State n → ℝ}
    {f : ℝ → State n → State n} {g : ℝ → State n → (Input m →L[ℝ] State n)}
    {d : ℝ → Input m} {τ : ℝ} {σ α : ℝ → ℝ}
    {k : ℝ → State n → InputHistory τ m → Input m}
    {u₀ : InputHistory τ m} {δ : ℝ} {x : ℝ → State n} {u : ℝ → Input m}
    (hτ : 0 < τ) (hh : ContDiff ℝ 1 h) (hf : LocallyLipschitz (uncurry f))
    (hg : LocallyLipschitz (uncurry g)) (htissf : IsDelayTISSfCBFWith h f g d τ σ α)
    (hσ_deriv : ∀ r : ℝ, deriv σ r ≤ 0)
    (hα_inv : ContDiff ℝ 1 (isDelayTISSfCBFWith_iff.mp htissf).2.2.1.invFun)
    (hk_tissf : ∀ t ≥ (0 : ℝ), ∀ x : State n, ∀ η : InputHistory τ m,
      let x_p := disturbedPredictorFlow f g d τ τ t x η;
      -α (h x_p) + σ (h x_p) * ‖lieDerivG h g (t + τ) x_p‖ ^ 2 ≤
        barrierDeriv h f g (t + τ) x_p (k t x η))
    (hd_meas : AEStronglyMeasurable d (volume.restrict (Ici 0)))
    (hd_bd : ∀ t ≥ (0 : ℝ), ‖d t‖ ≤ δ)
    (htraj : IsDisturbedDelayedClosedLoopTraj f g d τ u₀ k x u)
    (hx_init : ∀ t ∈ Icc 0 τ, x t ∈ issfSafeSet h (isDelayTISSfCBFWith_iff.mp htissf).2.2.1 σ δ) :
    ∀ t ≥ (0 : ℝ), x t ∈ issfSafeSet h (isDelayTISSfCBFWith_iff.mp htissf).2.2.1 σ δ :=
  safety_of_delay_tissf_cbf hτ hh hf hg (isDelayTISSfCBF_iff.mpr ⟨α, htissf⟩) hσ_deriv
    (isDelayTISSfCBFWith_iff.mp htissf).2.2.1 hα_inv hk_tissf hd_meas hd_bd htraj hx_init

/-- At `τ = 0`, `IsDelayTISSfCBFWith h f g d 0 σ α` coincides with `IsTISSfCBFWith h f g σ α`. -/
theorem isDelayTISSfCBFWith_zero_iff {n m : ℕ} {h : State n → ℝ}
    {f : ℝ → State n → State n} {g : ℝ → State n → (Input m →L[ℝ] State n)}
    {d : ℝ → Input m} {σ α : ℝ → ℝ} :
    IsDelayTISSfCBFWith h f g d 0 σ α ↔ IsTISSfCBFWith h f g σ α := by
  have hsub : Subsingleton (InputHistory 0 m) := ⟨fun φ ψ ↦ by
    apply InputHistory.ext
    intro θ
    exact absurd θ.2 (by simp)⟩
  simp only [isDelayTISSfCBFWith_iff, isTISSfCBFWith_iff, disturbedPredictorFlow_zero_delay,
    add_zero]
  exact ⟨fun ⟨h1, h2, h3, H⟩ ↦ ⟨h1, h2, h3, fun t ht x ↦ H t ht x 0⟩,
    fun ⟨h1, h2, h3, H⟩ ↦ ⟨h1, h2, h3, fun t ht x _ ↦ H t ht x⟩⟩

/-- At `τ = 0`, `IsDelayTISSfCBF h f g d 0 σ` coincides with `IsTISSfCBF h f g σ`. -/
theorem isDelayTISSfCBF_zero_iff {n m : ℕ} {h : State n → ℝ}
    {f : ℝ → State n → State n} {g : ℝ → State n → (Input m →L[ℝ] State n)}
    {d : ℝ → Input m} {σ : ℝ → ℝ} :
    IsDelayTISSfCBF h f g d 0 σ ↔ IsTISSfCBF h f g σ := by
  simp only [isDelayTISSfCBF_iff, isTISSfCBF_iff, isDelayTISSfCBFWith_zero_iff]

/-- Reduction of the delayed TISSf controller inequality to the delay-free TISSf inequality
at `τ = 0`. -/
theorem safety_delay_tissf_zero_reduction {n m : ℕ} {h : State n → ℝ}
    {f : ℝ → State n → State n} {g : ℝ → State n → (Input m →L[ℝ] State n)}
    {d : ℝ → Input m} {σ α : ℝ → ℝ}
    {k : ℝ → State n → InputHistory 0 m → Input m} :
    (∀ t ≥ (0 : ℝ), ∀ x : State n, ∀ η : InputHistory 0 m,
      let x_p := disturbedPredictorFlow f g d 0 0 t x η;
      -α (h x_p) + σ (h x_p) * ‖lieDerivG h g (t + 0) x_p‖ ^ 2 ≤
        barrierDeriv h f g (t + 0) x_p (k t x η)) ↔
    (∀ t ≥ (0 : ℝ), ∀ x : State n,
      -α (h x) + σ (h x) * ‖lieDerivG h g t x‖ ^ 2 ≤ barrierDeriv h f g t x (k t x 0)) := by
  have hsub : Subsingleton (InputHistory 0 m) := ⟨fun φ ψ ↦ by
    apply InputHistory.ext
    intro θ
    exact absurd θ.2 (by simp)⟩
  simp only [disturbedPredictorFlow_zero_delay, add_zero]
  exact ⟨fun H t ht x ↦ H t ht x 0,
    fun H t ht x η ↦ Subsingleton.elim η 0 ▸ H t ht x⟩

end DisturbedPredictorFlow

/-! ## 2. Approximate Predictor Robustness -/

section PredictionErrorRobustness

/-- Ideal predictor-feedback input signal $u$ reconstructed along a closed-loop trajectory
`(x, uhat)` from the exact predictor controller `k` and initial history `u₀`. -/
noncomputable def idealInputOfTraj {n m : ℕ} (τ : ℝ) (u₀ : InputHistory τ m)
    (k : ℝ → State n → InputHistory τ m → Input m)
    (x : ℝ → State n) (uhat : ℝ → Input m) (s : ℝ) : Input m :=
  if s < 0 then historyEval τ u₀ s else k s (x s) (historyShift τ uhat s)

theorem idealInputOfTraj_def {n m : ℕ} (τ : ℝ) (u₀ : InputHistory τ m)
    (k : ℝ → State n → InputHistory τ m → Input m)
    (x : ℝ → State n) (uhat : ℝ → Input m) (s : ℝ) :
    idealInputOfTraj τ u₀ k x uhat s =
      if s < 0 then historyEval τ u₀ s else k s (x s) (historyShift τ uhat s) := by rfl

theorem idealInputOfTraj_of_nonneg {n m : ℕ} (τ : ℝ) (u₀ : InputHistory τ m)
    (k : ℝ → State n → InputHistory τ m → Input m)
    (x : ℝ → State n) (uhat : ℝ → Input m) {s : ℝ} (hs : 0 ≤ s) :
    idealInputOfTraj τ u₀ k x uhat s = k s (x s) (historyShift τ uhat s) := by
  rw [idealInputOfTraj_def]
  exact ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr hs)

theorem idealInputOfTraj_of_neg {n m : ℕ} (τ : ℝ) (u₀ : InputHistory τ m)
    (k : ℝ → State n → InputHistory τ m → Input m)
    (x : ℝ → State n) (uhat : ℝ → Input m) {s : ℝ} (hs : s < 0) :
    idealInputOfTraj τ u₀ k x uhat s = historyEval τ u₀ s := by
  rw [idealInputOfTraj_def]
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd hs hnot

/-- Effective disturbance $\hat{d}(t) = d(t) + \hat{u}(t - \tau) - u(t - \tau)$ combining physical
disturbance and prediction-induced control discrepancy. -/
def effectiveDisturbance {m : ℕ} (d uhat u : ℝ → Input m) (τ t : ℝ) : Input m :=
  d t + uhat (t - τ) - u (t - τ)

theorem effectiveDisturbance_def {m : ℕ} (d uhat u : ℝ → Input m) (τ t : ℝ) :
    effectiveDisturbance d uhat u τ t = d t + uhat (t - τ) - u (t - τ) := by rfl

@[simp, grind =]
theorem effectiveDisturbance_apply {m : ℕ} (d uhat u : ℝ → Input m) (τ t : ℝ) :
    effectiveDisturbance d uhat u τ t = d t + uhat (t - τ) - u (t - τ) := by rfl

/-- **Robustness to Predictor Approximation Errors**:
Suppose an approximate controller $\hat{k}$ drives the delayed disturbed plant `(f, g, d, τ)`,
while an ideal controller `k` satisfies the exact TISSf-CBF inequality. If the effective
disturbance $\hat{d}(t) = d(t) + \hat{u}(t - \tau) - u(t - \tau)$ satisfies
$\|\hat{d}(t)\| \le \hat{\delta}$ for all $t \ge 0$, then $S_{\hat{\delta}}$ is forward
invariant: $(\forall t \in [0, \tau], x(t) \in S_{\hat{\delta}}) \implies
(\forall t \ge 0, x(t) \in S_{\hat{\delta}})$. -/
theorem safety_of_approx_predictor_tissf_cbf {n m : ℕ} {h : State n → ℝ}
    {f : ℝ → State n → State n} {g : ℝ → State n → (Input m →L[ℝ] State n)}
    {d : ℝ → Input m} {τ : ℝ} {σ α : ℝ → ℝ}
    {k khat : ℝ → State n → InputHistory τ m → Input m}
    {u₀ : InputHistory τ m} {δ δhat : ℝ} {x : ℝ → State n} {uhat : ℝ → Input m}
    (hτ : 0 < τ) (hh : ContDiff ℝ 1 h) (hf : LocallyLipschitz (uncurry f))
    (hg : LocallyLipschitz (uncurry g)) (hσ_diff : ContDiff ℝ 1 σ)
    (hσ_pos : ∀ r : ℝ, 0 < σ r) (hσ_deriv : ∀ r : ℝ, deriv σ r ≤ 0)
    (hα : IsExtendedClassKInf α) (hα_inv : ContDiff ℝ 1 hα.invFun)
    (hk_tissf : ∀ t ≥ (0 : ℝ), ∀ z : State n, ∀ η : InputHistory τ m,
      let x_p := disturbedPredictorFlow f g d τ τ t z η;
      -α (h x_p) + σ (h x_p) * ‖lieDerivG h g (t + τ) x_p‖ ^ 2 ≤
        barrierDeriv h f g (t + τ) x_p (k t z η))
    (hd_meas : AEStronglyMeasurable d (volume.restrict (Ici 0)))
    (hd_bd : ∀ t ≥ (0 : ℝ), ‖d t‖ ≤ δ)
    (htraj : IsDisturbedDelayedClosedLoopTraj f g d τ u₀ khat x uhat)
    (hdhat_bd : ∀ t ≥ (0 : ℝ),
      ‖effectiveDisturbance d uhat (idealInputOfTraj τ u₀ k x uhat) τ t‖ ≤ δhat)
    (hx_init : ∀ t ∈ Icc 0 τ, x t ∈ issfSafeSet h hα σ δhat) :
    ∀ t ≥ (0 : ℝ), x t ∈ issfSafeSet h hα σ δhat := by
  refine delayed_approx_predictor_invariance_aux hτ hh hf hg hσ_diff hσ_pos hσ_deriv
    hα hα_inv hk_tissf hd_meas hd_bd htraj (fun t ht ↦ ?_) hx_init
  simpa only [effectiveDisturbance_apply, idealInputOfTraj_def] using hdhat_bd t ht

/-- Quantitative prediction-error bound: if `k_fb` is Lipschitz in time and state with constants
`(Lt, Lx)`, and the approximate prediction `(t_hat, x_hat)` has bounded errors
`‖t_hat - (t + τ)‖ ≤ ε_t` and `‖x_hat - Ψ_d(τ, t, z, η)‖ ≤ ε_x`, then the effective
disturbance satisfies `‖dhat t‖ ≤ δ + Lt * ε_t + Lx * ε_x` for all `t ≥ 0`. -/
theorem safety_of_approx_predictor_lipschitz_error {n m : ℕ} {h : State n → ℝ}
    {f : ℝ → State n → State n} {g : ℝ → State n → (Input m →L[ℝ] State n)}
    {d : ℝ → Input m} {τ : ℝ} {σ α : ℝ → ℝ}
    {k_fb : ℝ → State n → Input m}
    {t_hat : ℝ → State n → InputHistory τ m → ℝ}
    {x_hat : ℝ → State n → InputHistory τ m → State n}
    {u₀ : InputHistory τ m} {δ Lt Lx ε_t ε_x : ℝ}
    {x : ℝ → State n} {uhat : ℝ → Input m}
    (hτ : 0 < τ) (hh : ContDiff ℝ 1 h) (hf : LocallyLipschitz (uncurry f))
    (hg : LocallyLipschitz (uncurry g)) (hσ_diff : ContDiff ℝ 1 σ)
    (hσ_pos : ∀ r : ℝ, 0 < σ r) (hσ_deriv : ∀ r : ℝ, deriv σ r ≤ 0)
    (hα : IsExtendedClassKInf α) (hα_inv : ContDiff ℝ 1 hα.invFun)
    (hLt : 0 ≤ Lt) (hLx : 0 ≤ Lx)
    (hk_lip : ∀ t₁ t₂ : ℝ, ∀ x₁ x₂ : State n,
      ‖k_fb t₁ x₁ - k_fb t₂ x₂‖ ≤ Lt * ‖t₁ - t₂‖ + Lx * ‖x₁ - x₂‖)
    (hk_tissf : ∀ t_p ≥ τ, ∀ x_p : State n,
      -α (h x_p) + σ (h x_p) * ‖lieDerivG h g t_p x_p‖ ^ 2 ≤
        barrierDeriv h f g t_p x_p (k_fb t_p x_p))
    (ht_err : ∀ t ≥ (0 : ℝ), ∀ z : State n, ∀ η : InputHistory τ m,
      ‖t_hat t z η - (t + τ)‖ ≤ ε_t)
    (hx_err : ∀ t ≥ (0 : ℝ), ∀ z : State n, ∀ η : InputHistory τ m,
      ‖x_hat t z η - disturbedPredictorFlow f g d τ τ t z η‖ ≤ ε_x)
    (hd_meas : AEStronglyMeasurable d (volume.restrict (Ici 0)))
    (hd_bd : ∀ t ≥ (0 : ℝ), ‖d t‖ ≤ δ)
    (htraj : IsDisturbedDelayedClosedLoopTraj f g d τ u₀
      (fun t z η ↦ k_fb (t_hat t z η) (x_hat t z η)) x uhat)
    (hx_init : ∀ t ∈ Icc 0 τ,
      x t ∈ issfSafeSet h hα σ (δ + Lt * ε_t + Lx * ε_x)) :
    ∀ t ≥ (0 : ℝ), x t ∈ issfSafeSet h hα σ (δ + Lt * ε_t + Lx * ε_x) := by
  let k : ℝ → State n → InputHistory τ m → Input m :=
    fun t z η ↦ k_fb (t + τ) (disturbedPredictorFlow f g d τ τ t z η)
  have hk_ideal : ∀ t ≥ (0 : ℝ), ∀ z : State n, ∀ η : InputHistory τ m,
      let x_p := disturbedPredictorFlow f g d τ τ t z η;
      -α (h x_p) + σ (h x_p) * ‖lieDerivG h g (t + τ) x_p‖ ^ 2 ≤
        barrierDeriv h f g (t + τ) x_p (k t z η) :=
    fun t ht z η ↦ hk_tissf (t + τ) (le_add_of_nonneg_left ht) _
  have htraj' := isDisturbedDelayedClosedLoopTraj_iff.mp htraj
  have hdhat_bd : ∀ t ≥ (0 : ℝ),
      ‖effectiveDisturbance d uhat (idealInputOfTraj τ u₀ k x uhat) τ t‖ ≤
        δ + Lt * ε_t + Lx * ε_x := by
    intro t ht
    rw [effectiveDisturbance_apply]
    have htri : ‖d t + uhat (t - τ) - idealInputOfTraj τ u₀ k x uhat (t - τ)‖ ≤
        ‖d t‖ + ‖uhat (t - τ) - idealInputOfTraj τ u₀ k x uhat (t - τ)‖ := by
      have hsplit : d t + uhat (t - τ) - idealInputOfTraj τ u₀ k x uhat (t - τ) =
          d t + (uhat (t - τ) - idealInputOfTraj τ u₀ k x uhat (t - τ)) := by abel
      rw [hsplit]
      exact norm_add_le _ _
    rcases lt_or_ge t τ with htτ | hτt
    · have hlt0 : t - τ < 0 := sub_neg.mpr htτ
      have hico : t - τ ∈ Ico (-τ) 0 := ⟨by linarith, hlt0⟩
      have huhat_eq : uhat (t - τ) = u₀ ⟨t - τ, hico⟩ := htraj'.1 ⟨t - τ, hico⟩
      have hideal_eq : idealInputOfTraj τ u₀ k x uhat (t - τ) = u₀ ⟨t - τ, hico⟩ := by
        rw [idealInputOfTraj_of_neg τ u₀ k x uhat hlt0, historyEval_of_mem u₀ hico]
      rw [huhat_eq, hideal_eq] at htri ⊢
      rw [sub_self, norm_zero, add_zero] at htri
      have h0t : 0 ≤ ε_t := (norm_nonneg _).trans (ht_err 0 le_rfl (x 0) u₀)
      have h0x : 0 ≤ ε_x := (norm_nonneg _).trans (hx_err 0 le_rfl (x 0) u₀)
      linarith [hd_bd t ht, mul_nonneg hLt h0t, mul_nonneg hLx h0x]
    · have hnn : 0 ≤ t - τ := sub_nonneg.mpr hτt
      have huhat_eq : uhat (t - τ) =
          k_fb (t_hat (t - τ) (x (t - τ)) (historyShift τ uhat (t - τ)))
            (x_hat (t - τ) (x (t - τ)) (historyShift τ uhat (t - τ))) :=
        htraj'.2.2.2.1 (t - τ) hnn
      have hideal_eq : idealInputOfTraj τ u₀ k x uhat (t - τ) =
          k_fb ((t - τ) + τ)
            (disturbedPredictorFlow f g d τ τ (t - τ) (x (t - τ)) (historyShift τ uhat (t - τ))) :=
        idealInputOfTraj_of_nonneg τ u₀ k x uhat hnn
      rw [huhat_eq, hideal_eq] at htri ⊢
      have hdiff : ‖k_fb (t_hat (t - τ) (x (t - τ)) (historyShift τ uhat (t - τ)))
            (x_hat (t - τ) (x (t - τ)) (historyShift τ uhat (t - τ))) -
          k_fb ((t - τ) + τ)
            (disturbedPredictorFlow f g d τ τ (t - τ) (x (t - τ)) (historyShift τ uhat (t - τ)))‖ ≤
          Lt * ε_t + Lx * ε_x := by
        refine (hk_lip _ _ _ _).trans (add_le_add ?_ ?_)
        · exact mul_le_mul_of_nonneg_left (ht_err (t - τ) hnn _ _) hLt
        · exact mul_le_mul_of_nonneg_left (hx_err (t - τ) hnn _ _) hLx
      linarith [hd_bd t ht]
  exact safety_of_approx_predictor_tissf_cbf hτ hh hf hg hσ_diff hσ_pos hσ_deriv
    hα hα_inv hk_ideal hd_meas hd_bd htraj hdhat_bd hx_init

end PredictionErrorRobustness

/-! ## 3. Appendix A Eq. `(A.4)` Counterexample and Sharp Repair -/

section AppendixErratum

private noncomputable def cubicInvWitness (y : ℝ) : ℝ := (y + 1) ^ 3 - 1

private noncomputable def cubicDirectWitness (r : ℝ) : ℝ :=
  if 0 ≤ r + 1 then (r + 1) ^ ((1 : ℝ) / 3) - 1 else -((-(r + 1)) ^ ((1 : ℝ) / 3)) - 1

private lemma cubicDirect_cubicInv (y : ℝ) :
    cubicDirectWitness (cubicInvWitness y) = y := by
  dsimp only [cubicDirectWitness, cubicInvWitness]
  have hadd : (y + 1) ^ 3 - 1 + 1 = (y + 1) ^ 3 := by ring
  rw [hadd]
  by_cases hy : 0 ≤ y + 1
  · have hpow3 : 0 ≤ (y + 1) ^ 3 := pow_nonneg hy 3
    rw [ite_eq_left hpow3]
    have hrpow : ((y + 1) ^ 3) ^ ((1 : ℝ) / 3) = y + 1 := by
      rw [← Real.rpow_natCast (y + 1) 3, ← Real.rpow_mul hy]
      norm_num
    rw [hrpow]; ring
  · push Not at hy
    have hpow3 : ¬ 0 ≤ (y + 1) ^ 3 := not_le.mpr (Odd.pow_neg (by decide) hy)
    rw [ite_eq_right hpow3]
    have hneg_pos : 0 ≤ -(y + 1) := by linarith
    have hneg_cube : -((y + 1) ^ 3) = (-(y + 1)) ^ 3 := by ring
    rw [hneg_cube]
    have hrpow : ((-(y + 1)) ^ 3) ^ ((1 : ℝ) / 3) = -(y + 1) := by
      rw [← Real.rpow_natCast (-(y + 1)) 3, ← Real.rpow_mul hneg_pos]
      norm_num
    rw [hrpow]; ring

private lemma cubicInv_cubicDirect (r : ℝ) :
    cubicInvWitness (cubicDirectWitness r) = r := by
  dsimp only [cubicDirectWitness, cubicInvWitness]
  by_cases hr : 0 ≤ r + 1
  · rw [ite_eq_left hr]
    have hadd : (r + 1) ^ ((1 : ℝ) / 3) - 1 + 1 = (r + 1) ^ ((1 : ℝ) / 3) := by ring
    rw [hadd, ← Real.rpow_natCast ((r + 1) ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hr]
    norm_num
  · rw [ite_eq_right hr]
    have hneg_nn : 0 ≤ -(r + 1) := by linarith [not_le.mp hr]
    have hadd : -((-(r + 1)) ^ ((1 : ℝ) / 3)) - 1 + 1 = -((-(r + 1)) ^ ((1 : ℝ) / 3)) := by ring
    have hcube : (-((-(r + 1)) ^ ((1 : ℝ) / 3))) ^ 3 =
        -((((-(r + 1)) ^ ((1 : ℝ) / 3)) ^ 3)) := by ring
    rw [hadd, hcube, ← Real.rpow_natCast ((-(r + 1)) ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hneg_nn]
    norm_num

private lemma strictMono_cubicInv : StrictMono cubicInvWitness := by
  intro y₁ y₂ hy
  dsimp only [cubicInvWitness]
  have hlt : y₁ + 1 < y₂ + 1 := by linarith
  have hpow : (y₁ + 1) ^ 3 < (y₂ + 1) ^ 3 :=
    Odd.strictMono_pow (by decide : Odd 3) hlt
  exact sub_lt_sub_right hpow 1

private lemma strictMono_cubicDirect : StrictMono cubicDirectWitness := by
  intro r₁ r₂ hr
  by_contra hle
  push Not at hle
  have h1 := strictMono_cubicInv.monotone hle
  rw [cubicInv_cubicDirect r₁, cubicInv_cubicDirect r₂] at h1
  linarith

private lemma isExtendedClassKInf_cubicDirect : IsExtendedClassKInf cubicDirectWitness := by
  have hsurj : Surjective cubicDirectWitness := fun y ↦ ⟨cubicInvWitness y, cubicDirect_cubicInv y⟩
  let e : ℝ ≃o ℝ := strictMono_cubicDirect.orderIsoOfSurjective cubicDirectWitness hsurj
  have he_eq : (e : ℝ → ℝ) = cubicDirectWitness := rfl
  refine isExtendedClassKInf_iff.mpr ⟨he_eq ▸ e.continuous, ?_, strictMono_cubicDirect,
    he_eq ▸ e.tendsto_atTop, he_eq ▸ e.tendsto_atBot⟩
  simpa only [cubicInvWitness, zero_add, one_pow, sub_self] using cubicDirect_cubicInv 0

/-- **Strict Margin-Derivative Counterexample**:
Under all standing and local assumptions of delay-free and delayed TISSf safety
(including `0 < δ`, `ContDiff ℝ 1 σ`, `∀ r, 0 < σ r`, `∀ r, deriv σ r < 0`,
`IsExtendedClassKInf α`, `ContDiff ℝ 1 hα.invFun`, and `IsTISSfCBFWith`), the strict inequality
`0 < deriv (fun r ↦ issfMargin hα σ r δ) (h x)` fails at an inflection point of `α⁻¹`. -/
theorem appendix_eq_A4_strict_pos_counterexample :
    ∃ (h : State 1 → ℝ) (f : ℝ → State 1 → State 1)
      (g : ℝ → State 1 → (Input 1 →L[ℝ] State 1))
      (σ α : ℝ → ℝ) (hα : IsExtendedClassKInf α) (δ : ℝ) (x : State 1),
      0 < δ ∧ ContDiff ℝ 1 h ∧ LocallyLipschitz (uncurry f) ∧ LocallyLipschitz (uncurry g) ∧
      ContDiff ℝ 1 σ ∧ (∀ r : ℝ, 0 < σ r) ∧ (∀ r : ℝ, deriv σ r < 0) ∧
      ContDiff ℝ 1 hα.invFun ∧ IsTISSfCBFWith h f g σ α ∧
      IsDelayTISSfCBFWith h f g 0 1 σ α ∧
      deriv (fun r : ℝ ↦ issfMargin hα σ r δ) (h x) = 0 := by
  let h : State 1 → ℝ := fun x ↦ x 0
  let f : ℝ → State 1 → State 1 := fun _ _ ↦ 0
  let g : ℝ → State 1 → (Input 1 →L[ℝ] State 1) :=
    fun _ _ ↦ ContinuousLinearMap.id ℝ (State 1)
  let σ : ℝ → ℝ := fun r ↦ Real.exp (-r)
  let α : ℝ → ℝ := cubicDirectWitness
  have hα : IsExtendedClassKInf α := isExtendedClassKInf_cubicDirect
  have hinv_eq : hα.invFun = cubicInvWitness := by
    ext y
    exact hα.strictMono.injective ((hα.apply_invFun y).trans (cubicDirect_cubicInv y).symm)
  have hσ_diff : ContDiff ℝ 1 σ := (contDiff_id.neg).exp
  have hσ_pos : ∀ r : ℝ, 0 < σ r := fun r ↦ Real.exp_pos (-r)
  have hσ_deriv : ∀ r : ℝ, deriv σ r < 0 := fun r ↦ by
    have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-r)) r := by
      convert (hasDerivAt_id r).neg.exp using 1 <;> simp
    change deriv (fun s : ℝ ↦ Real.exp (-s)) r < 0
    rw [hd.deriv]
    exact neg_lt_zero.mpr (Real.exp_pos (-r))
  have hα_inv_diff : ContDiff ℝ 1 hα.invFun := by
    rw [hinv_eq]
    exact ((contDiff_id.add contDiff_const).pow 3).sub contDiff_const
  have hh_diff : ContDiff ℝ 1 h := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  have hlg_ne : ∀ (t : ℝ) (z : State 1), lieDerivG h g t z ≠ 0 := by
    intro t z hzero
    have heval := DFunLike.congr_fun hzero (EuclideanSpace.single 0 (1 : ℝ))
    have hfderiv : fderiv ℝ h z =
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) : State 1 →L[ℝ] ℝ) :=
      ContinuousLinearMap.fderiv (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
    rw [lieDerivG_apply, hfderiv] at heval
    simp [g] at heval
  have htissf : IsTISSfCBFWith h f g σ α :=
    isTISSfCBFWith_iff.mpr ⟨hσ_diff, hσ_pos, hα, fun t _ z ↦
      coe_lt_supBarrierDeriv_iff_ne_zero_or.mpr (Or.inl (hlg_ne t z))⟩
  have hdelay_tissf : IsDelayTISSfCBFWith h f g 0 1 σ α :=
    isDelayTISSfCBFWith_iff.mpr ⟨hσ_diff, hσ_pos, hα, fun t _ z η ↦
      coe_lt_supBarrierDeriv_iff_ne_zero_or.mpr
        (Or.inl (hlg_ne (t + 1) (disturbedPredictorFlow f g 0 1 1 t z η)))⟩
  have hf_lip : LocallyLipschitz (uncurry f) := by
    have heq : uncurry f = fun _ : ℝ × State 1 ↦ 0 := rfl
    rw [heq]
    exact (LipschitzWith.const (0 : State 1)).locallyLipschitz
  have hg_lip : LocallyLipschitz (uncurry g) := by
    have heq : uncurry g = fun _ : ℝ × State 1 ↦ ContinuousLinearMap.id ℝ (State 1) := rfl
    rw [heq]
    exact (LipschitzWith.const (ContinuousLinearMap.id ℝ (State 1))).locallyLipschitz
  refine ⟨h, f, g, σ, α, hα, 2, 0, by norm_num, hh_diff, hf_lip, hg_lip,
    hσ_diff, hσ_pos, hσ_deriv, hα_inv_diff, htissf, hdelay_tissf, ?_⟩
  have hx0 : h (0 : State 1) = 0 := rfl
  rw [hx0]
  have hd_margin := hasDerivAt_issfMargin hα hσ_diff hσ_pos hα_inv_diff 2 0
  rw [hd_margin.deriv]
  have harg0 : -((2 : ℝ) ^ 2) / (4 * σ 0) = -1 := by
    simp only [σ, neg_zero, Real.exp_zero]; norm_num
  have hd_inv : deriv hα.invFun (-1) = 0 := by
    rw [hinv_eq]
    have hd_cub : HasDerivAt (fun y : ℝ ↦ (y + 1) ^ 3 - 1) (3 * ((-1 : ℝ) + 1) ^ 2) (-1) := by
      have h1 : HasDerivAt (fun y : ℝ ↦ y + 1) 1 (-1) := (hasDerivAt_id (-1)).add_const 1
      convert (h1.pow 3).sub_const 1 using 1
      norm_num
    change deriv (fun y : ℝ ↦ (y + 1) ^ 3 - 1) (-1) = 0
    rw [hd_cub.deriv]
    norm_num
  rw [harg0, hd_inv, zero_mul, neg_zero]

/-- **Sharp Nonnegative Margin Derivative**:
Under all hypotheses of delay-free and delayed TISSf safety,
$\frac{\partial \gamma}{\partial h}(h(x), \delta) \ge 0$ and
$1 + \frac{\partial \gamma}{\partial h}(h(x), \delta) \ge 1 > 0$ for all $x \in \mathbb{R}^n$. -/
theorem appendix_eq_A4_repaired {n : ℕ} {h : State n → ℝ}
    {α : ℝ → ℝ} (hα : IsExtendedClassKInf α) {σ : ℝ → ℝ}
    (hσ_diff : ContDiff ℝ 1 σ) (hσ_pos : ∀ r : ℝ, 0 < σ r)
    (hσ_deriv : ∀ r : ℝ, deriv σ r ≤ 0) (hα_inv : ContDiff ℝ 1 hα.invFun)
    (δ : ℝ) (x : State n) :
    0 ≤ deriv (fun r : ℝ ↦ issfMargin hα σ r δ) (h x) ∧
      1 ≤ 1 + deriv (fun r : ℝ ↦ issfMargin hα σ r δ) (h x) := by
  have hnn := deriv_issfMargin_nonneg hα hσ_diff hσ_pos hσ_deriv hα_inv δ (h x)
  exact ⟨hnn, le_add_of_nonneg_right hnn⟩

end AppendixErratum

end Papers.arxiv_2205_14567
