module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruce Pell, Samantha Brozak, Tin Phan,
   Fuqing Wu, Yang Kuang, "The emergence of a virus variant: dynamics of a competition model
   with cross-immunity time-delay validated by wastewater surveillance data for COVID-19",
   arXiv:2209.07563 (v2), https://arxiv.org/abs/2209.07563v2. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2209_07563.Defs

import PaperLib.Analysis.ODE.BarbalatSplit
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Scalar Asymptotic Comparison and Perturbed Volterra–Lyapunov Convergence

Asymptotic differential-inequality comparison lemmas and perturbed planar Volterra–Lyapunov global
convergence theory for the two-strain competition model with cross-immunity delay under standard
Lean axioms:

1. **Scalar linear and delayed-forcing comparison**: exponential envelopes and eventual bounds for
   `u'(t) ≤ c - α u(t)` and `c - α u(t) ≤ u'(t)`, asymptotic convergence `u(t) → c / α` under
   vanishing perturbations, and exponential decay plus `L¹([0, ∞))` integrability under
   `u'(t) ≤ -μ u(t)` and delayed forcing `r'(t) ≤ γ v(t - τ) - d r(t)`.
2. **Scalar Volterra logarithmic component**: `volterraTerm uStar u`, its derivative, strict
   monotonicity on `(0, uStar]` and `[uStar, ∞)`, nonnegativity and unique root at `uStar`,
   explicit positive sublevel bounds, and convergence transfer to a positive limit.
3. **Perturbed planar Volterra–Lyapunov convergence**: global convergence to
   `(c / β, (a - d (c / β)) / c)` for positive bounded trajectories under integrable multiplicative
   forcing `p(t) s(t)` and `q(t) i(t)` with `p(t) → 0`, plus `ODE.IsGloballyAsymptoticallyStableIn`
   for `limitingPlanarField` on `(0, ∞) × (0, ∞)`.

## Main declarations

* Scalar comparison: `Papers.arxiv_2209_07563.le_mul_exp_of_hasDerivAt_le_neg_mul`,
  `Papers.arxiv_2209_07563.le_add_exp_of_hasDerivAt_le_linear`,
  `Papers.arxiv_2209_07563.eventually_lt_of_hasDerivAt_le_linear`,
  `Papers.arxiv_2209_07563.ge_add_exp_of_hasDerivAt_ge_linear`,
  `Papers.arxiv_2209_07563.eventually_gt_of_hasDerivAt_ge_linear`,
  `Papers.arxiv_2209_07563.tendsto_div_of_hasDerivAt_perturbed_linear`,
  `Papers.arxiv_2209_07563.tendsto_zero_of_nonneg_of_hasDerivAt_le_perturbed_linear`,
  `Papers.arxiv_2209_07563.tendsto_zero_of_hasDerivAt_le_neg_mul`,
  `Papers.arxiv_2209_07563.tendsto_zero_and_integrableOn_of_hasDerivAt_le_neg_mul`,
  `Papers.arxiv_2209_07563.exp_decay_and_integrableOn_of_delayed_forcing`.
* Volterra component: `Papers.arxiv_2209_07563.volterraTerm`,
  `Papers.arxiv_2209_07563.hasDerivAt_volterraTerm`,
  `Papers.arxiv_2209_07563.strictAntiOn_volterraTerm_Ioc`,
  `Papers.arxiv_2209_07563.strictMonoOn_volterraTerm_Ici`,
  `Papers.arxiv_2209_07563.volterraTerm_nonneg`,
  `Papers.arxiv_2209_07563.volterraTerm_eq_zero_iff`,
  `Papers.arxiv_2209_07563.exp_neg_le_of_volterraTerm_le`,
  `Papers.arxiv_2209_07563.le_two_mul_of_volterraTerm_le`,
  `Papers.arxiv_2209_07563.exists_pos_tendsto_of_tendsto_volterraTerm`.
* Planar Volterra–Lyapunov convergence:
  `Papers.arxiv_2209_07563.tendsto_of_perturbed_limitingPlanar`,
  `Papers.arxiv_2209_07563.isGloballyAsymptoticallyStableIn_limitingPlanarField`.

## Source correspondence

* `Draft6.tex` (`arXiv:2209.07563v2`): `\label{GAS E0}`
  (L410–439), `\label{GS E1}` and `\label{res1}` (L494–531), `\label{thm: GS E2}` and
  `\label{eqn: limiting system}` (L600–639).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_07563

open Filter MeasureTheory Metric ODE Set Topology

/-! ### 1. Scalar Linear and Exponential-Decay Asymptotic Comparison -/

private lemma antitoneOn_Ici_of_hasDerivAt_nonpos {g : ℝ → ℝ} {t₀ : ℝ}
    (hg_cont : ContinuousOn g (Ici t₀))
    (hg_deriv : ∀ t > t₀, ∃ d : ℝ, HasDerivAt g d t ∧ d ≤ 0) :
    AntitoneOn g (Ici t₀) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici t₀) hg_cont (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · rw [interior_Ici] at ht
    exact (hg_deriv t ht).choose_spec.1.differentiableAt.differentiableWithinAt
  · rw [interior_Ici] at ht; obtain ⟨d, hd, hle⟩ := hg_deriv t ht; exact hd.deriv.trans_le hle

private lemma tendsto_exp_neg_mul_sub_atTop {α : ℝ} (hα : 0 < α) (t₀ : ℝ) :
    Tendsto (fun t : ℝ ↦ Real.exp (-α * (t - t₀))) atTop (𝓝 0) := by
  have hlin : Tendsto (fun t : ℝ ↦ α * (t - t₀)) atTop atTop :=
    (tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop hα
  simpa only [Function.comp_def, neg_mul] using
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hlin)

/-- Exponential differential inequality bound `u(t) ≤ u(t₀) * exp (-μ * (t - t₀))` on `[t₀, ∞)`
from `u'(t) ≤ -μ * u(t)` for `t > t₀`. -/
theorem le_mul_exp_of_hasDerivAt_le_neg_mul {u u' : ℝ → ℝ} {t₀ μ : ℝ}
    (hu_cont : ContinuousOn u (Ici t₀)) (hu_deriv : ∀ t > t₀, HasDerivAt u (u' t) t)
    (hu_le : ∀ t > t₀, u' t ≤ -μ * u t) :
    ∀ t ≥ t₀, u t ≤ u t₀ * Real.exp (-μ * (t - t₀)) := by
  let g : ℝ → ℝ := fun t ↦ u t * Real.exp (μ * (t - t₀))
  have hg_cont : ContinuousOn g (Ici t₀) := hu_cont.mul
    (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
  have hg_anti : AntitoneOn g (Ici t₀) := antitoneOn_Ici_of_hasDerivAt_nonpos hg_cont fun t ht ↦ by
    have hexp : HasDerivAt (fun s ↦ Real.exp (μ * (s - t₀)))
        (Real.exp (μ * (t - t₀)) * μ) t := by
      simpa only [id_eq, mul_one] using (((hasDerivAt_id t).sub_const t₀).const_mul μ).exp
    refine ⟨_, (hu_deriv t ht).mul hexp, ?_⟩
    rw [show u' t * Real.exp (μ * (t - t₀)) + u t * (Real.exp (μ * (t - t₀)) * μ) =
      (u' t + μ * u t) * Real.exp (μ * (t - t₀)) by ring]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hu_le t ht]) (Real.exp_pos _).le
  intro t ht
  have hmul := mul_le_mul_of_nonneg_right
    (show g t ≤ u t₀ by simpa [g] using hg_anti self_mem_Ici ht ht)
    (Real.exp_pos (-μ * (t - t₀))).le
  have hcancel : g t * Real.exp (-μ * (t - t₀)) = u t := by
    dsimp [g]; rw [mul_assoc, ← Real.exp_add]; simp
  linarith

/-- Upper exponential comparison bound on `[t₀, ∞)` for a continuous scalar function satisfying
the linear differential inequality `u'(t) ≤ c - α * u(t)` for `t > t₀` with `α > 0`. -/
theorem le_add_exp_of_hasDerivAt_le_linear {u u' : ℝ → ℝ} {t₀ c α : ℝ}
    (hα : 0 < α) (hu_cont : ContinuousOn u (Ici t₀))
    (hu_deriv : ∀ t > t₀, HasDerivAt u (u' t) t) (hu_le : ∀ t > t₀, u' t ≤ c - α * u t) :
    ∀ t ≥ t₀, u t ≤ c / α + (u t₀ - c / α) * Real.exp (-α * (t - t₀)) := fun t ht ↦ by
  have h := le_mul_exp_of_hasDerivAt_le_neg_mul (u := fun s ↦ u s - c / α) (u' := u') (μ := α)
    (hu_cont.sub continuousOn_const) (fun s hs ↦ (hu_deriv s hs).sub_const (c / α))
    (fun s hs ↦ by linarith [hu_le s hs, mul_div_cancel₀ c hα.ne']) t ht
  linarith

/-- Eventual asymptotic upper bound `u(t) < c / α + ε` from `u'(t) ≤ c - α * u(t)` with `α > 0`
and `ε > 0`. -/
theorem eventually_lt_of_hasDerivAt_le_linear {u u' : ℝ → ℝ} {t₀ c α ε : ℝ}
    (hα : 0 < α) (hε : 0 < ε) (hu_cont : ContinuousOn u (Ici t₀))
    (hu_deriv : ∀ t > t₀, HasDerivAt u (u' t) t) (hu_le : ∀ t > t₀, u' t ≤ c - α * u t) :
    ∀ᶠ t in atTop, u t < c / α + ε := by
  have hlim : Tendsto (fun t : ℝ ↦ c / α + (u t₀ - c / α) * Real.exp (-α * (t - t₀)))
      atTop (𝓝 (c / α)) := by
    simpa only [mul_zero, add_zero] using
      tendsto_const_nhds.add ((tendsto_exp_neg_mul_sub_atTop hα t₀).const_mul (u t₀ - c / α))
  filter_upwards [eventually_ge_atTop t₀, (tendsto_order.mp hlim).2 (c / α + ε) (by linarith)]
    with t ht hlt
  exact (le_add_exp_of_hasDerivAt_le_linear hα hu_cont hu_deriv hu_le t ht).trans_lt hlt

/-- Lower exponential comparison bound on `[t₀, ∞)` for a continuous scalar function satisfying
the linear differential inequality `c - α * u(t) ≤ u'(t)` for `t > t₀` with `α > 0`. -/
theorem ge_add_exp_of_hasDerivAt_ge_linear {u u' : ℝ → ℝ} {t₀ c α : ℝ}
    (hα : 0 < α) (hu_cont : ContinuousOn u (Ici t₀))
    (hu_deriv : ∀ t > t₀, HasDerivAt u (u' t) t) (hu_ge : ∀ t > t₀, c - α * u t ≤ u' t) :
    ∀ t ≥ t₀, c / α + (u t₀ - c / α) * Real.exp (-α * (t - t₀)) ≤ u t := fun t ht ↦ by
  have hneg := le_add_exp_of_hasDerivAt_le_linear (u := fun s ↦ -u s) (u' := fun s ↦ -u' s)
    (t₀ := t₀) (c := -c) hα hu_cont.neg (fun s hs ↦ (hu_deriv s hs).neg)
    (fun s hs ↦ by linarith [hu_ge s hs]) t ht
  rw [neg_div] at hneg; linarith

/-- Eventual asymptotic lower bound `c / α - ε < u(t)` from `c - α * u(t) ≤ u'(t)` with `α > 0`
and `ε > 0`. -/
theorem eventually_gt_of_hasDerivAt_ge_linear {u u' : ℝ → ℝ} {t₀ c α ε : ℝ}
    (hα : 0 < α) (hε : 0 < ε) (hu_cont : ContinuousOn u (Ici t₀))
    (hu_deriv : ∀ t > t₀, HasDerivAt u (u' t) t) (hu_ge : ∀ t > t₀, c - α * u t ≤ u' t) :
    ∀ᶠ t in atTop, c / α - ε < u t := by
  filter_upwards [eventually_lt_of_hasDerivAt_le_linear (u := fun s ↦ -u s) (u' := fun s ↦ -u' s)
    (t₀ := t₀) (c := -c) hα hε hu_cont.neg (fun s hs ↦ (hu_deriv s hs).neg)
    (fun s hs ↦ by linarith [hu_ge s hs])] with t ht
  rw [neg_div] at ht; linarith

/-- Asymptotic convergence `u(t) → c / α` for a continuous scalar function satisfying the
perturbed linear ODE `u'(t) = c + η(t) - α * u(t)` for `t > t₀` with `α > 0` and `η(t) → 0`. -/
theorem tendsto_div_of_hasDerivAt_perturbed_linear {u η : ℝ → ℝ} {t₀ c α : ℝ}
    (hα : 0 < α) (hu_cont : ContinuousOn u (Ici t₀))
    (hu_deriv : ∀ t > t₀, HasDerivAt u (c + η t - α * u t) t) (hη : Tendsto η atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 (c / α)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hη (α * (ε / 2)) (by positivity)
  let T : ℝ := max t₀ T₁; have hT_ge : t₀ ≤ T := le_max_left t₀ T₁
  have hη_bd : ∀ t > T, |η t| < α * (ε / 2) := fun t ht ↦ by
    simpa [Real.dist_eq] using hT₁ t ((le_max_right t₀ T₁).trans ht.le)
  have hu_T : ContinuousOn u (Ici T) := hu_cont.mono (Ici_subset_Ici.mpr hT_ge)
  have hup := eventually_lt_of_hasDerivAt_le_linear (t₀ := T) (c := c + α * (ε / 2)) hα
    (half_pos hε) hu_T (fun t ht ↦ hu_deriv t (hT_ge.trans_lt ht))
    (fun t ht ↦ by linarith [(abs_lt.mp (hη_bd t ht)).2])
  have hlow := eventually_gt_of_hasDerivAt_ge_linear (t₀ := T) (c := c - α * (ε / 2)) hα
    (half_pos hε) hu_T (fun t ht ↦ hu_deriv t (hT_ge.trans_lt ht))
    (fun t ht ↦ by linarith [(abs_lt.mp (hη_bd t ht)).1])
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp (hup.and hlow)
  refine ⟨T₂, fun t ht ↦ ?_⟩; obtain ⟨h1, h2⟩ := hT₂ t ht
  have heq₁ : (c + α * (ε / 2)) / α + ε / 2 = c / α + ε := by field_simp [hα.ne']; ring
  have heq₂ : (c - α * (ε / 2)) / α - ε / 2 = c / α - ε := by field_simp [hα.ne']; ring
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- Asymptotic decay `u(t) → 0` for a nonnegative continuous function satisfying the perturbed
linear differential inequality `u'(t) ≤ η(t) - α * u(t)` for `t > t₀` with `α > 0` and
`η(t) → 0`. -/
theorem tendsto_zero_of_nonneg_of_hasDerivAt_le_perturbed_linear {u u' η : ℝ → ℝ} {t₀ α : ℝ}
    (hα : 0 < α) (hu_cont : ContinuousOn u (Ici t₀)) (hu_nonneg : ∀ t ≥ t₀, 0 ≤ u t)
    (hu_deriv : ∀ t > t₀, HasDerivAt u (u' t) t) (hu_le : ∀ t > t₀, u' t ≤ η t - α * u t)
    (hη : Tendsto η atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hη (α * (ε / 2)) (by positivity)
  let T : ℝ := max t₀ T₁; have hT_ge : t₀ ≤ T := le_max_left t₀ T₁
  have hup := eventually_lt_of_hasDerivAt_le_linear (t₀ := T) (c := α * (ε / 2)) hα
    (half_pos hε) (hu_cont.mono (Ici_subset_Ici.mpr hT_ge))
    (fun t ht ↦ hu_deriv t (hT_ge.trans_lt ht)) (fun t ht ↦ by
      have hbd : |η t| < α * (ε / 2) := by
        simpa [Real.dist_eq] using hT₁ t ((le_max_right t₀ T₁).trans ht.le)
      linarith [hu_le t (hT_ge.trans_lt ht), (abs_lt.mp hbd).2])
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp ((eventually_ge_atTop t₀).and hup)
  refine ⟨T₂, fun t ht ↦ ?_⟩; obtain ⟨ht₀, hlt⟩ := hT₂ t ht
  have heq : α * (ε / 2) / α + ε / 2 = ε := by field_simp [hα.ne']; ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu_nonneg t ht₀)]; linarith

private lemma tendsto_zero_and_integrableOn_of_exp_decay {u : ℝ → ℝ} {T μ C : ℝ}
    (hT : 0 ≤ T) (hμ : 0 < μ) (hu_cont : ContinuousOn u (Ici 0))
    (hu_nonneg : ∀ t ≥ T, 0 ≤ u t) (hu_le : ∀ t ≥ T, u t ≤ C * Real.exp (-μ * t)) :
    Tendsto u atTop (𝓝 0) ∧ IntegrableOn u (Ici 0) volume := by
  have hexp_lim : Tendsto (fun t : ℝ ↦ C * Real.exp (-μ * t)) atTop (𝓝 0) := by
    simpa only [sub_zero, mul_zero] using (tendsto_exp_neg_mul_sub_atTop hμ 0).const_mul C
  have hlim : Tendsto u atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_lim
      (by filter_upwards [eventually_ge_atTop T] with t ht; exact hu_nonneg t ht)
      (by filter_upwards [eventually_ge_atTop T] with t ht; exact hu_le t ht)
  have hint_left : IntegrableOn u (Icc 0 T) volume :=
    (hu_cont.mono (fun _ h ↦ h.1 : Icc 0 T ⊆ Ici 0)).integrableOn_Icc
  have hint_right : IntegrableOn u (Ici T) volume := by
    have hexp_int : IntegrableOn (fun t : ℝ ↦ |C| * Real.exp (-μ * t)) (Ici T) volume := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hμ) T).const_mul |C|
    refine hexp_int.mono'
      ((hu_cont.mono (Ici_subset_Ici.mpr hT)).aestronglyMeasurable measurableSet_Ici) ?_
    rw [ae_restrict_iff' measurableSet_Ici]; refine Filter.Eventually.of_forall fun t ht ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hu_nonneg t ht)]
    exact (hu_le t ht).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
  exact ⟨hlim, Icc_union_Ici_eq_Ici hT ▸ hint_left.union hint_right⟩

/-- Exponential decay `u(t) → 0` as `t → +∞` for a nonnegative continuous function on `[t₀, ∞)`
satisfying `u'(t) ≤ -μ * u(t)` for `t > t₀` with `μ > 0`. -/
theorem tendsto_zero_of_hasDerivAt_le_neg_mul {u u' : ℝ → ℝ} {t₀ μ : ℝ}
    (hμ : 0 < μ) (hu_cont : ContinuousOn u (Ici t₀)) (hu_nonneg : ∀ t ≥ t₀, 0 ≤ u t)
    (hu_deriv : ∀ t > t₀, HasDerivAt u (u' t) t) (hu_le : ∀ t > t₀, u' t ≤ -μ * u t) :
    Tendsto u atTop (𝓝 0) := by
  have hlim : Tendsto (fun t : ℝ ↦ u t₀ * Real.exp (-μ * (t - t₀))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_exp_neg_mul_sub_atTop hμ t₀).const_mul (u t₀)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (by filter_upwards [eventually_ge_atTop t₀] with t ht; exact hu_nonneg t ht)
    (by filter_upwards [eventually_ge_atTop t₀] with t ht
        exact le_mul_exp_of_hasDerivAt_le_neg_mul hu_cont hu_deriv hu_le t ht)

/-- Exponential decay `u(t) → 0` and Lebesgue integrability on `[0, ∞)` for a continuous function
on `[0, ∞)` that is nonnegative on `[t₀, ∞)` (`0 ≤ t₀`) and satisfies `u'(t) ≤ -μ * u(t)` for
`t > t₀` with `μ > 0`. -/
theorem tendsto_zero_and_integrableOn_of_hasDerivAt_le_neg_mul {u u' : ℝ → ℝ} {t₀ μ : ℝ}
    (ht₀ : 0 ≤ t₀) (hμ : 0 < μ) (hu_cont : ContinuousOn u (Ici 0))
    (hu_nonneg : ∀ t ≥ t₀, 0 ≤ u t) (hu_deriv : ∀ t > t₀, HasDerivAt u (u' t) t)
    (hu_le : ∀ t > t₀, u' t ≤ -μ * u t) :
    Tendsto u atTop (𝓝 0) ∧ IntegrableOn u (Ici 0) volume := by
  have hdec := le_mul_exp_of_hasDerivAt_le_neg_mul
    (hu_cont.mono (Ici_subset_Ici.mpr ht₀)) hu_deriv hu_le
  refine tendsto_zero_and_integrableOn_of_exp_decay ht₀ hμ hu_cont hu_nonneg
    (C := u t₀ * Real.exp (μ * t₀)) fun t ht ↦ (hdec t ht).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]; ring_nf

/-- Exponential decay, convergence to `0`, and Lebesgue integrability on `[0, ∞)` for a
nonnegative continuous function `r` driven by a delayed exponentially decaying forcing term:
`r'(t) ≤ γ * v(t - τ) - d * r(t)` for `t > t₁ + τ` with `d > 0`, `μ > 0`, `t₁ ≥ 0`, `τ ≥ 0`,
and `γ ≥ 0`. -/
theorem exp_decay_and_integrableOn_of_delayed_forcing {v r r' : ℝ → ℝ} {d μ C t₁ τ γ : ℝ}
    (hd : 0 < d) (hμ : 0 < μ) (ht₁ : 0 ≤ t₁) (hτ : 0 ≤ τ) (hγ : 0 ≤ γ)
    (hv_le : ∀ t ≥ t₁, v t ≤ C * Real.exp (-μ * t))
    (hr_cont : ContinuousOn r (Ici 0)) (hr_nonneg : ∀ t ≥ 0, 0 ≤ r t)
    (hr_deriv : ∀ t > t₁ + τ, HasDerivAt r (r' t) t)
    (hr_le : ∀ t > t₁ + τ, r' t ≤ γ * v (t - τ) - d * r t) :
    (∃ ν > 0, ∃ K ≥ 0, ∃ T ≥ 0, ∀ t ≥ T, r t ≤ K * Real.exp (-ν * t)) ∧
      Tendsto r atTop (𝓝 0) ∧ IntegrableOn r (Ici 0) volume := by
  let T : ℝ := t₁ + τ; have hT_nonneg : 0 ≤ T := add_nonneg ht₁ hτ
  let ν : ℝ := min (d / 2) (μ / 2); have hν_pos : 0 < ν := lt_min (half_pos hd) (half_pos hμ)
  have hν_lt_d : ν < d := (min_le_left _ _).trans_lt (half_lt_self hd)
  have hν_le_μ : ν ≤ μ := (min_le_right _ _).trans (half_le_self hμ.le)
  have hdν_pos : 0 < d - ν := sub_pos.mpr hν_lt_d
  let C₀ : ℝ := max C 0; have hC₀_nonneg : 0 ≤ C₀ := le_max_right C 0
  let A : ℝ := γ * C₀ * Real.exp (μ * τ); have hA_nonneg : 0 ≤ A := by positivity
  let Φ : ℝ → ℝ := fun t ↦ Real.exp (d * t) * r t - A / (d - ν) * Real.exp ((d - ν) * t)
  have hΦ_cont : ContinuousOn Φ (Ici T) :=
    ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id)).mul
      (hr_cont.mono (Ici_subset_Ici.mpr hT_nonneg))).sub (continuousOn_const.mul
        (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id)))
  have hΦ_anti : AntitoneOn Φ (Ici T) := antitoneOn_Ici_of_hasDerivAt_nonpos hΦ_cont fun t ht ↦ by
    have hexp₁ : HasDerivAt (fun s ↦ Real.exp (d * s)) (Real.exp (d * t) * d) t := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul d).exp
    have hexp₂ : HasDerivAt (fun s ↦ Real.exp ((d - ν) * s))
        (Real.exp ((d - ν) * t) * (d - ν)) t := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul (d - ν)).exp
    refine ⟨_, (hexp₁.mul (hr_deriv t ht)).sub (hexp₂.const_mul (A / (d - ν))), ?_⟩
    have ht_pos : 0 ≤ t := hT_nonneg.trans ht.le
    have h1 : v (t - τ) ≤ C₀ * Real.exp (-μ * (t - τ)) :=
      (hv_le (t - τ) (by dsimp [T] at ht; linarith)).trans
        (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.exp_pos _).le)
    have h3 : Real.exp (-μ * (t - τ)) ≤ Real.exp (μ * τ) * Real.exp (-ν * t) := by
      calc Real.exp (-μ * (t - τ)) ≤ Real.exp (μ * τ - ν * t) :=
            Real.exp_le_exp.mpr (by nlinarith)
        _ = Real.exp (μ * τ) * Real.exp (-ν * t) := by rw [← Real.exp_add]; ring_nf
    have hv_bd : γ * v (t - τ) ≤ A * Real.exp (-ν * t) :=
      (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h3 hC₀_nonneg)) hγ).trans_eq
        (by dsimp [A]; ring)
    have hprod : Real.exp (d * t) * (r' t + d * r t) ≤ A * Real.exp ((d - ν) * t) := by
      calc Real.exp (d * t) * (r' t + d * r t)
          ≤ Real.exp (d * t) * (A * Real.exp (-ν * t)) :=
            mul_le_mul_of_nonneg_left (by linarith [hr_le t ht]) (Real.exp_pos _).le
        _ = A * Real.exp ((d - ν) * t) := by rw [mul_left_comm, ← Real.exp_add]; ring_nf
    have hcancel : A / (d - ν) * (d - ν) = A := div_mul_cancel₀ A hdν_pos.ne'
    have hsimp : Real.exp (d * t) * d * r t + Real.exp (d * t) * r' t -
        A / (d - ν) * (Real.exp ((d - ν) * t) * (d - ν)) =
        Real.exp (d * t) * (r' t + d * r t) - A * Real.exp ((d - ν) * t) := by
      linear_combination -Real.exp ((d - ν) * t) * hcancel
    linarith
  let K : ℝ := A / (d - ν) + Real.exp (d * T) * r T
  have hK_nonneg : 0 ≤ K := add_nonneg (div_nonneg hA_nonneg hdν_pos.le)
    (mul_nonneg (Real.exp_pos _).le (hr_nonneg T hT_nonneg))
  have hbound : ∀ t ≥ T, r t ≤ K * Real.exp (-ν * t) := fun t ht ↦ by
    have ht_nonneg : 0 ≤ t := hT_nonneg.trans ht
    have hΦT : Φ t ≤ Real.exp (d * T) * r T := (hΦ_anti self_mem_Ici ht ht).trans <| by
      dsimp [Φ]
      linarith [mul_nonneg (div_nonneg hA_nonneg hdν_pos.le) (Real.exp_pos ((d - ν) * T)).le]
    have h1 := mul_le_mul_of_nonneg_right hΦT (Real.exp_pos (-d * t)).le
    have hlhs : Φ t * Real.exp (-d * t) = r t - A / (d - ν) * Real.exp (-ν * t) := by
      dsimp [Φ]; rw [sub_mul, mul_right_comm (Real.exp (d * t)), ← Real.exp_add,
        mul_assoc (A / (d - ν)), ← Real.exp_add, show d * t + -d * t = 0 by ring,
        show (d - ν) * t + -d * t = -ν * t by ring, Real.exp_zero, one_mul]
    have hrhs : Real.exp (d * T) * r T * Real.exp (-d * t) ≤
        Real.exp (d * T) * r T * Real.exp (-ν * t) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
        (mul_nonneg (Real.exp_pos _).le (hr_nonneg T hT_nonneg))
    rw [hlhs] at h1; dsimp [K]; linarith
  exact ⟨⟨ν, hν_pos, K, hK_nonneg, T, hT_nonneg, hbound⟩,
    tendsto_zero_and_integrableOn_of_exp_decay hT_nonneg hν_pos hr_cont
      (fun t ht ↦ hr_nonneg t (hT_nonneg.trans ht)) hbound⟩

/-! ### 2. Volterra Logarithmic Component and Convergence Transfer -/

/-- The scalar Volterra logarithmic Lyapunov component
$g_{u^*}(u) = u - u^* - u^* \log(u / u^*)$. -/
noncomputable def volterraTerm (uStar u : ℝ) : ℝ := u - uStar - uStar * Real.log (u / uStar)

theorem volterraTerm_def (uStar u : ℝ) :
    volterraTerm uStar u = u - uStar - uStar * Real.log (u / uStar) := by rfl

@[simp, grind =]
theorem volterraTerm_apply (uStar u : ℝ) :
    volterraTerm uStar u = u - uStar - uStar * Real.log (u / uStar) := by rfl

/-- The Volterra logarithmic component vanishes at its reference point `uStar`. -/
theorem volterraTerm_self (uStar : ℝ) : volterraTerm uStar uStar = 0 := by
  by_cases h : uStar = 0 <;> simp [h]

/-- Derivative `1 - uStar / u` of `volterraTerm uStar` on `(0, ∞)` for `uStar > 0`. -/
theorem hasDerivAt_volterraTerm {uStar u : ℝ} (huStar : 0 < uStar) (hu : 0 < u) :
    HasDerivAt (volterraTerm uStar) (1 - uStar / u) u := by
  have hlog : HasDerivAt (fun x ↦ Real.log (x / uStar)) ((1 / uStar) / (u / uStar)) u :=
    ((hasDerivAt_id u).div_const uStar).log (div_pos hu huStar).ne'
  refine (((hasDerivAt_id u).sub_const uStar).sub (hlog.const_mul uStar)).congr_deriv ?_
  field_simp [huStar.ne', hu.ne']

/-- Continuity of `volterraTerm uStar` on `(0, ∞)` for `uStar > 0`. -/
theorem continuousOn_volterraTerm {uStar : ℝ} (huStar : 0 < uStar) :
    ContinuousOn (volterraTerm uStar) (Ioi 0) := fun _ hu ↦
  (hasDerivAt_volterraTerm huStar hu).continuousAt.continuousWithinAt

/-- Strict antitonicity of `volterraTerm uStar` on `(0, uStar]` for `uStar > 0`. -/
theorem strictAntiOn_volterraTerm_Ioc {uStar : ℝ} (huStar : 0 < uStar) :
    StrictAntiOn (volterraTerm uStar) (Ioc 0 uStar) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 uStar)
    ((continuousOn_volterraTerm huStar).mono Ioc_subset_Ioi_self) fun u hu ↦ ?_
  rw [interior_Ioc] at hu; rw [(hasDerivAt_volterraTerm huStar hu.1).deriv]
  linarith [(one_lt_div hu.1).mpr hu.2]

/-- Strict monotonicity of `volterraTerm uStar` on `[uStar, ∞)` for `uStar > 0`. -/
theorem strictMonoOn_volterraTerm_Ici {uStar : ℝ} (huStar : 0 < uStar) :
    StrictMonoOn (volterraTerm uStar) (Ici uStar) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici uStar)
    ((continuousOn_volterraTerm huStar).mono (Ici_subset_Ioi.mpr huStar)) fun u hu ↦ ?_
  rw [interior_Ici] at hu; rw [(hasDerivAt_volterraTerm huStar (huStar.trans hu)).deriv]
  linarith [(div_lt_one (huStar.trans hu)).mpr hu]

/-- Nonnegativity of `volterraTerm uStar u` for `uStar > 0` and `u > 0`. -/
theorem volterraTerm_nonneg {uStar u : ℝ} (huStar : 0 < uStar) (hu : 0 < u) :
    0 ≤ volterraTerm uStar u := by
  rcases le_total u uStar with hle | hge
  · simpa only [volterraTerm_self] using
      (strictAntiOn_volterraTerm_Ioc huStar).antitoneOn ⟨hu, hle⟩ ⟨huStar, le_rfl⟩ hle
  · simpa only [volterraTerm_self] using
      (strictMonoOn_volterraTerm_Ici huStar).monotoneOn self_mem_Ici hge hge

/-- For `uStar > 0` and `u > 0`, `volterraTerm uStar u = 0` if and only if `u = uStar`. -/
theorem volterraTerm_eq_zero_iff {uStar u : ℝ} (huStar : 0 < uStar) (hu : 0 < u) :
    volterraTerm uStar u = 0 ↔ u = uStar := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ volterraTerm_self uStar⟩
  rcases lt_trichotomy u uStar with hlt | heq | hgt
  · linarith [show 0 < volterraTerm uStar u by
      simpa only [volterraTerm_self] using
        strictAntiOn_volterraTerm_Ioc huStar ⟨hu, hlt.le⟩ ⟨huStar, le_rfl⟩ hlt]
  · exact heq
  · linarith [show 0 < volterraTerm uStar u by
      simpa only [volterraTerm_self] using
        strictMonoOn_volterraTerm_Ici huStar self_mem_Ici hgt.le hgt]

/-- Explicit positive lower bound `uStar * exp (-(B / uStar + 1)) ≤ u` on the sublevel set
`volterraTerm uStar u ≤ B` for `uStar > 0` and `u > 0`. -/
theorem exp_neg_le_of_volterraTerm_le {uStar u B : ℝ}
    (huStar : 0 < uStar) (hu : 0 < u) (hle : volterraTerm uStar u ≤ B) :
    uStar * Real.exp (-(B / uStar + 1)) ≤ u := by
  have hlog_ge : -(B / uStar + 1) ≤ Real.log (u / uStar) := by
    have h2 : -(B + uStar) / uStar ≤ Real.log (u / uStar) := by
      rw [div_le_iff₀ huStar]; rw [volterraTerm_apply] at hle; linarith
    linarith [show -(B + uStar) / uStar = -(B / uStar + 1) by field_simp [huStar.ne']]
  have hexp := Real.exp_le_exp.mpr hlog_ge
  rwa [Real.exp_log (div_pos hu huStar), le_div_iff₀ huStar, mul_comm] at hexp

/-- Explicit finite upper bound `u ≤ 2 * (B + uStar)` on the sublevel set
`volterraTerm uStar u ≤ B` for `uStar > 0` and `u > 0`. -/
theorem le_two_mul_of_volterraTerm_le {uStar u B : ℝ}
    (huStar : 0 < uStar) (hu : 0 < u) (hle : volterraTerm uStar u ≤ B) :
    u ≤ 2 * (B + uStar) := by
  let x : ℝ := u / uStar; have hx : 0 < x := div_pos hu huStar
  have hlog_x : Real.log x ≤ x / 2 := by
    have hmul : Real.log x = Real.log (x / 2) + Real.log 2 := by
      conv_lhs => rw [show x = x / 2 * 2 by ring]
      exact Real.log_mul (half_pos hx).ne' two_ne_zero
    linarith [Real.log_le_sub_one_of_pos (half_pos hx), Real.log_le_sub_one_of_pos two_pos]
  have hprod : uStar * Real.log (u / uStar) ≤ u / 2 := by
    linarith [mul_le_mul_of_nonneg_left hlog_x huStar.le,
      show uStar * (x / 2) = u / 2 by dsimp [x]; field_simp [huStar.ne']]
  rw [volterraTerm_apply] at hle; linarith

private lemma tendsto_of_strictMonoOn_Ioo {g f : ℝ → ℝ} {s : Set ℝ} {p q L : ℝ}
    (hg : StrictMonoOn g s) (hsub : Ioo p q ⊆ s) (hL : L ∈ Ioo p q)
    (hf_mem : ∀ᶠ t in atTop, f t ∈ s)
    (hlim : Tendsto (fun t ↦ g (f t)) atTop (𝓝 (g L))) :
    Tendsto f atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  let δ : ℝ := min (ε / 2) (min (L - p) (q - L) / 2)
  have hδ_pos : 0 < δ :=
    lt_min (half_pos hε) (half_pos (lt_min (sub_pos.mpr hL.1) (sub_pos.mpr hL.2)))
  have hδ_eps : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hδ_mid : δ ≤ min (L - p) (q - L) / 2 := min_le_right _ _
  have hl_mem : L - δ ∈ s :=
    hsub ⟨by linarith [hL.1, min_le_left (L - p) (q - L)], by linarith [hL.2]⟩
  have hr_mem : L + δ ∈ s :=
    hsub ⟨by linarith [hL.1], by linarith [hL.2, min_le_right (L - p) (q - L)]⟩
  have hL_mem : L ∈ s := hsub hL
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp <|
    hf_mem.and (((tendsto_order.mp hlim).1 _ (hg hl_mem hL_mem (by linarith))).and
      ((tendsto_order.mp hlim).2 _ (hg hL_mem hr_mem (by linarith))))
  refine ⟨T₁, fun t ht ↦ ?_⟩; obtain ⟨hft, hlo, hhi⟩ := hT₁ t ht
  have h1 : L - δ < f t := (hg.lt_iff_lt hl_mem hft).mp hlo
  have h2 : f t < L + δ := (hg.lt_iff_lt hft hr_mem).mp hhi
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- Convergence transfer principle for `volterraTerm`: if a positive continuous function `f` on
`[T, ∞)` satisfies `volterraTerm uStar (f t) → c` as `t → +∞` with `uStar > 0`, then `f(t)`
converges to a strictly positive limit `L > 0`. -/
theorem exists_pos_tendsto_of_tendsto_volterraTerm {f : ℝ → ℝ} {uStar T c : ℝ}
    (huStar : 0 < uStar) (hf_cont : ContinuousOn f (Ici T)) (hf_pos : ∀ t ≥ T, 0 < f t)
    (hlim : Tendsto (fun t ↦ volterraTerm uStar (f t)) atTop (𝓝 c)) :
    ∃ L > 0, Tendsto f atTop (𝓝 L) := by
  have hc_nonneg : 0 ≤ c := ge_of_tendsto hlim <| by
    filter_upwards [eventually_ge_atTop T] with t ht; exact volterraTerm_nonneg huStar (hf_pos t ht)
  rcases eq_or_lt_of_le hc_nonneg with rfl | hc_pos
  · refine ⟨uStar, huStar, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    let δ : ℝ := min (ε / 2) (uStar / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos huStar)
    have hδ_lt : δ < uStar := (min_le_right _ _).trans_lt (half_lt_self huStar)
    have hδ_eps : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    have hl_pos : 0 < volterraTerm uStar (uStar - δ) := by
      simpa only [volterraTerm_self] using strictAntiOn_volterraTerm_Ioc huStar
        ⟨by linarith, by linarith⟩ ⟨huStar, le_rfl⟩ (by linarith)
    have hr_pos : 0 < volterraTerm uStar (uStar + δ) := by
      simpa only [volterraTerm_self] using strictMonoOn_volterraTerm_Ici huStar self_mem_Ici
        (mem_Ici.mpr (by linarith)) (by linarith)
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp ((eventually_ge_atTop T).and
      ((tendsto_order.mp hlim).2 _ (lt_min hl_pos hr_pos)))
    refine ⟨T₁, fun t ht ↦ ?_⟩; obtain ⟨htT, hvt⟩ := hT₁ t ht
    have hgt : uStar - δ < f t := by
      by_contra hle; push Not at hle
      have := (strictAntiOn_volterraTerm_Ioc huStar).antitoneOn
        ⟨hf_pos t htT, by linarith⟩ ⟨by linarith, by linarith⟩ hle
      linarith [min_le_left (volterraTerm uStar (uStar - δ)) (volterraTerm uStar (uStar + δ))]
    have hlt : f t < uStar + δ := by
      by_contra hge; push Not at hge
      have := (strictMonoOn_volterraTerm_Ici huStar).monotoneOn
        (mem_Ici.mpr (by linarith)) (mem_Ici.mpr (by linarith)) hge
      linarith [min_le_right (volterraTerm uStar (uStar - δ)) (volterraTerm uStar (uStar + δ))]
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  · obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
      ((eventually_ge_atTop T).and ((tendsto_order.mp hlim).1 (c / 2) (half_lt_self hc_pos)))
    have hne : ∀ t ≥ T₁, f t ≠ uStar := fun t ht heq ↦ by
      have h1 := (hT₁ t ht).2; rw [heq, volterraTerm_self] at h1; linarith
    have hside : (∀ t ≥ T₁, f t < uStar) ∨ (∀ t ≥ T₁, uStar < f t) := by
      rcases lt_or_gt_of_ne (hne T₁ le_rfl) with hlt₀ | hgt₀
      · refine Or.inl fun t ht ↦ by_contra fun hge ↦ ?_
        obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc ht
          (hf_cont.mono fun s hs ↦ (hT₁ T₁ le_rfl).1.trans hs.1) ⟨hlt₀.le, not_lt.mp hge⟩
        exact hne s hs.1 hfs
      · refine Or.inr fun t ht ↦ by_contra fun hle ↦ ?_
        obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc' ht
          (hf_cont.mono fun s hs ↦ (hT₁ T₁ le_rfl).1.trans hs.1) ⟨not_lt.mp hle, hgt₀.le⟩
        exact hne s hs.1 hfs
    rcases hside with hleft | hright
    · let a : ℝ := uStar * Real.exp (-((c + 1) / uStar + 1))
      have ha_pos : 0 < a := mul_pos huStar (Real.exp_pos _)
      have ha_lt : a < uStar :=
        (mul_lt_mul_of_pos_left
          (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))) huStar).trans_eq
          (mul_one uStar)
      have hva : c < volterraTerm uStar a := by
        rw [volterraTerm_apply, show a / uStar = Real.exp (-((c + 1) / uStar + 1)) by
          dsimp [a]; field_simp [huStar.ne'], Real.log_exp]
        linarith [show uStar * -((c + 1) / uStar + 1) = -(c + 1 + uStar) by
          field_simp [huStar.ne']]
      obtain ⟨L, hL_mem, hL_eq⟩ := intermediate_value_Icc' ha_lt.le
        ((continuousOn_volterraTerm huStar).mono fun x hx ↦ ha_pos.trans_le hx.1)
        ⟨by rw [volterraTerm_self]; exact hc_pos.le, hva.le⟩
      have hL_gt_a : a < L := lt_of_le_of_ne hL_mem.1 fun h ↦ by rw [← h] at hL_eq; linarith
      have hL_lt_u : L < uStar := lt_of_le_of_ne hL_mem.2 fun h ↦ by
        rw [h, volterraTerm_self] at hL_eq; linarith
      refine ⟨L, ha_pos.trans hL_gt_a, tendsto_of_strictMonoOn_Ioo
        (strictAntiOn_volterraTerm_Ioc huStar).neg
        (fun x hx ↦ ⟨ha_pos.trans hx.1, hx.2.le⟩) ⟨hL_gt_a, hL_lt_u⟩ ?_
        (by simpa only [hL_eq] using hlim.neg)⟩
      filter_upwards [eventually_ge_atTop T₁] with t ht
      exact ⟨hf_pos t (hT₁ t ht).1, (hleft t ht).le⟩
    · let b : ℝ := 2 * (c + 1 + uStar); have hb_gt : uStar < b := by dsimp [b]; linarith
      have hvb : c < volterraTerm uStar b := by_contra fun hle ↦ by
        have hbd := le_two_mul_of_volterraTerm_le huStar (huStar.trans hb_gt) (not_lt.mp hle)
        dsimp [b] at hbd; linarith
      obtain ⟨L, hL_mem, hL_eq⟩ := intermediate_value_Icc hb_gt.le
        ((continuousOn_volterraTerm huStar).mono fun x hx ↦ huStar.trans_le hx.1)
        ⟨by rw [volterraTerm_self]; exact hc_pos.le, hvb.le⟩
      have hL_gt_u : uStar < L := lt_of_le_of_ne hL_mem.1 fun h ↦ by
        rw [← h, volterraTerm_self] at hL_eq; linarith
      have hL_lt_b : L < b := lt_of_le_of_ne hL_mem.2 fun h ↦ by rw [h] at hL_eq; linarith
      refine ⟨L, huStar.trans hL_gt_u, tendsto_of_strictMonoOn_Ioo
        (strictMonoOn_volterraTerm_Ici huStar) (fun x hx ↦ hx.1.le) ⟨hL_gt_u, hL_lt_b⟩ ?_
        (hL_eq ▸ hlim)⟩
      filter_upwards [eventually_ge_atTop T₁] with t ht; exact (hright t ht).le

/-! ### 3. Perturbed Planar Volterra–Lyapunov Global Convergence -/

private lemma continuousOn_intervalIntegral_Ici {g : ℝ → ℝ} {t₀ : ℝ}
    (hg : ContinuousOn g (Ici t₀)) :
    ContinuousOn (fun t ↦ ∫ u in t₀..t, g u) (Ici t₀) := fun x hx ↦ by
  have hprim : ContinuousOn (fun u ↦ ∫ s in Ioc t₀ u, g s) (Icc t₀ (x + 1)) :=
    intervalIntegral.continuousOn_primitive
      ((hg.mono (fun _ h ↦ h.1 : Icc t₀ (x + 1) ⊆ Ici t₀)).integrableOn_Icc)
  have heq : EqOn (fun u ↦ ∫ s in t₀..u, g s) (fun u ↦ ∫ s in Ioc t₀ u, g s)
      (Icc t₀ (x + 1)) := fun u hu ↦ intervalIntegral.integral_of_le hu.1
  refine ((hprim.congr heq) x ⟨hx, (lt_add_one x).le⟩).mono_of_mem_nhdsWithin ?_
  exact mem_nhdsWithin.mpr ⟨Iio (x + 1), isOpen_Iio, lt_add_one x, fun y hy ↦ ⟨hy.2, hy.1.le⟩⟩

private lemma hasDerivAt_intervalIntegral_Ioi {g : ℝ → ℝ} {t₀ t : ℝ}
    (hg : ContinuousOn g (Ici t₀)) (ht : t₀ < t) :
    HasDerivAt (fun u ↦ ∫ s in t₀..u, g s) (g t) t :=
  intervalIntegral.integral_hasDerivAt_right
    ((hg.mono (fun _ h ↦ h.1 : Icc t₀ t ⊆ Ici t₀)).intervalIntegrable_of_Icc ht.le)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi (hg.mono Ioi_subset_Ici_self) t ht)
    (hg.continuousAt (Ici_mem_nhds ht))

private lemma exists_tendsto_of_antitoneOn_Ici {W : ℝ → ℝ} {t₀ B₀ : ℝ}
    (hanti : AntitoneOn W (Ici t₀)) (hbdd : ∀ t ≥ t₀, B₀ ≤ W t) :
    ∃ L : ℝ, Tendsto W atTop (𝓝 L) := by
  let W_ext : ℝ → ℝ := fun t ↦ W (max t t₀)
  have hW_anti : Antitone W_ext := fun x y hxy ↦
    hanti (le_max_right _ _) (le_max_right _ _) (max_le_max_right t₀ hxy)
  have hW_bdd : BddBelow (range W_ext) :=
    ⟨B₀, by rintro _ ⟨t, rfl⟩; exact hbdd _ (le_max_right _ _)⟩
  refine ⟨⨅ t, W_ext t, (tendsto_atTop_ciInf hW_anti hW_bdd).congr' ?_⟩
  filter_upwards [eventually_ge_atTop t₀] with t ht; simp [W_ext, max_eq_left ht]

private lemma eq_zero_of_tendsto_of_hasDerivAt_tendsto {s s' : ℝ → ℝ} {t₀ sStar L : ℝ}
    (hs_cont : ContinuousOn s (Ici t₀)) (hs_deriv : ∀ t > t₀, HasDerivAt s (s' t) t)
    (hs_lim : Tendsto s atTop (𝓝 sStar)) (hs'_lim : Tendsto s' atTop (𝓝 L)) :
    L = 0 := by
  let seq : ℕ → ℝ := fun n ↦ s ((n : ℝ) + t₀ + 2) - s ((n : ℝ) + t₀ + 1)
  have hseq_zero : Tendsto seq atTop (𝓝 0) := by
    have h1 := (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := t₀))).atTop_add
      (tendsto_const_nhds (x := (1 : ℝ)))
    have h2 := (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := t₀))).atTop_add
      (tendsto_const_nhds (x := (2 : ℝ)))
    simpa only [Function.comp_def, sub_self, seq] using (hs_lim.comp h2).sub (hs_lim.comp h1)
  have hseq_L : Tendsto seq atTop (𝓝 L) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hs'_lim ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (T - t₀)
    refine ⟨N, fun n hn ↦ ?_⟩
    let a_n : ℝ := (n : ℝ) + t₀ + 1
    have ha_gt : t₀ < a_n := by dsimp [a_n]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have ha_T : T ≤ a_n := by dsimp [a_n]; linarith [show (N : ℝ) ≤ (n : ℝ) from Nat.cast_le.mpr hn]
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope s s' (lt_add_one a_n)
      (hs_cont.mono fun u hu ↦ ha_gt.le.trans hu.1) (fun u hu ↦ hs_deriv u (ha_gt.trans hu.1))
    have hseq_eq : seq n = s' ξ := by
      rw [show a_n + 1 - a_n = 1 by ring, div_one,
        show a_n + 1 = (n : ℝ) + t₀ + 2 by dsimp [a_n]; ring] at hξ_eq
      exact hξ_eq.symm
    rw [hseq_eq]; exact hT ξ (ha_T.trans hξ_mem.1.le)
  exact tendsto_nhds_unique hseq_L hseq_zero

private lemma uniformContinuousOn_of_hasDerivAt_bounded {f f' : ℝ → ℝ} {t₀ L : ℝ}
    (hf_cont : ContinuousOn f (Ici t₀)) (hf_deriv : ∀ t > t₀, HasDerivAt f (f' t) t)
    (hf_bd : ∀ t > t₀, |f' t| ≤ L) :
    UniformContinuousOn f (Ici t₀) := by
  let L₀ : ℝ := max L 0
  have hlip : ∀ x y, t₀ ≤ x → x < y → |f y - f x| ≤ L₀ * (y - x) := fun x y hx hxy ↦ by
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope f f' hxy
      (hf_cont.mono fun u hu ↦ hx.trans hu.1) (fun u hu ↦ hf_deriv u (hx.trans_lt hu.1))
    rw [((eq_div_iff (sub_pos.mpr hxy).ne').mp hξ_eq).symm, abs_mul, abs_of_pos (sub_pos.mpr hxy)]
    exact mul_le_mul_of_nonneg_right
      ((hf_bd ξ (hx.trans_lt hξ_mem.1)).trans (le_max_left L 0)) (sub_pos.mpr hxy).le
  rw [Metric.uniformContinuousOn_iff]; intro ε hε
  have hpos : 0 < L₀ + 1 := add_pos_of_nonneg_of_pos (le_max_right L 0) zero_lt_one
  refine ⟨ε / (L₀ + 1), div_pos hε hpos, fun x hx y hy hxy ↦ ?_⟩
  have hmul : ∀ dxy ≥ 0, dxy < ε / (L₀ + 1) → L₀ * dxy < ε := fun dxy hdxy hlt ↦ by
    nlinarith [mul_lt_mul_of_pos_left hlt hpos, mul_div_cancel₀ ε hpos.ne', le_max_right L 0]
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · rw [Real.dist_eq, abs_sub_comm]
    refine (hlip x y hx hlt).trans_lt (hmul _ (sub_pos.mpr hlt).le ?_)
    rwa [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)] at hxy
  · simpa using hε
  · rw [Real.dist_eq]
    refine (hlip y x hy hgt).trans_lt (hmul _ (sub_pos.mpr hgt).le ?_)
    rwa [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)] at hxy

private lemma exists_bound_of_continuousOn_Ici_of_tendsto_zero {p : ℝ → ℝ} {t₀ : ℝ}
    (hp_cont : ContinuousOn p (Ici t₀)) (hp_lim : Tendsto p atTop (𝓝 0)) :
    ∃ Bp ≥ 0, ∀ t ≥ t₀, |p t| ≤ Bp := by
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hp_lim 1 zero_lt_one
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hp_cont.mono (fun _ h ↦ h.1 : Icc t₀ (max t₀ T₁) ⊆ Ici t₀))
  refine ⟨max (max C₁ 1) 0, le_max_right _ _, fun t ht ↦ ?_⟩
  rcases le_or_gt t (max t₀ T₁) with hle | hgt
  · exact (Real.norm_eq_abs _ ▸ hC₁ t ⟨ht, hle⟩).trans
      ((le_max_left C₁ 1).trans (le_max_left _ 0))
  · have h := hT₁ t ((le_max_right t₀ T₁).trans hgt.le)
    rw [Real.dist_eq, sub_zero] at h
    exact h.le.trans ((le_max_right C₁ 1).trans (le_max_left _ 0))

/-- Global convergence `(s(t), i(t)) → (c / β, (a - d * (c / β)) / c)` for positive bounded
trajectories of the mass-action limiting planar system perturbed by integrable multiplicative
forcing terms `p(t) * s(t)` and `q(t) * i(t)` with `p(t) → 0`. -/
theorem tendsto_of_perturbed_limitingPlanar {a d β c t₀ M : ℝ} {s i p q : ℝ → ℝ}
    (ha : 0 < a) (hd : 0 < d) (hβ : 0 < β) (hc : 0 < c) (hR : c / β < a / d)
    (hs_cont : ContinuousOn s (Ici t₀)) (hi_cont : ContinuousOn i (Ici t₀))
    (hs_pos : ∀ t ≥ t₀, 0 < s t) (hi_pos : ∀ t ≥ t₀, 0 < i t)
    (hbd : ∀ t ≥ t₀, s t ≤ M ∧ i t ≤ M)
    (hs_deriv : ∀ t > t₀, HasDerivAt s (a - d * s t - β * s t * i t + p t * s t) t)
    (hi_deriv : ∀ t > t₀, HasDerivAt i ((β * s t - c) * i t + q t * i t) t)
    (hp_cont : ContinuousOn p (Ici t₀)) (hq_cont : ContinuousOn q (Ici t₀))
    (hp_int : IntegrableOn p (Ici t₀) volume) (hq_int : IntegrableOn q (Ici t₀) volume)
    (hp_lim : Tendsto p atTop (𝓝 0)) :
    Tendsto s atTop (𝓝 (c / β)) ∧ Tendsto i atTop (𝓝 ((a - d * (c / β)) / c)) := by
  let sStar : ℝ := c / β; let iStar : ℝ := (a - d * sStar) / c
  have hsStar : 0 < sStar := div_pos hc hβ
  have hβs : β * sStar = c := mul_div_cancel₀ c hβ.ne'
  have ha_gt : d * sStar < a := by have := (lt_div_iff₀ hd).mp hR; dsimp [sStar]; linarith
  have hiStar : 0 < iStar := div_pos (sub_pos.mpr ha_gt) hc
  have ha_eq : a = d * sStar + β * sStar * iStar := by
    dsimp [iStar]; rw [hβs, mul_div_cancel₀ _ hc.ne']; ring
  have hM_pos : 0 < M := (hs_pos t₀ le_rfl).trans_le (hbd t₀ le_rfl).1
  let V : ℝ → ℝ := fun t ↦ volterraTerm sStar (s t) + volterraTerm iStar (i t)
  have hV_cont : ContinuousOn V (Ici t₀) :=
    ((continuousOn_volterraTerm hsStar).comp hs_cont fun t ht ↦ hs_pos t ht).add
      ((continuousOn_volterraTerm hiStar).comp hi_cont fun t ht ↦ hi_pos t ht)
  have hV_nonneg : ∀ t ≥ t₀, 0 ≤ V t := fun t ht ↦
    add_nonneg (volterraTerm_nonneg hsStar (hs_pos t ht))
      (volterraTerm_nonneg hiStar (hi_pos t ht))
  have hV_deriv : ∀ t > t₀, HasDerivAt V
      (-((d + β * iStar) / s t) * (s t - sStar) ^ 2 +
        (s t - sStar) * p t + (i t - iStar) * q t) t := fun t ht ↦ by
    have hs_ne := (hs_pos t ht.le).ne'; have hi_ne := (hi_pos t ht.le).ne'
    refine (((hasDerivAt_volterraTerm hsStar (hs_pos t ht.le)).comp t (hs_deriv t ht)).add
      ((hasDerivAt_volterraTerm hiStar (hi_pos t ht.le)).comp t (hi_deriv t ht))).congr_deriv ?_
    rw [ha_eq, ← hβs]; field_simp [hs_ne, hi_ne]; ring
  let G : ℝ → ℝ := fun t ↦ (M + sStar) * |p t| + (M + iStar) * |q t|
  have hG_nonneg : ∀ t, 0 ≤ G t := fun _ ↦ by dsimp [G]; positivity
  have hG_cont : ContinuousOn G (Ici t₀) :=
    (continuousOn_const.mul hp_cont.norm).add (continuousOn_const.mul hq_cont.norm)
  have hG_int_Ioi : IntegrableOn G (Ioi t₀) volume := by
    rw [← integrableOn_Ici_iff_integrableOn_Ioi]
    exact (hp_int.norm.const_mul (M + sStar)).add (hq_int.norm.const_mul (M + iStar))
  have hpert_le : ∀ t ≥ t₀, (s t - sStar) * p t + (i t - iStar) * q t ≤ G t := fun t ht ↦ by
    have hs_abs : |s t - sStar| ≤ M + sStar :=
      abs_le.mpr ⟨by linarith [hs_pos t ht], by linarith [(hbd t ht).1, hsStar]⟩
    have hi_abs : |i t - iStar| ≤ M + iStar :=
      abs_le.mpr ⟨by linarith [hi_pos t ht], by linarith [(hbd t ht).2, hiStar]⟩
    have hp_prod : (s t - sStar) * p t ≤ (M + sStar) * |p t| := (le_abs_self _).trans <| by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hs_abs (abs_nonneg _)
    have hq_prod : (i t - iStar) * q t ≤ (M + iStar) * |q t| := (le_abs_self _).trans <| by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hi_abs (abs_nonneg _)
    dsimp [G]; linarith
  have hd_term_le : ∀ t ≥ t₀,
      -((d + β * iStar) / s t) * (s t - sStar) ^ 2 ≤ -(d / M) * (s t - sStar) ^ 2 := fun t ht ↦ by
    have h1 : d / M ≤ (d + β * iStar) / s t :=
      (div_le_div_of_nonneg_left hd.le (hs_pos t ht) (hbd t ht).1).trans
        (div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (hs_pos t ht).le)
    nlinarith [sq_nonneg (s t - sStar)]
  let W : ℝ → ℝ := fun t ↦ V t - ∫ u in t₀..t, G u
  have hW_cont : ContinuousOn W (Ici t₀) := hV_cont.sub (continuousOn_intervalIntegral_Ici hG_cont)
  have hW_anti : AntitoneOn W (Ici t₀) := antitoneOn_Ici_of_hasDerivAt_nonpos hW_cont fun t ht ↦
    ⟨_, (hV_deriv t ht).sub (hasDerivAt_intervalIntegral_Ioi hG_cont ht), by
      have h3 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_pos hd hM_pos).le)
        (sq_nonneg (s t - sStar))
      linarith [hd_term_le t ht.le, hpert_le t ht.le]⟩
  have hG_int_le : ∀ t ≥ t₀, ∫ u in t₀..t, G u ≤ ∫ u in Ioi t₀, G u := fun t ht ↦ by
    rw [intervalIntegral.integral_of_le ht]
    exact setIntegral_mono_set hG_int_Ioi (Filter.Eventually.of_forall hG_nonneg)
      Ioc_subset_Ioi_self.eventuallySubset
  obtain ⟨wLim, hwLim⟩ := exists_tendsto_of_antitoneOn_Ici hW_anti
    (B₀ := -(∫ u in Ioi t₀, G u)) fun t ht ↦ by dsimp [W]; linarith [hV_nonneg t ht, hG_int_le t ht]
  have hV_tendsto : Tendsto V atTop (𝓝 (wLim + ∫ u in Ioi t₀, G u)) := by
    simpa only [W, id_eq, sub_add_cancel] using
      hwLim.add (intervalIntegral_tendsto_integral_Ioi t₀ hG_int_Ioi tendsto_id)
  let f_sq : ℝ → ℝ := fun t ↦ (s t - sStar) ^ 2
  have hf_sq_cont : ContinuousOn f_sq (Ici t₀) := (hs_cont.sub continuousOn_const).pow 2
  let W₂ : ℝ → ℝ := fun t ↦ W t + (d / M) * ∫ u in t₀..t, f_sq u
  have hW₂_anti : AntitoneOn W₂ (Ici t₀) :=
    antitoneOn_Ici_of_hasDerivAt_nonpos
      (hW_cont.add (continuousOn_const.mul (continuousOn_intervalIntegral_Ici hf_sq_cont)))
      fun t ht ↦ ⟨_, ((hV_deriv t ht).sub (hasDerivAt_intervalIntegral_Ioi hG_cont ht)).add
        ((hasDerivAt_intervalIntegral_Ioi hf_sq_cont ht).const_mul (d / M)), by
          dsimp [f_sq]; linarith [hd_term_le t ht.le, hpert_le t ht.le]⟩
  have hf_sq_int : IntegrableOn f_sq (Ici t₀) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded
      (I := (V t₀ + ∫ u in Ioi t₀, G u) / (d / M)) (a := t₀) (b := fun t : ℝ ↦ t)
      (fun t ↦ ?_) tendsto_id ?_
    · by_cases ht : t₀ ≤ t
      · exact ((hf_sq_cont.mono (fun _ h ↦ h.1 : Icc t₀ t ⊆ Ici t₀)).integrableOn_Icc).mono_set
          Ioc_subset_Icc_self
      · rw [Ioc_eq_empty (not_lt.mpr (le_of_not_ge ht))]; exact integrableOn_empty
    · filter_upwards [eventually_ge_atTop t₀] with t ht
      have hle : W₂ t ≤ V t₀ := (hW₂_anti self_mem_Ici ht ht).trans_eq (by simp [W₂, W])
      rw [intervalIntegral.integral_congr fun x _ ↦ Real.norm_of_nonneg (sq_nonneg (s x - sStar)),
        le_div_iff₀ (div_pos hd hM_pos), mul_comm]
      dsimp [W₂, W, f_sq] at hle ⊢; linarith [hV_nonneg t ht, hG_int_le t ht]
  obtain ⟨Bp, hBp_nonneg, hBp⟩ := exists_bound_of_continuousOn_Ici_of_tendsto_zero hp_cont hp_lim
  have hf_sq_uc : UniformContinuousOn f_sq (Ici t₀) := by
    refine uniformContinuousOn_of_hasDerivAt_bounded
      (f' := fun u ↦ 2 * (s u - sStar) * (a - d * s u - β * s u * i u + p u * s u))
      (L := 2 * (M + sStar) * (a + d * M + β * M * M + Bp * M)) hf_sq_cont
      (fun u hu ↦ (((hs_deriv u hu).sub_const sStar).pow 2).congr_deriv (by ring))
      fun u hu ↦ ?_
    have hs_abs : |s u - sStar| ≤ M + sStar :=
      abs_le.mpr ⟨by linarith [hs_pos u hu.le], by linarith [(hbd u hu.le).1, hsStar]⟩
    have hps : |p u * s u| ≤ Bp * M := by
      rw [abs_mul, abs_of_pos (hs_pos u hu.le)]
      exact mul_le_mul (hBp u hu.le) (hbd u hu.le).1 (hs_pos u hu.le).le hBp_nonneg
    have hβsi : β * s u * i u ≤ β * M * M := by
      have hsi := mul_le_mul (hbd u hu.le).1 (hbd u hu.le).2 (hi_pos u hu.le).le hM_pos.le
      linarith [mul_le_mul_of_nonneg_left hsi hβ.le]
    have hrhs : |a - d * s u - β * s u * i u + p u * s u| ≤ a + d * M + β * M * M + Bp * M := by
      have hds := mul_le_mul_of_nonneg_left (hbd u hu.le).1 hd.le
      have hβpos : 0 ≤ β * s u * i u := by
        have := hs_pos u hu.le; have := hi_pos u hu.le; positivity
      have hdpos : 0 ≤ d * s u := mul_nonneg hd.le (hs_pos u hu.le).le
      exact abs_le.mpr ⟨by linarith [abs_le.mp hps, ha], by linarith [abs_le.mp hps, ha]⟩
    rw [abs_mul, abs_mul, abs_of_pos two_pos, mul_assoc]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul hs_abs hrhs (abs_nonneg _) (by positivity)) zero_le_two).trans_eq (by ring)
  have hs_lim : Tendsto s atTop (𝓝 sStar) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp
      (ODE.tendsto_zero_of_integrableOn_of_uniformContinuousOn hf_sq_int hf_sq_uc)
    rw [Real.sqrt_zero] at hsqrt; refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    simpa only [Function.comp_def, f_sq, Real.sqrt_sq_eq_abs, Real.norm_eq_abs] using hsqrt
  refine ⟨hs_lim, ?_⟩
  have hvs_lim : Tendsto (fun t ↦ volterraTerm sStar (s t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, volterraTerm_self] using
      (hasDerivAt_volterraTerm hsStar hsStar).continuousAt.tendsto.comp hs_lim
  have hvi_lim : Tendsto (fun t ↦ volterraTerm iStar (i t)) atTop
      (𝓝 (wLim + ∫ u in Ioi t₀, G u)) := by
    rw [show (fun t ↦ volterraTerm iStar (i t)) = fun t ↦ V t - volterraTerm sStar (s t) by
      ext t; dsimp [V]; ring]
    simpa only [sub_zero] using hV_tendsto.sub hvs_lim
  obtain ⟨iBar, _, hiBar_lim⟩ :=
    exists_pos_tendsto_of_tendsto_volterraTerm hiStar hi_cont hi_pos hvi_lim
  have hs'_lim : Tendsto (fun t ↦ a - d * s t - β * s t * i t + p t * s t) atTop
      (𝓝 (a - d * sStar - β * sStar * iBar + 0 * sStar)) :=
    (((tendsto_const_nhds.sub (hs_lim.const_mul d)).sub
      ((hs_lim.const_mul β).mul hiBar_lim)).add (hp_lim.mul hs_lim))
  have hzero := eq_zero_of_tendsto_of_hasDerivAt_tendsto hs_cont hs_deriv hs_lim hs'_lim
  have hiBar_eq : iBar = iStar := by
    rcases mul_eq_zero.mp (show β * sStar * (iBar - iStar) = 0 by linarith [ha_eq, hzero])
      with h0 | h0
    · exfalso; linarith [hβs, hc]
    · exact sub_eq_zero.mp h0
  rw [hiBar_eq] at hiBar_lim; exact hiBar_lim

/-- Global asymptotic stability of the interior equilibrium `(c / β, (a - d * (c / β)) / c)` for
the unperturbed two-dimensional mass-action limiting vector field `limitingPlanarField a d β c`
in the positive quadrant `(0, ∞) × (0, ∞)` whenever `0 < a, d, β, c` and `c / β < a / d`. -/
theorem isGloballyAsymptoticallyStableIn_limitingPlanarField {a d β c : ℝ}
    (ha : 0 < a) (hd : 0 < d) (hβ : 0 < β) (hc : 0 < c) (hR : c / β < a / d) :
    ODE.IsGloballyAsymptoticallyStableIn (limitingPlanarField a d β c)
      (Ioi 0 ×ˢ Ioi 0) (c / β, (a - d * (c / β)) / c) := by
  let sStar : ℝ := c / β; let iStar : ℝ := (a - d * sStar) / c
  have hsStar : 0 < sStar := div_pos hc hβ
  have hβs : β * sStar = c := mul_div_cancel₀ c hβ.ne'
  have ha_gt : d * sStar < a := by have := (lt_div_iff₀ hd).mp hR; dsimp [sStar]; linarith
  have hiStar : 0 < iStar := div_pos (sub_pos.mpr ha_gt) hc
  have ha_eq : a = d * sStar + β * sStar * iStar := by
    dsimp [iStar]; rw [hβs, mul_div_cancel₀ _ hc.ne']; ring
  have heq0 : limitingPlanarField a d β c (sStar, iStar) = 0 := by
    ext <;> [rw [limitingPlanarField_fst, Prod.fst_zero, ha_eq];
      rw [limitingPlanarField_snd, Prod.snd_zero, ← hβs]] <;> ring
  let M_jac : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun j k ↦
    match j, k with
    | 0, 0 => -d - β * iStar | 0, 1 => -c | 1, 0 => β * iStar | 1, 1 => 0
  have hfderiv : HasFDerivAt (limitingPlanarField a d β c)
      (ODE.prodMatrixCLM M_jac) (sStar, iStar) := by
    let fstL := ContinuousLinearMap.fst ℝ ℝ ℝ; let sndL := ContinuousLinearMap.snd ℝ ℝ ℝ
    have hprod := (fstL.hasFDerivAt (x := (sStar, iStar))).mul
      (sndL.hasFDerivAt (x := (sStar, iStar)))
    have hf1 := ((hasFDerivAt_const a (sStar, iStar)).sub (fstL.hasFDerivAt.const_mul d)).sub
      (hprod.const_mul β)
    have hf2 := (hprod.const_mul β).sub (sndL.hasFDerivAt.const_mul c)
    refine ((hf1.prodMk hf2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p ↦ ?_)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    · ext <;> simp [fstL, sndL] <;> ring
    · ext <;> simp [ODE.prodMatrixCLM_apply, M_jac, fstL, sndL, ← hβs] <;> ring
  have htr : M_jac.trace < 0 := by
    rw [Matrix.trace_fin_two]; dsimp [M_jac]; linarith [mul_pos hβ hiStar]
  have hdet : 0 < M_jac.det := by
    rw [Matrix.det_fin_two]; dsimp [M_jac]; linarith [mul_pos hc (mul_pos hβ hiStar)]
  refine ⟨⟨hsStar, hiStar⟩,
    (ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz heq0 hfderiv htr hdet).1,
    fun x hx hx0 ↦ ?_⟩
  let s : ℝ → ℝ := fun t ↦ (x t).1; let i : ℝ → ℝ := fun t ↦ (x t).2
  have hs_cont : ContinuousOn s (Ici 0) := continuous_fst.comp_continuousOn hx.continuousOn
  have hi_cont : ContinuousOn i (Ici 0) := continuous_snd.comp_continuousOn hx.continuousOn
  have hs_deriv : ∀ t > 0, HasDerivAt s (a - d * s t - β * s t * i t) t := fun t ht ↦
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hx.hasDerivAt ht)).congr_deriv
      (by simp [s, i])
  have hi_deriv : ∀ t > 0, HasDerivAt i ((β * s t - c) * i t) t := fun t ht ↦
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hx.hasDerivAt ht)).congr_deriv
      (by simp [s, i]; ring)
  have hi_pos : ∀ t ≥ 0, 0 < i t := fun t ht ↦ by
    have hi_within : ∀ u ∈ Ici (0 : ℝ),
        HasDerivWithinAt i ((β * s u - c) • i u) (Ici 0) u := fun u hu ↦
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt u
        (hx.hasDerivWithinAt hu)).congr_deriv (by simp [s, i, smul_eq_mul]; ring)
    have hsol := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_Ici
      (g := fun u ↦ β * s u - c) ((hs_cont.const_mul β).sub continuousOn_const)
      hi_within self_mem_Ici ht
    rw [hsol, smul_eq_mul]; exact mul_pos (Real.exp_pos _) hx0.2
  have hs_pos : ∀ t ≥ 0, 0 < s t := by
    let Q : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, (d + β * i u)
    have hQ_arg : ContinuousOn (fun u ↦ d + β * i u) (Ici 0) :=
      continuousOn_const.add (hi_cont.const_mul β)
    let F : ℝ → ℝ := fun t ↦ -s t * Real.exp (Q t)
    have hF_cont : ContinuousOn F (Ici 0) :=
      (continuousOn_neg.comp hs_cont (mapsTo_univ _ _)).mul
        (Real.continuous_exp.comp_continuousOn (continuousOn_intervalIntegral_Ici hQ_arg))
    have hF_anti : AntitoneOn F (Ici 0) :=
      antitoneOn_Ici_of_hasDerivAt_nonpos hF_cont fun t ht ↦ by
      have hdF : HasDerivAt F (-(a - d * s t - β * s t * i t) * Real.exp (Q t) +
          -s t * (Real.exp (Q t) * (d + β * i t))) t :=
        (hs_deriv t ht).neg.mul ((hasDerivAt_intervalIntegral_Ioi hQ_arg ht).exp)
      refine ⟨_, hdF, ?_⟩
      rw [show -(a - d * s t - β * s t * i t) * Real.exp (Q t) +
        -s t * (Real.exp (Q t) * (d + β * i t)) = -a * Real.exp (Q t) by ring]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (Real.exp_pos _).le
    intro t ht
    have hF0 : F 0 < 0 := by
      dsimp [F, Q]; simp only [intervalIntegral.integral_same, Real.exp_zero, mul_one]
      exact neg_lt_zero.mpr hx0.1
    have hFt_neg : F t < 0 := (hF_anti self_mem_Ici ht ht).trans_lt hF0
    dsimp [F] at hFt_neg; nlinarith [Real.exp_pos (Q t)]
  let μ : ℝ := min d c; have hμ_pos : 0 < μ := lt_min hd hc
  have hsum_le : ∀ t ≥ 0, s t + i t ≤ a / μ + |s 0 + i 0 - a / μ| := fun t ht ↦ by
    have hcomp := le_add_exp_of_hasDerivAt_le_linear (u := fun r ↦ s r + i r)
      (u' := fun r ↦ a - d * s r - c * i r) (t₀ := 0) (c := a) hμ_pos (hs_cont.add hi_cont)
      (fun r hr ↦ ((hs_deriv r hr).add (hi_deriv r hr)).congr_deriv (by ring))
      (fun r hr ↦ by nlinarith [min_le_left d c, min_le_right d c, hs_pos r hr.le, hi_pos r hr.le])
      t ht
    have hprod_le : (s 0 + i 0 - a / μ) * Real.exp (-μ * (t - 0)) ≤ |s 0 + i 0 - a / μ| :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans
        ((mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith))
          (abs_nonneg _)).trans_eq (mul_one _))
    linarith
  let M : ℝ := a / μ + |s 0 + i 0 - a / μ|
  have hbd : ∀ t ≥ 0, s t ≤ M ∧ i t ≤ M := fun t ht ↦
    ⟨by dsimp [M]; linarith [hsum_le t ht, hi_pos t ht],
     by dsimp [M]; linarith [hsum_le t ht, hs_pos t ht]⟩
  have hconv := tendsto_of_perturbed_limitingPlanar ha hd hβ hc hR hs_cont hi_cont hs_pos hi_pos
    hbd (p := fun _ ↦ 0) (q := fun _ ↦ 0)
    (fun t ht ↦ (hs_deriv t ht).congr_deriv (by ring))
    (fun t ht ↦ (hi_deriv t ht).congr_deriv (by ring))
    continuousOn_const continuousOn_const integrableOn_zero integrableOn_zero tendsto_const_nhds
  exact hconv.1.prodMk_nhds hconv.2

end Papers.arxiv_2209_07563
