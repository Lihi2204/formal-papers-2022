module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, "Better bounds for the
   union-closed sets conjecture using the entropy approach", arXiv:2212.12500v1,
   https://arxiv.org/abs/2212.12500. Copyright © 2022 Stijn Cambie, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_12500.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2212_12500.SupportReduction
import Papers.arxiv_2212_12500.ThreePointCoupling
import Papers.arxiv_2212_12500.ThreePointKKT

/-!
# Three-Point Support Reduction for Sawin's Inequality (`arxiv-2212.12500`)

Completes the variational support reduction from finite distributions on `[0, 1]` to three-point
distributions supported on `{a₁, a₂, 1}` with `0 ≤ a₁ ≤ 1/4` and `a₁ ≤ a₂ ≤ 1/2`
(`\label{subsec:redSup_to4}` of Cambie 2022, `arXiv:2212.12500v1`), using only standard Lean axioms.

## Main declarations

* `discreteSawinInequality_of_threePoint`: reduces `DiscreteSawinInequality.{u} α c` for
  `0 ≤ α < 1`, `(1 - α)⁻¹ ≤ 1044 / 1000`, and `0 ≤ c ≤ 39 / 100` to `ThreePointSawinBound α c`.

## Source correspondence

* `UCconj.tex:362-396`: parametric derivatives of `sawinF`,
  weighted second-derivative sign-change zero counting, and `discreteSawinInequality_of_threePoint`.
-/

public section

namespace Papers.arxiv_2212_12500

open MeasureTheory Filter Topology

section ParametricDerivatives

private noncomputable def sawinFDeriv (α : ℝ) (μ : FiniteMeasure HalfI) (q : ℝ) : ℝ :=
  2 * (1 - α) * (∫ p : HalfI, ((1 - (p : ℝ)) *
      (Real.log (1 - sawinIndepArg (p : ℝ) q) - Real.log (sawinIndepArg (p : ℝ) q)) /
        Real.log 2) ∂μ) -
    (Real.log (1 - q) - Real.log q) / Real.log 2

private noncomputable def sawinFDeriv2 (α : ℝ) (μ : FiniteMeasure HalfI) (q : ℝ) : ℝ :=
  (1 / (q * (1 - q)) -
      2 * (1 - α) * ∫ p : HalfI, (1 - (p : ℝ)) / ((1 - q) * sawinIndepArg (p : ℝ) q) ∂μ) /
    Real.log 2

private lemma integrable_const_halfI (μ : FiniteMeasure HalfI) (C : ℝ) :
    Integrable (fun _ : HalfI ↦ C) μ := integrable_const C

private lemma sawinIndepArg_bounds_ball {q₀ : ℝ} (hq₀ : q₀ ∈ Set.Ioo (0 : ℝ) 1) :
    let r := min q₀ (1 - q₀) / 2
    0 < r ∧ ∀ (p : HalfI) {t : ℝ}, t ∈ Metric.ball q₀ r →
      q₀ / 2 ≤ sawinIndepArg (p : ℝ) t ∧
      (1 - q₀) / 4 ≤ 1 - sawinIndepArg (p : ℝ) t ∧
      q₀ / 2 ≤ t ∧ (1 - q₀) / 2 ≤ 1 - t := by
  intro r
  have hr : 0 < r := half_pos (lt_min hq₀.1 (sub_pos.2 hq₀.2))
  refine ⟨hr, fun p t ht ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
  have ht_lo : q₀ / 2 ≤ t := by
    have : t > q₀ - r := by linarith
    have : r ≤ q₀ / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    linarith
  have h1t_lo : (1 - q₀) / 2 ≤ 1 - t := by
    have : r ≤ (1 - q₀) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    linarith
  have ht_le : t ≤ 1 := by linarith [hq₀.2]
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have h1p : (1 / 2 : ℝ) ≤ 1 - (p : ℝ) := by linarith [p.2.2]
  have hs_lo : t ≤ sawinIndepArg (p : ℝ) t := by
    rw [sawinIndepArg_def]; nlinarith [mul_nonneg hp0 (sub_nonneg.2 ht_le)]
  have h1s_eq : 1 - sawinIndepArg (p : ℝ) t = (1 - (p : ℝ)) * (1 - t) := by
    rw [sawinIndepArg_eq_one_sub]; ring
  refine ⟨ht_lo.trans hs_lo, ?_, ht_lo, h1t_lo⟩
  rw [h1s_eq]; nlinarith

private lemma hasDerivAt_sawinF {α : ℝ} (μ : FiniteMeasure HalfI) {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (sawinF α μ) (sawinFDeriv α μ q) q := by
  obtain ⟨hr, hball⟩ := sawinIndepArg_bounds_ball hq
  set r := min q (1 - q) / 2
  let K : ℝ → HalfI → ℝ := fun t p ↦ binEntropy₂ (sawinIndepArg (p : ℝ) t)
  let K' : ℝ → HalfI → ℝ := fun t p ↦
    (1 - (p : ℝ)) * (Real.log (1 - sawinIndepArg (p : ℝ) t) -
      Real.log (sawinIndepArg (p : ℝ) t)) / Real.log 2
  have hK_cont : ∀ t : ℝ, Continuous (K t) := fun t ↦ by
    have heq : K t = fun p : HalfI ↦ binEntropy₂ ((p : ℝ) + t - (p : ℝ) * t) :=
      funext fun p ↦ by dsimp [K]; rw [sawinIndepArg_def]
    rw [heq]; exact binEntropy₂_continuous.comp ((continuous_subtype_val.add continuous_const).sub
      (continuous_subtype_val.mul continuous_const))
  have hK'_cont : Continuous (K' q) := by
    have heq : K' q = fun p : HalfI ↦
        (1 - (p : ℝ)) * (Real.log (1 - ((p : ℝ) + q - (p : ℝ) * q)) -
          Real.log ((p : ℝ) + q - (p : ℝ) * q)) / Real.log 2 :=
      funext fun p ↦ by dsimp [K']; rw [sawinIndepArg_def]
    rw [heq]
    refine ((continuous_const.sub continuous_subtype_val).mul ?_).div_const _
    refine (Continuous.log ?_ fun p ↦ ?_).sub (Continuous.log ?_ fun p ↦ ?_)
    · exact continuous_const.sub ((continuous_subtype_val.add continuous_const).sub
        (continuous_subtype_val.mul continuous_const))
    · have := (hball p (Metric.mem_ball_self hr)).2.1
      rw [sawinIndepArg_def] at this; linarith [hq.2]
    · exact (continuous_subtype_val.add continuous_const).sub
        (continuous_subtype_val.mul continuous_const)
    · have := (hball p (Metric.mem_ball_self hr)).1
      rw [sawinIndepArg_def] at this; linarith [hq.1]
  set B : ℝ :=
    (-Real.log ((1 - q) / 4) + (-Real.log (q / 2))) / Real.log 2
  have hB_nn : 0 ≤ B := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hl1 : Real.log ((1 - q) / 4) ≤ 0 :=
      Real.log_nonpos (by linarith [hq.2]) (by linarith [hq.1])
    have hl2 : Real.log (q / 2) ≤ 0 := Real.log_nonpos (by linarith [hq.1]) (by linarith [hq.2])
    exact div_nonneg (by linarith) hlog2.le
  have hint := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := K) (F' := K')
    (s := Metric.ball q r) (x₀ := q) (μ := (μ : Measure HalfI)) (bound := fun _ ↦ B)
    (Metric.ball_mem_nhds q hr)
    (Filter.Eventually.of_forall fun t ↦ (hK_cont t).aestronglyMeasurable)
    (integrable_continuous_halfI μ (hK_cont q))
    hK'_cont.aestronglyMeasurable
    (ae_of_all _ fun p t ht ↦ by
      obtain ⟨hs_lo, h1s_lo, _, _⟩ := hball p ht
      have h1s_le1 : 1 - sawinIndepArg (p : ℝ) t ≤ 1 := by
        have : t ∈ Set.Icc (0 : ℝ) 1 := by
          have := (hball p ht).2.2; exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
        linarith [(sawinIndepArg_mem_Icc ⟨p.2.1, p.2.2.trans (by norm_num)⟩ this).1]
      have hs_le1 : sawinIndepArg (p : ℝ) t ≤ 1 := by
        have : t ∈ Set.Icc (0 : ℝ) 1 := by
          have := (hball p ht).2.2; exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
        exact (sawinIndepArg_mem_Icc ⟨p.2.1, p.2.2.trans (by norm_num)⟩ this).2
      have h1s_pos : 0 < (1 - q) / 4 := by linarith [hq.2]
      have hs_pos : 0 < q / 2 := by linarith [hq.1]
      have hl1 := Real.log_le_log h1s_pos h1s_lo
      have hl2 := Real.log_le_log hs_pos hs_lo
      have hl1u : Real.log (1 - sawinIndepArg (p : ℝ) t) ≤ 0 :=
        Real.log_nonpos (by linarith) h1s_le1
      have hl2u : Real.log (sawinIndepArg (p : ℝ) t) ≤ 0 := Real.log_nonpos (by linarith) hs_le1
      have h1p0 : 0 ≤ 1 - (p : ℝ) := by linarith [p.2.2]
      have h1p1 : 1 - (p : ℝ) ≤ 1 := by linarith [p.2.1]
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hlog2, div_le_div_iff_of_pos_right hlog2]
      have habs : |Real.log (1 - sawinIndepArg (p : ℝ) t) - Real.log (sawinIndepArg (p : ℝ) t)| ≤
          -Real.log ((1 - q) / 4) + (-Real.log (q / 2)) := by
        rw [abs_le]; constructor <;> linarith
      rw [abs_mul, abs_of_nonneg h1p0]
      nlinarith [abs_nonneg (Real.log (1 - sawinIndepArg (p : ℝ) t) -
        Real.log (sawinIndepArg (p : ℝ) t))])
    (integrable_const_halfI μ B)
    (ae_of_all _ fun p t ht ↦ by
      obtain ⟨hs_lo, h1s_lo, _, _⟩ := hball p ht
      have hs_pos : 0 < sawinIndepArg (p : ℝ) t := lt_of_lt_of_le (by linarith [hq.1]) hs_lo
      have h1s_pos : 0 < 1 - sawinIndepArg (p : ℝ) t := lt_of_lt_of_le (by linarith [hq.2]) h1s_lo
      have hs_deriv : HasDerivAt (fun x ↦ sawinIndepArg (p : ℝ) x) (1 - (p : ℝ)) t := by
        have heq : (fun x ↦ sawinIndepArg (p : ℝ) x) = fun x ↦ (p : ℝ) + (1 - (p : ℝ)) * x :=
          funext fun x ↦ by rw [sawinIndepArg_def]; ring
        rw [heq]
        simpa using ((hasDerivAt_id t).const_mul (1 - (p : ℝ))).const_add (p : ℝ)
      have hb := (hasDerivAt_binEntropy₂ hs_pos.ne' (sub_ne_zero.1 h1s_pos.ne').symm).comp
        t hs_deriv
      exact hb.congr_deriv (by dsimp [K']; ring))
  have hrew : sawinF α μ = fun t ↦ 2 * (1 - α) * (∫ p : HalfI, K t p ∂μ) - binEntropy₂ t :=
    funext fun t ↦ by rw [sawinF_def]
  rw [hrew]
  exact ((hint.2.const_mul (2 * (1 - α))).sub
    (hasDerivAt_binEntropy₂ hq.1.ne' hq.2.ne)).congr_deriv (by dsimp [sawinFDeriv, K'])

private lemma hasDerivAt_sawinFDeriv {α : ℝ} (μ : FiniteMeasure HalfI) {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (sawinFDeriv α μ) (sawinFDeriv2 α μ q) q := by
  obtain ⟨hr, hball⟩ := sawinIndepArg_bounds_ball hq
  set r := min q (1 - q) / 2
  let G : ℝ → HalfI → ℝ := fun t p ↦
    (1 - (p : ℝ)) * (Real.log (1 - sawinIndepArg (p : ℝ) t) -
      Real.log (sawinIndepArg (p : ℝ) t)) / Real.log 2
  let G' : ℝ → HalfI → ℝ := fun t p ↦
    -((1 - (p : ℝ)) / ((1 - t) * sawinIndepArg (p : ℝ) t)) / Real.log 2
  have hG_cont : ∀ {t : ℝ}, t ∈ Metric.ball q r → Continuous (G t) := fun {t} ht ↦ by
    have heq : G t = fun p : HalfI ↦
        (1 - (p : ℝ)) * (Real.log (1 - ((p : ℝ) + t - (p : ℝ) * t)) -
          Real.log ((p : ℝ) + t - (p : ℝ) * t)) / Real.log 2 :=
      funext fun p ↦ by dsimp [G]; rw [sawinIndepArg_def]
    rw [heq]
    refine ((continuous_const.sub continuous_subtype_val).mul ?_).div_const _
    refine (Continuous.log ?_ fun p ↦ ?_).sub (Continuous.log ?_ fun p ↦ ?_)
    · exact continuous_const.sub ((continuous_subtype_val.add continuous_const).sub
        (continuous_subtype_val.mul continuous_const))
    · have := (hball p ht).2.1
      rw [sawinIndepArg_def] at this; linarith [hq.2]
    · exact (continuous_subtype_val.add continuous_const).sub
        (continuous_subtype_val.mul continuous_const)
    · have := (hball p ht).1
      rw [sawinIndepArg_def] at this; linarith [hq.1]
  have hG'_cont : Continuous (G' q) := by
    have heq : G' q = fun p : HalfI ↦
        -((1 - (p : ℝ)) / ((1 - q) * ((p : ℝ) + q - (p : ℝ) * q))) / Real.log 2 :=
      funext fun p ↦ by dsimp [G']; rw [sawinIndepArg_def]
    rw [heq]
    refine (Continuous.neg ?_).div_const _
    refine (continuous_const.sub continuous_subtype_val).div
      (continuous_const.mul ((continuous_subtype_val.add continuous_const).sub
        (continuous_subtype_val.mul continuous_const))) fun p ↦ ?_
    have hs := (hball p (Metric.mem_ball_self hr)).1
    rw [sawinIndepArg_def] at hs
    exact mul_ne_zero (sub_pos.2 hq.2).ne' (by linarith [hq.1])
  set B : ℝ := 1 / (((1 - q) / 2) * (q / 2) * Real.log 2)
  have hint := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := G) (F' := G')
    (s := Metric.ball q r) (x₀ := q) (μ := (μ : Measure HalfI)) (bound := fun _ ↦ B)
    (Metric.ball_mem_nhds q hr)
    ((Filter.eventually_of_mem (Metric.ball_mem_nhds q hr)) fun _ ht ↦
      (hG_cont ht).aestronglyMeasurable)
    (integrable_continuous_halfI μ (hG_cont (Metric.mem_ball_self hr)))
    hG'_cont.aestronglyMeasurable
    (ae_of_all _ fun p t ht ↦ by
      obtain ⟨hs_lo, _, ht_lo, h1t_lo⟩ := hball p ht
      have hs_pos : 0 < q / 2 := by linarith [hq.1]
      have h1t_pos : 0 < (1 - q) / 2 := by linarith [hq.2]
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have h1p0 : 0 ≤ 1 - (p : ℝ) := by linarith [p.2.2]
      have h1p1 : 1 - (p : ℝ) ≤ 1 := by linarith [p.2.1]
      have hden_pos : 0 < (1 - t) * sawinIndepArg (p : ℝ) t * Real.log 2 :=
        mul_pos (mul_pos (h1t_pos.trans_le h1t_lo) (hs_pos.trans_le hs_lo)) hlog2
      have hden_ge : ((1 - q) / 2) * (q / 2) * Real.log 2 ≤
          (1 - t) * sawinIndepArg (p : ℝ) t * Real.log 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul h1t_lo hs_lo hs_pos.le (by linarith)) hlog2.le
      dsimp [G']
      rw [abs_div, abs_neg, abs_div, abs_of_pos hlog2,
        abs_of_nonneg h1p0, abs_of_pos (mul_pos (by linarith) (by linarith)), div_div]
      exact (div_le_div_of_nonneg_right h1p1 hden_pos.le).trans
        (div_le_div_of_nonneg_left zero_le_one (by positivity) hden_ge))
    (integrable_const_halfI μ B)
    (ae_of_all _ fun p t ht ↦ by
      obtain ⟨hs_lo, h1s_lo, _, h1t_lo⟩ := hball p ht
      have hs_pos : 0 < sawinIndepArg (p : ℝ) t := lt_of_lt_of_le (by linarith [hq.1]) hs_lo
      have h1s_pos : 0 < 1 - sawinIndepArg (p : ℝ) t := lt_of_lt_of_le (by linarith [hq.2]) h1s_lo
      have h1t_pos : 0 < 1 - t := lt_of_lt_of_le (by linarith [hq.2]) h1t_lo
      have h1p_pos : 0 < 1 - (p : ℝ) := by linarith [p.2.2]
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
      have hs_deriv : HasDerivAt (fun x ↦ sawinIndepArg (p : ℝ) x) (1 - (p : ℝ)) t := by
        have heq : (fun x ↦ sawinIndepArg (p : ℝ) x) = fun x ↦ (p : ℝ) + (1 - (p : ℝ)) * x :=
          funext fun x ↦ by rw [sawinIndepArg_def]; ring
        rw [heq]
        simpa using ((hasDerivAt_id t).const_mul (1 - (p : ℝ))).const_add (p : ℝ)
      have hlog1 : HasDerivAt (fun x ↦ Real.log (1 - sawinIndepArg (p : ℝ) x))
          (-(1 - (p : ℝ)) / (1 - sawinIndepArg (p : ℝ) t)) t :=
        ((hs_deriv.const_sub 1).congr_deriv (by ring)).log h1s_pos.ne'
      have hlog2d : HasDerivAt (fun x ↦ Real.log (sawinIndepArg (p : ℝ) x))
          ((1 - (p : ℝ)) / sawinIndepArg (p : ℝ) t) t := hs_deriv.log hs_pos.ne'
      have hcomb : HasDerivAt (fun x ↦ G x p)
          ((1 - (p : ℝ)) * (-(1 - (p : ℝ)) / (1 - sawinIndepArg (p : ℝ) t) -
            (1 - (p : ℝ)) / sawinIndepArg (p : ℝ) t) / Real.log 2) t :=
        (((hlog1.sub hlog2d).const_mul (1 - (p : ℝ))).div_const (Real.log 2)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x ↦ by simp only [G, Pi.sub_apply])
      refine hcomb.congr_deriv ?_
      dsimp [G']
      have h1s_eq : 1 - sawinIndepArg (p : ℝ) t = (1 - (p : ℝ)) * (1 - t) := by
        rw [sawinIndepArg_eq_one_sub]; ring
      have hsum : sawinIndepArg (p : ℝ) t + (1 - (p : ℝ)) * (1 - t) = 1 := by
        rw [← h1s_eq]; ring
      rw [h1s_eq]
      have hid1 : -(1 - (p : ℝ)) / ((1 - (p : ℝ)) * (1 - t)) -
          (1 - (p : ℝ)) / sawinIndepArg (p : ℝ) t =
          -(sawinIndepArg (p : ℝ) t + (1 - (p : ℝ)) * (1 - t)) /
            ((1 - t) * sawinIndepArg (p : ℝ) t) := by
        field_simp [h1p_pos.ne', h1t_pos.ne', hs_pos.ne']; ring
      rw [hid1, hsum]; ring)
  have h1q_pos : 0 < 1 - q := sub_pos.2 hq.2
  have hq_pos : 0 < q := hq.1
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hterm2 : HasDerivAt (fun t : ℝ ↦ (Real.log (1 - t) - Real.log t) / Real.log 2)
      ((-1 / (1 - q) - 1 / q) / Real.log 2) q := by
    have h1 := ((hasDerivAt_id q).const_sub 1).log h1q_pos.ne'
    have h2 := (hasDerivAt_id q).log hq_pos.ne'
    exact ((h1.sub h2).div_const (Real.log 2)).congr_deriv (by simp)
  have hrew : sawinFDeriv α μ = fun t ↦
      2 * (1 - α) * (∫ p : HalfI, G t p ∂μ) - (Real.log (1 - t) - Real.log t) / Real.log 2 :=
    funext fun t ↦ by dsimp [sawinFDeriv, G]
  rw [hrew]
  refine ((hint.2.const_mul (2 * (1 - α))).sub hterm2).congr_deriv ?_
  dsimp [sawinFDeriv2, G']
  have hint_neg : (∫ p : HalfI, -((1 - (p : ℝ)) / ((1 - q) * sawinIndepArg (p : ℝ) q)) /
        Real.log 2 ∂μ) =
      -(∫ p : HalfI, (1 - (p : ℝ)) / ((1 - q) * sawinIndepArg (p : ℝ) q) ∂μ) / Real.log 2 := by
    rw [integral_div, integral_neg]
  rw [hint_neg]
  field_simp [hq_pos.ne', h1q_pos.ne', hlog2]; ring

private lemma strictAntiOn_weighted_sawinFDeriv2 {α : ℝ} (hα₁ : α < 1)
    {μ : FiniteMeasure HalfI}
    (hpos : 0 < (μ : Measure HalfI) {x : HalfI | 0 < (x : ℝ)}) :
    StrictAntiOn (fun q ↦ q * (1 - q) * sawinFDeriv2 α μ q) (Set.Ioo (0 : ℝ) 1) := by
  intro q₁ hq₁ q₂ hq₂ hlt
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1α : 0 < 1 - α := sub_pos.2 hα₁
  have hcont_w : ∀ q ∈ Set.Ioo (0 : ℝ) 1,
      Continuous fun p : HalfI ↦ (1 - (p : ℝ)) / ((1 - q) * sawinIndepArg (p : ℝ) q) :=
    fun q hq ↦ by
      have heq : (fun p : HalfI ↦ (1 - (p : ℝ)) / ((1 - q) * sawinIndepArg (p : ℝ) q)) =
          fun p : HalfI ↦ (1 - (p : ℝ)) / ((1 - q) * ((p : ℝ) + q - (p : ℝ) * q)) :=
        funext fun p ↦ by rw [sawinIndepArg_def]
      rw [heq]
      refine (continuous_const.sub continuous_subtype_val).div
        (continuous_const.mul ((continuous_subtype_val.add continuous_const).sub
          (continuous_subtype_val.mul continuous_const))) fun p ↦ ?_
      have hs : 0 < (p : ℝ) + q - (p : ℝ) * q := by
        rw [← sawinIndepArg_def, sawinIndepArg_eq_one_sub]
        have : (1 - (p : ℝ)) * (1 - q) < 1 := by nlinarith [p.2.1, p.2.2, hq.1, hq.2]
        linarith
      exact mul_ne_zero (sub_pos.2 hq.2).ne' hs.ne'
  have hmul_eq : ∀ q ∈ Set.Ioo (0 : ℝ) 1,
      q * (1 - q) * sawinFDeriv2 α μ q =
        (1 - 2 * (1 - α) * ∫ p : HalfI,
          q * (1 - (p : ℝ)) / sawinIndepArg (p : ℝ) q ∂μ) / Real.log 2 := fun q hq ↦ by
    dsimp only [sawinFDeriv2]
    have h1q : (1 - q) ≠ 0 := (sub_pos.2 hq.2).ne'
    have hq0 : q ≠ 0 := hq.1.ne'
    have hint_eq : q * (1 - q) *
        (∫ p : HalfI, (1 - (p : ℝ)) / ((1 - q) * sawinIndepArg (p : ℝ) q) ∂μ) =
        ∫ p : HalfI, q * (1 - (p : ℝ)) / sawinIndepArg (p : ℝ) q ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
      field_simp [h1q]
    have heq : q * (1 - q) * (1 / (q * (1 - q)) - 2 * (1 - α) *
          ∫ p : HalfI, (1 - (p : ℝ)) / ((1 - q) * sawinIndepArg (p : ℝ) q) ∂μ) =
        1 - 2 * (1 - α) * (q * (1 - q) *
          ∫ p : HalfI, (1 - (p : ℝ)) / ((1 - q) * sawinIndepArg (p : ℝ) q) ∂μ) := by
      field_simp [hq0, h1q]
    rw [mul_div_assoc', heq, hint_eq]
  dsimp only
  rw [hmul_eq q₁ hq₁, hmul_eq q₂ hq₂, div_lt_div_iff_of_pos_right hlog2]
  have hs_pos : ∀ (p : HalfI) {q : ℝ}, q ∈ Set.Ioo (0 : ℝ) 1 → 0 < sawinIndepArg (p : ℝ) q :=
    fun p q hq ↦ by
      rw [sawinIndepArg_eq_one_sub]
      have : (1 - (p : ℝ)) * (1 - q) < 1 := by nlinarith [p.2.1, p.2.2, hq.1, hq.2]
      linarith
  let f₁ : HalfI → ℝ := fun p ↦ q₁ * (1 - (p : ℝ)) / sawinIndepArg (p : ℝ) q₁
  let f₂ : HalfI → ℝ := fun p ↦ q₂ * (1 - (p : ℝ)) / sawinIndepArg (p : ℝ) q₂
  have hf_int1 : Integrable f₁ μ := by
    have : f₁ = fun p : HalfI ↦
        q₁ * (1 - q₁) * ((1 - (p : ℝ)) / ((1 - q₁) * sawinIndepArg (p : ℝ) q₁)) :=
      funext fun p ↦ by dsimp [f₁]; field_simp [(sub_pos.2 hq₁.2).ne']
    rw [this]; exact (integrable_continuous_halfI μ (hcont_w q₁ hq₁)).const_mul _
  have hf_int2 : Integrable f₂ μ := by
    have : f₂ = fun p : HalfI ↦
        q₂ * (1 - q₂) * ((1 - (p : ℝ)) / ((1 - q₂) * sawinIndepArg (p : ℝ) q₂)) :=
      funext fun p ↦ by dsimp [f₂]; field_simp [(sub_pos.2 hq₂.2).ne']
    rw [this]; exact (integrable_continuous_halfI μ (hcont_w q₂ hq₂)).const_mul _
  have hdiff_eq : ∀ p : HalfI, f₂ p - f₁ p =
      (p : ℝ) * (1 - (p : ℝ)) * (q₂ - q₁) /
        (sawinIndepArg (p : ℝ) q₁ * sawinIndepArg (p : ℝ) q₂) := fun p ↦ by
    dsimp [f₁, f₂]
    field_simp [(hs_pos p hq₁).ne', (hs_pos p hq₂).ne']
    rw [sawinIndepArg_def, sawinIndepArg_def]
    ring
  have hdiff_nn : ∀ p : HalfI, 0 ≤ f₂ p - f₁ p := fun p ↦ by
    rw [hdiff_eq]
    exact div_nonneg (mul_nonneg (mul_nonneg p.2.1 (by linarith [p.2.2])) (sub_pos.2 hlt).le)
      (mul_pos (hs_pos p hq₁) (hs_pos p hq₂)).le
  have hdiff_pos : 0 < ∫ p : HalfI, (f₂ p - f₁ p) ∂μ := by
    refine lt_of_le_of_ne (integral_nonneg hdiff_nn) fun h0 ↦ ?_
    have hae := (integral_eq_zero_iff_of_nonneg hdiff_nn (hf_int2.sub hf_int1)).1 h0.symm
    change ∀ᵐ p ∂(μ : Measure HalfI), f₂ p - f₁ p = 0 at hae
    have hnull : (μ : Measure HalfI) {p : HalfI | f₂ p - f₁ p ≠ 0} = 0 := by
      rw [ae_iff] at hae; exact hae
    have hsub : {x : HalfI | 0 < (x : ℝ)} ⊆ {p : HalfI | f₂ p - f₁ p ≠ 0} := fun p hp ↦ by
      rw [Set.mem_ofPred_eq, hdiff_eq]
      have h1p : 0 < 1 - (p : ℝ) := by linarith [p.2.2]
      exact (div_pos (mul_pos (mul_pos hp h1p) (sub_pos.2 hlt))
        (mul_pos (hs_pos p hq₁) (hs_pos p hq₂))).ne'
    exact hpos.ne' (le_antisymm ((measure_mono hsub).trans hnull.le) bot_le)
  rw [integral_sub hf_int2 hf_int1] at hdiff_pos
  linarith [mul_lt_mul_of_pos_left hdiff_pos (by linarith : 0 < 2 * (1 - α))]

end ParametricDerivatives

section ZeroCounting

private lemma atMostOneZero_lt_right {L R : ℝ} {h h' h'' w : ℝ → ℝ}
    (hcont : ContinuousOn h (Set.Icc L R))
    (hd1 : ∀ x ∈ Set.Ioo L R, HasDerivAt h (h' x) x)
    (hd2 : ∀ x ∈ Set.Ioo L R, HasDerivAt h' (h'' x) x)
    (hw_pos : ∀ x ∈ Set.Ioo L R, 0 < w x)
    (hanti : StrictAntiOn (fun x ↦ w x * h'' x) (Set.Ioo L R))
    {x₁ x₂ : ℝ} (hx₁L : L ≤ x₁) (hx₁₂ : x₁ < x₂) (hx₂R : x₂ < R)
    (hnn : ∀ x ∈ Set.Icc L x₂, 0 ≤ h x) (hR : 0 ≤ h R)
    (hz₁ : h x₁ = 0) (hz₂ : h x₂ = 0) : False := by
  have hx₂_mem : x₂ ∈ Set.Ioo L R := ⟨hx₁L.trans_lt hx₁₂, hx₂R⟩
  have h1_nonpos : h' x₂ ≤ 0 := by
    have htend_within : Tendsto (slope h x₂) (𝓝[<] x₂) (𝓝 (h' x₂)) := by
      have hsl := (hd1 x₂ hx₂_mem).tendsto_slope_zero_left
      have hid : Tendsto (fun x ↦ x - x₂) (𝓝[<] x₂) (𝓝[<] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨by
          have hca : ContinuousAt (fun x : ℝ ↦ x - x₂) x₂ :=
            continuousAt_id.sub continuousAt_const
          simpa using hca.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio x₂)),
          eventually_nhdsWithin_of_forall fun _ hx ↦ sub_neg.2 hx⟩
      refine (hsl.comp hid).congr fun x ↦ ?_
      simp only [Function.comp_apply, smul_eq_mul, add_sub_cancel, slope_def_field,
        div_eq_mul_inv, mul_comm]
    refine le_of_tendsto htend_within ?_
    filter_upwards [Ioo_mem_nhdsLT (hx₁L.trans_lt hx₁₂)] with x hx
    rw [slope_def_field, hz₂, sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos (hnn x ⟨hx.1.le, hx.2.le⟩) (sub_neg.2 hx.2).le
  have hsub1 : Set.Icc x₁ x₂ ⊆ Set.Icc L R := Set.Icc_subset_Icc hx₁L hx₂R.le
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_zero hx₁₂ (hcont.mono hsub1)
    (hz₁.trans hz₂.symm) fun x hx ↦ hd1 x ⟨hx₁L.trans_lt hx.1, hx.2.trans hx₂R⟩
  have hξ_mem : ξ ∈ Set.Ioo L R := ⟨hx₁L.trans_lt hξ.1, hξ.2.trans hx₂R⟩
  have hcont_d1 : ContinuousOn h' (Set.Icc ξ x₂) := fun x hx ↦
    (hd2 x ⟨hξ_mem.1.trans_le hx.1, hx.2.trans_lt hx₂R⟩).continuousAt.continuousWithinAt
  obtain ⟨η, hη, hη_eq⟩ := exists_hasDerivAt_eq_slope h' h'' hξ.2 hcont_d1
    fun x hx ↦ hd2 x ⟨hξ_mem.1.trans hx.1, hx.2.trans hx₂R⟩
  have hη_nonpos : h'' η ≤ 0 := by
    rw [hη_eq, hξ_eq, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg h1_nonpos (sub_pos.2 hξ.2).le
  have hη_mem : η ∈ Set.Ioo L R := ⟨hξ_mem.1.trans hη.1, hη.2.trans hx₂R⟩
  have hwη_nonpos : w η * h'' η ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hw_pos η hη_mem).le hη_nonpos
  have h''_neg : ∀ z ∈ Set.Ioo x₂ R, h'' z < 0 := fun z hz ↦ by
    have hz_mem : z ∈ Set.Ioo L R := ⟨(hx₁L.trans_lt hx₁₂).trans hz.1, hz.2⟩
    have hlt := lt_of_lt_of_le (hanti hη_mem hz_mem (hη.2.trans hz.1)) hwη_nonpos
    have hwz := hw_pos z hz_mem
    rw [mul_neg_iff] at hlt
    rcases hlt with ⟨_, hok⟩ | ⟨hbad, _⟩
    · exact hok
    · linarith
  have h'_neg : ∀ ζ ∈ Set.Ioo x₂ R, h' ζ < 0 := fun ζ hζ ↦ by
    have hcont_d2 : ContinuousOn h' (Set.Icc x₂ ζ) := fun x hx ↦
      (hd2 x ⟨hx₂_mem.1.trans_le hx.1, hx.2.trans_lt hζ.2⟩).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope h' h'' hζ.1 hcont_d2
      fun x hx ↦ hd2 x ⟨hx₂_mem.1.trans hx.1, hx.2.trans hζ.2⟩
    have hc_neg : h'' c < 0 := h''_neg c ⟨hc.1, hc.2.trans hζ.2⟩
    have hdiv : (h' ζ - h' x₂) / (ζ - x₂) < 0 := hc_eq ▸ hc_neg
    have hpos_d : 0 < ζ - x₂ := sub_pos.2 hζ.1
    rw [div_neg_iff] at hdiv
    have hdiff : h' ζ - h' x₂ < 0 := by
      rcases hdiv with ⟨_, hbad⟩ | ⟨hok, _⟩
      · linarith
      · exact hok
    linarith
  have hsub2 : Set.Icc x₂ R ⊆ Set.Icc L R := Set.Icc_subset_Icc (hx₁L.trans_lt hx₁₂).le le_rfl
  obtain ⟨ζ, hζ, hζ_eq⟩ := exists_hasDerivAt_eq_slope h h' hx₂R (hcont.mono hsub2)
    fun x hx ↦ hd1 x ⟨hx₂_mem.1.trans hx.1, hx.2⟩
  have hlt0 : (h R - h x₂) / (R - x₂) < 0 := hζ_eq ▸ h'_neg ζ hζ
  rw [hz₂, sub_zero, div_neg_iff] at hlt0
  have hpos_r : 0 < R - x₂ := sub_pos.2 hx₂R
  have : h R < 0 := by
    rcases hlt0 with ⟨_, hbad⟩ | ⟨hok, _⟩
    · linarith
    · exact hok
  linarith

end ZeroCounting

section SupportSizeReduction

private lemma integral_of_support_subset_pair (ν : FiniteMeasure HalfI) {a₁ a₂ : HalfI}
    (hsupp : (ν : Measure HalfI).support ⊆ ({a₁, a₂} : Set HalfI)) :
    (∀ f : HalfI → ℝ, Continuous f →
      (a₁ = a₂ → ∫ x : HalfI, f x ∂ν = (ν.mass : ℝ) * f a₁) ∧
      (a₁ ≠ a₂ → ∫ x : HalfI, f x ∂ν =
        (ν : Measure HalfI).real {a₁} * f a₁ + (ν : Measure HalfI).real {a₂} * f a₂)) := by
  intro f _
  have hae : ∀ᵐ x ∂(ν : Measure HalfI), x = a₁ ∨ x = a₂ := by
    filter_upwards [Measure.support_mem_ae (μ := (ν : Measure HalfI))] with x hx
    exact hsupp hx
  refine ⟨fun h12 ↦ ?_, fun hne ↦ ?_⟩
  · subst h12
    have hae1 : f =ᵐ[(ν : Measure HalfI)] fun _ ↦ f a₁ := hae.mono fun x hx ↦ by
      rcases hx with rfl | rfl <;> rfl
    rw [integral_congr_ae hae1, integral_const, smul_eq_mul, Measure.real_def,
      ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal]
  · have hae2 : f =ᵐ[(ν : Measure HalfI)] fun x ↦
        ({a₁} : Set HalfI).indicator (fun _ ↦ f a₁) x +
        ({a₂} : Set HalfI).indicator (fun _ ↦ f a₂) x := hae.mono fun x hx ↦ by
      rcases hx with rfl | rfl
      · dsimp only
        rw [Set.indicator_of_mem (Set.mem_singleton _),
          Set.indicator_of_notMem (by simpa using hne), add_zero]
      · dsimp only
        rw [Set.indicator_of_notMem (by simpa using hne.symm),
          Set.indicator_of_mem (Set.mem_singleton _), zero_add]
    rw [integral_congr_ae hae2, integral_add
        ((integrable_const (f a₁)).indicator (measurableSet_singleton a₁))
        ((integrable_const (f a₂)).indicator (measurableSet_singleton a₂)),
      integral_indicator_const (f a₁) (measurableSet_singleton a₁),
      integral_indicator_const (f a₂) (measurableSet_singleton a₂),
      smul_eq_mul, smul_eq_mul, mul_comm ((ν : Measure HalfI).real {a₁}),
      mul_comm ((ν : Measure HalfI).real {a₂})]

private lemma double_integral_of_support_subset_pair (μ : FiniteMeasure HalfI) {a₁ a₂ : HalfI}
    (hne : a₁ ≠ a₂) (hsupp : (μ : Measure HalfI).support ⊆ ({a₁, a₂} : Set HalfI))
    (K : HalfI → HalfI → ℝ) (hK_sym : K a₁ a₂ = K a₂ a₁)
    (hK_cont : Continuous (fun z : HalfI × HalfI ↦ K z.1 z.2)) :
    let w₁ := (μ : Measure HalfI).real {a₁}
    let w₂ := (μ : Measure HalfI).real {a₂}
    (∫ x : HalfI, ∫ y : HalfI, K x y ∂μ ∂μ) =
      w₁ ^ 2 * K a₁ a₁ + 2 * w₁ * w₂ * K a₁ a₂ + w₂ ^ 2 * K a₂ a₂ := by
  intro w₁ w₂
  have hin : ∀ x : HalfI, (∫ y : HalfI, K x y ∂μ) = w₁ * K x a₁ + w₂ * K x a₂ := fun x ↦
    (integral_of_support_subset_pair μ hsupp (K x)
      (hK_cont.comp (Continuous.prodMk_right x))).2 hne
  simp_rw [hin]
  have houter := (integral_of_support_subset_pair μ hsupp (fun x ↦ w₁ * K x a₁ + w₂ * K x a₂)
    (((continuous_const.mul (hK_cont.comp (Continuous.prodMk_left a₁))).add
      (continuous_const.mul (hK_cont.comp (Continuous.prodMk_left a₂)))))).2 hne
  rw [houter, hK_sym]; ring

private lemma continuous_sawinIndepArg_halfI :
    Continuous fun z : HalfI × HalfI ↦ binEntropy₂ (sawinIndepArg (z.1 : ℝ) (z.2 : ℝ)) := by
  have h1 : Continuous fun z : HalfI × HalfI ↦ (z.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have h2 : Continuous fun z : HalfI × HalfI ↦ (z.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  rw [show (fun z : HalfI × HalfI ↦ binEntropy₂ (sawinIndepArg (z.1 : ℝ) (z.2 : ℝ))) =
      fun z ↦ binEntropy₂ ((z.1 : ℝ) + (z.2 : ℝ) - (z.1 : ℝ) * (z.2 : ℝ)) from
    funext fun z ↦ by rw [sawinIndepArg_def]]
  exact binEntropy₂_continuous.comp ((h1.add h2).sub (h1.mul h2))

private lemma gap_nonneg_of_pair_support {α c : ℝ} (h3 : ThreePointSawinBound α c)
    {mstar rstar : FiniteMeasure HalfI} {astar : ℝ}
    (hstar : (mstar, rstar, astar) ∈ sawinFeasible c)
    {a₁ a₂ : HalfI} (ha₁_le_q : (a₁ : ℝ) ≤ 1 / 4) (ha₁₂ : (a₁ : ℝ) ≤ (a₂ : ℝ))
    (hm_supp : (mstar : Measure HalfI).support ⊆ ({a₁, a₂} : Set HalfI))
    (hr_supp : (rstar : Measure HalfI).support ⊆ ({a₁, a₂} : Set HalfI))
    (hr_on_a2 : a₁ ≠ a₂ → (rstar : Measure HalfI).support ⊆ ({a₂} : Set HalfI)) :
    0 ≤ sawinPhi α mstar rstar := by
  rw [sawinFeasible_def] at hstar
  have hm_mass : (mstar.mass : ℝ) = 1 - 2 * astar := hstar.2.1
  have hr_mass : (rstar.mass : ℝ) = astar := hstar.2.2.1
  have ha₀ : 0 ≤ astar := hstar.1
  have hm_nn : 0 ≤ 1 - 2 * astar := by
    have : (0 : ℝ) ≤ (mstar.mass : ℝ) := mstar.mass.coe_nonneg
    linarith
  have hstar_exp :
      (∫ x : HalfI, (x : ℝ) ∂mstar) + (∫ x : HalfI, (x : ℝ) ∂rstar) + astar ≤ c :=
    hstar.2.2.2
  have ha₁0 : 0 ≤ (a₁ : ℝ) := a₁.2.1
  have ha₂2 : (a₂ : ℝ) ≤ 1 / 2 := a₂.2.2
  have hμ_supp : ((mstar + rstar : FiniteMeasure HalfI) : Measure HalfI).support ⊆
      ({a₁, a₂} : Set HalfI) := fun x hx ↦ by
    by_contra hnot
    have hcm : (mstar : Measure HalfI) ({a₁, a₂}ᶜ) = 0 := by
      have := Measure.measure_compl_support (μ := (mstar : Measure HalfI))
      exact le_antisymm ((measure_mono (Set.compl_subset_compl.2 hm_supp)).trans this.le) bot_le
    have hcr : (rstar : Measure HalfI) ({a₁, a₂}ᶜ) = 0 := by
      have := Measure.measure_compl_support (μ := (rstar : Measure HalfI))
      exact le_antisymm ((measure_mono (Set.compl_subset_compl.2 hr_supp)).trans this.le) bot_le
    have hzero : ((mstar + rstar : FiniteMeasure HalfI) : Measure HalfI) ({a₁, a₂}ᶜ) = 0 := by
      rw [FiniteMeasure.toMeasure_add, add_apply, hcm, hcr, add_zero]
    have hmem : x ∈ ({a₁, a₂} : Set HalfI)ᶜ := hnot
    have hpos : 0 < ((mstar + rstar : FiniteMeasure HalfI) : Measure HalfI) ({a₁, a₂}ᶜ) :=
      (Measure.mem_support_iff_forall x).1 hx _
        (((isClosed_singleton.union isClosed_singleton).isOpen_compl).mem_nhds hmem)
    exact hpos.ne' hzero
  rcases eq_or_lt_of_le ha₁₂ with h_eq | hlt
  · have ha_eq : a₁ = a₂ := Subtype.ext h_eq
    subst ha_eq
    have hm_int : ∀ f : HalfI → ℝ, Continuous f →
        ∫ x : HalfI, f x ∂mstar = (1 - 2 * astar) * f a₁ :=
      fun f hf ↦ by
        rw [(integral_of_support_subset_pair mstar hm_supp f hf).1 rfl, hm_mass]
    have hμ_mass : ((mstar + rstar).mass : ℝ) = 1 - astar := by
      rw [finiteMeasure_mass_add, NNReal.coe_add, hm_mass, hr_mass]; ring
    have hμ_int : ∀ f : HalfI → ℝ, Continuous f →
        ∫ x : HalfI, f x ∂(mstar + rstar) = (1 - astar) * f a₁ := fun f hf ↦ by
      rw [(integral_of_support_subset_pair (mstar + rstar) hμ_supp f hf).1 rfl, hμ_mass]
    have hdbl : (∫ x : HalfI, ∫ y : HalfI,
        binEntropy₂ (sawinIndepArg (x : ℝ) (y : ℝ)) ∂(mstar + rstar) ∂(mstar + rstar)) =
        (1 - astar) ^ 2 * binEntropy₂ (sawinIndepArg (a₁ : ℝ) (a₁ : ℝ)) := by
      have hin : ∀ x : HalfI,
          (∫ y : HalfI, binEntropy₂ (sawinIndepArg (x : ℝ) (y : ℝ)) ∂(mstar + rstar)) =
            (1 - astar) * binEntropy₂ (sawinIndepArg (x : ℝ) (a₁ : ℝ)) := fun x ↦
        hμ_int _ ((continuous_sawinIndepArg_halfI).comp (Continuous.prodMk_right x))
      simp_rw [hin]
      have hout := hμ_int (fun x ↦ (1 - astar) * binEntropy₂ (sawinIndepArg (x : ℝ) (a₁ : ℝ)))
        (continuous_const.mul ((continuous_sawinIndepArg_halfI).comp (Continuous.prodMk_left a₁)))
      rw [hout]; ring
    have hx_eq : (1 - astar) * (a₁ : ℝ) + astar ≤ c := by
      have hm_x := hm_int (fun x ↦ (x : ℝ)) continuous_subtype_val
      have hr_x : ∫ x : HalfI, (x : ℝ) ∂rstar = astar * (a₁ : ℝ) := by
        rw [(integral_of_support_subset_pair rstar hr_supp (fun x ↦ (x : ℝ))
          continuous_subtype_val).1 rfl, hr_mass]
      linarith [hstar_exp]
    have hp1_nn : 0 ≤ 1 - astar := by
      have : (0 : ℝ) ≤ (mstar.mass : ℝ) := mstar.mass.coe_nonneg
      linarith
    have h3pt := h3 0 (a₁ : ℝ) 0 (1 - astar) astar le_rfl (by norm_num) ha₁0 ha₂2 le_rfl
      hp1_nn ha₀ (by ring) (by linarith)
    rw [threePointSawinGap_def] at h3pt
    dsimp only at h3pt
    rw [min_eq_left hm_nn, max_eq_right (by linarith [hm_nn])] at h3pt
    rw [sawinPhi_def, hdbl,
      hm_int (fun x ↦ minHalfBinEntropy (2 * (x : ℝ)))
        (minHalfBinEntropy_continuous.comp (continuous_const.mul continuous_subtype_val)),
      hμ_int (fun x ↦ binEntropy₂ (x : ℝ)) (binEntropy₂_continuous.comp continuous_subtype_val)]
    rw [minHalfBinEntropy_def] at ⊢
    linarith
  · have hne : a₁ ≠ a₂ := fun h ↦ hlt.ne (congrArg Subtype.val h)
    have hr_sub := hr_on_a2 hne
    have hm_int : ∀ f : HalfI → ℝ, Continuous f →
        ∫ x : HalfI, f x ∂mstar =
          (mstar : Measure HalfI).real {a₁} * f a₁ + (mstar : Measure HalfI).real {a₂} * f a₂ :=
      fun f hf ↦ (integral_of_support_subset_pair mstar hm_supp f hf).2 hne
    have hr_univ : (rstar : Measure HalfI).real Set.univ = astar := by
      rw [Measure.real_def, ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal, hr_mass]
    have hm_univ : (mstar : Measure HalfI).real Set.univ = 1 - 2 * astar := by
      rw [Measure.real_def, ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal, hm_mass]
    have hr_int : ∀ f : HalfI → ℝ, Continuous f →
        ∫ x : HalfI, f x ∂rstar = (rstar : Measure HalfI).real {a₂} * f a₂ := fun f hf ↦ by
      have hr2 : (rstar : Measure HalfI).support ⊆ ({a₂, a₂} : Set HalfI) := by
        simpa using hr_sub
      rw [(integral_of_support_subset_pair rstar hr2 f hf).1 rfl, hr_mass]
      have h1 := (integral_of_support_subset_pair rstar hr_supp (fun _ ↦ 1) continuous_const).2 hne
      simp only [integral_const, smul_eq_mul, mul_one, hr_univ] at h1
      have hzero_a1 : (rstar : Measure HalfI).real {a₁} = 0 := by
        have hnot : a₁ ∉ (rstar : Measure HalfI).support := fun h ↦ hne (hr_sub h)
        obtain ⟨U, hUN, hU0⟩ := Measure.notMem_support_iff_exists.1 hnot
        have h0 : (rstar : Measure HalfI) {a₁} = 0 :=
          le_antisymm ((measure_mono (Set.singleton_subset_iff.2 (mem_of_mem_nhds hUN))).trans
            hU0.le) bot_le
        simp [Measure.real, h0]
      rw [hzero_a1, zero_add] at h1
      rw [h1]
    set m₁ := (mstar : Measure HalfI).real {a₁}
    set m₂ := (mstar : Measure HalfI).real {a₂}
    have hm_sum : m₁ + m₂ = 1 - 2 * astar := by
      have h1 := hm_int (fun _ ↦ 1) continuous_const
      simp only [integral_const, smul_eq_mul, mul_one, hm_univ] at h1
      linarith
    have hr_a2 : (rstar : Measure HalfI).real {a₂} = astar := by
      have h1 := hr_int (fun _ ↦ 1) continuous_const
      simp only [integral_const, smul_eq_mul, mul_one, hr_univ] at h1
      exact h1.symm
    have hr_a1 : (rstar : Measure HalfI).real {a₁} = 0 := by
      have hnot : a₁ ∉ (rstar : Measure HalfI).support := fun h ↦ hne (hr_sub h)
      obtain ⟨U, hUN, hU0⟩ := Measure.notMem_support_iff_exists.1 hnot
      have h0 : (rstar : Measure HalfI) {a₁} = 0 :=
        le_antisymm ((measure_mono (Set.singleton_subset_iff.2 (mem_of_mem_nhds hUN))).trans
          hU0.le) bot_le
      simp [Measure.real, h0]
    have hμ_w1 : ((mstar + rstar : FiniteMeasure HalfI) : Measure HalfI).real {a₁} = m₁ := by
      rw [FiniteMeasure.toMeasure_add, Measure.real, add_apply,
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      change m₁ + (rstar : Measure HalfI).real {a₁} = m₁
      rw [hr_a1, add_zero]
    have hμ_w2 :
        ((mstar + rstar : FiniteMeasure HalfI) : Measure HalfI).real {a₂} = m₂ + astar := by
      rw [FiniteMeasure.toMeasure_add, Measure.real, add_apply,
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      change m₂ + (rstar : Measure HalfI).real {a₂} = m₂ + astar
      rw [hr_a2]
    set p₁ := m₁
    set p₂ := m₂ + astar
    have hp₁_nn : 0 ≤ p₁ := measureReal_nonneg
    have hm₂_nn : 0 ≤ m₂ := measureReal_nonneg
    have hp₂_nn : 0 ≤ p₂ := add_nonneg hm₂_nn ha₀
    have hp_sum : p₁ + p₂ + astar = 1 := by dsimp [p₁, p₂]; linarith
    have hμ_int : ∀ f : HalfI → ℝ, Continuous f →
        ∫ x : HalfI, f x ∂(mstar + rstar) = p₁ * f a₁ + p₂ * f a₂ := fun f hf ↦ by
      rw [(integral_of_support_subset_pair (mstar + rstar) hμ_supp f hf).2 hne, hμ_w1, hμ_w2]
    have hdbl := double_integral_of_support_subset_pair (mstar + rstar) hne hμ_supp
      (fun x y ↦ binEntropy₂ (sawinIndepArg (x : ℝ) (y : ℝ)))
      (by rw [sawinIndepArg_comm]) continuous_sawinIndepArg_halfI
    dsimp only at hdbl
    rw [hμ_w1, hμ_w2] at hdbl
    have hexp : p₁ * (a₁ : ℝ) + p₂ * (a₂ : ℝ) + astar ≤ c := by
      have h1 := hm_int (fun x ↦ (x : ℝ)) continuous_subtype_val
      have h2 := hr_int (fun x ↦ (x : ℝ)) continuous_subtype_val
      rw [hr_a2] at h2
      dsimp [p₁, p₂]; linarith [hstar_exp]
    have h3pt := h3 (a₁ : ℝ) (a₂ : ℝ) p₁ p₂ astar ha₁0 ha₁_le_q hlt.le ha₂2 hp₁_nn hp₂_nn ha₀
      hp_sum hexp
    rw [threePointSawinGap_def] at h3pt
    dsimp only at h3pt
    rw [min_eq_left (by dsimp [p₁]; linarith),
      max_eq_right (by dsimp [p₁]; linarith)] at h3pt
    have hd_m2 : 1 - 2 * astar - p₁ = m₂ := by dsimp [p₁]; linarith
    rw [hd_m2] at h3pt
    rw [sawinPhi_def, hdbl,
      hm_int (fun x ↦ minHalfBinEntropy (2 * (x : ℝ)))
        (minHalfBinEntropy_continuous.comp (continuous_const.mul continuous_subtype_val)),
      hμ_int (fun x ↦ binEntropy₂ (x : ℝ)) (binEntropy₂_continuous.comp continuous_subtype_val)]
    simp only [minHalfBinEntropy_def] at h3pt ⊢
    exact h3pt

private theorem sawinPhi_nonneg_of_threePoint {α c : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hc₀ : 0 < c) (hc₁ : c ≤ 39 / 100)
    (h3 : ThreePointSawinBound α c) :
    ∀ {mstar rstar : FiniteMeasure HalfI} {astar : ℝ},
      (mstar, rstar, astar) ∈ sawinFeasible c →
      IsMinOn (fun p : FiniteMeasure HalfI × FiniteMeasure HalfI × ℝ ↦
        sawinPhi α p.1 p.2.1) (sawinFeasible c) (mstar, rstar, astar) →
      0 ≤ sawinPhi α mstar rstar := by
  intro mstar rstar astar hstar hmin
  by_cases hzero :
      ((mstar + rstar : FiniteMeasure HalfI) : Measure HalfI) {x : HalfI | 0 < (x : ℝ)} = 0
  · exact boundary_zero_support_gap h3 hstar hzero
  have hpos : 0 < ((mstar + rstar : FiniteMeasure HalfI) : Measure HalfI)
      {x : HalfI | 0 < (x : ℝ)} := bot_lt_iff_ne_bot.2 hzero
  set μstar := mstar + rstar
  obtain ⟨lamR, lamC, hlamC, hm_ge, hm_supp, hr_ge, hr_supp, ha_ge, ha_supp⟩ :=
    kkt_multipliers hc₀ hstar hmin
  rw [sawinFeasible_def] at hstar
  dsimp only at hm_ge hm_supp hr_ge hr_supp ha_ge ha_supp
  set H0 : ℝ → ℝ := fun q ↦ sawinF α μstar q + lamC * q
  set C0 : ℝ := ∫ x : HalfI, H0 (x : ℝ) ∂μstar +
    α * ∫ x : HalfI, minHalfBinEntropy (2 * (x : ℝ)) ∂mstar -
    lamR * (rstar.mass : ℝ) + (lamR + lamC) * astar
  let g1 : ℝ → ℝ := fun q ↦ H0 q + α * minHalfBinEntropy (2 * q) - C0
  let g2 : ℝ → ℝ := fun q ↦ H0 q - lamR - C0
  have ha_lt_half : astar < 1 / 2 := by
    have hm0 : 0 ≤ ∫ x : HalfI, (x : ℝ) ∂mstar := integral_nonneg fun x ↦ x.2.1
    have hr0 : 0 ≤ ∫ x : HalfI, (x : ℝ) ∂rstar := integral_nonneg fun x ↦ x.2.1
    linarith [hstar.2.2.2]
  have hm_mass_pos : 0 < (mstar.mass : ℝ) := by linarith [hstar.2.1]
  have hm_supp_ne : (mstar : Measure HalfI).support.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h0 := Measure.measure_compl_support (μ := (mstar : Measure HalfI))
    rw [hemp, Set.compl_empty] at h0
    have hmr : (mstar.mass : ℝ) = 0 := by
      rw [← ENNReal.coe_toReal, FiniteMeasure.ennreal_mass, h0, ENNReal.toReal_zero]
    linarith
  obtain ⟨x_m, hx_m⟩ := hm_supp_ne
  have hlamR_le : lamR ≤ 0 := by
    have h1 := hm_supp x_m hx_m
    have h2 := hr_ge x_m
    have hM := minHalfBinEntropy_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) x_m.2.1)
    have : 0 ≤ α * minHalfBinEntropy (2 * (x_m : ℝ)) := mul_nonneg hα₀ hM
    linarith
  have hg2_cont : ContinuousOn g2 (Set.Icc 0 1) := by
    have hsub : g2 = fun q ↦ (sawinF α μstar q + lamC * q) - lamR - C0 := rfl
    rw [hsub]
    exact (((continuousOn_sawinF α μstar).add
      ((continuous_const (y := lamC)).mul continuous_id).continuousOn).sub
        (continuousOn_const (c := lamR))).sub (continuousOn_const (c := C0))
  have hg2_d1 : ∀ q ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt g2 (sawinFDeriv α μstar q + lamC) q := fun q hq ↦ by
    have heq : g2 = fun t ↦ sawinF α μstar t + lamC * t - lamR - C0 := rfl
    rw [heq]
    exact ((((hasDerivAt_sawinF μstar hq).add
      ((hasDerivAt_id q).const_mul lamC)).sub_const lamR).sub_const C0).congr_deriv (by simp)
  have hg2_d2 : ∀ q ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun t ↦ sawinFDeriv α μstar t + lamC) (sawinFDeriv2 α μstar q) q :=
    fun q hq ↦ (hasDerivAt_sawinFDeriv μstar hq).add_const lamC
  have hw_pos : ∀ q ∈ Set.Ioo (0 : ℝ) 1, 0 < q * (1 - q) := fun q hq ↦
    mul_pos hq.1 (sub_pos.2 hq.2)
  have hg2_anti : StrictAntiOn (fun q ↦ q * (1 - q) * sawinFDeriv2 α μstar q) (Set.Ioo (0 : ℝ) 1) :=
    strictAntiOn_weighted_sawinFDeriv2 hα₁ hpos
  have hg2_one : 0 ≤ g2 1 := by
    have hF1 : sawinF α μstar 1 = 0 := by
      rw [sawinF_def]; simp [sawinIndepArg_one_right, binEntropy₂_one]
    have : g2 1 = (lamR + lamC - C0) - 2 * lamR := by
      dsimp [g2, H0]; rw [hF1]; ring
    linarith
  have hg2_sub : ∀ {y₁ y₂ : HalfI}, (y₁ : ℝ) < (y₂ : ℝ) →
      g2 (y₁ : ℝ) = 0 → g2 (y₂ : ℝ) = 0 → False := fun {y₁ y₂} hlt hz₁ hz₂ ↦
    atMostOneZero_lt_right hg2_cont hg2_d1 hg2_d2 hw_pos hg2_anti
      y₁.2.1 hlt (y₂.2.2.trans_lt (by norm_num))
      (fun x hx ↦ hr_ge ⟨x, hx.1, hx.2.trans y₂.2.2⟩) hg2_one hz₁ hz₂
  have hg2_zero_sub : ({y : HalfI | g2 (y : ℝ) = 0}).Subsingleton := fun y₁ hy₁ y₂ hy₂ ↦ by
    rcases lt_trichotomy (y₁ : ℝ) (y₂ : ℝ) with hlt | heq | hgt
    · exact absurd hy₂ (fun hz₂ ↦ hg2_sub hlt hy₁ hz₂)
    · exact Subtype.ext heq
    · exact absurd hy₁ (fun hz₁ ↦ hg2_sub hgt hy₂ hz₁)
  have hr_subsingleton : (rstar : Measure HalfI).support.Subsingleton :=
    hg2_zero_sub.anti fun y hy ↦ hr_supp y hy
  have hg1_quarter_cont : ContinuousOn g1 (Set.Icc 0 (1 / 4)) := by
    have hM : ContinuousOn (fun q ↦ α * minHalfBinEntropy (2 * q)) (Set.Icc 0 (1 / 4)) :=
      continuous_const.continuousOn.mul
        (minHalfBinEntropy_continuous.comp (continuous_const.mul continuous_id)).continuousOn
    exact (((continuousOn_sawinF α μstar).mono (Set.Icc_subset_Icc_right (by norm_num))).add
      (continuous_const.mul continuous_id).continuousOn |>.add hM).sub continuousOn_const
  let g1' : ℝ → ℝ := fun q ↦
    sawinFDeriv α μstar q + lamC + 2 * α * ((Real.log (1 - 2 * q) - Real.log (2 * q)) / Real.log 2)
  let g1'' : ℝ → ℝ := fun q ↦
    sawinFDeriv2 α μstar q - 2 * α / (q * (1 - 2 * q) * Real.log 2)
  have hg1_d1 : ∀ q ∈ Set.Ioo (0 : ℝ) (1 / 4), HasDerivAt g1 (g1' q) q := fun q hq ↦ by
    have hq01 : q ∈ Set.Ioo (0 : ℝ) 1 := ⟨hq.1, hq.2.trans (by norm_num)⟩
    have hM_deriv : HasDerivAt (fun t ↦ minHalfBinEntropy (2 * t))
        (2 * ((Real.log (1 - 2 * q) - Real.log (2 * q)) / Real.log 2)) q := by
      have hd := (hasDerivAt_binEntropy₂ (by dsimp; linarith [hq.1])
        (by dsimp; linarith [hq.2])).comp q ((hasDerivAt_id q).const_mul 2)
      refine (hd.congr_of_eventuallyEq ?_).congr_deriv (by simp; ring)
      filter_upwards [Ioo_mem_nhds hq.1 hq.2] with t ht
      rw [minHalfBinEntropy_def, min_eq_left (by linarith [ht.2] : 2 * t ≤ 1 / 2)]; rfl
    exact (((((hasDerivAt_sawinF μstar hq01).add
      ((hasDerivAt_id q).const_mul lamC)).add
      (hM_deriv.const_mul α)).sub_const C0)).congr_deriv (by dsimp [g1']; simp; ring)
  have hg1_d2 : ∀ q ∈ Set.Ioo (0 : ℝ) (1 / 4), HasDerivAt g1' (g1'' q) q := fun q hq ↦ by
    have hq01 : q ∈ Set.Ioo (0 : ℝ) 1 := ⟨hq.1, hq.2.trans (by norm_num)⟩
    have h12q : 0 < 1 - 2 * q := by linarith [hq.2]
    have h2q : 0 < 2 * q := by linarith [hq.1]
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    have hd1 : HasDerivAt (fun t ↦ Real.log (1 - 2 * t)) (-2 / (1 - 2 * q)) q :=
      ((((hasDerivAt_id q).const_mul 2).const_sub 1).congr_deriv (by simp)).log h12q.ne'
    have hd2 : HasDerivAt (fun t ↦ Real.log (2 * t)) (2 / (2 * q)) q :=
      (((hasDerivAt_id q).const_mul 2).congr_deriv (by simp)).log h2q.ne'
    have hM2 : HasDerivAt (fun t ↦ 2 * α * ((Real.log (1 - 2 * t) - Real.log (2 * t)) / Real.log 2))
        (-2 * α / (q * (1 - 2 * q) * Real.log 2)) q := by
      refine ((((hd1.sub hd2).div_const (Real.log 2)).const_mul (2 * α))).congr_deriv ?_
      field_simp [hq.1.ne', h12q.ne', hlog2]; ring
    exact ((hasDerivAt_sawinFDeriv μstar hq01).add_const lamC).add hM2 |>.congr_deriv
      (by dsimp [g1'']; ring)
  have hg1_anti : StrictAntiOn (fun q ↦ q * (1 - q) * g1'' q) (Set.Ioo (0 : ℝ) (1 / 4)) := by
    intro q₁ hq₁ q₂ hq₂ hlt
    have hq1_01 : q₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hq₁.1, hq₁.2.trans (by norm_num)⟩
    have hq2_01 : q₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hq₂.1, hq₂.2.trans (by norm_num)⟩
    have hF := hg2_anti hq1_01 hq2_01 hlt
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h12q1 : 0 < 1 - 2 * q₁ := by linarith [hq₁.2]
    have h12q2 : 0 < 1 - 2 * q₂ := by linarith [hq₂.2]
    have hmono : (1 - q₁) / (1 - 2 * q₁) < (1 - q₂) / (1 - 2 * q₂) := by
      rw [div_lt_div_iff₀ h12q1 h12q2]; nlinarith
    have hmul_eq : ∀ q ∈ Set.Ioo (0 : ℝ) (1 / 4),
        q * (1 - q) * g1'' q = q * (1 - q) * sawinFDeriv2 α μstar q -
          2 * α * ((1 - q) / (1 - 2 * q)) / Real.log 2 := fun q hq ↦ by
      dsimp only [g1'']
      have hq0 : q ≠ 0 := hq.1.ne'
      have h12q : 1 - 2 * q ≠ 0 := by linarith [hq.2]
      field_simp [hq0, h12q, hlog2.ne']
    dsimp only
    rw [hmul_eq q₁ hq₁, hmul_eq q₂ hq₂]
    have hα_le : 2 * α * ((1 - q₁) / (1 - 2 * q₁)) / Real.log 2 ≤
        2 * α * ((1 - q₂) / (1 - 2 * q₂)) / Real.log 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmono.le (by linarith)) hlog2.le
    linarith
  have hg1_quarter_sub : ∀ {y₁ y₂ : HalfI}, (y₁ : ℝ) < (y₂ : ℝ) → (y₂ : ℝ) < 1 / 4 →
      g1 (y₁ : ℝ) = 0 → g1 (y₂ : ℝ) = 0 → False := fun {y₁ y₂} hlt hy₂q hz₁ hz₂ ↦
    atMostOneZero_lt_right hg1_quarter_cont hg1_d1 hg1_d2
      (fun q hq ↦ mul_pos hq.1 (sub_pos.2 (hq.2.trans (by norm_num)))) hg1_anti
      y₁.2.1 hlt hy₂q (fun x hx ↦ hm_ge ⟨x, hx.1, hx.2.trans (hy₂q.le.trans (by norm_num))⟩)
      (hm_ge ⟨1 / 4, by norm_num, by norm_num⟩) hz₁ hz₂
  by_cases hα_zero : α = 0
  · subst hα_zero
    have hg1_eq : g1 = fun q ↦ sawinF 0 μstar q + lamC * q - C0 := by
      ext q; dsimp [g1, H0]; simp
    have hg1_one : 0 ≤ g1 1 := by
      have hF1 : sawinF 0 μstar 1 = 0 := by
        rw [sawinF_def]; simp [sawinIndepArg_one_right, binEntropy₂_one]
      have : g1 1 = (lamR + lamC - C0) - lamR := by dsimp [g1, H0]; rw [hF1]; simp; ring
      linarith
    have hm_sub : (mstar : Measure HalfI).support.Subsingleton := fun y₁ hy₁ y₂ hy₂ ↦ by
      have hc0 : ContinuousOn g1 (Set.Icc 0 1) := by
        rw [hg1_eq]
        have hadd : ContinuousOn (fun q ↦ sawinF 0 μstar q + lamC * q) (Set.Icc 0 1) :=
          (continuousOn_sawinF 0 μstar).add (continuous_const.mul continuous_id).continuousOn
        exact hadd.sub continuousOn_const
      have hd1 : ∀ q ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g1 (sawinFDeriv 0 μstar q + lamC) q :=
        fun q hq ↦ by
          rw [hg1_eq]
          exact (((hasDerivAt_sawinF μstar hq).add
            ((hasDerivAt_id q).const_mul lamC)).sub_const C0).congr_deriv (by simp)
      rcases lt_trichotomy (y₁ : ℝ) (y₂ : ℝ) with hlt | heq | hgt
      · exact absurd (hm_supp y₂ hy₂) (fun hz₂ ↦ atMostOneZero_lt_right hc0 hd1
          (fun q hq ↦ (hasDerivAt_sawinFDeriv μstar hq).add_const lamC) hw_pos hg2_anti
          y₁.2.1 hlt (y₂.2.2.trans_lt (by norm_num))
          (fun x hx ↦ by simpa [hg1_eq] using hm_ge ⟨x, hx.1, hx.2.trans y₂.2.2⟩)
          hg1_one (by simpa [hg1_eq] using hm_supp y₁ hy₁) (by simpa [hg1_eq] using hz₂))
      · exact Subtype.ext heq
      · exact absurd (hm_supp y₁ hy₁) (fun hz₁ ↦ atMostOneZero_lt_right hc0 hd1
          (fun q hq ↦ (hasDerivAt_sawinFDeriv μstar hq).add_const lamC) hw_pos hg2_anti
          y₂.2.1 hgt (y₁.2.2.trans_lt (by norm_num))
          (fun x hx ↦ by simpa [hg1_eq] using hm_ge ⟨x, hx.1, hx.2.trans y₁.2.2⟩)
          hg1_one (by simpa [hg1_eq] using hm_supp y₂ hy₂) (by simpa [hg1_eq] using hz₁))
    rcases Set.Subsingleton.eq_empty_or_singleton hm_sub with hemp | ⟨b₁, hb₁⟩
    · exact absurd hemp (Set.nonempty_iff_ne_empty.1 ⟨x_m, hx_m⟩)
    rcases Set.Subsingleton.eq_empty_or_singleton hr_subsingleton with hemp | ⟨b₂, hb₂⟩
    · have ha0 : astar = 0 := by
        have h0 := Measure.measure_compl_support (μ := (rstar : Measure HalfI))
        rw [hemp, Set.compl_empty] at h0
        have hmr : (rstar.mass : ℝ) = 0 := by
          rw [← ENNReal.coe_toReal, FiniteMeasure.ennreal_mass, h0, ENNReal.toReal_zero]
        linarith [hstar.2.2.1]
      exact gap_nonneg_of_pair_support h3 (by rw [sawinFeasible_def]; exact hstar)
        (a₁ := ⟨0, le_rfl, by norm_num⟩) (a₂ := b₁) (by norm_num) b₁.2.1
        (fun x hx ↦ by rw [hb₁] at hx; exact Or.inr hx)
        (fun x hx ↦ by rw [hemp] at hx; exact hx.elim)
        (fun _ x hx ↦ by rw [hemp] at hx; exact hx.elim)
    · have h12_eq : b₁ = b₂ := by
        have hx1 := hm_supp b₁ (by rw [hb₁]; rfl)
        have hx2 := hr_supp b₂ (by rw [hb₂]; rfl)
        have hgx1 := hr_ge b₁; have hgx2 := hm_ge b₂
        have hlam0 : lamR = 0 := by linarith
        rw [hlam0] at hx2 hgx1
        have hb1_g2 : g2 (b₁ : ℝ) = 0 := by dsimp [g2, H0]; linarith
        have hb2_g2 : g2 (b₂ : ℝ) = 0 := by dsimp [g2, H0]; rw [hlam0]; exact hx2
        rcases lt_trichotomy (b₁ : ℝ) (b₂ : ℝ) with hlt | heq | hgt
        · exact False.elim (hg2_sub hlt hb1_g2 hb2_g2)
        · exact Subtype.ext heq
        · exact False.elim (hg2_sub hgt hb2_g2 hb1_g2)
      subst h12_eq
      exact gap_nonneg_of_pair_support h3 (by rw [sawinFeasible_def]; exact hstar)
        (a₁ := ⟨0, le_rfl, by norm_num⟩) (a₂ := b₁) (by norm_num) b₁.2.1
        (fun x hx ↦ by rw [hb₁] at hx; exact Or.inr hx)
        (fun x hx ↦ by rw [hb₂] at hx; exact Or.inr hx)
        (fun _ x hx ↦ by rw [hb₂] at hx; exact hx)
  have hα_pos : 0 < α := lt_of_le_of_ne hα₀ (Ne.symm hα_zero)
  by_cases hhigh : ∃ x₀ ∈ (mstar : Measure HalfI).support, (1 / 4 : ℝ) ≤ (x₀ : ℝ)
  · obtain ⟨x₀, hx₀, hx₀_ge⟩ := hhigh
    have hlamR_neg : lamR ≤ -α := by
      have h1 := hm_supp x₀ hx₀
      have h2 := hr_ge x₀
      have hM : minHalfBinEntropy (2 * (x₀ : ℝ)) = 1 := by
        rw [minHalfBinEntropy_def, min_eq_right (by linarith), show (1 / 2 : ℝ) = 2⁻¹ by norm_num,
          binEntropy₂_two_inv]
      rw [hM] at h1; linarith
    let h1 : ℝ → ℝ := fun q ↦ H0 q + α - C0
    have hh1_cont : ContinuousOn h1 (Set.Icc (1 / 4) 1) :=
      (((continuousOn_sawinF α μstar).mono (Set.Icc_subset_Icc_left (by norm_num))).add
        (continuous_const.mul continuous_id).continuousOn |>.add continuousOn_const).sub
        continuousOn_const
    have hh1_d1 : ∀ q ∈ Set.Ioo (1 / 4 : ℝ) 1,
        HasDerivAt h1 (sawinFDeriv α μstar q + lamC) q := fun q hq ↦ by
      have hq01 : q ∈ Set.Ioo (0 : ℝ) 1 := ⟨(by norm_num : (0 : ℝ) < 1 / 4).trans hq.1, hq.2⟩
      exact ((((hasDerivAt_sawinF μstar hq01).add
        ((hasDerivAt_id q).const_mul lamC)).add_const α).sub_const C0).congr_deriv (by simp)
    have hh1_d2 : ∀ q ∈ Set.Ioo (1 / 4 : ℝ) 1,
        HasDerivAt (fun t ↦ sawinFDeriv α μstar t + lamC) (sawinFDeriv2 α μstar q) q :=
      fun q hq ↦ (hasDerivAt_sawinFDeriv μstar
        ⟨(by norm_num : (0 : ℝ) < 1 / 4).trans hq.1, hq.2⟩).add_const lamC
    have hh1_one : 0 ≤ h1 1 := by
      have hF1 : sawinF α μstar 1 = 0 := by
        rw [sawinF_def]; simp [sawinIndepArg_one_right, binEntropy₂_one]
      have : h1 1 = (lamR + lamC - C0) + (α - lamR) := by dsimp [h1, H0]; rw [hF1]; ring
      linarith
    have hh1_anti : StrictAntiOn (fun q ↦ q * (1 - q) * sawinFDeriv2 α μstar q)
        (Set.Ioo (1 / 4 : ℝ) 1) :=
      hg2_anti.mono fun q hq ↦ ⟨(by norm_num : (0 : ℝ) < 1 / 4).trans hq.1, hq.2⟩
    have hh1_ge : ∀ q ∈ Set.Icc (1 / 4 : ℝ) (1 / 2), 0 ≤ h1 q := fun q hq ↦ by
      have hM : minHalfBinEntropy (2 * q) = 1 := by
        rw [minHalfBinEntropy_def, min_eq_right (by linarith [hq.1]),
          show (1 / 2 : ℝ) = 2⁻¹ by norm_num, binEntropy₂_two_inv]
      have hm := hm_ge ⟨q, (by norm_num : (0 : ℝ) ≤ 1 / 4).trans hq.1, hq.2⟩
      dsimp only [h1, H0] at hm ⊢; rw [hM, mul_one] at hm; exact hm
    have hm_high_sub : ∀ {y₁ y₂ : HalfI}, 1 / 4 ≤ (y₁ : ℝ) → (y₁ : ℝ) < (y₂ : ℝ) →
        y₁ ∈ (mstar : Measure HalfI).support → y₂ ∈ (mstar : Measure HalfI).support → False :=
      fun {y₁ y₂} hy₁ hlt hz₁ hz₂ ↦ by
        have hM1 : minHalfBinEntropy (2 * (y₁ : ℝ)) = 1 := by
          rw [minHalfBinEntropy_def, min_eq_right (by linarith),
            show (1 / 2 : ℝ) = 2⁻¹ by norm_num, binEntropy₂_two_inv]
        have hM2 : minHalfBinEntropy (2 * (y₂ : ℝ)) = 1 := by
          rw [minHalfBinEntropy_def, min_eq_right (by linarith),
            show (1 / 2 : ℝ) = 2⁻¹ by norm_num, binEntropy₂_two_inv]
        have hz1' : h1 (y₁ : ℝ) = 0 := by
          have := hm_supp y₁ hz₁; dsimp only [h1, H0] at this ⊢
          rw [hM1, mul_one] at this; exact this
        have hz2' : h1 (y₂ : ℝ) = 0 := by
          have := hm_supp y₂ hz₂; dsimp only [h1, H0] at this ⊢
          rw [hM2, mul_one] at this; exact this
        exact atMostOneZero_lt_right hh1_cont hh1_d1 hh1_d2
          (fun q hq ↦ mul_pos ((by norm_num : (0 : ℝ) < 1 / 4).trans hq.1) (sub_pos.2 hq.2))
          hh1_anti hy₁ hlt (y₂.2.2.trans_lt (by norm_num))
          (fun x hx ↦ hh1_ge x ⟨hx.1, hx.2.trans y₂.2.2⟩) hh1_one hz1' hz2'
    have hx₀_unique : ∀ x ∈ (mstar : Measure HalfI).support, 1 / 4 ≤ (x : ℝ) → x = x₀ :=
      fun x hx hx_ge ↦ by
        rcases lt_trichotomy (x : ℝ) (x₀ : ℝ) with hlt | heq | hgt
        · exact False.elim (hm_high_sub hx_ge hlt hx hx₀)
        · exact Subtype.ext heq
        · exact False.elim (hm_high_sub hx₀_ge hgt hx₀ hx)
    have hr_unique : ∀ y ∈ (rstar : Measure HalfI).support, y = x₀ := fun y hy ↦ by
      have h1_y := hr_supp y hy
      have h2_y := hm_ge y
      have hM_le1 : minHalfBinEntropy (2 * (y : ℝ)) ≤ 1 := by
        rw [minHalfBinEntropy_def]; exact binEntropy₂_le_one _
      have hlamR_eq : lamR = -α := by
        have hM_nonneg : 0 ≤ minHalfBinEntropy (2 * (y : ℝ)) :=
          minHalfBinEntropy_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) y.2.1)
        have hαm : α * minHalfBinEntropy (2 * (y : ℝ)) ≤ α :=
          mul_le_of_le_one_right hα₀ hM_le1
        linarith
      have hx₀_g2 : g2 (x₀ : ℝ) = 0 := by
        have hm0 := hm_supp x₀ hx₀
        have hr0 := hr_ge x₀
        have hM0 : minHalfBinEntropy (2 * (x₀ : ℝ)) = 1 := by
          rw [minHalfBinEntropy_def, min_eq_right (by linarith),
            show (1 / 2 : ℝ) = 2⁻¹ by norm_num, binEntropy₂_two_inv]
        dsimp only [g2, H0] at hm0 hr0 ⊢; rw [hM0, mul_one] at hm0; linarith
      exact hg2_zero_sub h1_y hx₀_g2
    set m_lo : Set HalfI := {x ∈ (mstar : Measure HalfI).support | (x : ℝ) < 1 / 4}
    have hm_lo_sub : m_lo.Subsingleton := fun y₁ hy₁ y₂ hy₂ ↦ by
      rcases lt_trichotomy (y₁ : ℝ) (y₂ : ℝ) with hlt | heq | hgt
      · exact absurd (hm_supp y₂ hy₂.1)
          (fun hz₂ ↦ hg1_quarter_sub hlt hy₂.2 (hm_supp y₁ hy₁.1) hz₂)
      · exact Subtype.ext heq
      · exact absurd (hm_supp y₁ hy₁.1)
          (fun hz₁ ↦ hg1_quarter_sub hgt hy₁.2 (hm_supp y₂ hy₂.1) hz₁)
    rcases Set.Subsingleton.eq_empty_or_singleton hm_lo_sub with hemp | ⟨z₁, hz₁_eq⟩
    · have hm_supp_x0 : (mstar : Measure HalfI).support ⊆
          ({(⟨0, le_rfl, by norm_num⟩ : HalfI), x₀} : Set HalfI) := fun x hx ↦ by
        by_cases hlt : (x : ℝ) < 1 / 4
        · have hx_mem : x ∈ m_lo := ⟨hx, hlt⟩
          rw [hemp] at hx_mem; exact hx_mem.elim
        · push Not at hlt
          exact Or.inr (hx₀_unique x hx hlt)
      exact gap_nonneg_of_pair_support h3 (by rw [sawinFeasible_def]; exact hstar)
        (a₁ := (⟨0, le_rfl, by norm_num⟩ : HalfI)) (a₂ := x₀) (by norm_num) x₀.2.1 hm_supp_x0
        (fun y hy ↦ Or.inr (hr_unique y hy)) (fun _ y hy ↦ hr_unique y hy)
    · have hz₁_mem : z₁ ∈ m_lo := by rw [hz₁_eq]; rfl
      have hz₁_q : (z₁ : ℝ) ≤ 1 / 4 := hz₁_mem.2.le
      have hz₁_le : (z₁ : ℝ) ≤ (x₀ : ℝ) := hz₁_q.trans hx₀_ge
      have hm_supp_pair : (mstar : Measure HalfI).support ⊆ ({z₁, x₀} : Set HalfI) :=
        fun x hx ↦ by
          by_cases hlt : (x : ℝ) < 1 / 4
          · have hx_mem : x ∈ m_lo := ⟨hx, hlt⟩
            rw [hz₁_eq, Set.mem_singleton_iff] at hx_mem
            exact Or.inl hx_mem
          · push Not at hlt
            exact Or.inr (hx₀_unique x hx hlt)
      exact gap_nonneg_of_pair_support h3 (by rw [sawinFeasible_def]; exact hstar)
        (a₁ := z₁) (a₂ := x₀) hz₁_q hz₁_le hm_supp_pair (fun y hy ↦ Or.inr (hr_unique y hy))
        (fun _ y hy ↦ hr_unique y hy)
  · push Not at hhigh
    have hm_sub : (mstar : Measure HalfI).support.Subsingleton := fun y₁ hy₁ y₂ hy₂ ↦ by
      rcases lt_trichotomy (y₁ : ℝ) (y₂ : ℝ) with hlt | heq | hgt
      · exact absurd (hm_supp y₂ hy₂)
          (fun hz₂ ↦ hg1_quarter_sub hlt (hhigh y₂ hy₂) (hm_supp y₁ hy₁) hz₂)
      · exact Subtype.ext heq
      · exact absurd (hm_supp y₁ hy₁)
          (fun hz₁ ↦ hg1_quarter_sub hgt (hhigh y₁ hy₁) (hm_supp y₂ hy₂) hz₁)
    have hm_supp_x : (mstar : Measure HalfI).support ⊆ ({x_m} : Set HalfI) :=
      fun x hx ↦ hm_sub hx hx_m
    have hx_m_q : (x_m : ℝ) ≤ 1 / 4 := (hhigh x_m hx_m).le
    rcases Set.Subsingleton.eq_empty_or_singleton hr_subsingleton with hemp | ⟨y_r, hy_r_eq⟩
    · exact gap_nonneg_of_pair_support h3 (by rw [sawinFeasible_def]; exact hstar)
        (a₁ := x_m) (a₂ := x_m) hx_m_q le_rfl (fun x hx ↦ Or.inl (hm_supp_x hx))
        (fun y hy ↦ by rw [hemp] at hy; exact hy.elim) (fun hne ↦ absurd rfl hne)
    · have hy_r_mem : y_r ∈ (rstar : Measure HalfI).support := by rw [hy_r_eq]; rfl
      have hxm_le_yr : (x_m : ℝ) ≤ (y_r : ℝ) := by
        by_cases hy_q : 1 / 4 ≤ (y_r : ℝ)
        · exact hx_m_q.trans hy_q
        · push Not at hy_q
          have hm0 := hm_supp x_m hx_m
          have hr0 := hr_ge x_m
          have hr1 := hr_supp y_r hy_r_mem
          have hm1 := hm_ge y_r
          have hM_le : minHalfBinEntropy (2 * (x_m : ℝ)) ≤ minHalfBinEntropy (2 * (y_r : ℝ)) := by
            nlinarith [hα_pos]
          have hxm2_le : 2 * (x_m : ℝ) ≤ 2 * (y_r : ℝ) := by
            by_contra hlt
            push Not at hlt
            have hltM := minHalfBinEntropy_strictMonoOn
              ⟨by linarith [y_r.2.1], by linarith⟩
              ⟨by linarith [x_m.2.1], by linarith [hhigh x_m hx_m]⟩ hlt
            linarith
          linarith
      exact gap_nonneg_of_pair_support h3 (by rw [sawinFeasible_def]; exact hstar)
        (a₁ := x_m) (a₂ := y_r) hx_m_q hxm_le_yr (fun x hx ↦ Or.inl (hm_supp_x hx))
        (fun y hy ↦ by rw [hy_r_eq] at hy; exact Or.inr hy)
        (fun _ y hy ↦ by rw [hy_r_eq] at hy; exact hy)

theorem discreteSawinInequality_of_threePoint.{u} {α c : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hαw : (1 - α)⁻¹ ≤ 1044 / 1000)
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 39 / 100) (h3 : ThreePointSawinBound α c) :
    DiscreteSawinInequality.{u} α c := by
  rw [discreteSawinInequality_iff]
  intro ι _ w p r hw₀ hw₁ hp hr hmarg hexp
  rcases eq_or_lt_of_le hc₀ with rfl | hc_pos
  · have hzero : ∀ i, w i = 0 ∨ p i = 0 := fun i ↦ by
      have hterm : 0 ≤ w i * p i := mul_nonneg (hw₀ i) (hp i).1
      have hle : w i * p i ≤ ∑ j, w j * p j :=
        Finset.single_le_sum (fun j _ ↦ mul_nonneg (hw₀ j) (hp j).1) (Finset.mem_univ i)
      exact mul_eq_zero.1 (le_antisymm (hle.trans hexp) hterm)
    have hp0_sum : (Finset.univ.filter fun i ↦ p i = 0).sum w = 1 := by
      have hsplit : (Finset.univ.filter fun i ↦ p i = 0).sum w +
          (Finset.univ.filter fun i ↦ p i ≠ 0).sum w = ∑ i, w i :=
        Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ p i = 0) w
      have hne0 : (Finset.univ.filter fun i ↦ p i ≠ 0).sum w = 0 :=
        Finset.sum_eq_zero fun i hi ↦ (hzero i).resolve_right (Finset.mem_filter.1 hi).2
      linarith
    have hr0_sum : (Finset.univ.filter fun i ↦ r i = 0).sum w = 1 := by
      rw [← hmarg 0]; exact hp0_sum
    have hzero_r : ∀ i, w i = 0 ∨ r i = 0 := fun i ↦ by
      by_cases hri : r i = 0
      · exact Or.inr hri
      · left
        have hne_sum : (Finset.univ.filter fun j ↦ r j ≠ 0).sum w = 0 := by
          have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ r j = 0) w
          rw [hr0_sum, hw₁] at hsplit; linarith
        exact le_antisymm ((Finset.single_le_sum (fun j _ ↦ hw₀ j)
          (Finset.mem_filter.2 ⟨Finset.mem_univ i, hri⟩)).trans hne_sum.le) (hw₀ i)
    rw [discreteSawinGap_def]
    have hs1 : ∑ i : ι, ∑ j : ι, w i * w j * binEntropy₂ (sawinIndepArg (p i) (p j)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        rcases hzero i with hwi | hpi <;> rcases hzero j with hwj | hpj <;> simp [*]
    have hs2 : ∑ i : ι, w i * binEntropy₂ (sawinDepArg (p i) (r i)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rcases hzero i with hwi | hpi
        · simp [hwi]
        rcases hzero_r i with hwi | hri
        · simp [hwi]
        have hdep0 : sawinDepArg (0 : ℝ) 0 = 0 := by rw [sawinDepArg_def]; norm_num
        simp [hpi, hri, hdep0]
    have hs3 : ∑ i : ι, w i * binEntropy₂ (p i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rcases hzero i with hwi | hpi <;> simp [*]
    rw [hs1, hs2, hs3]; norm_num
  obtain ⟨n, w', p', r', hw'₀, hw'₁, hp', hr', hmarg', hexp', hgap'⟩ :=
    reduction_to_no_half_one hα₀ hα₁ hαw w p r hw₀ hw₁ hp hr hmarg (hexp.trans hc₁)
  obtain ⟨m₀, r₀, a, ha₀, _, hm_mass, hr_mass, hexp_m, hle_gap⟩ :=
    quantile_coupling_lower_bound hα₀ hc₁ w' p' r' hw'₀ hw'₁ hp' hr' hmarg'
      (hexp'.symm ▸ hexp)
  have hm_fe : (m₀, r₀, a) ∈ sawinFeasible c := by
    rw [sawinFeasible_def]; exact ⟨ha₀, hm_mass, hr_mass, hexp_m⟩
  obtain ⟨pstar, hpstar_mem, hpstar_min⟩ := (isCompact_sawinFeasible c).exists_isMinOn
    ⟨(diracHalf halfZero, (0 : FiniteMeasure HalfI), (0 : ℝ)), deltaZero_mem_sawinFeasible hc₀⟩
    (continuous_sawinPhi α).continuousOn
  have hphi_nn : 0 ≤ sawinPhi α pstar.1 pstar.2.1 :=
    sawinPhi_nonneg_of_threePoint hα₀ hα₁ hc_pos hc₁ h3 hpstar_mem hpstar_min
  have hphi_le : sawinPhi α pstar.1 pstar.2.1 ≤ sawinPhi α m₀ r₀ := hpstar_min hm_fe
  simp_rw [sawinPhi_def] at hphi_nn hphi_le
  exact (hphi_nn.trans (hphi_le.trans hle_gap)).trans hgap'

end SupportSizeReduction

end Papers.arxiv_2212_12500
