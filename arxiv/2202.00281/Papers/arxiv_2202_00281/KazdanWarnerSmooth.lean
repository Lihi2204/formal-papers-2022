/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Urs Frauenfelder, "The Gradient flow
   equation of Rabinowitz action functional in a symplectization", arXiv:2202.00281,
   https://arxiv.org/abs/2202.00281. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Filter.Defs

import Papers.arxiv_2202_00281.KazdanWarner

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Unconditional `H¹(ℝ) ∩ C_0(ℝ)` Smooth Kazdan–Warner Existence and Uniqueness

Extends Section 3 of Urs Frauenfelder, *"The Gradient flow equation of Rabinowitz action
functional in a symplectization"* (`arXiv:2202.00281`) from `b ∈ L¹(ℝ) ∩ L²(ℝ)` to all
nonnegative smooth functions `b ∈ C^∞(ℝ) ∩ L¹(ℝ)` without requiring `b ∈ L²(ℝ)`.

Since narrow smooth `L¹(ℝ)` spikes need not belong to `L²(ℝ)`, a solution of
`∂_s^2 ρ = 1 - e^{-ρ} - b` need not lie in `W^{2,2}(ℝ)`, yet it always exists uniquely in
`C^∞(ℝ) ∩ H¹(ℝ) ∩ C_0(ℝ)` via compactly supported cutoffs `b_n = χ_n b ∈ C_c^∞(ℝ)` and
uniform `H¹(ℝ)` energy bounds.

## Main declarations

* `Papers.arxiv_2202_00281.kazdanWarner_smooth_unique`
* `Papers.arxiv_2202_00281.kazdanWarner_smooth_nonneg`
* `Papers.arxiv_2202_00281.existsUnique_kazdanWarner_smooth`
* `Papers.arxiv_2202_00281.memLp_of_kazdanWarner_smooth`
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory RealLineElliptic Set TauCeti
  TopologicalSpace intervalIntegral
open scoped BoundedContinuousFunction ContDiff Distributions ENNReal
  InnerProductSpace Interval NNReal Topology

namespace Papers.arxiv_2202_00281

local instance instFactOneLeTwoKWS : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

/-! ### Maximum principle uniqueness and nonnegativity for smooth `C_0(ℝ)` solutions -/

private lemma smooth_second_deriv_nonneg_of_isLocalMin {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {s₀ : ℝ} (hmin : IsLocalMin f s₀) : 0 ≤ iteratedDeriv 2 f s₀ := by
  by_contra hlt
  push Not at hlt
  have hd0 : deriv f s₀ = 0 := hmin.deriv_eq_zero
  have hf2_cont : Continuous (iteratedDeriv 2 f) := hf.continuous_iteratedDeriv 2 le_rfl
  obtain ⟨δ, hδ, hneg⟩ := Metric.eventually_nhds_iff.mp
    (hf2_cont.continuousAt.eventually (Iio_mem_nhds hlt))
  obtain ⟨ε, hε, hmin_ball⟩ := Metric.eventually_nhds_iff.mp hmin
  let r : ℝ := min (δ / 2) (ε / 2)
  have hr : 0 < r := lt_min (half_pos hδ) (half_pos hε)
  have hf1_diff : Differentiable ℝ (deriv f) := by
    simpa only [iteratedDeriv_one] using hf.differentiable_iteratedDeriv 1 (by norm_num)
  have hf0_diff : Differentiable ℝ f := (hf.of_le one_le_two).differentiable one_ne_zero
  have hderiv_neg : ∀ t ∈ Ioc s₀ (s₀ + r), deriv f t < 0 := fun t ht ↦ by
    obtain ⟨c, hc, hceq⟩ := exists_deriv_eq_slope (deriv f) ht.1
      hf1_diff.continuous.continuousOn hf1_diff.differentiableOn
    have hc_ball : dist c s₀ < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc.1)]
      linarith [hc.2, ht.2, min_le_left (δ / 2) (ε / 2)]
    have hc_neg : deriv (deriv f) c < 0 := by
      have h2 : deriv (deriv f) c = iteratedDeriv 2 f c := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
      rw [h2]
      exact hneg hc_ball
    rw [hd0, sub_zero] at hceq
    have hmul : deriv f t = deriv (deriv f) c * (t - s₀) :=
      (div_eq_iff (sub_ne_zero.mpr ht.1.ne')).mp hceq.symm
    nlinarith [sub_pos.mpr ht.1]
  obtain ⟨c, hc, hceq⟩ := exists_deriv_eq_slope f (by linarith : s₀ < s₀ + r)
    hf0_diff.continuous.continuousOn hf0_diff.differentiableOn
  have hc_lt : deriv f c < 0 := hderiv_neg c ⟨hc.1, hc.2.le⟩
  have hle_min : f s₀ ≤ f (s₀ + r) := hmin_ball (by
    rw [Real.dist_eq, abs_of_pos (by linarith)]
    linarith [min_le_right (δ / 2) (ε / 2)])
  have hmul : f (s₀ + r) - f s₀ = deriv f c * ((s₀ + r) - s₀) :=
    (div_eq_iff (by linarith : (s₀ + r) - s₀ ≠ 0)).mp hceq.symm
  nlinarith

private lemma smooth_second_deriv_nonpos_of_isLocalMax {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {s₀ : ℝ} (hmax : IsLocalMax f s₀) : iteratedDeriv 2 f s₀ ≤ 0 := by
  have hmin : IsLocalMin (fun x ↦ -f x) s₀ := hmax.neg
  have h2 : iteratedDeriv 2 (fun x ↦ -f x) s₀ = -iteratedDeriv 2 f s₀ :=
    iteratedDeriv_neg 2 f s₀
  have hnn := smooth_second_deriv_nonneg_of_isLocalMin hf.neg hmin
  linarith

private lemma smooth_exists_global_min_of_tendsto_zero {f : ℝ → ℝ} (hf : Continuous f)
    (htop : Tendsto f atTop (𝓝 0)) (hbot : Tendsto f atBot (𝓝 0))
    {s₁ : ℝ} (hs₁ : f s₁ < 0) :
    ∃ s₀ : ℝ, f s₀ < 0 ∧ ∀ x : ℝ, f s₀ ≤ f x := by
  have hpos : 0 < -f s₁ / 2 := by linarith
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (htop.eventually (Metric.ball_mem_nhds 0 hpos))
  obtain ⟨R₂, hR₂⟩ := eventually_atBot.mp (hbot.eventually (Metric.ball_mem_nhds 0 hpos))
  let R : ℝ := max (max (|s₁| + 1) R₁) (-R₂ + 1)
  have hs₁_mem : s₁ ∈ Icc (-R) R := by
    rw [mem_Icc, ← abs_le]
    exact (le_add_of_nonneg_right zero_le_one).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨s₀, hs₀_mem, hs₀_min⟩ := isCompact_Icc.exists_isMinOn
    ⟨s₁, hs₁_mem⟩ hf.continuousOn
  have hs₀_le : f s₀ ≤ f s₁ := hs₀_min hs₁_mem
  refine ⟨s₀, hs₀_le.trans_lt hs₁, fun x ↦ ?_⟩
  by_cases hx : x ∈ Icc (-R) R
  · exact hs₀_min hx
  · have habs : R < |x| := not_le.mp (fun hle ↦ hx (mem_Icc.mpr (abs_le.mp hle)))
    rcases le_abs.mp habs.le with hge | hle
    · have hb := hR₁ x (((le_max_right _ _).trans (le_max_left _ _)).trans hge)
      rw [Real.dist_eq, sub_zero, abs_lt] at hb
      linarith [hs₀_le, hb.1]
    · have hb := hR₂ x (by linarith [le_max_right (max (|s₁| + 1) R₁) (-R₂ + 1)])
      rw [Real.dist_eq, sub_zero, abs_lt] at hb
      linarith [hs₀_le, hb.1]

private lemma smooth_exists_global_max_of_tendsto_zero {f : ℝ → ℝ} (hf : Continuous f)
    (htop : Tendsto f atTop (𝓝 0)) (hbot : Tendsto f atBot (𝓝 0))
    {s₁ : ℝ} (hs₁ : 0 < f s₁) :
    ∃ s₀ : ℝ, 0 < f s₀ ∧ ∀ x : ℝ, f x ≤ f s₀ := by
  have htop' : Tendsto (fun x ↦ -f x) atTop (𝓝 0) := by simpa using htop.neg
  have hbot' : Tendsto (fun x ↦ -f x) atBot (𝓝 0) := by simpa using hbot.neg
  obtain ⟨s₀, hneg, hmin⟩ := smooth_exists_global_min_of_tendsto_zero hf.neg htop' hbot'
    (by dsimp; linarith)
  exact ⟨s₀, by dsimp at hneg; linarith, fun x ↦ by have hx := hmin x; dsimp at hx; linarith⟩

/-- Uniqueness among classical `C²(ℝ) ∩ C_0(ℝ)` solutions of `∂_s^2 ρ = 1 - e^{-ρ} - b`
via the maximum principle. -/
theorem kazdanWarner_smooth_unique {b ρ₁ ρ₂ : ℝ → ℝ}
    (h1 : ContDiff ℝ 2 ρ₁) (h2 : ContDiff ℝ 2 ρ₂)
    (hode1 : ∀ s : ℝ, iteratedDeriv 2 ρ₁ s = 1 - Real.exp (-ρ₁ s) - b s)
    (hode2 : ∀ s : ℝ, iteratedDeriv 2 ρ₂ s = 1 - Real.exp (-ρ₂ s) - b s)
    (htop1 : Tendsto ρ₁ atTop (𝓝 0)) (hbot1 : Tendsto ρ₁ atBot (𝓝 0))
    (htop2 : Tendsto ρ₂ atTop (𝓝 0)) (hbot2 : Tendsto ρ₂ atBot (𝓝 0)) :
    ρ₁ = ρ₂ := by
  let w : ℝ → ℝ := fun s ↦ ρ₁ s - ρ₂ s
  have hw_c2 : ContDiff ℝ 2 w := h1.sub h2
  have hw_top : Tendsto w atTop (𝓝 0) := by
    simpa only [sub_zero] using htop1.sub htop2
  have hw_bot : Tendsto w atBot (𝓝 0) := by
    simpa only [sub_zero] using hbot1.sub hbot2
  have hw_ode : ∀ s : ℝ, iteratedDeriv 2 w s = Real.exp (-ρ₂ s) - Real.exp (-ρ₁ s) := fun s ↦ by
    change iteratedDeriv 2 (ρ₁ - ρ₂) s = _
    rw [iteratedDeriv_sub (h1.contDiffAt.of_le le_rfl) (h2.contDiffAt.of_le le_rfl),
      hode1 s, hode2 s]
    ring
  have hw_le0 : ∀ s : ℝ, w s ≤ 0 := fun s ↦ by
    by_contra hgt
    push Not at hgt
    obtain ⟨s₀, hs₀_pos, hmax_all⟩ := smooth_exists_global_max_of_tendsto_zero hw_c2.continuous
      hw_top hw_bot hgt
    have hmax : IsLocalMax w s₀ := Filter.Eventually.of_forall hmax_all
    have h2_nonpos := smooth_second_deriv_nonpos_of_isLocalMax hw_c2 hmax
    have hlt : ρ₂ s₀ < ρ₁ s₀ := by dsimp [w] at hs₀_pos; linarith
    have hexp : Real.exp (-ρ₁ s₀) < Real.exp (-ρ₂ s₀) := Real.exp_lt_exp.mpr (by linarith)
    linarith [hw_ode s₀]
  have hw_ge0 : ∀ s : ℝ, 0 ≤ w s := fun s ↦ by
    by_contra hlt
    push Not at hlt
    obtain ⟨s₀, hs₀_neg, hmin_all⟩ := smooth_exists_global_min_of_tendsto_zero hw_c2.continuous
      hw_top hw_bot hlt
    have hmin : IsLocalMin w s₀ := Filter.Eventually.of_forall hmin_all
    have h2_nonneg := smooth_second_deriv_nonneg_of_isLocalMin hw_c2 hmin
    have hgt : ρ₁ s₀ < ρ₂ s₀ := by dsimp [w] at hs₀_neg; linarith
    have hexp : Real.exp (-ρ₂ s₀) < Real.exp (-ρ₁ s₀) := Real.exp_lt_exp.mpr (by linarith)
    linarith [hw_ode s₀]
  ext s
  have hle := hw_le0 s
  have hge := hw_ge0 s
  dsimp [w] at hle hge
  linarith

/-- Nonnegativity of any `C²(ℝ) ∩ C_0(ℝ)` solution of `∂_s^2 ρ = 1 - e^{-ρ} - b` when
`b ≥ 0`. -/
theorem kazdanWarner_smooth_nonneg {b ρ : ℝ → ℝ} (hb_nonneg : ∀ s : ℝ, 0 ≤ b s)
    (hρ : ContDiff ℝ 2 ρ)
    (hode : ∀ s : ℝ, iteratedDeriv 2 ρ s = 1 - Real.exp (-ρ s) - b s)
    (htop : Tendsto ρ atTop (𝓝 0)) (hbot : Tendsto ρ atBot (𝓝 0)) (s : ℝ) :
    0 ≤ ρ s := by
  by_contra hlt
  push Not at hlt
  obtain ⟨s₀, hs₀_neg, hmin_all⟩ := smooth_exists_global_min_of_tendsto_zero hρ.continuous
    htop hbot hlt
  have hmin : IsLocalMin ρ s₀ := Filter.Eventually.of_forall hmin_all
  have h2_nonneg := smooth_second_deriv_nonneg_of_isLocalMin hρ hmin
  have hexp : 1 < Real.exp (-ρ s₀) := Real.one_lt_exp_iff.mpr (by linarith)
  linarith [hode s₀, hb_nonneg s₀]

/-! ### Compactly supported cutoffs and uniform `H¹(ℝ)` bounds -/

private lemma smooth_linear_le_secant {κ x : ℝ} (hκ : 0 < κ) (hx0 : 0 ≤ x) (hxκ : x ≤ κ) :
    x ≤ (κ / (1 - Real.exp (-κ))) * (1 - Real.exp (-x)) := by
  have hden : 0 < 1 - Real.exp (-κ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  rw [div_mul_eq_mul_div, le_div_iff₀ hden]
  let g : ℝ → ℝ := fun t ↦ (1 - Real.exp (-κ)) * t - κ * (1 - Real.exp (-t))
  have hg_diff : Differentiable ℝ g := by fun_prop
  have hdg_eq : deriv g = fun u ↦ (1 - Real.exp (-κ)) - κ * Real.exp (-u) := by
    ext u
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 - Real.exp (-κ)) * t) (1 - Real.exp (-κ)) u := by
      simpa using (hasDerivAt_id u).const_mul (1 - Real.exp (-κ))
    have h2 : HasDerivAt (fun t : ℝ ↦ κ * (1 - Real.exp (-t))) (κ * Real.exp (-u)) u := by
      have he : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-u)) u := by
        simpa [Function.comp_def] using (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).neg
      simpa using (he.const_sub 1).const_mul κ
    exact (h1.sub h2).deriv
  have hdg_diff : Differentiable ℝ (deriv g) := by rw [hdg_eq]; fun_prop
  have hddg_pos : ∀ u : ℝ, 0 < deriv (deriv g) u := fun u ↦ by
    rw [hdg_eq]
    have he : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-u)) u := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).neg
    have h := (he.const_mul κ).const_sub (1 - Real.exp (-κ))
    have hder : deriv (fun x ↦ (1 - Real.exp (-κ)) - κ * Real.exp (-x)) u = κ * Real.exp (-u) := by
      simpa using h.deriv
    rw [hder]
    positivity
  have hg0 : g 0 = 0 := by simp [g]
  have hgκ : g κ = 0 := by simp [g]; ring
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp
  rcases eq_or_lt_of_le hxκ with rfl | hx_lt
  · dsimp [g] at hgκ; linarith
  by_contra hgt
  push Not at hgt
  have hgx_pos : 0 < g x := by dsimp [g]; linarith
  obtain ⟨c₁, hc₁, hceq₁⟩ := exists_deriv_eq_slope g hx_pos
    hg_diff.continuous.continuousOn hg_diff.differentiableOn
  obtain ⟨c₂, hc₂, hceq₂⟩ := exists_deriv_eq_slope g hx_lt
    hg_diff.continuous.continuousOn hg_diff.differentiableOn
  have hc₁_pos : 0 < deriv g c₁ := by
    rw [hceq₁, hg0, sub_zero, sub_zero]
    exact div_pos hgx_pos hx_pos
  have hc₂_neg : deriv g c₂ < 0 := by
    rw [hceq₂, hgκ, zero_sub]
    exact div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hx_lt)
  have hc₁_lt_c₂ : c₁ < c₂ := hc₁.2.trans hc₂.1
  obtain ⟨c₃, _, hceq₃⟩ := exists_deriv_eq_slope (deriv g) hc₁_lt_c₂
    hdg_diff.continuous.continuousOn hdg_diff.differentiableOn
  have hc₃_neg : deriv (deriv g) c₃ < 0 := by
    rw [hceq₃]
    exact div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hc₁_lt_c₂)
  linarith [hddg_pos c₃]

private def kwCutoff (n : ℕ) (s : ℝ) : ℝ :=
  Real.smoothTransition (2 - s / ((n : ℝ) + 1)) *
    Real.smoothTransition (2 + s / ((n : ℝ) + 1))

private lemma contDiff_kwCutoff (n : ℕ) : ContDiff ℝ ∞ (kwCutoff n) := by
  unfold kwCutoff
  have h1 : ContDiff ℝ ∞ (fun s : ℝ ↦ 2 - s / ((n : ℝ) + 1)) :=
    contDiff_const.sub (contDiff_id.div_const _)
  have h2 : ContDiff ℝ ∞ (fun s : ℝ ↦ 2 + s / ((n : ℝ) + 1)) :=
    contDiff_const.add (contDiff_id.div_const _)
  exact (Real.smoothTransition.contDiff.comp h1).mul (Real.smoothTransition.contDiff.comp h2)

private lemma kwCutoff_nonneg (n : ℕ) (s : ℝ) : 0 ≤ kwCutoff n s :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private lemma kwCutoff_le_one (n : ℕ) (s : ℝ) : kwCutoff n s ≤ 1 := by
  have h1 := Real.smoothTransition.le_one (2 - s / ((n : ℝ) + 1))
  have h2 := Real.smoothTransition.le_one (2 + s / ((n : ℝ) + 1))
  exact (mul_le_mul_of_nonneg_left h2 (Real.smoothTransition.nonneg _)).trans (by simpa using h1)

private lemma kwCutoff_eq_one_of_abs_le (n : ℕ) {s : ℝ} (hs : |s| ≤ (n : ℝ) + 1) :
    kwCutoff n s = 1 := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have habs := abs_le.mp hs
  have hle1 : s / ((n : ℝ) + 1) ≤ 1 := (div_le_one hn).mpr habs.2
  have hge1 : -1 ≤ s / ((n : ℝ) + 1) := by
    rw [le_div_iff₀ hn]
    linarith [habs.1]
  have ha : 1 ≤ 2 - s / ((n : ℝ) + 1) := by linarith
  have hb : 1 ≤ 2 + s / ((n : ℝ) + 1) := by linarith
  simp [kwCutoff, Real.smoothTransition.one_of_one_le ha,
    Real.smoothTransition.one_of_one_le hb]

private lemma kwCutoff_eq_zero_of_abs_ge (n : ℕ) {s : ℝ} (hs : 2 * ((n : ℝ) + 1) ≤ |s|) :
    kwCutoff n s = 0 := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rcases le_abs.mp hs with hpos | hneg
  · have hge2 : 2 ≤ s / ((n : ℝ) + 1) := (le_div_iff₀ hn).mpr hpos
    have hle0 : 2 - s / ((n : ℝ) + 1) ≤ 0 := by linarith
    simp [kwCutoff, Real.smoothTransition.zero_of_nonpos hle0]
  · have hle2 : s / ((n : ℝ) + 1) ≤ -2 := (div_le_iff₀ hn).mpr (by linarith)
    have hle0 : 2 + s / ((n : ℝ) + 1) ≤ 0 := by linarith
    simp [kwCutoff, Real.smoothTransition.zero_of_nonpos hle0]

private lemma memLp_two_kwCutoff_mul {b : ℝ → ℝ} (hb_cont : Continuous b) (n : ℕ) :
    MemLp (fun s : ℝ ↦ kwCutoff n s * b s) 2 volume := by
  let f : ℝ → ℝ := fun s ↦ kwCutoff n s * b s
  have hf_cont : Continuous f := (contDiff_kwCutoff n).continuous.mul hb_cont
  have hf_supp : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -(2 * ((n : ℝ) + 1))) (b := 2 * ((n : ℝ) + 1)))
      fun s hs ↦ ?_
    rw [Function.mem_support] at hs
    by_contra hnot
    rw [mem_Icc, ← abs_le] at hnot
    have h0 : kwCutoff n s = 0 := kwCutoff_eq_zero_of_abs_ge n (le_of_not_ge hnot)
    exact hs (by simp [f, h0])
  have hf_sq_int : Integrable (fun s : ℝ ↦ ‖f s‖ ^ 2) volume :=
    (by fun_prop : Continuous fun s ↦ ‖f s‖ ^ 2).integrable_of_hasCompactSupport
      (hf_supp.comp_left (g := fun y : ℝ ↦ ‖y‖ ^ 2) (by simp))
  refine (memLp_two_iff_integrable_sq_norm hf_cont.aestronglyMeasurable).mpr ?_
  simpa only [Real.norm_eq_abs, sq_abs] using hf_sq_int

private lemma integrable_kwCutoff_mul {b : ℝ → ℝ} (hb_cont : Continuous b)
    (hb_nonneg : ∀ s, 0 ≤ b s) (hb_int : Integrable b volume) (n : ℕ) :
    Integrable (fun s : ℝ ↦ kwCutoff n s * b s) volume := by
  refine hb_int.mono' ((contDiff_kwCutoff n).continuous.mul hb_cont).aestronglyMeasurable
    (Filter.Eventually.of_forall fun s ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (kwCutoff_nonneg n s) (hb_nonneg s))]
  exact mul_le_of_le_one_left (hb_nonneg s) (kwCutoff_le_one n s)

private lemma h1_norm_bound_of_trunc_sol {b : ℝ → ℝ} (hb_cont : Continuous b)
    (hb_nonneg : ∀ s, 0 ≤ b s) (hb_int : Integrable b volume) (n : ℕ)
    {ρn : Wkp (volume : Measure ℝ) ⊤ 2 2}
    (hρn : IsKazdanWarnerSol (fun s ↦ kwCutoff n s * b s) ρn) :
    let B : ℝ := ∫ s, b s
    let κ : ℝ := max (2 * Real.log 2) (4 * B ^ 2)
    ‖h2ToH1L ρn‖ ≤ Real.sqrt (((κ / (1 - Real.exp (-κ))) ^ 2 + Real.exp κ) * B) := by
  intro B κ
  let bn : ℝ → ℝ := fun s ↦ kwCutoff n s * b s
  have hbn_cont : Continuous bn := (contDiff_kwCutoff n).continuous.mul hb_cont
  have hbn_nn : ∀ s, 0 ≤ bn s := fun s ↦ mul_nonneg (kwCutoff_nonneg n s) (hb_nonneg s)
  have hbn_le : ∀ s, bn s ≤ b s := fun s ↦
    mul_le_of_le_one_left (hb_nonneg s) (kwCutoff_le_one n s)
  have hbn_int : Integrable bn volume := integrable_kwCutoff_mul hb_cont hb_nonneg hb_int n
  have hBn_nn : 0 ≤ ∫ s, bn s := integral_nonneg hbn_nn
  have hBn_le : ∫ s, bn s ≤ B := integral_mono hbn_int hb_int hbn_le
  have hB0 : 0 ≤ B := integral_nonneg hb_nonneg
  have hκ_pos : 0 < κ :=
    lt_of_lt_of_le (mul_pos zero_lt_two (Real.log_pos one_lt_two)) (le_max_left _ _)
  let f : ℝ → ℝ := h2ContCLM ρn
  have hf_nn : ∀ s, 0 ≤ f s := kazdanWarner_nonneg hbn_nn hρn
  have hf_le_κ : ∀ s, f s ≤ κ := fun s ↦ by
    have h1 := kazdanWarner_le_max hbn_cont hbn_nn hbn_int hρn s
    have h4 : 4 * (∫ t, bn t) ^ 2 ≤ 4 * B ^ 2 := by nlinarith
    exact h1.trans (max_le (le_max_left _ _) (h4.trans (le_max_right _ _)))
  have hen := kazdanWarner_energy_identity hbn_cont hbn_nn hbn_int hρn
  have hf_c2 : ContDiff ℝ 2 f := hρn.contDiff
  have hf1_cont : Continuous (deriv f) := by
    rw [deriv_h2ContCLM]
    exact (h2DerivContCLM ρn).continuous
  have h_one_sub_mem : MemLp (fun s ↦ 1 - Real.exp (-f s)) 2 volume := by
    refine ((Lp.memLp (h2ValueL ρn)).ae_eq (h2ContCLM_ae_eq ρn).symm).of_le
      (continuous_const.sub (Real.continuous_exp.comp
        (h2ContCLM ρn).continuous.neg)).aestronglyMeasurable ?_
    filter_upwards with s
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hf_nn s),
      abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [hf_nn s])))]
    linarith [Real.add_one_le_exp (-f s)]
  have h_one_sub_sq_int : Integrable (fun s ↦ (1 - Real.exp (-f s)) ^ 2) volume := by
    simpa only [Real.norm_eq_abs, sq_abs] using h_one_sub_mem.integrable_sq
  have h_deriv_mem : MemLp (deriv f) 2 volume := by
    rw [show deriv f = h2DerivContCLM ρn from deriv_h2ContCLM ρn]
    exact (Lp.memLp (h2DerivL ρn)).ae_eq (h2DerivContCLM_ae_eq ρn).symm
  have h_deriv_sq_int : Integrable (fun s ↦ (deriv f s) ^ 2) volume := by
    simpa only [Real.norm_eq_abs, sq_abs] using h_deriv_mem.integrable_sq
  have h_first_int : Integrable (fun s ↦ Real.exp (-f s) * (bn s + deriv f s ^ 2)) volume := by
    refine (hbn_int.add h_deriv_sq_int).mono'
      ((Real.continuous_exp.comp (h2ContCLM ρn).continuous.neg).mul
        (hbn_cont.add (hf1_cont.pow 2))).aestronglyMeasurable ?_
    filter_upwards with s
    have hnn_term : 0 ≤ bn s + deriv f s ^ 2 := add_nonneg (hbn_nn s) (sq_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hnn_term)]
    exact mul_le_of_le_one_left hnn_term (Real.exp_le_one_iff.mpr (by linarith [hf_nn s]))
  have h_first_nn : 0 ≤ ∫ s, Real.exp (-f s) * (bn s + deriv f s ^ 2) :=
    integral_nonneg fun s ↦ mul_nonneg (Real.exp_pos _).le (add_nonneg (hbn_nn s) (sq_nonneg _))
  have h_sq_nn : 0 ≤ ∫ s, (1 - Real.exp (-f s)) ^ 2 :=
    integral_nonneg fun s ↦ sq_nonneg _
  have h_one_sub_le_B : ∫ s, (1 - Real.exp (-f s)) ^ 2 ≤ B := by
    dsimp [f] at hen ⊢
    linarith
  have h_first_le_B : ∫ s, Real.exp (-f s) * (bn s + deriv f s ^ 2) ≤ B := by
    dsimp [f] at hen ⊢
    linarith
  let c₁ : ℝ := κ / (1 - Real.exp (-κ))
  have hc₁_pos : 0 < c₁ :=
    div_pos hκ_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
  have h_val_sq : ‖h1ValueL (h2ToH1L ρn)‖ ^ 2 ≤ c₁ ^ 2 * B := by
    have h_ae : (h2ValueL ρn : ℝ → ℝ) =ᵐ[volume] f := (h2ContCLM_ae_eq ρn).symm
    have h_eq : ‖h1ValueL (h2ToH1L ρn)‖ ^ 2 = ∫ s, (f s) ^ 2 := by
      rw [← h2ValueL_apply ρn, ← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae (h_ae.mono fun s hs ↦ ?_)
      simp [hs, sq]
    have hf_sq_int : Integrable (fun s ↦ (f s) ^ 2) volume := by
      simpa only [Real.norm_eq_abs, sq_abs] using
        ((Lp.memLp (h2ValueL ρn)).ae_eq h_ae).integrable_sq
    have h_pt : ∀ s : ℝ, (f s) ^ 2 ≤ c₁ ^ 2 * (1 - Real.exp (-f s)) ^ 2 := fun s ↦ by
      have hlin := smooth_linear_le_secant hκ_pos (hf_nn s) (hf_le_κ s)
      rw [← mul_pow]
      exact pow_le_pow_left₀ (hf_nn s) hlin 2
    have h_int_mono : ∫ s, (f s) ^ 2 ≤ ∫ s, c₁ ^ 2 * (1 - Real.exp (-f s)) ^ 2 :=
      integral_mono hf_sq_int (h_one_sub_sq_int.const_mul (c₁ ^ 2)) h_pt
    rw [MeasureTheory.integral_const_mul] at h_int_mono
    rw [h_eq]
    exact h_int_mono.trans (mul_le_mul_of_nonneg_left h_one_sub_le_B (sq_nonneg c₁))
  have h_deriv_sq : ‖h1DerivL (h2ToH1L ρn)‖ ^ 2 ≤ Real.exp κ * B := by
    have h_ae : (h2DerivL ρn : ℝ → ℝ) =ᵐ[volume] deriv f := by
      rw [show deriv f = h2DerivContCLM ρn from deriv_h2ContCLM ρn]
      exact (h2DerivContCLM_ae_eq ρn).symm
    have h_eq : ‖h1DerivL (h2ToH1L ρn)‖ ^ 2 = ∫ s, (deriv f s) ^ 2 := by
      rw [← h2DerivL_apply ρn, ← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae (h_ae.mono fun s hs ↦ ?_)
      simp [hs, sq]
    have h_pt : ∀ s : ℝ,
        Real.exp (-κ) * (deriv f s) ^ 2 ≤ Real.exp (-f s) * (bn s + deriv f s ^ 2) := fun s ↦ by
      have hexp : Real.exp (-κ) ≤ Real.exp (-f s) := Real.exp_le_exp.mpr (by linarith [hf_le_κ s])
      have h1 : Real.exp (-κ) * deriv f s ^ 2 ≤ Real.exp (-f s) * deriv f s ^ 2 :=
        mul_le_mul_of_nonneg_right hexp (sq_nonneg _)
      have h2 : Real.exp (-f s) * deriv f s ^ 2 ≤ Real.exp (-f s) * (bn s + deriv f s ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith [hbn_nn s]) (Real.exp_pos _).le
      exact h1.trans h2
    have h_int_mono :
        ∫ s, Real.exp (-κ) * (deriv f s) ^ 2 ≤
          ∫ s, Real.exp (-f s) * (bn s + deriv f s ^ 2) :=
      integral_mono (h_deriv_sq_int.const_mul _) h_first_int h_pt
    rw [MeasureTheory.integral_const_mul, ← h_eq] at h_int_mono
    have h_prod : Real.exp (-κ) * ‖h1DerivL (h2ToH1L ρn)‖ ^ 2 ≤ B := h_int_mono.trans h_first_le_B
    calc ‖h1DerivL (h2ToH1L ρn)‖ ^ 2
        = Real.exp κ * (Real.exp (-κ) * ‖h1DerivL (h2ToH1L ρn)‖ ^ 2) := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp κ * B := mul_le_mul_of_nonneg_left h_prod (Real.exp_pos _).le
  have h_norm_sq : ‖h2ToH1L ρn‖ ^ 2 ≤ (c₁ ^ 2 + Real.exp κ) * B := by
    rw [norm_sq_h1_eq (h2ToH1L ρn)]
    linarith
  exact Real.le_sqrt_of_sq_le h_norm_sq

private lemma weak_lhs_tendsto {φ : ℕ → ℕ} {u : ℕ → W1p (volume : Measure ℝ) ⊤ 2}
    {ρInf : W1p (volume : Measure ℝ) ⊤ 2}
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ (W1p (volume : Measure ℝ) ⊤ 2) (u (φ k)))
      atTop (𝓝 (toWeakSpace ℝ (W1p (volume : Measure ℝ) ⊤ 2) ρInf)))
    (ψ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    Tendsto (fun k ↦ ∫ x, deriv (ψ : ℝ → ℝ) x * h1DerivL (u (φ k)) x) atTop
      (𝓝 (∫ x, deriv (ψ : ℝ → ℝ) x * h1DerivL ρInf x)) := by
  let dψ : ℝ → ℝ := deriv (ψ : ℝ → ℝ)
  have hdψ_cont : Continuous dψ :=
    ψ.contDiff.continuous_deriv (by simp)
  have hdψ_supp : HasCompactSupport dψ := ψ.hasCompactSupport.deriv
  have hdψ_mem : MemLp dψ 2 volume := by
    have hsupp2 : HasCompactSupport (fun x ↦ ‖dψ x‖ ^ 2) :=
      hdψ_supp.comp_left (g := fun y : ℝ ↦ ‖y‖ ^ 2) (by simp)
    have hint : Integrable (fun x ↦ ‖dψ x‖ ^ 2) volume :=
      (by fun_prop : Continuous fun x ↦ ‖dψ x‖ ^ 2).integrable_of_hasCompactSupport hsupp2
    refine (memLp_two_iff_integrable_sq_norm hdψ_cont.aestronglyMeasurable).mpr ?_
    simpa only [Real.norm_eq_abs, sq_abs] using hint
  let dψL2 : Lp ℝ 2 volume := hdψ_mem.toLp dψ
  have hdψ_ae : (dψL2 : ℝ → ℝ) =ᵐ[volume] dψ := hdψ_mem.coeFn_toLp
  let Lψ : W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] ℝ := (innerSL ℝ dψL2).comp h1DerivL
  have hlim := ((WeakBilin.eval_continuous
    (topDualPairing ℝ (W1p (volume : Measure ℝ) ⊤ 2)).flip Lψ).tendsto
      (toWeakSpace ℝ _ ρInf)).comp hweak
  have heq : ∀ w : W1p (volume : Measure ℝ) ⊤ 2,
      ((topDualPairing ℝ (W1p (volume : Measure ℝ) ⊤ 2)).flip (toWeakSpace ℝ _ w)) Lψ =
        ∫ x, dψ x * h1DerivL w x := fun w ↦ by
    change ⟪dψL2, h1DerivL w⟫_ℝ = _
    rw [L2.inner_def]
    refine integral_congr_ae (hdψ_ae.mono fun x hx ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, conj_trivial, hx, mul_comm]
  rw [heq ρInf] at hlim
  exact hlim.congr fun k ↦ heq (u (φ k))

private lemma weak_rhs_tendsto {b : ℝ → ℝ} (hb_cont : Continuous b) (hb_nonneg : ∀ s, 0 ≤ b s)
    (hb_int : Integrable b volume) {R : ℝ} {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    {u : ℕ → W1p (volume : Measure ℝ) ⊤ 2} {ρInf : W1p (volume : Measure ℝ) ⊤ 2}
    (hu_bound : ∀ n : ℕ, ‖u n‖ ≤ R)
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ (W1p (volume : Measure ℝ) ⊤ 2) (u (φ k)))
      atTop (𝓝 (toWeakSpace ℝ (W1p (volume : Measure ℝ) ⊤ 2) ρInf)))
    (ψ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    Tendsto (fun k ↦
      -∫ x, (ψ : ℝ → ℝ) x *
        (1 - Real.exp (-h1ContCLM (u (φ k)) x) - kwCutoff (φ k) x * b x)) atTop
      (𝓝 (-∫ x, (ψ : ℝ → ℝ) x * (1 - Real.exp (-h1ContCLM ρInf x) - b x))) := by
  refine Tendsto.neg ?_
  obtain ⟨Cψ, hCψ⟩ := ψ.hasCompactSupport.isCompact.bddAbove_image
    ψ.contDiff.continuous.norm.continuousOn
  let Mψ : ℝ := max (‖(ψ : ℝ → ℝ) 0‖) Cψ
  have hMψ_bound : ∀ x : ℝ, ‖(ψ : ℝ → ℝ) x‖ ≤ Mψ := fun x ↦ by
    by_cases hx : (ψ : ℝ → ℝ) x = 0
    · simp only [hx, norm_zero]
      exact le_max_of_le_left (norm_nonneg _)
    · exact le_max_of_le_right (hCψ ⟨x, subset_tsupport _ hx, rfl⟩)
  let bound : ℝ → ℝ := fun x ↦ ‖(ψ : ℝ → ℝ) x‖ * (1 + Real.exp R) + Mψ * b x
  have hbound_int : Integrable bound volume := by
    have hsupp : HasCompactSupport (fun x ↦ ‖(ψ : ℝ → ℝ) x‖ * (1 + Real.exp R)) :=
      (ψ.hasCompactSupport.comp_left norm_zero).comp_left (g := fun r ↦ r * (1 + Real.exp R))
        (zero_mul _)
    have h1 : Integrable (fun x ↦ ‖(ψ : ℝ → ℝ) x‖ * (1 + Real.exp R)) volume :=
      (ψ.contDiff.continuous.norm.mul continuous_const).integrable_of_hasCompactSupport hsupp
    exact h1.add (hb_int.const_mul Mψ)
  refine tendsto_integral_of_dominated_convergence bound ?_ hbound_int ?_ ?_
  · intro k
    exact (ψ.contDiff.continuous.mul ((continuous_const.sub (Real.continuous_exp.comp
      (h1ContCLM (u (φ k))).continuous.neg)).sub
        ((contDiff_kwCutoff (φ k)).continuous.mul hb_cont))).aestronglyMeasurable
  · intro k
    filter_upwards with x
    have hu_le : |h1ContCLM (u (φ k)) x| ≤ R :=
      (abs_h1ContCLM_le_norm (u (φ k)) x).trans (hu_bound (φ k))
    have hexp_le : Real.exp (-h1ContCLM (u (φ k)) x) ≤ Real.exp R :=
      Real.exp_le_exp.mpr (by linarith [neg_abs_le (h1ContCLM (u (φ k)) x)])
    have hbn_le : ‖kwCutoff (φ k) x * b x‖ ≤ b x := by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (kwCutoff_nonneg _ _) (hb_nonneg x))]
      exact mul_le_of_le_one_left (hb_nonneg x) (kwCutoff_le_one _ _)
    have hdiff_le : ‖1 - Real.exp (-h1ContCLM (u (φ k)) x) - kwCutoff (φ k) x * b x‖ ≤
        (1 + Real.exp R) + b x := by
      calc ‖1 - Real.exp (-h1ContCLM (u (φ k)) x) - kwCutoff (φ k) x * b x‖
          ≤ ‖1 - Real.exp (-h1ContCLM (u (φ k)) x)‖ + ‖kwCutoff (φ k) x * b x‖ := norm_sub_le _ _
        _ ≤ (‖(1 : ℝ)‖ + ‖Real.exp (-h1ContCLM (u (φ k)) x)‖) + b x :=
            add_le_add (norm_sub_le _ _) hbn_le
        _ = (1 + Real.exp (-h1ContCLM (u (φ k)) x)) + b x := by
            rw [Real.norm_of_nonneg zero_le_one, Real.norm_of_nonneg (Real.exp_pos _).le]
        _ ≤ (1 + Real.exp R) + b x := by linarith
    calc ‖(ψ : ℝ → ℝ) x * (1 - Real.exp (-h1ContCLM (u (φ k)) x) - kwCutoff (φ k) x * b x)‖
        = ‖(ψ : ℝ → ℝ) x‖ *
            ‖1 - Real.exp (-h1ContCLM (u (φ k)) x) - kwCutoff (φ k) x * b x‖ := norm_mul _ _
      _ ≤ ‖(ψ : ℝ → ℝ) x‖ * ((1 + Real.exp R) + b x) :=
          mul_le_mul_of_nonneg_left hdiff_le (norm_nonneg _)
      _ = ‖(ψ : ℝ → ℝ) x‖ * (1 + Real.exp R) + ‖(ψ : ℝ → ℝ) x‖ * b x := by ring
      _ ≤ ‖(ψ : ℝ → ℝ) x‖ * (1 + Real.exp R) + Mψ * b x :=
          add_le_add_right (mul_le_mul_of_nonneg_right (hMψ_bound x) (hb_nonneg x)) _
  · filter_upwards with x
    have h_pt := tendsto_h1ContCLM_of_tendsto_toWeakSpace hweak x
    have h_exp : Tendsto (fun k ↦ Real.exp (-h1ContCLM (u (φ k)) x)) atTop
        (𝓝 (Real.exp (-h1ContCLM ρInf x))) :=
      (Real.continuous_exp.tendsto _).comp h_pt.neg
    have h_cut : Tendsto (fun k ↦ kwCutoff (φ k) x * b x) atTop (𝓝 (b x)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hφ_mono.tendsto_atTop.eventually
        (eventually_ge_atTop (Nat.ceil |x|))] with k hk
      have hle : |x| ≤ (φ k : ℝ) + 1 :=
        (Nat.le_ceil |x|).trans (by exact_mod_cast hk.trans (Nat.le_succ _))
      rw [kwCutoff_eq_one_of_abs_le (φ k) hle, one_mul]
    exact tendsto_const_nhds.mul ((tendsto_const_nhds.sub h_exp).sub h_cut)

private lemma exists_kazdanWarner_h1 {b : ℝ → ℝ} (hb_cd : ContDiff ℝ ∞ b)
    (hb_nonneg : ∀ s, 0 ≤ b s) (hb_int : Integrable b volume) :
    ∃ ρ : W1p (volume : Measure ℝ) ⊤ 2,
      ContDiff ℝ ∞ (h1ContCLM ρ) ∧
        (∀ s : ℝ, iteratedDeriv 2 (h1ContCLM ρ) s = 1 - Real.exp (-h1ContCLM ρ s) - b s) ∧
        (∀ s : ℝ, 0 ≤ h1ContCLM ρ s) ∧
        MemLp (deriv (h1ContCLM ρ)) 2 volume := by
  let bn : ℕ → ℝ → ℝ := fun n s ↦ kwCutoff n s * b s
  have hbn_cd : ∀ n, ContDiff ℝ ∞ (bn n) := fun n ↦ (contDiff_kwCutoff n).mul hb_cd
  have hbn_nn : ∀ n s, 0 ≤ bn n s := fun n s ↦ mul_nonneg (kwCutoff_nonneg n s) (hb_nonneg s)
  have hbn_int : ∀ n, Integrable (bn n) volume :=
    fun n ↦ integrable_kwCutoff_mul hb_cd.continuous hb_nonneg hb_int n
  have hbn_mem2 : ∀ n, MemLp (bn n) 2 volume :=
    fun n ↦ memLp_two_kwCutoff_mul hb_cd.continuous n
  have h_sols : ∀ n : ℕ, ∃ ρn : Wkp (volume : Measure ℝ) ⊤ 2 2,
      IsKazdanWarnerSol (bn n) ρn := fun n ↦
    ⟨Classical.choose (existsUnique_kazdanWarner (hbn_cd n) (hbn_nn n)
        (hbn_int n) (hbn_mem2 n)).exists,
      (Classical.choose_spec (existsUnique_kazdanWarner (hbn_cd n) (hbn_nn n)
        (hbn_int n) (hbn_mem2 n)).exists).1⟩
  choose ρn hρn using h_sols
  let u : ℕ → W1p (volume : Measure ℝ) ⊤ 2 := fun n ↦ h2ToH1L (ρn n)
  let B : ℝ := ∫ s, b s
  let κ : ℝ := max (2 * Real.log 2) (4 * B ^ 2)
  let R : ℝ := Real.sqrt (((κ / (1 - Real.exp (-κ))) ^ 2 + Real.exp κ) * B)
  have hu_bound : ∀ n : ℕ, u n ∈ Metric.closedBall (0 : W1p (volume : Measure ℝ) ⊤ 2) R :=
    fun n ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact h1_norm_bound_of_trunc_sol hb_cd.continuous hb_nonneg hb_int n (hρn n)
  have huc : UniformConvexSpace (W1p (volume : Measure ℝ) ⊤ 2) := ⟨fun {ε} hε ↦ by
    refine ⟨min 1 (ε ^ 2 / 4), lt_min zero_lt_one (by positivity), fun {x} hx {y} hy hxy ↦ ?_⟩
    have pv := parallelogram_law_with_norm ℝ (h1ValueL x) (h1ValueL y)
    have pd := parallelogram_law_with_norm ℝ (h1DerivL x) (h1DerivL y)
    rw [← map_add, ← map_sub] at pv pd
    have hpar : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
      rw [norm_sq_h1_eq (x + y), norm_sq_h1_eq (x - y), norm_sq_h1_eq x, norm_sq_h1_eq y]
      linarith
    rw [hx, hy] at hpar
    have hmin1 : min 1 (ε ^ 2 / 4) ≤ 1 := min_le_left _ _
    have hmin2 : min 1 (ε ^ 2 / 4) ≤ ε ^ 2 / 4 := min_le_right _ _
    have hsq : ‖x + y‖ ^ 2 ≤ (2 - min 1 (ε ^ 2 / 4)) ^ 2 := by
      nlinarith [sq_nonneg (min 1 (ε ^ 2 / 4)), sq_nonneg (‖x - y‖ - ε), sq_nonneg (‖x - y‖ + ε)]
    nlinarith [norm_nonneg (x + y)]⟩
  have hball_compact :
      IsCompact (closure (toWeakSpace ℝ (W1p (volume : Measure ℝ) ⊤ 2) ''
        Metric.closedBall (0 : W1p (volume : Measure ℝ) ⊤ 2) R)) := by
    have hc := isCompact_toWeakSpace_closedBall
      (@surjective_inclusionInDoubleDual_of_uniformConvexSpace ℝ
        (W1p (volume : Measure ℝ) ⊤ 2) _ _ _ huc _)
      (0 : W1p (volume : Measure ℝ) ⊤ 2) R
    rwa [hc.isClosed.closure_eq]
  obtain ⟨ρInf, φ, hφ_mono, hweak⟩ :=
    tendsto_subseq_toWeakSpace_of_isCompact_closure hball_compact hu_bound
  have hu_norm : ∀ n : ℕ, ‖u n‖ ≤ R := fun n ↦ by
    have h := hu_bound n
    rwa [Metric.mem_closedBall, dist_zero_right] at h
  let gInf : ℝ → ℝ := fun s ↦ 1 - Real.exp (-h1ContCLM ρInf s) - b s
  have hgInf_cont : Continuous gInf :=
    (continuous_const.sub (Real.continuous_exp.comp
      (h1ContCLM ρInf).continuous.neg)).sub hb_cd.continuous
  have hweak_second : ∀ ψ : 𝓓((⊤ : Opens ℝ), ℝ),
      ∫ x, deriv (ψ : ℝ → ℝ) x * h1DerivL ρInf x = -∫ x, (ψ : ℝ → ℝ) x * gInf x := fun ψ ↦ by
    have h_step : ∀ k : ℕ,
        ∫ x, deriv (ψ : ℝ → ℝ) x * h1DerivL (u (φ k)) x =
          -∫ x, (ψ : ℝ → ℝ) x *
            (1 - Real.exp (-h1ContCLM (u (φ k)) x) - kwCutoff (φ k) x * b x) := fun k ↦ by
      have hibp := integral_deriv_mul_h1ValueL (h2DerivToH1L (ρn (φ k))) ψ
      have hae_val : (fun x ↦ deriv (ψ : ℝ → ℝ) x * h1ValueL (h2DerivToH1L (ρn (φ k))) x) =
          fun x ↦ deriv (ψ : ℝ → ℝ) x * h1DerivL (u (φ k)) x := by
        ext x
        rw [h1ValueL_h2DerivToH1L, h2DerivL_apply]
      rw [hae_val] at hibp
      have hae_sd : (h1DerivL (h2DerivToH1L (ρn (φ k))) : ℝ → ℝ) =ᵐ[volume]
          fun x ↦ 1 - Real.exp (-h1ContCLM (u (φ k)) x) - kwCutoff (φ k) x * b x := by
        filter_upwards [h2SecondDerivL_ae_eq_of_contDiff_two (hρn (φ k)).contDiff] with x hx
        rw [h1DerivL_h2DerivToH1L, hx, (hρn (φ k)).iteratedDeriv_two x]
        dsimp only [bn, u]
        rw [h2ContCLM_apply]
      rw [hibp]
      congr 1
      refine integral_congr_ae (hae_sd.mono fun x hx ↦ ?_)
      dsimp only
      rw [hx]
    have hlhs := weak_lhs_tendsto hweak ψ
    have hrhs := weak_rhs_tendsto hb_cd.continuous hb_nonneg hb_int hφ_mono hu_norm hweak ψ
    simp_rw [h_step] at hlhs
    exact tendsto_nhds_unique hlhs hrhs
  have hc2 : ContDiff ℝ 2 (h1ContCLM ρInf) :=
    contDiff_two_h1ContCLM_of_weakSecondDeriv ρInf hgInf_cont hweak_second
  have hode : ∀ s : ℝ,
      iteratedDeriv 2 (h1ContCLM ρInf) s = 1 - Real.exp (-h1ContCLM ρInf s) - b s := fun s ↦
    congrFun (iteratedDeriv_two_h1ContCLM_of_weakSecondDeriv ρInf hgInf_cont hweak_second) s
  have hcInf : ContDiff ℝ ∞ (h1ContCLM ρInf) :=
    contDiff_infty_of_iteratedDeriv_two_eq hc2
      (contDiff_const.sub (Real.contDiff_exp.comp contDiff_neg)) hb_cd hode
  have hnn : ∀ s : ℝ, 0 ≤ h1ContCLM ρInf s :=
    kazdanWarner_smooth_nonneg hb_nonneg hc2 hode
      (tendsto_h1ContCLM_atTop ρInf) (tendsto_h1ContCLM_atBot ρInf)
  have hmem_deriv : MemLp (deriv (h1ContCLM ρInf)) 2 volume := by
    have hw := hasWeakLineDerivOn_h1DerivL_of_integral_testFunction ρInf hgInf_cont hweak_second
    obtain ⟨c, hc⟩ := hw.exists_ae_eq_add_intervalIntegral_top 0
    let w : ℝ → ℝ := fun t ↦ c + ∫ s in (0 : ℝ)..t, gInf s
    have hw_deriv : ∀ x : ℝ, HasDerivAt w (gInf x) x := fun x ↦
      (intervalIntegral.integral_hasDerivAt_right (hgInf_cont.intervalIntegrable 0 x)
        hgInf_cont.stronglyMeasurable.stronglyMeasurableAtFilter
        hgInf_cont.continuousAt).const_add c
    have hw_cont : Continuous w :=
      continuous_iff_continuousAt.mpr fun x ↦ (hw_deriv x).continuousAt
    rw [deriv_h1ContCLM_of_ae_eq ρInf hw_cont hc]
    exact (Lp.memLp (h1DerivL ρInf)).ae_eq hc
  exact ⟨ρInf, hcInf, hode, hnn, hmem_deriv⟩

/-! ### Public unconditional existence, uniqueness, and `H¹(ℝ)` regularity -/

/-- **Unconditional Kazdan–Warner existence and uniqueness** (`arXiv:2202.00281`, Section 3–4):
for every nonnegative smooth `b ∈ C^∞(ℝ) ∩ L¹(ℝ)` (without requiring `b ∈ L²(ℝ)`), there is a
unique smooth `C_0(ℝ)` solution `ρ ∈ C^∞(ℝ)` of `∂_s^2 ρ = 1 - e^{-ρ} - b` with
`lim_{s → ±∞} ρ(s) = 0`, and it satisfies `0 ≤ ρ(s)` everywhere. -/
theorem existsUnique_kazdanWarner_smooth {b : ℝ → ℝ} (hb_cd : ContDiff ℝ ∞ b)
    (hb_nonneg : ∀ s : ℝ, 0 ≤ b s) (hb_int : Integrable b volume) :
    ∃! ρ : ℝ → ℝ,
      ContDiff ℝ ∞ ρ ∧
        (∀ s : ℝ, iteratedDeriv 2 ρ s = 1 - Real.exp (-ρ s) - b s) ∧
        Tendsto ρ atTop (𝓝 0) ∧ Tendsto ρ atBot (𝓝 0) := by
  obtain ⟨ρInf, hcInf, hode, _, _⟩ := exists_kazdanWarner_h1 hb_cd hb_nonneg hb_int
  refine ⟨h1ContCLM ρInf, ⟨hcInf, hode, tendsto_h1ContCLM_atTop ρInf,
    tendsto_h1ContCLM_atBot ρInf⟩, fun ρ' ⟨hc', hode', htop', hbot'⟩ ↦ ?_⟩
  exact kazdanWarner_smooth_unique (hc'.of_le (by norm_num)) (hcInf.of_le (by norm_num))
    hode' hode htop' hbot' (tendsto_h1ContCLM_atTop ρInf) (tendsto_h1ContCLM_atBot ρInf)

/-- Any smooth `C_0(ℝ)` solution `ρ` of `∂_s^2 ρ = 1 - e^{-ρ} - b` for `0 ≤ b ∈ C^∞(ℝ) ∩ L¹(ℝ)`
belongs to `H¹(ℝ)`: both `ρ ∈ L²(ℝ)` and `∂_s ρ ∈ L²(ℝ)`. -/
theorem memLp_of_kazdanWarner_smooth {b ρ : ℝ → ℝ} (hb_cd : ContDiff ℝ ∞ b)
    (hb_nonneg : ∀ s : ℝ, 0 ≤ b s) (hb_int : Integrable b volume)
    (hρ_cd : ContDiff ℝ 2 ρ)
    (hode : ∀ s : ℝ, iteratedDeriv 2 ρ s = 1 - Real.exp (-ρ s) - b s)
    (htop : Tendsto ρ atTop (𝓝 0)) (hbot : Tendsto ρ atBot (𝓝 0)) :
    MemLp ρ 2 volume ∧ MemLp (deriv ρ) 2 volume := by
  obtain ⟨ρInf, hcInf, hodeInf, _, hmem_deriv⟩ := exists_kazdanWarner_h1 hb_cd hb_nonneg hb_int
  have h_eq : ρ = h1ContCLM ρInf :=
    kazdanWarner_smooth_unique hρ_cd (hcInf.of_le (by norm_num)) hode hodeInf htop hbot
      (tendsto_h1ContCLM_atTop ρInf) (tendsto_h1ContCLM_atBot ρInf)
  rw [h_eq]
  exact ⟨(Lp.memLp (h1ValueL ρInf)).ae_eq (h1ContCLM_ae_eq ρInf).symm, hmem_deriv⟩

end Papers.arxiv_2202_00281
