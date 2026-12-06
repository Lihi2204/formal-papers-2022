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

public import PaperLib.Analysis.Sobolev.RealLineElliptic
public import PaperLib.Analysis.Sobolev.RealLineH2

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Kazdan–Warner ODE on the Real Line

Formalizes Section 3 of Urs Frauenfelder, *"The Gradient flow equation of Rabinowitz action
functional in a symplectization"* (`arXiv:2202.00281`), establishing existence, uniqueness,
nonnegativity, and smoothness of solutions `ρ ∈ W^{2,2}(ℝ)` to the nonlinear second-order ODE

`∂_s^2 ρ = 1 - e^{-ρ} - b`

for smooth nonnegative `b ∈ L¹(ℝ) ∩ L²(ℝ)`:

1. **Pointwise a priori bounds (`Lemma 1`)**: `kazdanWarner_nonneg` and
   `kazdanWarner_le_max` showing `0 ≤ ρ(s) ≤ max(2 ln 2, 4 ‖b‖_{L¹}²)`.
2. **Energy identity (`Lemma 2`, equation `(10)`)**: `kazdanWarner_energy_identity` proving
   `∫ e^{-ρ}(b + (∂_s ρ)²) ds + ∫ (1 - e^{-ρ})² ds = ‖b‖_{L¹}`.
3. **Uniform `W^{2,2}(ℝ)` bound (`Lemma 3`)**:
   `kazdanWarnerBoundConst` and `exists_continuous_kazdanWarner_w22_bound`.
4. **Fredholm regularity of the linearization (`Proposition 1`)**:
   `kazdanWarnerMap`, `hasStrictFDerivAt_kazdanWarnerMap`, `kazdanWarnerDerivCLE`, and
   `fderiv_kazdanWarnerMap_isCLE` proving `D_ρ = dℱ_b(ρ) : W^{2,2}(ℝ) ≃L[ℝ] L²(ℝ)` is a
   continuous linear isomorphism.
5. **Existence and uniqueness (`Theorem 1`, equation `(6)`)**: `existsUnique_kazdanWarner` via
   maximum-principle uniqueness and the continuity method on `[0, 1]`, together with the
   counterexample `exists_smooth_integrable_not_memLp_two_not_isKazdanWarnerSol` showing that
   smooth nonnegative `b ∈ L¹(ℝ)` need not lie in `L²(ℝ)` or admit a `W^{2,2}(ℝ)` solution.

## Main declarations

* `Papers.arxiv_2202_00281.IsKazdanWarnerSol`
* `Papers.arxiv_2202_00281.kazdanWarner_nonneg`,
  `Papers.arxiv_2202_00281.kazdanWarner_le_max`
* `Papers.arxiv_2202_00281.kazdanWarner_energy_identity`
* `Papers.arxiv_2202_00281.kazdanWarnerBoundConst`,
  `Papers.arxiv_2202_00281.exists_continuous_kazdanWarner_w22_bound`
* `Papers.arxiv_2202_00281.kazdanWarnerMap`,
  `Papers.arxiv_2202_00281.kazdanWarnerDerivCLE`,
  `Papers.arxiv_2202_00281.fderiv_kazdanWarnerMap_isCLE`
* `Papers.arxiv_2202_00281.existsUnique_kazdanWarner`
* `Papers.arxiv_2202_00281.exists_smooth_integrable_not_memLp_two_not_isKazdanWarnerSol`

## Source correspondence

* Section 3 (`arXiv:2202.00281`, lines 210–493):
  - `Theorem 1` (equation `(6)`): `IsKazdanWarnerSol`, `existsUnique_kazdanWarner`.
  - `Lemma 1`: `kazdanWarner_nonneg`, `kazdanWarner_le_max`.
  - `Lemma 2` (equation `(10)`): `kazdanWarner_energy_identity`.
  - `Lemma 3`: `kazdanWarnerBoundConst`, `exists_continuous_kazdanWarner_w22_bound`.
  - `Lemma 4` and `Proposition 1`: `kazdanWarnerMap`, `kazdanWarnerDerivCLE`,
    `fderiv_kazdanWarnerMap_isCLE`.

## Formalization Notes

* Section 3 (lines 306–307 and 354–355) asserts that smoothness and `b ∈ L¹(ℝ)` imply
  `b ∈ L²(ℝ)`. On unbounded `ℝ`, narrow high spikes can belong to `L¹(ℝ) ∩ C^∞(ℝ)` without
  lying in `L²(ℝ)` (`exists_smooth_integrable_not_memLp_two_not_isKazdanWarnerSol`), and no
  `W^{2,2}(ℝ)` solution can exist when `b ∉ L²(ℝ)`. Adding `MemLp b 2 volume` repairs `Lemma 3`,
  `Lemma 4`, and `Theorem 1` (`existsUnique_kazdanWarner`); see `KazdanWarnerSmooth` for the
  unconditional `H¹(ℝ) ∩ C_0(ℝ)` existence theorem without `b ∈ L²(ℝ)` (see
  `README.md#formalization-notes`).
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory RealLineElliptic Set TauCeti TopologicalSpace
  intervalIntegral
open scoped BoundedContinuousFunction ContDiff ENNReal InnerProductSpace Interval NNReal Topology

namespace Papers.arxiv_2202_00281

local instance instFactOneLeTwoKW : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Predicate stating that `ρ ∈ W^{2,2}(ℝ)` solves the Kazdan–Warner ODE
`∂_s^2 ρ = 1 - e^{-ρ} - b` classically everywhere on `ℝ`. -/
def IsKazdanWarnerSol (b : ℝ → ℝ) (ρ : Wkp (volume : Measure ℝ) ⊤ 2 2) : Prop :=
  ContDiff ℝ 2 (h2ContCLM ρ) ∧
    ∀ s : ℝ, iteratedDeriv 2 (h2ContCLM ρ) s = 1 - Real.exp (-h2ContCLM ρ s) - b s

theorem isKazdanWarnerSol_iff {b : ℝ → ℝ} {ρ : Wkp (volume : Measure ℝ) ⊤ 2 2} :
    IsKazdanWarnerSol b ρ ↔
      ContDiff ℝ 2 (h2ContCLM ρ) ∧
        ∀ s : ℝ, iteratedDeriv 2 (h2ContCLM ρ) s = 1 - Real.exp (-h2ContCLM ρ s) - b s :=
  Iff.rfl

theorem IsKazdanWarnerSol.contDiff {b : ℝ → ℝ} {ρ : Wkp (volume : Measure ℝ) ⊤ 2 2}
    (hρ : IsKazdanWarnerSol b ρ) : ContDiff ℝ 2 (h2ContCLM ρ) :=
  hρ.1

theorem IsKazdanWarnerSol.iteratedDeriv_two {b : ℝ → ℝ} {ρ : Wkp (volume : Measure ℝ) ⊤ 2 2}
    (hρ : IsKazdanWarnerSol b ρ) (s : ℝ) :
    iteratedDeriv 2 (h2ContCLM ρ) s = 1 - Real.exp (-h2ContCLM ρ s) - b s :=
  hρ.2 s

/-- Smoothness bootstrap: if `b` is `C^∞`, every `W^{2,2}(ℝ)` solution `ρ` of equation `(6)` has
smooth continuous representative `h2ContCLM ρ ∈ C^∞(ℝ)`. -/
theorem contDiff_h2ContCLM_of_isKazdanWarnerSol {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b)
    {ρ : Wkp (volume : Measure ℝ) ⊤ 2 2} (hρ : IsKazdanWarnerSol b ρ) :
    ContDiff ℝ ∞ (h2ContCLM ρ) := by
  have hG : ContDiff ℝ ∞ (fun y : ℝ ↦ 1 - Real.exp (-y)) :=
    contDiff_const.sub (Real.contDiff_exp.comp contDiff_neg)
  exact contDiff_infty_of_iteratedDeriv_two_eq hρ.1 hG hb hρ.2

/-! ### Second-derivative extremum tests and asymptotic extremum attainment -/

private lemma second_deriv_nonneg_of_isLocalMin {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {s₀ : ℝ}
    (hmin : IsLocalMin f s₀) : 0 ≤ iteratedDeriv 2 f s₀ := by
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

private lemma second_deriv_nonpos_of_isLocalMax {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {s₀ : ℝ}
    (hmax : IsLocalMax f s₀) : iteratedDeriv 2 f s₀ ≤ 0 := by
  have hmin : IsLocalMin (fun x ↦ -f x) s₀ := hmax.neg
  have h2 : iteratedDeriv 2 (fun x ↦ -f x) s₀ = -iteratedDeriv 2 f s₀ :=
    iteratedDeriv_neg 2 f s₀
  have hnn := second_deriv_nonneg_of_isLocalMin hf.neg hmin
  linarith

private lemma exists_global_min_of_tendsto_zero {f : ℝ → ℝ} (hf : Continuous f)
    (htop : Tendsto f atTop (𝓝 0)) (hbot : Tendsto f atBot (𝓝 0))
    {s₁ : ℝ} (hs₁ : f s₁ < 0) :
    ∃ s₀ : ℝ, f s₀ < 0 ∧ ∀ x : ℝ, f s₀ ≤ f x := by
  have hpos : 0 < -f s₁ / 2 := by linarith
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (htop.eventually (Metric.ball_mem_nhds 0 hpos))
  obtain ⟨R₂, hR₂⟩ := eventually_atBot.mp (hbot.eventually (Metric.ball_mem_nhds 0 hpos))
  let R : ℝ := max (max (|s₁| + 1) R₁) (-R₂ + 1)
  have hs₁_mem : s₁ ∈ Icc (-R) R := by
    rw [mem_Icc, ← abs_le]
    have h1 : |s₁| ≤ |s₁| + 1 := by linarith
    exact h1.trans ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨s₀, hs₀_mem, hs₀_min⟩ := isCompact_Icc.exists_isMinOn
    ⟨s₁, hs₁_mem⟩ hf.continuousOn
  have hs₀_le : f s₀ ≤ f s₁ := hs₀_min hs₁_mem
  have hfs₀_lt : f s₀ < 0 := hs₀_le.trans_lt hs₁
  refine ⟨s₀, hfs₀_lt, fun x ↦ ?_⟩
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

private lemma exists_global_max_of_tendsto_zero {f : ℝ → ℝ} (hf : Continuous f)
    (htop : Tendsto f atTop (𝓝 0)) (hbot : Tendsto f atBot (𝓝 0))
    {s₁ : ℝ} (hs₁ : 0 < f s₁) :
    ∃ s₀ : ℝ, 0 < f s₀ ∧ ∀ x : ℝ, f x ≤ f s₀ := by
  have htop' : Tendsto (fun x ↦ -f x) atTop (𝓝 0) := by simpa using htop.neg
  have hbot' : Tendsto (fun x ↦ -f x) atBot (𝓝 0) := by simpa using hbot.neg
  obtain ⟨s₀, hneg, hmin⟩ := exists_global_min_of_tendsto_zero hf.neg htop' hbot'
    (by dsimp; linarith)
  exact ⟨s₀, by dsimp at hneg; linarith, fun x ↦ by have hx := hmin x; dsimp at hx; linarith⟩

/-! ### Lemma 1: Pointwise lower and upper bounds -/

/-- **Lemma 1 (lower bound)**: every `W^{2,2}(ℝ)` solution of
`∂_s^2 ρ = 1 - e^{-ρ} - b` with `b ≥ 0` satisfies `ρ(s) ≥ 0` for all `s ∈ ℝ`. -/
theorem kazdanWarner_nonneg {b : ℝ → ℝ} (hb_nonneg : ∀ s, 0 ≤ b s)
    {ρ : Wkp (volume : Measure ℝ) ⊤ 2 2} (hρ : IsKazdanWarnerSol b ρ) (s : ℝ) :
    0 ≤ h2ContCLM ρ s := by
  by_contra hlt
  push Not at hlt
  obtain ⟨s₀, hs₀_neg, hmin_all⟩ := exists_global_min_of_tendsto_zero (h2ContCLM ρ).continuous
    (tendsto_h2ContCLM_atTop ρ) (tendsto_h2ContCLM_atBot ρ) hlt
  have hmin : IsLocalMin (h2ContCLM ρ) s₀ := Filter.Eventually.of_forall hmin_all
  have h2_nonneg := second_deriv_nonneg_of_isLocalMin hρ.1 hmin
  have hode := hρ.2 s₀
  have hexp : 1 < Real.exp (-h2ContCLM ρ s₀) := Real.one_lt_exp_iff.mpr (by linarith)
  linarith [hb_nonneg s₀]

private lemma deriv_nonpos_of_forall_le_Icc {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {s₀ s₁ : ℝ} (hs : s₀ < s₁) (hle : ∀ x ∈ Icc s₀ s₁, f s₁ ≤ f x) :
    deriv f s₁ ≤ 0 := by
  by_contra hgt
  push Not at hgt
  have hcont : Continuous (deriv f) := hf.continuous_deriv le_rfl
  obtain ⟨δ, hδ, hpos⟩ := Metric.eventually_nhds_iff.mp
    (hcont.continuousAt.eventually (Ioi_mem_nhds hgt))
  let r : ℝ := min ((s₁ - s₀) / 2) (δ / 2)
  have hr : 0 < r := lt_min (half_pos (sub_pos.mpr hs)) (half_pos hδ)
  have hf_diff : Differentiable ℝ f := hf.differentiable one_ne_zero
  obtain ⟨c, hc, hceq⟩ := exists_deriv_eq_slope f (by linarith : s₁ - r < s₁)
    hf_diff.continuous.continuousOn hf_diff.differentiableOn
  have hc_ball : dist c s₁ < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hc.2)]
    linarith [hc.1, min_le_right ((s₁ - s₀) / 2) (δ / 2)]
  have hc_pos : 0 < deriv f c := hpos hc_ball
  have hmul : f s₁ - f (s₁ - r) = deriv f c * (s₁ - (s₁ - r)) :=
    (div_eq_iff (by linarith : s₁ - (s₁ - r) ≠ 0)).mp hceq.symm
  have hmem : s₁ - r ∈ Icc s₀ s₁ :=
    ⟨by linarith [min_le_left ((s₁ - s₀) / 2) (δ / 2)], by linarith⟩
  have hle' := hle (s₁ - r) hmem
  nlinarith

/-- **Lemma 1 (upper bound)**: every `W^{2,2}(ℝ)` solution of
`∂_s^2 ρ = 1 - e^{-ρ} - b` with `0 ≤ b ∈ L¹(ℝ)` satisfies
`ρ(s) ≤ max (2 ln 2) (4 ‖b‖_{L¹}²)` for all `s ∈ ℝ`. -/
theorem kazdanWarner_le_max {b : ℝ → ℝ} (hb_cont : Continuous b)
    (hb_nonneg : ∀ s, 0 ≤ b s) (hb_int : Integrable b volume)
    {ρ : Wkp (volume : Measure ℝ) ⊤ 2 2} (hρ : IsKazdanWarnerSol b ρ) (s : ℝ) :
    h2ContCLM ρ s ≤ max (2 * Real.log 2) (4 * (∫ t, b t) ^ 2) := by
  let f : ℝ → ℝ := h2ContCLM ρ
  let B : ℝ := ∫ t, b t
  have hB_nonneg : 0 ≤ B := integral_nonneg hb_nonneg
  have hf_c2 : ContDiff ℝ 2 f := hρ.1
  have hf_nonneg : ∀ x, 0 ≤ f x := kazdanWarner_nonneg hb_nonneg hρ
  by_contra hgt
  push Not at hgt
  have hfs_pos : 0 < f s :=
    (lt_of_lt_of_le (mul_pos zero_lt_two (Real.log_pos one_lt_two)) (le_max_left _ _)).trans hgt
  obtain ⟨s₀, _, hmax_all⟩ := exists_global_max_of_tendsto_zero (h2ContCLM ρ).continuous
    (tendsto_h2ContCLM_atTop ρ) (tendsto_h2ContCLM_atBot ρ) hfs_pos
  let μ : ℝ := f s₀
  have hμ_gt : max (2 * Real.log 2) (4 * B ^ 2) < μ := hgt.trans_le (hmax_all s)
  have hμ_pos : 0 < μ :=
    (lt_of_lt_of_le (mul_pos zero_lt_two (Real.log_pos one_lt_two)) (le_max_left _ _)).trans hμ_gt
  have hmax_s₀ : IsLocalMax f s₀ := Filter.Eventually.of_forall hmax_all
  have hd_s₀ : deriv f s₀ = 0 := hmax_s₀.deriv_eq_zero
  have hf1_diff : Differentiable ℝ (deriv f) := by
    simpa only [iteratedDeriv_one] using hf_c2.differentiable_iteratedDeriv 1 (by norm_num)
  have hf2_cont : Continuous (iteratedDeriv 2 f) := hf_c2.continuous_iteratedDeriv 2 le_rfl
  -- Lower bound `f''(x) ≥ -b(x)` everywhere since `f(x) ≥ 0`
  have hf2_ge_neg_b : ∀ x : ℝ, -b x ≤ iteratedDeriv 2 f x := fun x ↦ by
    have h1 : Real.exp (-f x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hf_nonneg x])
    linarith [hρ.2 x]
  -- Velocity lower bound `f'(x) ≥ -B` for all `x ≥ s₀`
  have hvel : ∀ x : ℝ, s₀ ≤ x → -B ≤ deriv f x := fun x hx ↦ by
    have hftc : deriv f x - deriv f s₀ = ∫ t in s₀..x, iteratedDeriv 2 f t := by
      refine (integral_eq_sub_of_hasDerivAt (fun t _ ↦ ?_)
        (hf2_cont.intervalIntegrable (μ := volume) s₀ x)).symm
      have hd := (hf1_diff t).hasDerivAt
      have h2 : deriv (deriv f) t = iteratedDeriv 2 f t := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
      rwa [h2] at hd
    rw [hd_s₀, sub_zero] at hftc
    have hint1 : ∫ t in s₀..x, (-b t) ≤ ∫ t in s₀..x, iteratedDeriv 2 f t :=
      intervalIntegral.integral_mono_on hx
        (hb_cont.neg.intervalIntegrable (μ := volume) s₀ x)
        (hf2_cont.intervalIntegrable (μ := volume) s₀ x) fun t _ ↦ hf2_ge_neg_b t
    have hint2 : ∫ t in s₀..x, b t ≤ B := by
      rw [intervalIntegral.integral_of_le hx]
      exact setIntegral_le_integral hb_int (Filter.Eventually.of_forall hb_nonneg)
    rw [intervalIntegral.integral_neg] at hint1
    linarith
  -- First exit time `s₁ > s₀` where `f(s₁) = μ / 2`
  let S : Set ℝ := {x : ℝ | s₀ ≤ x ∧ f x = μ / 2}
  have hS_ne : S.Nonempty := by
    obtain ⟨R, hR⟩ := eventually_atTop.mp
      ((tendsto_h2ContCLM_atTop ρ).eventually (Metric.ball_mem_nhds 0 (half_pos hμ_pos)))
    let R' : ℝ := max (s₀ + 1) R
    have hR'_lt : f R' < μ / 2 := by
      have hb := hR R' (le_max_right _ _)
      rw [Real.dist_eq, sub_zero, abs_lt] at hb
      exact hb.2
    have hmem_ivt : μ / 2 ∈ Icc (f R') (f s₀) := ⟨hR'_lt.le, by dsimp [μ]; linarith⟩
    obtain ⟨x, hx_mem, hx_eq⟩ := intermediate_value_Icc'
      (by linarith [le_max_left (s₀ + 1) R] : s₀ ≤ R')
      (h2ContCLM ρ).continuous.continuousOn hmem_ivt
    exact ⟨x, hx_mem.1, hx_eq⟩
  have hS_closed : IsClosed S :=
    isClosed_Ici.inter (isClosed_eq (h2ContCLM ρ).continuous continuous_const)
  have hS_bdd : BddBelow S := ⟨s₀, fun _ hx ↦ hx.1⟩
  let s₁ : ℝ := sInf S
  have hs₁_mem : s₁ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hs₀_lt_s₁ : s₀ < s₁ := lt_of_le_of_ne hs₁_mem.1 fun heq ↦ by
    have h2 := hs₁_mem.2
    rw [← heq] at h2
    dsimp [μ] at h2
    linarith
  have hf_ge_half : ∀ x ∈ Icc s₀ s₁, μ / 2 ≤ f x := fun x hx ↦ by
    by_contra hlt_x
    push Not at hlt_x
    have hx_lt_s₁ : x < s₁ := lt_of_le_of_ne hx.2 fun heq ↦ by
      rw [heq, hs₁_mem.2] at hlt_x
      exact lt_irrefl _ hlt_x
    obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Icc' hx.1
      (h2ContCLM ρ).continuous.continuousOn ⟨hlt_x.le, by dsimp [μ]; linarith⟩
    have hy_le : s₁ ≤ y := csInf_le hS_bdd ⟨hy_mem.1, hy_eq⟩
    linarith [hy_mem.2]
  have hd_s₁_nonpos : deriv f s₁ ≤ 0 :=
    deriv_nonpos_of_forall_le_Icc (hf_c2.of_le one_le_two)
      hs₀_lt_s₁ fun x hx ↦ by rw [hs₁_mem.2]; exact hf_ge_half x hx
  -- Travel time bound `s₁ - s₀ > 2 B`
  have h_half_le : μ / 2 ≤ B * (s₁ - s₀) := by
    have hftc0 : f s₁ - f s₀ = ∫ x in s₀..s₁, deriv f x :=
      (integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ ((hf_c2.of_le one_le_two).differentiable one_ne_zero x).hasDerivAt)
        (hf1_diff.continuous.intervalIntegrable (μ := volume) s₀ s₁)).symm
    have hint_vel : ∫ x in s₀..s₁, (-B) ≤ ∫ x in s₀..s₁, deriv f x :=
      intervalIntegral.integral_mono_on hs₀_lt_s₁.le intervalIntegrable_const
        (hf1_diff.continuous.intervalIntegrable (μ := volume) s₀ s₁) fun x hx ↦ hvel x hx.1
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint_vel
    have hfs₁ : f s₁ = μ / 2 := hs₁_mem.2
    have hfs₀ : f s₀ = μ := rfl
    linarith
  have hB_pos : 0 < B := by
    by_contra hle0
    have hB0 : B = 0 := le_antisymm (not_lt.mp hle0) hB_nonneg
    rw [hB0, zero_mul] at h_half_le
    linarith
  have htime : 2 * B < s₁ - s₀ := by
    have h4B : 4 * B ^ 2 < μ := (le_max_right _ _).trans_lt hμ_gt
    nlinarith
  -- Second derivative bound `f''(x) ≥ 1/2 - b(x)` on `[s₀, s₁]` gives `f'(s₁) > 0`
  have hf2_ge_half : ∀ x ∈ Icc s₀ s₁, 1 / 2 - b x ≤ iteratedDeriv 2 f x := fun x hx ↦ by
    have hfx_gt : Real.log 2 < f x := by
      have h2l : 2 * Real.log 2 < μ := (le_max_left _ _).trans_lt hμ_gt
      linarith [hf_ge_half x hx]
    have hexp : Real.exp (-f x) ≤ 1 / 2 := by
      have h1 : Real.exp (-f x) = (Real.exp (f x))⁻¹ := Real.exp_neg (f x)
      have h2 : (2 : ℝ) < Real.exp (f x) := by
        simpa [Real.exp_log zero_lt_two] using Real.exp_lt_exp.mpr hfx_gt
      rw [h1]
      exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 1 / 2)).mpr
        (by norm_num; linarith)
    linarith [hρ.2 x]
  have hftc1 : deriv f s₁ - deriv f s₀ = ∫ x in s₀..s₁, iteratedDeriv 2 f x := by
    refine (integral_eq_sub_of_hasDerivAt (fun x _ ↦ ?_)
      (hf2_cont.intervalIntegrable (μ := volume) s₀ s₁)).symm
    have hd := (hf1_diff x).hasDerivAt
    have h2 : deriv (deriv f) x = iteratedDeriv 2 f x := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rwa [h2] at hd
  rw [hd_s₀, sub_zero] at hftc1
  have hint_pos : ∫ x in s₀..s₁, (1 / 2 - b x) ≤ ∫ x in s₀..s₁, iteratedDeriv 2 f x :=
    intervalIntegral.integral_mono_on hs₀_lt_s₁.le
      (intervalIntegrable_const.sub (hb_cont.intervalIntegrable (μ := volume) s₀ s₁))
      (hf2_cont.intervalIntegrable (μ := volume) s₀ s₁) hf2_ge_half
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (hb_cont.intervalIntegrable (μ := volume) s₀ s₁),
    intervalIntegral.integral_const, smul_eq_mul] at hint_pos
  have hint_b_le : ∫ x in s₀..s₁, b x ≤ B := by
    rw [intervalIntegral.integral_of_le hs₀_lt_s₁.le]
    exact setIntegral_le_integral hb_int (Filter.Eventually.of_forall hb_nonneg)
  linarith

/-! ### Energy identity and uniform `W^{2,2}(ℝ)` bound -/

/-- **Energy identity**: for any `W^{2,2}(ℝ)` solution `ρ` of
`∂_s^2 ρ = 1 - e^{-ρ} - b` with `0 ≤ b ∈ C(ℝ) ∩ L¹(ℝ)`,
`∫ e^{-ρ}(b + (∂_s ρ)²) ds + ∫ (1 - e^{-ρ})² ds = ∫ b ds`. -/
theorem kazdanWarner_energy_identity {b : ℝ → ℝ} (hb_cont : Continuous b)
    (hb_nonneg : ∀ s, 0 ≤ b s) (hb_int : Integrable b volume)
    {ρ : Wkp (volume : Measure ℝ) ⊤ 2 2} (hρ : IsKazdanWarnerSol b ρ) :
    (∫ s, Real.exp (-h2ContCLM ρ s) * (b s + deriv (h2ContCLM ρ) s ^ 2)) +
      (∫ s, (1 - Real.exp (-h2ContCLM ρ s)) ^ 2) = ∫ s, b s := by
  let f : ℝ → ℝ := h2ContCLM ρ
  let g : ℝ → ℝ := fun s ↦ f s + Real.exp (-f s)
  let dg : ℝ → ℝ := fun s ↦ (1 - Real.exp (-f s)) * deriv f s
  let ddg : ℝ → ℝ := fun s ↦
    Real.exp (-f s) * (b s + deriv f s ^ 2) + (1 - Real.exp (-f s)) ^ 2 - b s
  have hf_c2 : ContDiff ℝ 2 f := hρ.1
  have hf0_diff : Differentiable ℝ f := (hf_c2.of_le one_le_two).differentiable one_ne_zero
  have hf1_diff : Differentiable ℝ (deriv f) := by
    simpa only [iteratedDeriv_one] using hf_c2.differentiable_iteratedDeriv 1 (by norm_num)
  have hdg_deriv : ∀ s : ℝ, HasDerivAt g (dg s) s := fun s ↦ by
    have h1 : HasDerivAt f (deriv f s) s := (hf0_diff s).hasDerivAt
    have h2 : HasDerivAt (fun x ↦ Real.exp (-f x)) (Real.exp (-f s) * (-deriv f s)) s := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-f s)).comp s h1.neg
    convert h1.add h2 using 1
    dsimp [dg]
    ring
  have hddg_deriv : ∀ s : ℝ, HasDerivAt dg (ddg s) s := fun s ↦ by
    have h1 : HasDerivAt f (deriv f s) s := (hf0_diff s).hasDerivAt
    have h2 : HasDerivAt (fun x ↦ 1 - Real.exp (-f x))
        (-(Real.exp (-f s) * (-deriv f s))) s := by
      simpa [Function.comp_def] using ((Real.hasDerivAt_exp (-f s)).comp s h1.neg).const_sub 1
    have h3 : HasDerivAt (deriv f) (iteratedDeriv 2 f s) s := by
      have hd := (hf1_diff s).hasDerivAt
      have h2eq : deriv (deriv f) s = iteratedDeriv 2 f s := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
      rwa [h2eq] at hd
    convert h2.mul h3 using 1
    dsimp [ddg]
    rw [hρ.2 s]
    ring
  have hdg_top : Tendsto dg atTop (𝓝 0) := by
    dsimp [dg, f]
    have hneg : Tendsto (fun s ↦ -h2ContCLM ρ s) atTop (𝓝 0) := by
      simpa only [neg_zero] using (tendsto_h2ContCLM_atTop ρ).neg
    have hexp : Tendsto (fun s ↦ Real.exp (-h2ContCLM ρ s)) atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hneg
    have h1 : Tendsto (fun s ↦ 1 - Real.exp (-h2ContCLM ρ s)) atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hexp
    rw [deriv_h2ContCLM]
    simpa only [mul_zero] using h1.mul (tendsto_h2DerivContCLM_atTop ρ)
  have hdg_bot : Tendsto dg atBot (𝓝 0) := by
    dsimp [dg, f]
    have hneg : Tendsto (fun s ↦ -h2ContCLM ρ s) atBot (𝓝 0) := by
      simpa only [neg_zero] using (tendsto_h2ContCLM_atBot ρ).neg
    have hexp : Tendsto (fun s ↦ Real.exp (-h2ContCLM ρ s)) atBot (𝓝 1) := by
      simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hneg
    have h1 : Tendsto (fun s ↦ 1 - Real.exp (-h2ContCLM ρ s)) atBot (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hexp
    rw [deriv_h2ContCLM]
    simpa only [mul_zero] using h1.mul (tendsto_h2DerivContCLM_atBot ρ)
  -- Integrability of the three pieces
  have hf_nonneg : ∀ s, 0 ≤ f s := kazdanWarner_nonneg hb_nonneg hρ
  have h_one_sub_memLp : MemLp (fun s ↦ 1 - Real.exp (-f s)) 2 volume := by
    have hmem : MemLp (fun s ↦ f s) 2 volume :=
      (Lp.memLp (h2ValueL ρ)).ae_eq (h2ContCLM_ae_eq ρ).symm
    refine hmem.of_le ((continuous_const.sub (Real.continuous_exp.comp
      (h2ContCLM ρ).continuous.neg)).aestronglyMeasurable) ?_
    filter_upwards with s
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hf_nonneg s),
      abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [hf_nonneg s])))]
    linarith [Real.add_one_le_exp (-f s)]
  have h_sq_int : Integrable (fun s ↦ (1 - Real.exp (-f s)) ^ 2) volume := by
    simpa using h_one_sub_memLp.integrable_sq
  have h_exp_le_one : ∀ s, Real.exp (-f s) ≤ 1 := fun s ↦
    Real.exp_le_one_iff.mpr (by linarith [hf_nonneg s])
  have h_first_int : Integrable (fun s ↦ Real.exp (-f s) * (b s + deriv f s ^ 2)) volume := by
    have hdom : Integrable (fun s ↦ b s + deriv f s ^ 2) volume := by
      refine hb_int.add ?_
      have hderiv_mem : MemLp (deriv f) 2 volume := by
        rw [show deriv f = h2DerivContCLM ρ from deriv_h2ContCLM ρ]
        exact (Lp.memLp (h2DerivL ρ)).ae_eq (h2DerivContCLM_ae_eq ρ).symm
      simpa using hderiv_mem.integrable_sq
    refine hdom.mono' ((Real.continuous_exp.comp (h2ContCLM ρ).continuous.neg).mul
      (hb_cont.add (hf1_diff.continuous.pow 2))).aestronglyMeasurable ?_
    filter_upwards with s
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
      (add_nonneg (hb_nonneg s) (sq_nonneg _)))]
    exact mul_le_of_le_one_left (add_nonneg (hb_nonneg s) (sq_nonneg _)) (h_exp_le_one s)
  have h_ddg_int : Integrable ddg volume := (h_first_int.add h_sq_int).sub hb_int
  have h_int_zero : ∫ s, ddg s = 0 := by
    simpa using integral_of_hasDerivAt_of_tendsto hddg_deriv h_ddg_int hdg_bot hdg_top
  have h_sub : ∫ s, ddg s =
      (∫ s, (Real.exp (-f s) * (b s + deriv f s ^ 2) + (1 - Real.exp (-f s)) ^ 2)) -
        ∫ s, b s :=
    integral_sub (h_first_int.add h_sq_int) hb_int
  have h_add :
      ∫ s, (Real.exp (-f s) * (b s + deriv f s ^ 2) + (1 - Real.exp (-f s)) ^ 2) =
        (∫ s, Real.exp (-f s) * (b s + deriv f s ^ 2)) +
          ∫ s, (1 - Real.exp (-f s)) ^ 2 :=
    integral_add h_first_int h_sq_int
  dsimp [f] at h_sub h_add
  linarith

private lemma linear_le_secant_one_sub_exp {κ x : ℝ} (hκ : 0 < κ) (hx0 : 0 ≤ x) (hxκ : x ≤ κ) :
    x ≤ (κ / (1 - Real.exp (-κ))) * (1 - Real.exp (-x)) := by
  have hden : 0 < 1 - Real.exp (-κ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  rw [div_mul_eq_mul_div, le_div_iff₀ hden]
  let g : ℝ → ℝ := fun t ↦ (1 - Real.exp (-κ)) * t - κ * (1 - Real.exp (-t))
  have hg_diff : Differentiable ℝ g := by fun_prop
  have hdg_eq : deriv g = fun u ↦ (1 - Real.exp (-κ)) - κ * Real.exp (-u) := by
    ext u
    have h : HasDerivAt (fun t ↦ (1 - Real.exp (-κ)) * t - κ * (1 - Real.exp (-t)))
        ((1 - Real.exp (-κ)) - κ * Real.exp (-u)) u := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (1 - Real.exp (-κ)) * t) (1 - Real.exp (-κ)) u := by
        simpa using (hasDerivAt_id u).const_mul (1 - Real.exp (-κ))
      have h2 : HasDerivAt (fun t : ℝ ↦ κ * (1 - Real.exp (-t))) (κ * Real.exp (-u)) u := by
        have h2a : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) (Real.exp (-u)) u := by
          have he : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-u)) u := by
            simpa [Function.comp_def] using (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).neg
          simpa using he.const_sub 1
        simpa using h2a.const_mul κ
      exact h1.sub h2
    exact h.deriv
  have hdg_diff : Differentiable ℝ (deriv g) := by
    rw [hdg_eq]
    fun_prop
  have hddg_pos : ∀ u : ℝ, 0 < deriv (deriv g) u := fun u ↦ by
    rw [hdg_eq]
    have h : HasDerivAt (fun t ↦ (1 - Real.exp (-κ)) - κ * Real.exp (-t))
        (κ * Real.exp (-u)) u := by
      have he : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-u)) u := by
        simpa [Function.comp_def] using (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).neg
      simpa using (he.const_mul κ).const_sub (1 - Real.exp (-κ))
    rw [h.deriv]
    positivity
  have hg0 : g 0 = 0 := by simp [g]
  have hgκ : g κ = 0 := by simp [g]; ring
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp
  rcases eq_or_lt_of_le hxκ with rfl | hx_lt
  · dsimp [g] at hgκ
    linarith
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

/-- Explicit continuous function `(B, L) ↦ C(B, L)` bounding `‖ρ‖_{W^{2,2}}` in terms of
`B = ‖b‖_{L¹}` and `L = ‖b‖_{L²}` (`Lemma 3`). -/
def kazdanWarnerBoundConst (B L : ℝ) : ℝ :=
  let κ : ℝ := max (2 * Real.log 2) (4 * B ^ 2)
  let c₁ : ℝ := κ / (1 - Real.exp (-κ))
  let c₀ : ℝ := c₁ * Real.sqrt (max B 0)
  let c₂ : ℝ := Real.sqrt (max B 0) + max L 0
  Real.sqrt (c₀ ^ 2 + c₀ * c₂ + c₂ ^ 2)

/-- Continuity of `kazdanWarnerBoundConst` on `ℝ × ℝ`. -/
theorem continuous_kazdanWarnerBoundConst :
    Continuous (fun p : ℝ × ℝ ↦ kazdanWarnerBoundConst p.1 p.2) := by
  have hκ : Continuous (fun p : ℝ × ℝ ↦ max (2 * Real.log 2) (4 * p.1 ^ 2)) :=
    continuous_const.max (continuous_const.mul (continuous_fst.pow 2))
  have hden : Continuous (fun p : ℝ × ℝ ↦ 1 - Real.exp (-max (2 * Real.log 2) (4 * p.1 ^ 2))) :=
    continuous_const.sub (Real.continuous_exp.comp hκ.neg)
  have hden_ne : ∀ p : ℝ × ℝ, 1 - Real.exp (-max (2 * Real.log 2) (4 * p.1 ^ 2)) ≠ 0 := fun p ↦ by
    have hpos : 0 < max (2 * Real.log 2) (4 * p.1 ^ 2) :=
      lt_of_lt_of_le (mul_pos zero_lt_two (Real.log_pos one_lt_two)) (le_max_left _ _)
    exact ne_of_gt (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
  have hc₁ : Continuous (fun p : ℝ × ℝ ↦
      max (2 * Real.log 2) (4 * p.1 ^ 2) /
        (1 - Real.exp (-max (2 * Real.log 2) (4 * p.1 ^ 2)))) :=
    hκ.div hden hden_ne
  have hsqrtB : Continuous (fun p : ℝ × ℝ ↦ Real.sqrt (max p.1 0)) :=
    (continuous_fst.max continuous_const).sqrt
  have hc₀ : Continuous (fun p : ℝ × ℝ ↦
      (max (2 * Real.log 2) (4 * p.1 ^ 2) /
        (1 - Real.exp (-max (2 * Real.log 2) (4 * p.1 ^ 2)))) * Real.sqrt (max p.1 0)) :=
    hc₁.mul hsqrtB
  have hc₂ : Continuous (fun p : ℝ × ℝ ↦ Real.sqrt (max p.1 0) + max p.2 0) :=
    hsqrtB.add (continuous_snd.max continuous_const)
  exact ((hc₀.pow 2).add ((hc₀.mul hc₂).add (hc₂.pow 2))).sqrt.congr fun p ↦ by
    dsimp [kazdanWarnerBoundConst]
    ring_nf

/-- Almost-everywhere identification of the weak second derivative `h2SecondDerivL ρ` with the
classical second derivative `iteratedDeriv 2 (h2ContCLM ρ)` when `h2ContCLM ρ ∈ C²(ℝ)`. -/
theorem h2SecondDerivL_ae_eq_of_contDiff_two {ρ : Wkp (volume : Measure ℝ) ⊤ 2 2}
    (hc2 : ContDiff ℝ 2 (h2ContCLM ρ)) :
    (h2SecondDerivL ρ : ℝ → ℝ) =ᵐ[volume] iteratedDeriv 2 (h2ContCLM ρ) := by
  have hf1_diff : Differentiable ℝ (deriv (h2ContCLM ρ)) := by
    simpa only [iteratedDeriv_one] using hc2.differentiable_iteratedDeriv 1 (by norm_num)
  have hf2_cont : Continuous (iteratedDeriv 2 (h2ContCLM ρ)) :=
    hc2.continuous_iteratedDeriv 2 le_rfl
  have hw1 : HasWeakLineDerivOn (volume : Measure ℝ) ⊤
      (deriv (h2ContCLM ρ)) (h2SecondDerivL ρ) 1 := by
    have h0 := hasWeakLineDerivOn_h1ValueL (h2DerivToH1L ρ)
    rw [h1DerivL_h2DerivToH1L] at h0
    refine h0.congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [h2DerivContCLM_ae_eq ρ] with x hx
    rw [h1ValueL_h2DerivToH1L, ← hx, deriv_h2ContCLM]
  have hw2 : HasWeakLineDerivOn (volume : Measure ℝ) ⊤
      (deriv (h2ContCLM ρ)) (iteratedDeriv 2 (h2ContCLM ρ)) 1 := by
    have hcont_fd : Continuous (fderiv ℝ (deriv (h2ContCLM ρ))) := by
      have heq : fderiv ℝ (deriv (h2ContCLM ρ)) = fun x ↦
          ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (iteratedDeriv 2 (h2ContCLM ρ) x) := by
        ext x
        have h2 : deriv (deriv (h2ContCLM ρ)) x = iteratedDeriv 2 (h2ContCLM ρ) x := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]
        simp [h2]
      rw [heq]
      fun_prop
    have hf := (hasWeakFDerivOn_of_differentiableOn
      (μ := (volume : Measure ℝ)) (Ω := ⊤)
      (hcont_fd.locallyIntegrable.locallyIntegrableOn _)
      (fun x _ ↦ hf1_diff x)).hasWeakLineDerivOn 1
    refine hf.congr_ae_deriv (Filter.Eventually.of_forall fun x ↦ ?_)
    have h2 : deriv (deriv (h2ContCLM ρ)) x = iteratedDeriv 2 (h2ContCLM ρ) x := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    simp [h2]
  have hae_top := hw1.ae_eq hw2
  rwa [Opens.coe_top, Measure.restrict_univ] at hae_top

/-- **Lemma 3**: for every `0 ≤ b ∈ C(ℝ) ∩ L¹(ℝ) ∩ L²(ℝ)`, every
`W^{2,2}(ℝ)` solution `ρ` of equation `(6)` satisfies
`‖ρ‖_{W^{2,2}} ≤ kazdanWarnerBoundConst (∫ s, b s) ‖bL2‖`. -/
theorem exists_continuous_kazdanWarner_w22_bound {b : ℝ → ℝ} (hb_cont : Continuous b)
    (hb_nonneg : ∀ s, 0 ≤ b s) (hb_int : Integrable b volume) (bL2 : Lp ℝ 2 (volume : Measure ℝ))
    (hbL2 : (bL2 : ℝ → ℝ) =ᵐ[volume] b)
    {ρ : Wkp (volume : Measure ℝ) ⊤ 2 2} (hρ : IsKazdanWarnerSol b ρ) :
    ‖ρ‖ ≤ kazdanWarnerBoundConst (∫ s, b s) ‖bL2‖ := by
  let B : ℝ := ∫ s, b s
  let L : ℝ := ‖bL2‖
  have hB0 : 0 ≤ B := integral_nonneg hb_nonneg
  have hL0 : 0 ≤ L := norm_nonneg bL2
  have hen := kazdanWarner_energy_identity hb_cont hb_nonneg hb_int hρ
  have hfirst_nonneg :
      0 ≤ ∫ s, Real.exp (-h2ContCLM ρ s) * (b s + deriv (h2ContCLM ρ) s ^ 2) :=
    integral_nonneg fun s ↦ mul_nonneg (Real.exp_pos _).le
      (add_nonneg (hb_nonneg s) (sq_nonneg _))
  have hsq_le_B : ∫ s, (1 - Real.exp (-h2ContCLM ρ s)) ^ 2 ≤ B := by
    dsimp [B] at hen ⊢
    linarith
  -- Bound on `‖1 - e^{-ρ}‖_{L²}`
  have h_one_sub_memLp : MemLp (fun s ↦ 1 - Real.exp (-h2ContCLM ρ s)) 2 volume := by
    have hf0 := kazdanWarner_nonneg hb_nonneg hρ
    refine ((Lp.memLp (h2ValueL ρ)).ae_eq (h2ContCLM_ae_eq ρ).symm).of_le
      (continuous_const.sub (Real.continuous_exp.comp
        (h2ContCLM ρ).continuous.neg)).aestronglyMeasurable ?_
    filter_upwards with s
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hf0 s),
      abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [hf0 s])))]
    linarith [Real.add_one_le_exp (-h2ContCLM ρ s)]
  let gL2 : Lp ℝ 2 (volume : Measure ℝ) :=
    h_one_sub_memLp.toLp (fun s ↦ 1 - Real.exp (-h2ContCLM ρ s))
  have hgL2_ae : (gL2 : ℝ → ℝ) =ᵐ[volume] fun s ↦ 1 - Real.exp (-h2ContCLM ρ s) :=
    h_one_sub_memLp.coeFn_toLp
  have hgL2_norm_sq : ‖gL2‖ ^ 2 ≤ B := by
    have hsq : ‖gL2‖ ^ 2 = ∫ s, (1 - Real.exp (-h2ContCLM ρ s)) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae (hgL2_ae.mono fun s hs ↦ ?_)
      simp [hs, sq]
    dsimp [B]
    linarith
  have hgL2_norm : ‖gL2‖ ≤ Real.sqrt B := Real.le_sqrt_of_sq_le hgL2_norm_sq
  -- Bound on `‖∂_s^2 ρ‖_{L²}`
  have h_second_eq : h2SecondDerivL ρ = gL2 - bL2 := by
    refine Lp.ext ?_
    filter_upwards [h2SecondDerivL_ae_eq_of_contDiff_two hρ.1, Lp.coeFn_sub gL2 bL2,
      hgL2_ae, hbL2] with s hs hsub hg hb_eq
    rw [hs, hsub, Pi.sub_apply, hg, hb_eq, hρ.2 s]
  let c₂ : ℝ := Real.sqrt (max B 0) + max L 0
  have h_second_norm : ‖h2SecondDerivL ρ‖ ≤ c₂ := by
    calc ‖h2SecondDerivL ρ‖ = ‖gL2 - bL2‖ := by rw [h_second_eq]
      _ ≤ ‖gL2‖ + ‖bL2‖ := norm_sub_le gL2 bL2
      _ ≤ Real.sqrt B + L := add_le_add hgL2_norm le_rfl
      _ = c₂ := by dsimp [c₂]; rw [max_eq_left hB0, max_eq_left hL0]
  -- Bound on `‖ρ‖_{L²}` via convexity of `e^{-x}` on `[0, κ]`
  let κ : ℝ := max (2 * Real.log 2) (4 * B ^ 2)
  have hκ_pos : 0 < κ :=
    lt_of_lt_of_le (mul_pos zero_lt_two (Real.log_pos one_lt_two)) (le_max_left _ _)
  let c₁ : ℝ := κ / (1 - Real.exp (-κ))
  have hc₁_pos : 0 < c₁ :=
    div_pos hκ_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
  have h_val_le : ‖h2ValueL ρ‖ ≤ c₁ * ‖gL2‖ := by
    have hae : ∀ᵐ s ∂(volume : Measure ℝ),
        ‖(h2ValueL ρ : ℝ → ℝ) s‖ ≤ ‖(c₁ • gL2 : Lp ℝ 2 (volume : Measure ℝ)) s‖ := by
      filter_upwards [h2ContCLM_ae_eq ρ, Lp.coeFn_smul c₁ gL2, hgL2_ae] with s hc hsm hg
      rw [← hc, hsm, Pi.smul_apply, smul_eq_mul, hg, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (kazdanWarner_nonneg hb_nonneg hρ s),
        abs_of_nonneg (mul_nonneg hc₁_pos.le (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
          (by linarith [kazdanWarner_nonneg hb_nonneg hρ s]))))]
      exact linear_le_secant_one_sub_exp hκ_pos (kazdanWarner_nonneg hb_nonneg hρ s)
        (kazdanWarner_le_max hb_cont hb_nonneg hb_int hρ s)
    calc ‖h2ValueL ρ‖ ≤ ‖c₁ • gL2‖ := Lp.norm_le_norm_of_ae_le hae
      _ = c₁ * ‖gL2‖ := by rw [norm_smul, Real.norm_of_nonneg hc₁_pos.le]
  let c₀ : ℝ := c₁ * Real.sqrt (max B 0)
  have h_val_norm : ‖h2ValueL ρ‖ ≤ c₀ := by
    calc ‖h2ValueL ρ‖ ≤ c₁ * ‖gL2‖ := h_val_le
      _ ≤ c₁ * Real.sqrt B := mul_le_mul_of_nonneg_left hgL2_norm hc₁_pos.le
      _ = c₀ := by dsimp [c₀]; rw [max_eq_left hB0]
  -- Bound on `‖∂_s ρ‖_{L²}² = -⟪∂_s^2 ρ, ρ⟫ ≤ ‖∂_s^2 ρ‖ ‖ρ‖`
  have h_deriv_sq : ‖h2DerivL ρ‖ ^ 2 ≤ c₀ * c₂ := by
    have h_ibp := inner_h2SecondDerivL_self ρ
    have hcs : ‖h2DerivL ρ‖ ^ 2 ≤ ‖h2SecondDerivL ρ‖ * ‖h2ValueL ρ‖ := by
      calc ‖h2DerivL ρ‖ ^ 2 = -⟪h2SecondDerivL ρ, h2ValueL ρ⟫_ℝ := by linarith
        _ = ⟪-h2SecondDerivL ρ, h2ValueL ρ⟫_ℝ := by rw [inner_neg_left]
        _ ≤ ‖-h2SecondDerivL ρ‖ * ‖h2ValueL ρ‖ := real_inner_le_norm _ _
        _ = ‖h2SecondDerivL ρ‖ * ‖h2ValueL ρ‖ := by rw [norm_neg]
    calc ‖h2DerivL ρ‖ ^ 2 ≤ ‖h2SecondDerivL ρ‖ * ‖h2ValueL ρ‖ := hcs
      _ ≤ c₂ * c₀ := mul_le_mul h_second_norm h_val_norm (norm_nonneg _)
        (add_nonneg (Real.sqrt_nonneg _) (le_max_right _ _))
      _ = c₀ * c₂ := mul_comm _ _
  -- Combine via `‖ρ‖² = ‖ρ‖_{L²}² + ‖∂_s ρ‖_{L²}² + ‖∂_s^2 ρ‖_{L²}²`
  have h_norm_sq : ‖ρ‖ ^ 2 ≤ c₀ ^ 2 + c₀ * c₂ + c₂ ^ 2 := by
    rw [norm_sq_h2_eq ρ]
    nlinarith [norm_nonneg (h2ValueL ρ), norm_nonneg (h2SecondDerivL ρ)]
  exact Real.le_sqrt_of_sq_le h_norm_sq

/-! ### Proposition 1: Fredholm isomorphism of the linearization -/

private def kwNonlinF (x : ℝ) : ℝ := 1 - Real.exp (-x)

private lemma contDiff_kwNonlinF : ContDiff ℝ 2 kwNonlinF :=
  contDiff_const.sub (Real.contDiff_exp.comp contDiff_neg)

private lemma kwNonlinF_zero : kwNonlinF 0 = 0 := by simp [kwNonlinF]

private lemma deriv_kwNonlinF (x : ℝ) : deriv kwNonlinF x = Real.exp (-x) := by
  have hd : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) (Real.exp (-x)) x := by
    have he : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg
    simpa using he.const_sub 1
  exact hd.deriv

/-- The nonlinear Kazdan–Warner operator
`ℱ_b : W^{2,2}(ℝ) → L²(ℝ)`, `ρ ↦ ∂_s^2 ρ + e^{-ρ} - 1 + b`. -/
def kazdanWarnerMap (bL2 : Lp ℝ 2 (volume : Measure ℝ)) (ρ : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    Lp ℝ 2 (volume : Measure ℝ) :=
  h2SecondDerivL ρ - nemytskiiH2 kwNonlinF contDiff_kwNonlinF kwNonlinF_zero ρ + bL2

/-- Almost-everywhere formula for `kazdanWarnerMap bL2 ρ`. -/
theorem kazdanWarnerMap_ae (bL2 : Lp ℝ 2 (volume : Measure ℝ))
    (ρ : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    (kazdanWarnerMap bL2 ρ : ℝ → ℝ) =ᵐ[volume]
      fun s ↦ (h2SecondDerivL ρ : ℝ → ℝ) s + Real.exp (-h2ContCLM ρ s) - 1 + bL2 s := by
  rw [kazdanWarnerMap]
  filter_upwards [Lp.coeFn_add (h2SecondDerivL ρ -
      nemytskiiH2 kwNonlinF contDiff_kwNonlinF kwNonlinF_zero ρ) bL2,
    Lp.coeFn_sub (h2SecondDerivL ρ) (nemytskiiH2 kwNonlinF contDiff_kwNonlinF kwNonlinF_zero ρ),
    nemytskiiH2_ae kwNonlinF contDiff_kwNonlinF kwNonlinF_zero ρ] with s hadd hsub hnem
  rw [hadd, Pi.add_apply, hsub, Pi.sub_apply, hnem, kwNonlinF]
  ring

/-- The linearization `D_ρ = dℱ_b(ρ) : W^{2,2}(ℝ) →L[ℝ] L²(ℝ)`,
`ξ ↦ ∂_s^2 ξ - e^{-ρ} ξ`. -/
def kazdanWarnerDerivCLM (ρ : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    Wkp (volume : Measure ℝ) ⊤ 2 2 →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  h2SecondDerivL - nemytskiiH2DerivCLM kwNonlinF contDiff_kwNonlinF ρ

/-- Strict Fréchet differentiability of `kazdanWarnerMap bL2` at every `ρ ∈ W^{2,2}(ℝ)`. -/
theorem hasStrictFDerivAt_kazdanWarnerMap (bL2 : Lp ℝ 2 (volume : Measure ℝ))
    (ρ : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    HasStrictFDerivAt (kazdanWarnerMap bL2) (kazdanWarnerDerivCLM ρ) ρ := by
  have h1 : HasStrictFDerivAt
      (fun u : Wkp (volume : Measure ℝ) ⊤ 2 2 ↦
        h2SecondDerivL u - nemytskiiH2 kwNonlinF contDiff_kwNonlinF kwNonlinF_zero u)
      (kazdanWarnerDerivCLM ρ) ρ :=
    h2SecondDerivL.hasStrictFDerivAt.sub
      (hasStrictFDerivAt_nemytskiiH2 kwNonlinF contDiff_kwNonlinF kwNonlinF_zero ρ)
  exact h1.add_const bL2

/-- **Proposition 1 (isomorphism)**: for every `ρ ∈ W^{2,2}(ℝ)`,
the linearization `D_ρ : W^{2,2}(ℝ) ≃L[ℝ] L²(ℝ)` is a continuous linear equivalence. -/
def kazdanWarnerDerivCLE (ρ : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    Wkp (volume : Measure ℝ) ⊤ 2 2 ≃L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  let V : ℝ →ᵇ ℝ := nemytskiiDerivBCF kwNonlinF contDiff_kwNonlinF (h2ToH1L ρ)
  have hV_eq : ∀ s : ℝ, V s = Real.exp (-h2ContCLM ρ s) := fun s ↦ by
    simp only [V, nemytskiiDerivBCF_apply, deriv_kwNonlinF]
    rw [← h2ContCLM_apply]
  have hV_top : Tendsto (V : ℝ → ℝ) atTop (𝓝 1) := by
    rw [show (V : ℝ → ℝ) = fun s ↦ Real.exp (-h2ContCLM ρ s) from funext hV_eq]
    have hneg : Tendsto (fun s ↦ -h2ContCLM ρ s) atTop (𝓝 0) := by
      simpa only [neg_zero] using (tendsto_h2ContCLM_atTop ρ).neg
    simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hneg
  have hV_bot : Tendsto (V : ℝ → ℝ) atBot (𝓝 1) := by
    rw [show (V : ℝ → ℝ) = fun s ↦ Real.exp (-h2ContCLM ρ s) from funext hV_eq]
    have hneg : Tendsto (fun s ↦ -h2ContCLM ρ s) atBot (𝓝 0) := by
      simpa only [neg_zero] using (tendsto_h2ContCLM_atBot ρ).neg
    simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hneg
  have hV_pos : ∀ s : ℝ, 0 < V s := fun s ↦ by rw [hV_eq]; exact Real.exp_pos _
  schrodingerOpCLE V zero_lt_one hV_top hV_bot hV_pos

/-- The continuous linear map underlying `kazdanWarnerDerivCLE ρ` equals
`kazdanWarnerDerivCLM ρ` (`Proposition 1`). -/
theorem kazdanWarnerDerivCLE_toContinuousLinearMap (ρ : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    (kazdanWarnerDerivCLE ρ : Wkp (volume : Measure ℝ) ⊤ 2 2 →L[ℝ] Lp ℝ 2 (volume : Measure ℝ)) =
      kazdanWarnerDerivCLM ρ := by
  dsimp [kazdanWarnerDerivCLE]
  rw [coe_schrodingerOpCLE]
  have heq := h2SecondDerivL_sub_fderiv_nemytskiiH2_eq_schrodingerOpCLM
    kwNonlinF contDiff_kwNonlinF kwNonlinF_zero ρ
  rw [fderiv_nemytskiiH2_eq] at heq
  exact heq.symm

/-- **Proposition 1**: `fderiv ℝ (kazdanWarnerMap bL2) ρ` is a continuous
linear isomorphism for every `ρ ∈ W^{2,2}(ℝ)`. -/
theorem fderiv_kazdanWarnerMap_isCLE (bL2 : Lp ℝ 2 (volume : Measure ℝ))
    (ρ : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    ∃ e : Wkp (volume : Measure ℝ) ⊤ 2 2 ≃L[ℝ] Lp ℝ 2 (volume : Measure ℝ),
      (e : Wkp (volume : Measure ℝ) ⊤ 2 2 →L[ℝ] Lp ℝ 2 (volume : Measure ℝ)) =
        fderiv ℝ (kazdanWarnerMap bL2) ρ := by
  refine ⟨kazdanWarnerDerivCLE ρ, ?_⟩
  rw [kazdanWarnerDerivCLE_toContinuousLinearMap,
    (hasStrictFDerivAt_kazdanWarnerMap bL2 ρ).hasFDerivAt.fderiv]

/-! ### Theorem 1: Existence and uniqueness via continuity method -/

/-- Uniqueness of `W^{2,2}(ℝ)` solutions to equation `(6)` (`Theorem 1`). -/
theorem kazdanWarner_unique {b : ℝ → ℝ}
    {ρ₁ ρ₂ : Wkp (volume : Measure ℝ) ⊤ 2 2}
    (hρ₁ : IsKazdanWarnerSol b ρ₁) (hρ₂ : IsKazdanWarnerSol b ρ₂) :
    ρ₁ = ρ₂ := by
  suffices h0 : ρ₂ - ρ₁ = 0 from (sub_eq_zero.mp h0).symm
  let δ : ℝ → ℝ := h2ContCLM (ρ₂ - ρ₁)
  have hδ_eq : ∀ s : ℝ, δ s = h2ContCLM ρ₂ s - h2ContCLM ρ₁ s := fun s ↦ by
    simp [δ]
  have hδ_c2 : ContDiff ℝ 2 δ := by
    rw [show δ = fun s ↦ h2ContCLM ρ₂ s - h2ContCLM ρ₁ s from funext hδ_eq]
    exact hρ₂.1.sub hρ₁.1
  have hd1 : deriv (fun x ↦ h2ContCLM ρ₂ x - h2ContCLM ρ₁ x) =
      fun x ↦ deriv (h2ContCLM ρ₂) x - deriv (h2ContCLM ρ₁) x :=
    funext fun x ↦ deriv_sub
      ((hρ₂.1.of_le one_le_two).differentiable one_ne_zero x)
      ((hρ₁.1.of_le one_le_two).differentiable one_ne_zero x)
  have hf2_diff : Differentiable ℝ (deriv (h2ContCLM ρ₂)) := by
    simpa only [iteratedDeriv_one] using hρ₂.1.differentiable_iteratedDeriv 1 (by norm_num)
  have hf1_diff : Differentiable ℝ (deriv (h2ContCLM ρ₁)) := by
    simpa only [iteratedDeriv_one] using hρ₁.1.differentiable_iteratedDeriv 1 (by norm_num)
  have hδ_ode : ∀ s : ℝ, iteratedDeriv 2 δ s =
      Real.exp (-h2ContCLM ρ₂ s) * (Real.exp (δ s) - 1) := fun s ↦ by
    have h2 : iteratedDeriv 2 δ s =
        iteratedDeriv 2 (h2ContCLM ρ₂) s - iteratedDeriv 2 (h2ContCLM ρ₁) s := by
      have hd2 := deriv_sub (hf2_diff s) (hf1_diff s)
      rw [show δ = fun x ↦ h2ContCLM ρ₂ x - h2ContCLM ρ₁ x from funext hδ_eq,
        iteratedDeriv_succ, iteratedDeriv_one, hd1]
      exact hd2.trans (by
        rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one])
    rw [h2, hρ₂.2 s, hρ₁.2 s, hδ_eq s]
    have hexp : Real.exp (-h2ContCLM ρ₂ s) * Real.exp (h2ContCLM ρ₂ s - h2ContCLM ρ₁ s) =
        Real.exp (-h2ContCLM ρ₁ s) := by
      rw [← Real.exp_add]
      ring_nf
    linarith
  have hδ_zero : ∀ s : ℝ, δ s = 0 := fun s ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨s₀, hs₀_neg, hmin_all⟩ := exists_global_min_of_tendsto_zero
        (h2ContCLM (ρ₂ - ρ₁)).continuous
        (tendsto_h2ContCLM_atTop (ρ₂ - ρ₁)) (tendsto_h2ContCLM_atBot (ρ₂ - ρ₁)) hlt
      have h2 := second_deriv_nonneg_of_isLocalMin hδ_c2 (Filter.Eventually.of_forall hmin_all)
      have hode := hδ_ode s₀
      have hexp : Real.exp (δ s₀) < 1 := Real.exp_lt_one_iff.mpr hs₀_neg
      have hprod : Real.exp (-h2ContCLM ρ₂ s₀) * (Real.exp (δ s₀) - 1) < 0 :=
        mul_neg_of_pos_of_neg (Real.exp_pos _) (by linarith)
      linarith
    · obtain ⟨s₀, hs₀_pos, hmax_all⟩ := exists_global_max_of_tendsto_zero
        (h2ContCLM (ρ₂ - ρ₁)).continuous
        (tendsto_h2ContCLM_atTop (ρ₂ - ρ₁)) (tendsto_h2ContCLM_atBot (ρ₂ - ρ₁)) hgt
      have h2 := second_deriv_nonpos_of_isLocalMax hδ_c2 (Filter.Eventually.of_forall hmax_all)
      have hode := hδ_ode s₀
      have hexp : 1 < Real.exp (δ s₀) := Real.one_lt_exp_iff.mpr hs₀_pos
      have hprod : 0 < Real.exp (-h2ContCLM ρ₂ s₀) * (Real.exp (δ s₀) - 1) :=
        mul_pos (Real.exp_pos _) (by linarith)
      linarith
  exact h2ContCLM_injective (by
    rw [map_zero]
    exact BoundedContinuousFunction.ext fun s ↦ hδ_zero s)

private lemma isKazdanWarnerSol_iff_kazdanWarnerMap_eq_zero {b : ℝ → ℝ} (hb_cont : Continuous b)
    (bL2 : Lp ℝ 2 (volume : Measure ℝ)) (hbL2 : (bL2 : ℝ → ℝ) =ᵐ[volume] b)
    (ρ : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    IsKazdanWarnerSol b ρ ↔ kazdanWarnerMap bL2 ρ = 0 := by
  refine ⟨fun hρ ↦ Lp.ext ?_, fun h0 ↦ ?_⟩
  · filter_upwards [kazdanWarnerMap_ae bL2 ρ, h2SecondDerivL_ae_eq_of_contDiff_two hρ.1, hbL2,
      Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with s hm hs2 hb_eq hz
    simp only [hm, hs2, hb_eq, hz, Pi.zero_apply, hρ.2 s]
    ring
  · have hf_cont : Continuous (fun s ↦ 1 - Real.exp (-h2ContCLM ρ s) - b s) :=
      (continuous_const.sub (Real.continuous_exp.comp (h2ContCLM ρ).continuous.neg)).sub hb_cont
    have hae : (h2SecondDerivL ρ : ℝ → ℝ) =ᵐ[volume]
        fun s ↦ 1 - Real.exp (-h2ContCLM ρ s) - b s := by
      have hm := kazdanWarnerMap_ae bL2 ρ
      have hz : (kazdanWarnerMap bL2 ρ : ℝ → ℝ) =ᵐ[volume] 0 := by
        rw [h0]
        exact Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)
      filter_upwards [hm, hz, hbL2] with s hm_s hz_s hb_eq
      rw [hz_s, Pi.zero_apply] at hm_s
      rw [hb_eq] at hm_s
      linarith
    exact ⟨contDiff_two_h2ContCLM_of_ae_eq ρ hf_cont hae,
      fun s ↦ congrFun (iteratedDeriv_two_h2ContCLM_of_ae_eq ρ hf_cont hae) s⟩

/-- **Theorem 1**: for every smooth nonnegative `b ∈ L¹(ℝ) ∩ L²(ℝ)`, there
exists a unique `ρ ∈ W^{2,2}(ℝ)` solving `∂_s^2 ρ = 1 - e^{-ρ} - b`, and `0 ≤ ρ(s)` for all
`s ∈ ℝ`. -/
theorem existsUnique_kazdanWarner {b : ℝ → ℝ} (hb_smooth : ContDiff ℝ ∞ b)
    (hb_nonneg : ∀ s, 0 ≤ b s) (hb_int : Integrable b volume) (hb_memLp : MemLp b 2 volume) :
    ∃! ρ : Wkp (volume : Measure ℝ) ⊤ 2 2,
      IsKazdanWarnerSol b ρ ∧ ∀ s : ℝ, 0 ≤ h2ContCLM ρ s := by
  have hb_cont : Continuous b := hb_smooth.continuous
  let bL2 : Lp ℝ 2 (volume : Measure ℝ) := hb_memLp.toLp b
  have hbL2 : (bL2 : ℝ → ℝ) =ᵐ[volume] b := hb_memLp.coeFn_toLp
  -- Continuity method set `E = {r ∈ [0, 1] | ∃ ρ ∈ W^{2,2}(ℝ), IsKazdanWarnerSol (r • b) ρ}`
  let E : Set ℝ := {r : ℝ | r ∈ Icc (0 : ℝ) 1 ∧
    ∃ ρ : Wkp (volume : Measure ℝ) ⊤ 2 2, IsKazdanWarnerSol (fun s ↦ r * b s) ρ}
  -- Step 1: `0 ∈ E` via `ρ = 0`
  have h0_mem : (0 : ℝ) ∈ E := by
    refine ⟨⟨le_rfl, zero_le_one⟩, 0, ?_⟩
    rw [isKazdanWarnerSol_iff_kazdanWarnerMap_eq_zero (b := fun s ↦ 0 * b s) (by fun_prop)
      (0 : Lp ℝ 2 (volume : Measure ℝ))
      ((Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)).trans
        (Filter.Eventually.of_forall fun _ ↦ by simp)) 0]
    simp [kazdanWarnerMap]
  -- Step 2: `E` is open in `Icc 0 1` via `HasStrictFDerivAt.toOpenPartialHomeomorph` on `ℱ_0`
  have hE_open : IsOpen (Subtype.val ⁻¹' E : Set (Icc (0 : ℝ) 1)) := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨r₀, hr₀_icc⟩ hr₀_mem
    obtain ⟨_, ρ₀, hρ₀⟩ := hr₀_mem
    have hF0_eq : kazdanWarnerMap 0 ρ₀ = -(r₀ • bL2) := by
      have hFr : kazdanWarnerMap (r₀ • bL2) ρ₀ = 0 :=
        (isKazdanWarnerSol_iff_kazdanWarnerMap_eq_zero (continuous_const.mul hb_cont)
          (r₀ • bL2) ((Lp.coeFn_smul r₀ bL2).trans (hbL2.mono fun s hs ↦ by simp [hs])) ρ₀).mp hρ₀
      have hsplit : kazdanWarnerMap (r₀ • bL2) ρ₀ = kazdanWarnerMap 0 ρ₀ + r₀ • bL2 := by
        simp [kazdanWarnerMap]
      rw [hsplit, add_eq_zero_iff_eq_neg] at hFr
      exact hFr
    have hf_cle : HasStrictFDerivAt (kazdanWarnerMap 0)
        (kazdanWarnerDerivCLE ρ₀ :
          Wkp (volume : Measure ℝ) ⊤ 2 2 →L[ℝ] Lp ℝ 2 (volume : Measure ℝ)) ρ₀ := by
      rw [kazdanWarnerDerivCLE_toContinuousLinearMap]
      exact hasStrictFDerivAt_kazdanWarnerMap 0 ρ₀
    let φ := hf_cle.toOpenPartialHomeomorph (kazdanWarnerMap 0)
    have hρ₀_src : ρ₀ ∈ φ.source := hf_cle.mem_toOpenPartialHomeomorph_source
    have htarget : -(r₀ • bL2) ∈ φ.target := by
      rw [← hF0_eq]
      exact φ.map_source hρ₀_src
    have hcont_rhs : Continuous (fun p : Icc (0 : ℝ) 1 ↦ -((p : ℝ) • bL2)) :=
      (continuous_subtype_val.smul continuous_const).neg
    filter_upwards [hcont_rhs.continuousAt.preimage_mem_nhds (φ.open_target.mem_nhds htarget)] with
      p hp
    refine ⟨p.2, φ.symm (-((p : ℝ) • bL2)), ?_⟩
    rw [isKazdanWarnerSol_iff_kazdanWarnerMap_eq_zero (b := fun s ↦ (p : ℝ) * b s)
      (continuous_const.mul hb_cont) ((p : ℝ) • bL2) ((Lp.coeFn_smul (p : ℝ) bL2).trans
        (hbL2.mono fun s hs ↦ by simp [hs]))]
    have hright := φ.right_inv hp
    change kazdanWarnerMap 0 (φ.symm (-((p : ℝ) • bL2))) = -((p : ℝ) • bL2) at hright
    dsimp [kazdanWarnerMap] at hright ⊢
    rw [add_zero] at hright
    rw [hright, neg_add_cancel]
  -- Step 3: `E` is closed in `Icc 0 1` via uniform `W^{2,2}` bound + weak sequential compactness
  have hE_closed : IsClosed (Subtype.val ⁻¹' E : Set (Icc (0 : ℝ) 1)) := by
    rw [← isSeqClosed_iff_isClosed]
    intro u p hu_mem hp_tendsto
    choose ρ hρ using fun n ↦ (hu_mem n).2
    let B : ℝ := ∫ s, b s
    let L : ℝ := ‖bL2‖
    have hB0 : 0 ≤ B := integral_nonneg hb_nonneg
    have hL0 : 0 ≤ L := norm_nonneg bL2
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      continuous_kazdanWarnerBoundConst.continuousOn
    let R : ℝ := max M 0
    have hρ_bound : ∀ n : ℕ, ρ n ∈ Metric.closedBall (0 : Wkp (volume : Measure ℝ) ⊤ 2 2) R :=
      fun n ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hr0 : 0 ≤ (u n : ℝ) := (u n).2.1
        have hr1 : (u n : ℝ) ≤ 1 := (u n).2.2
        have hBn : ∫ s, (u n : ℝ) * b s ≤ B := by
          rw [MeasureTheory.integral_const_mul]
          exact mul_le_of_le_one_left hB0 hr1
        have hBn0 : 0 ≤ ∫ s, (u n : ℝ) * b s :=
          integral_nonneg fun s ↦ mul_nonneg hr0 (hb_nonneg s)
        have hLn : ‖(u n : ℝ) • bL2‖ ≤ L := by
          rw [norm_smul, Real.norm_of_nonneg hr0]
          exact mul_le_of_le_one_left hL0 hr1
        have hwbo := exists_continuous_kazdanWarner_w22_bound (continuous_const.mul hb_cont)
          (fun s ↦ mul_nonneg hr0 (hb_nonneg s)) (hb_int.const_mul _)
          ((u n : ℝ) • bL2) ((Lp.coeFn_smul (u n : ℝ) bL2).trans
            (hbL2.mono fun s hs ↦ by simp [hs])) (hρ n)
        have hM_apply := hM ((∫ s, (u n : ℝ) * b s), ‖(u n : ℝ) • bL2‖)
          ⟨⟨hBn0, hBn⟩, ⟨norm_nonneg _, hLn⟩⟩
        rw [Real.norm_eq_abs] at hM_apply
        exact hwbo.trans ((le_abs_self _).trans (hM_apply.trans (le_max_left _ _)))
    have huc : UniformConvexSpace (Wkp (volume : Measure ℝ) ⊤ 2 2) := ⟨fun {ε} hε ↦ by
      refine ⟨min 1 (ε ^ 2 / 4), lt_min zero_lt_one (by positivity), fun {x} hx {y} hy hxy ↦ ?_⟩
      have pv := parallelogram_law_with_norm ℝ (h2ValueL x) (h2ValueL y)
      have pd := parallelogram_law_with_norm ℝ (h2DerivL x) (h2DerivL y)
      have ps := parallelogram_law_with_norm ℝ (h2SecondDerivL x) (h2SecondDerivL y)
      rw [← map_add, ← map_sub] at pv pd ps
      have hpar : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
        rw [norm_sq_h2_eq (x + y), norm_sq_h2_eq (x - y), norm_sq_h2_eq x, norm_sq_h2_eq y]
        linarith
      rw [hx, hy] at hpar
      have hmin1 : min 1 (ε ^ 2 / 4) ≤ 1 := min_le_left _ _
      have hmin2 : min 1 (ε ^ 2 / 4) ≤ ε ^ 2 / 4 := min_le_right _ _
      have hsq : ‖x + y‖ ^ 2 ≤ (2 - min 1 (ε ^ 2 / 4)) ^ 2 := by
        nlinarith [sq_nonneg (min 1 (ε ^ 2 / 4)), sq_nonneg (‖x - y‖ - ε), sq_nonneg (‖x - y‖ + ε)]
      nlinarith [norm_nonneg (x + y)]⟩
    have hball_compact :
        IsCompact (closure (toWeakSpace ℝ (Wkp (volume : Measure ℝ) ⊤ 2 2) ''
          Metric.closedBall (0 : Wkp (volume : Measure ℝ) ⊤ 2 2) R)) := by
      have hc := isCompact_toWeakSpace_closedBall
        (@surjective_inclusionInDoubleDual_of_uniformConvexSpace ℝ
          (Wkp (volume : Measure ℝ) ⊤ 2 2) _ _ _ huc _)
        (0 : Wkp (volume : Measure ℝ) ⊤ 2 2) R
      rwa [hc.isClosed.closure_eq]
    obtain ⟨ρInf, φ, hφ_mono, hρ_weak⟩ :=
      tendsto_subseq_toWeakSpace_of_isCompact_closure hball_compact hρ_bound
    have hr_sub : Tendsto (fun k ↦ (u (φ k) : ℝ)) atTop (𝓝 (p : ℝ)) :=
      (continuous_subtype_val.tendsto p).comp (hp_tendsto.comp hφ_mono.tendsto_atTop)
    refine ⟨p.2, ρInf, ?_⟩
    -- Pass to the limit via FTC + Dominated Convergence on `[0, d]`
    let FInf : ℝ → ℝ := fun s ↦ 1 - Real.exp (-h2ContCLM ρInf s) - (p : ℝ) * b s
    have hFInf_cont : Continuous FInf :=
      (continuous_const.sub (Real.continuous_exp.comp (h2ContCLM ρInf).continuous.neg)).sub
        (continuous_const.mul hb_cont)
    have hftc_lim : ∀ d : ℝ,
        h2DerivContCLM ρInf d - h2DerivContCLM ρInf 0 = ∫ s in (0 : ℝ)..d, FInf s := fun d ↦ by
      have h_lhs : Tendsto (fun k ↦ h2DerivContCLM (ρ (φ k)) d - h2DerivContCLM (ρ (φ k)) 0)
          atTop (𝓝 (h2DerivContCLM ρInf d - h2DerivContCLM ρInf 0)) := by
        let evd : Wkp (volume : Measure ℝ) ⊤ 2 2 →L[ℝ] ℝ :=
          (BoundedContinuousFunction.evalCLM ℝ d).comp h2DerivContCLM
        let ev0 : Wkp (volume : Measure ℝ) ⊤ 2 2 →L[ℝ] ℝ :=
          (BoundedContinuousFunction.evalCLM ℝ 0).comp h2DerivContCLM
        have hd_lim :=
          ((WeakBilin.eval_continuous
              (topDualPairing ℝ (Wkp (volume : Measure ℝ) ⊤ 2 2)).flip evd).tendsto
            (toWeakSpace ℝ _ ρInf)).comp hρ_weak
        have h0_lim :=
          ((WeakBilin.eval_continuous
              (topDualPairing ℝ (Wkp (volume : Measure ℝ) ⊤ 2 2)).flip ev0).tendsto
            (toWeakSpace ℝ _ ρInf)).comp hρ_weak
        exact hd_lim.sub h0_lim
      let Fk : ℕ → ℝ → ℝ := fun k s ↦
        1 - Real.exp (-h2ContCLM (ρ (φ k)) s) - (u (φ k) : ℝ) * b s
      have hFk_eq : ∀ k : ℕ,
          h2DerivContCLM (ρ (φ k)) d - h2DerivContCLM (ρ (φ k)) 0 = ∫ s in (0 : ℝ)..d, Fk k s :=
        fun k ↦ by
          have h1 : Differentiable ℝ (h2DerivContCLM (ρ (φ k))) := by
            rw [← deriv_h2ContCLM]
            simpa only [iteratedDeriv_one] using
              (hρ (φ k)).1.differentiable_iteratedDeriv 1 (by norm_num)
          have h2 : ∀ s : ℝ, deriv (h2DerivContCLM (ρ (φ k))) s = Fk k s := fun s ↦ by
            rw [← deriv_h2ContCLM]
            have hstep : deriv (deriv (h2ContCLM (ρ (φ k)))) s =
                iteratedDeriv 2 (h2ContCLM (ρ (φ k))) s := by
              rw [iteratedDeriv_succ, iteratedDeriv_one]
            rw [hstep, (hρ (φ k)).2 s]
          have hcont_k : Continuous (Fk k) :=
            (continuous_const.sub (Real.continuous_exp.comp
              (h2ContCLM (ρ (φ k))).continuous.neg)).sub (continuous_const.mul hb_cont)
          refine (integral_eq_sub_of_hasDerivAt (fun s _ ↦ ?_)
            (hcont_k.intervalIntegrable (μ := volume) 0 d)).symm
          rw [← h2 s]
          exact (h1 s).hasDerivAt
      have h_rhs : Tendsto (fun k ↦ ∫ s in (0 : ℝ)..d, Fk k s) atTop
          (𝓝 (∫ s in (0 : ℝ)..d, FInf s)) := by
        refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
          (fun s ↦ (1 + Real.exp R) + b s) ?_ ?_ ?_ ?_
        · exact Filter.Eventually.of_forall fun k ↦
            ((continuous_const.sub (Real.continuous_exp.comp
              (h2ContCLM (ρ (φ k))).continuous.neg)).sub
              (continuous_const.mul hb_cont)).aestronglyMeasurable
        · refine Filter.Eventually.of_forall fun k ↦ Filter.Eventually.of_forall fun s _ ↦ ?_
          have hρ_le : |h2ContCLM (ρ (φ k)) s| ≤ R := by
            have hb_norm := hρ_bound (φ k)
            rw [Metric.mem_closedBall, dist_zero_right] at hb_norm
            exact (abs_h2ContCLM_le_norm (ρ (φ k)) s).trans hb_norm
          have hexp_le : Real.exp (-h2ContCLM (ρ (φ k)) s) ≤ Real.exp R :=
            Real.exp_le_exp.mpr (by linarith [neg_abs_le (h2ContCLM (ρ (φ k)) s)])
          have hu_nn : 0 ≤ (u (φ k) : ℝ) * b s :=
            mul_nonneg (u (φ k)).2.1 (hb_nonneg s)
          have hu_le : (u (φ k) : ℝ) * b s ≤ b s :=
            mul_le_of_le_one_left (hb_nonneg s) (u (φ k)).2.2
          rw [Real.norm_eq_abs, abs_le]
          constructor <;> linarith [Real.exp_pos (-h2ContCLM (ρ (φ k)) s), hb_nonneg s]
        · exact (continuous_const.add hb_cont).intervalIntegrable (μ := volume) 0 d
        · refine Filter.Eventually.of_forall fun s _ ↦ ?_
          have hs_lim : Tendsto (fun k ↦ h2ContCLM (ρ (φ k)) s) atTop (𝓝 (h2ContCLM ρInf s)) :=
            tendsto_h2ContCLM_of_tendsto_toWeakSpace hρ_weak s
          have hexp_lim : Tendsto (fun k ↦ Real.exp (-h2ContCLM (ρ (φ k)) s)) atTop
              (𝓝 (Real.exp (-h2ContCLM ρInf s))) :=
            (Real.continuous_exp.tendsto _).comp hs_lim.neg
          exact (tendsto_const_nhds.sub hexp_lim).sub (hr_sub.mul_const (b s))
      simp_rw [hFk_eq] at h_lhs
      exact tendsto_nhds_unique h_lhs h_rhs
    have hderiv_hasDeriv : ∀ d : ℝ, HasDerivAt (h2DerivContCLM ρInf) (FInf d) d := fun d ↦ by
      have heq : (h2DerivContCLM ρInf : ℝ → ℝ) =
          fun x ↦ h2DerivContCLM ρInf 0 + ∫ s in (0 : ℝ)..x, FInf s :=
        funext fun x ↦ by linarith [hftc_lim x]
      rw [heq]
      exact (intervalIntegral.integral_hasDerivAt_right
        (hFInf_cont.intervalIntegrable (μ := volume) 0 d)
        hFInf_cont.stronglyMeasurable.stronglyMeasurableAtFilter
        hFInf_cont.continuousAt).const_add _
    have hc2_ρInf : ContDiff ℝ 2 (h2ContCLM ρInf) := by
      rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl, contDiff_succ_iff_deriv]
      refine ⟨fun x ↦ (hasDerivAt_h2ContCLM ρInf x).differentiableAt, by simp, ?_⟩
      rw [deriv_h2ContCLM]
      exact contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hderiv_hasDeriv x).differentiableAt, by
        rw [show deriv (h2DerivContCLM ρInf) = FInf from funext fun x ↦ (hderiv_hasDeriv x).deriv]
        exact hFInf_cont⟩
    refine ⟨hc2_ρInf, fun s ↦ ?_⟩
    rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_h2ContCLM]
    exact (hderiv_hasDeriv s).deriv
  -- Step 4: Connectedness of `[0, 1]` yields `1 ∈ E`
  have hconn : ConnectedSpace (Icc (0 : ℝ) 1) :=
    Subtype.connectedSpace (isConnected_Icc zero_le_one)
  have h_univ : (Subtype.val ⁻¹' E : Set (Icc (0 : ℝ) 1)) = univ :=
    IsClopen.eq_univ (s := (Subtype.val ⁻¹' E : Set (Icc (0 : ℝ) 1))) ⟨hE_closed, hE_open⟩
      ⟨⟨0, ⟨le_rfl, zero_le_one⟩⟩, h0_mem⟩
  have h1_mem : (1 : ℝ) ∈ E := by
    have h := Set.ext_iff.mp h_univ ⟨1, ⟨zero_le_one, le_rfl⟩⟩
    exact h.mpr trivial
  obtain ⟨_, ρ, hρ⟩ := h1_mem
  have hρ_sol : IsKazdanWarnerSol b ρ := by
    simpa only [one_mul] using hρ
  exact ⟨ρ, ⟨hρ_sol, kazdanWarner_nonneg hb_nonneg hρ_sol⟩,
    fun ρ' hρ' ↦ kazdanWarner_unique hρ'.1 hρ_sol⟩

/-! ### Counterexample for `C^∞(ℝ) ∩ L¹(ℝ) ⊄ L²(ℝ)` (`Section 3`) -/

section Counterexample

private def kwBump (t : ℝ) : ℝ :=
  Real.smoothTransition (2 + 4 * t) * Real.smoothTransition (2 - 4 * t)

private lemma contDiff_kwBump : ContDiff ℝ ∞ kwBump :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))

private lemma kwBump_nonneg (t : ℝ) : 0 ≤ kwBump t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private lemma kwBump_le_one (t : ℝ) : kwBump t ≤ 1 := by
  have h1 := Real.smoothTransition.le_one (2 + 4 * t)
  have h2 := Real.smoothTransition.le_one (2 - 4 * t)
  have h02 := Real.smoothTransition.nonneg (2 - 4 * t)
  unfold kwBump
  exact (mul_le_mul h1 h2 h02 zero_le_one).trans_eq (one_mul 1)

private lemma kwBump_eq_one_of_abs_le {t : ℝ} (ht : |t| ≤ 1 / 4) : kwBump t = 1 := by
  have h1 : -(1 / 4 : ℝ) ≤ t := (abs_le.mp ht).1
  have h2 : t ≤ 1 / 4 := (abs_le.mp ht).2
  simp [kwBump, Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ 2 + 4 * t),
    Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ 2 - 4 * t)]

private lemma kwBump_eq_zero_of_abs_ge {t : ℝ} (ht : 1 / 2 ≤ |t|) : kwBump t = 0 := by
  rcases le_abs.mp ht with hpos | hneg
  · simp [kwBump, Real.smoothTransition.zero_of_nonpos (by linarith : 2 - 4 * t ≤ 0)]
  · simp [kwBump, Real.smoothTransition.zero_of_nonpos (by linarith : 2 + 4 * t ≤ 0)]

private def kwSpike (n : ℕ) (s : ℝ) : ℝ :=
  ((n : ℝ) + 1) * kwBump (((n : ℝ) + 1) ^ 3 * (s - (n : ℝ)))

private lemma contDiff_kwSpike (n : ℕ) : ContDiff ℝ ∞ (kwSpike n) :=
  contDiff_const.mul (contDiff_kwBump.comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const)))

private lemma kwSpike_nonneg (n : ℕ) (s : ℝ) : 0 ≤ kwSpike n s :=
  mul_nonneg (by positivity) (kwBump_nonneg _)

private lemma kwSpike_le (n : ℕ) (s : ℝ) : kwSpike n s ≤ (n : ℝ) + 1 := by
  simpa [kwSpike] using mul_le_of_le_one_right (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
    (kwBump_le_one _)

private lemma kwSpike_eq_zero_of_abs_ge (n : ℕ) {s : ℝ}
    (hs : (1 / 2 : ℝ) * (((n : ℝ) + 1) ^ 3)⁻¹ ≤ |s - (n : ℝ)|) :
    kwSpike n s = 0 := by
  have hpos : (0 : ℝ) < ((n : ℝ) + 1) ^ 3 := by positivity
  have habs : (1 / 2 : ℝ) ≤ |((n : ℝ) + 1) ^ 3 * (s - (n : ℝ))| := by
    rw [abs_mul, abs_of_pos hpos]
    calc (1 / 2 : ℝ) = ((n : ℝ) + 1) ^ 3 * ((1 / 2 : ℝ) * (((n : ℝ) + 1) ^ 3)⁻¹) := by
          field_simp
      _ ≤ ((n : ℝ) + 1) ^ 3 * |s - (n : ℝ)| := mul_le_mul_of_nonneg_left hs hpos.le
  simp [kwSpike, kwBump_eq_zero_of_abs_ge habs]

private lemma kwSpike_eq_zero_of_lt (n : ℕ) {s : ℝ} (hs : s < (n : ℝ) - 1 / 2) :
    kwSpike n s = 0 := by
  refine kwSpike_eq_zero_of_abs_ge n ?_
  have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 3 :=
    one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hinv : (((n : ℝ) + 1) ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  have habs : (1 / 2 : ℝ) ≤ |s - (n : ℝ)| := by
    rw [abs_of_neg (by linarith)]
    linarith
  nlinarith

private lemma kwSpike_eq_of_abs_le (n : ℕ) {s : ℝ}
    (hs : |s - (n : ℝ)| ≤ (1 / 4 : ℝ) * (((n : ℝ) + 1) ^ 3)⁻¹) :
    kwSpike n s = (n : ℝ) + 1 := by
  have hpos : (0 : ℝ) < ((n : ℝ) + 1) ^ 3 := by positivity
  have habs : |((n : ℝ) + 1) ^ 3 * (s - (n : ℝ))| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_pos hpos]
    calc ((n : ℝ) + 1) ^ 3 * |s - (n : ℝ)|
        ≤ ((n : ℝ) + 1) ^ 3 * ((1 / 4 : ℝ) * (((n : ℝ) + 1) ^ 3)⁻¹) :=
          mul_le_mul_of_nonneg_left hs hpos.le
      _ = 1 / 4 := by field_simp
  simp [kwSpike, kwBump_eq_one_of_abs_le habs]

private def kwCounterexampleB (s : ℝ) : ℝ :=
  ∑' n : ℕ, kwSpike n s

private lemma kwCounterexampleB_eq_finset_sum {R : ℝ} (N : ℕ) (hRN : R + 1 ≤ (N : ℝ))
    {s : ℝ} (hs : s < R) :
    kwCounterexampleB s = ∑ n ∈ Finset.range N, kwSpike n s := by
  refine tsum_eq_sum fun n hn ↦ ?_
  rw [Finset.mem_range, not_lt] at hn
  refine kwSpike_eq_zero_of_lt n ?_
  have hn_cast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

private lemma contDiff_kwCounterexampleB : ContDiff ℝ ∞ kwCounterexampleB := by
  refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
  let N : ℕ := Nat.ceil (|x| + 3)
  have hxN : (x + 1) + 1 ≤ (N : ℝ) := by
    have h1 : |x| + 3 ≤ (N : ℝ) := Nat.le_ceil _
    linarith [le_abs_self x]
  have hsum_cd : ContDiffAt ℝ ∞ (fun s ↦ ∑ n ∈ Finset.range N, kwSpike n s) x :=
    (ContDiff.sum fun n _ ↦ contDiff_kwSpike n).contDiffAt
  refine hsum_cd.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds (by linarith : x < x + 1)] with s hs
  exact kwCounterexampleB_eq_finset_sum N hxN hs

private lemma kwCounterexampleB_nonneg (s : ℝ) : 0 ≤ kwCounterexampleB s :=
  tsum_nonneg fun n ↦ kwSpike_nonneg n s

private lemma kwSpike_le_kwCounterexampleB (n : ℕ) (s : ℝ) :
    kwSpike n s ≤ kwCounterexampleB s := by
  have hs_fin : Summable (fun k : ℕ ↦ kwSpike k s) := by
    refine summable_of_ne_finset_zero (s := Finset.range (Nat.ceil (|s| + 3))) fun k hk ↦ ?_
    rw [Finset.mem_range, not_lt] at hk
    refine kwSpike_eq_zero_of_lt k ?_
    have hk_cast : (Nat.ceil (|s| + 3) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h1 : |s| + 3 ≤ (Nat.ceil (|s| + 3) : ℝ) := Nat.le_ceil _
    linarith [le_abs_self s]
  exact Summable.le_tsum hs_fin n (fun k _ ↦ kwSpike_nonneg k s)

private lemma integrable_kwCounterexampleB : Integrable kwCounterexampleB volume := by
  refine ⟨contDiff_kwCounterexampleB.continuous.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hpt : ∀ s : ℝ, ‖kwCounterexampleB s‖ₑ = ∑' n : ℕ, ENNReal.ofReal (kwSpike n s) :=
    fun s ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (kwCounterexampleB_nonneg s)]
      let N : ℕ := Nat.ceil (|s| + 3)
      have hsN : (s + 1) + 1 ≤ (N : ℝ) := by
        have h1 : |s| + 3 ≤ (N : ℝ) := Nat.le_ceil _
        linarith [le_abs_self s]
      have hzero : ∀ k ∉ Finset.range N, kwSpike k s = 0 := fun k hk ↦ by
        rw [Finset.mem_range, not_lt] at hk
        exact kwSpike_eq_zero_of_lt k (by
          have hk' : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          linarith)
      rw [kwCounterexampleB_eq_finset_sum N hsN (by linarith)]
      have hts : ∑' k : ℕ, ENNReal.ofReal (kwSpike k s) =
          ∑ k ∈ Finset.range N, ENNReal.ofReal (kwSpike k s) :=
        tsum_eq_sum fun k hk ↦ by rw [hzero k hk, ENNReal.ofReal_zero]
      rw [hts, ENNReal.ofReal_sum_of_nonneg fun k _ ↦ kwSpike_nonneg k s]
  simp_rw [hpt]
  rw [lintegral_tsum fun n ↦ (contDiff_kwSpike n).continuous.measurable.ennreal_ofReal.aemeasurable]
  have hle_n : ∀ n : ℕ,
      ∫⁻ s : ℝ, ENNReal.ofReal (kwSpike n s) ≤
        ENNReal.ofReal (2 / ((n : ℝ) + 1) ^ 2) := fun n ↦ by
    let r : ℝ := (1 / 2 : ℝ) * (((n : ℝ) + 1) ^ 3)⁻¹
    let a : ℝ := (n : ℝ) - r
    let b : ℝ := (n : ℝ) + r
    have hr_pos : 0 < r := by positivity
    have hab : a ≤ b := by dsimp [a, b]; linarith
    have hle_ind : ∀ s : ℝ,
        ENNReal.ofReal (kwSpike n s) ≤
          (Icc a b).indicator (fun _ ↦ ENNReal.ofReal ((n : ℝ) + 1)) s := fun s ↦ by
      by_cases hs : s ∈ Icc a b
      · rw [Set.indicator_of_mem hs]
        exact ENNReal.ofReal_le_ofReal (kwSpike_le n s)
      · rw [Set.indicator_of_notMem hs]
        have habs : r ≤ |s - (n : ℝ)| := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hs
          rcases hs with hlt | hgt
          · rw [abs_of_neg (by dsimp [a] at hlt; linarith)]
            dsimp [a] at hlt; linarith
          · rw [abs_of_nonneg (by dsimp [b] at hgt; linarith)]
            dsimp [b] at hgt; linarith
        rw [kwSpike_eq_zero_of_abs_ge n habs, ENNReal.ofReal_zero]
    calc ∫⁻ s : ℝ, ENNReal.ofReal (kwSpike n s)
        ≤ ∫⁻ s : ℝ, (Icc a b).indicator (fun _ ↦ ENNReal.ofReal ((n : ℝ) + 1)) s :=
          lintegral_mono hle_ind
      _ = ENNReal.ofReal ((n : ℝ) + 1) * volume (Icc a b) :=
          lintegral_indicator_const measurableSet_Icc _
      _ = ENNReal.ofReal ((n : ℝ) + 1) * ENNReal.ofReal (b - a) := by
          rw [Real.volume_Icc]
      _ = ENNReal.ofReal (((n : ℝ) + 1) * (b - a)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (2 / ((n : ℝ) + 1) ^ 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hba : b - a = (((n : ℝ) + 1) ^ 3)⁻¹ := by dsimp [a, b, r]; ring
          rw [hba]
          have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have heq : ((n : ℝ) + 1) * (((n : ℝ) + 1) ^ 3)⁻¹ = 1 / ((n : ℝ) + 1) ^ 2 := by
            field_simp
          rw [heq]
          exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have hsum_real : Summable (fun n : ℕ ↦ 2 / ((n : ℝ) + 1) ^ 2) := by
    have h1 : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2) := by
      convert (Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective Nat.succ_injective
        using 1
      ext n
      simp [Nat.cast_add, Nat.cast_one]
    convert h1.mul_left 2 using 1
    ext n
    ring
  have htop : ∑' n : ℕ, ENNReal.ofReal (2 / ((n : ℝ) + 1) ^ 2) < ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsum_real]
    exact ENNReal.ofReal_lt_top
  exact (tsum_le_tsum hle_n).trans_lt htop

private lemma not_memLp_two_kwCounterexampleB :
    ¬ MemLp kwCounterexampleB 2 volume := by
  intro hb2
  have hsq_int : Integrable (fun s : ℝ ↦ (kwCounterexampleB s) ^ 2) volume := by
    simpa only [Real.norm_eq_abs, sq_abs] using hb2.integrable_sq
  let J : ℕ → Set ℝ := fun n ↦
    Ioo ((n : ℝ) - (1 / 4 : ℝ) * (((n : ℝ) + 1) ^ 3)⁻¹)
        ((n : ℝ) + (1 / 4 : ℝ) * (((n : ℝ) + 1) ^ 3)⁻¹)
  have hJ_meas : ∀ n : ℕ, MeasurableSet (J n) := fun _ ↦ measurableSet_Ioo
  have hJ_disj : Pairwise (Function.onFun Disjoint J) := by
    intro m n hmn
    rw [Function.onFun, Set.disjoint_left]
    intro x hxm hxn
    have hm_le : (1 / 4 : ℝ) * (((m : ℝ) + 1) ^ 3)⁻¹ ≤ 1 / 4 := by
      have h1 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ 3 :=
        one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
      nlinarith [inv_le_one_of_one_le₀ h1]
    have hn_le : (1 / 4 : ℝ) * (((n : ℝ) + 1) ^ 3)⁻¹ ≤ 1 / 4 := by
      have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 3 :=
        one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      nlinarith [inv_le_one_of_one_le₀ h1]
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · have hmn1 : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt
      linarith [hxm.2, hxn.1]
    · have hnm1 : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hgt
      linarith [hxm.1, hxn.2]
  have hN_bound : ∀ N : ℕ,
      (1 / 2 : ℝ) * ∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 1) ≤
        ∫ s : ℝ, (kwCounterexampleB s) ^ 2 := fun N ↦ by
    have h_union :
        ∫ s in ⋃ n ∈ Finset.range N, J n, (kwCounterexampleB s) ^ 2 =
          ∑ n ∈ Finset.range N, ∫ s in J n, (kwCounterexampleB s) ^ 2 :=
      integral_biUnion_finset (Finset.range N) (fun n _ ↦ hJ_meas n)
        (fun m _ n _ hmn ↦ hJ_disj hmn) (fun n _ ↦ hsq_int.integrableOn)
    have h_le_total :
        ∫ s in ⋃ n ∈ Finset.range N, J n, (kwCounterexampleB s) ^ 2 ≤
          ∫ s : ℝ, (kwCounterexampleB s) ^ 2 := by
      conv_rhs => rw [← setIntegral_univ]
      exact setIntegral_mono_set hsq_int.integrableOn
        (ae_of_all _ fun s ↦ sq_nonneg _) (Eventually.of_forall fun _ _ ↦ mem_univ _)
    have h_each : ∀ n : ℕ,
        (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1)) ≤ ∫ s in J n, (kwCounterexampleB s) ^ 2 :=
      fun n ↦ by
        let r : ℝ := (1 / 4 : ℝ) * (((n : ℝ) + 1) ^ 3)⁻¹
        have hr_pos : 0 < r := by positivity
        have hconst_int : IntegrableOn (fun _ : ℝ ↦ ((n : ℝ) + 1) ^ 2) (J n) volume :=
          integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
        have h_mono :
            ∫ _ in J n, ((n : ℝ) + 1) ^ 2 ≤ ∫ s in J n, (kwCounterexampleB s) ^ 2 := by
          refine setIntegral_mono_on hconst_int hsq_int.integrableOn (hJ_meas n) fun s hs ↦ ?_
          have habs : |s - (n : ℝ)| ≤ r := abs_le.mpr ⟨by
            dsimp only [J, r] at hs ⊢; linarith [hs.1], by
            dsimp only [J, r] at hs ⊢; linarith [hs.2]⟩
          have hsp : kwSpike n s = (n : ℝ) + 1 := kwSpike_eq_of_abs_le n habs
          have hle := kwSpike_le_kwCounterexampleB n s
          rw [hsp] at hle
          exact pow_le_pow_left₀ (by positivity) hle 2
        have hval : ∫ _ in J n, ((n : ℝ) + 1) ^ 2 = (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1)) := by
          rw [setIntegral_const, Measure.real]
          simp only [J, Real.volume_Ioo, smul_eq_mul]
          rw [ENNReal.toReal_ofReal
            (by linarith [show (0 : ℝ) ≤ (1 / 4 : ℝ) * (((n : ℝ) + 1) ^ 3)⁻¹ by positivity])]
          have hlen : ((n : ℝ) + r) - ((n : ℝ) - r) = (1 / 2 : ℝ) * (((n : ℝ) + 1) ^ 3)⁻¹ := by
            dsimp [r]; ring
          have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          calc (((n : ℝ) + (1 / 4 : ℝ) * (((n : ℝ) + 1) ^ 3)⁻¹) -
                  ((n : ℝ) - (1 / 4 : ℝ) * (((n : ℝ) + 1) ^ 3)⁻¹)) * ((n : ℝ) + 1) ^ 2
              = ((1 / 2 : ℝ) * (((n : ℝ) + 1) ^ 3)⁻¹) * ((n : ℝ) + 1) ^ 2 := by
                rw [← hlen]
            _ = (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1)) := by field_simp
        linarith
    have h_sum_le :
        (1 / 2 : ℝ) * ∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 1) ≤
          ∑ n ∈ Finset.range N, ∫ s in J n, (kwCounterexampleB s) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun n _ ↦ h_each n
    linarith
  have hdiv := Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop
    (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp (hdiv.eventually_gt_atTop (∫ s : ℝ, (kwCounterexampleB s) ^ 2))
  linarith [hN N le_rfl, hN_bound N]

/-- **Counterexample to Section 3 (`lines 306–307, 354–355`, `Theorem 1`)**: there exists a
smooth nonnegative integrable function `b ∈ C^∞(ℝ) ∩ L¹(ℝ)` that does not belong to `L²(ℝ)`
and for which no `W^{2,2}(ℝ)` solution of `∂_s^2 ρ = 1 - e^{-ρ} - b` exists. -/
theorem exists_smooth_integrable_not_memLp_two_not_isKazdanWarnerSol :
    ∃ b : ℝ → ℝ,
      ContDiff ℝ ∞ b ∧
        (∀ s : ℝ, 0 ≤ b s) ∧
        Integrable b volume ∧
        ¬ MemLp b 2 volume ∧
        ¬ ∃ ρ : Wkp (volume : Measure ℝ) ⊤ 2 2, IsKazdanWarnerSol b ρ := by
  refine ⟨kwCounterexampleB, contDiff_kwCounterexampleB, kwCounterexampleB_nonneg,
    integrable_kwCounterexampleB, not_memLp_two_kwCounterexampleB, ?_⟩
  rintro ⟨ρ, hρ⟩
  apply not_memLp_two_kwCounterexampleB
  have h1 : MemLp (fun s : ℝ ↦ iteratedDeriv 2 (h2ContCLM ρ) s) 2 volume := by
    refine (Lp.memLp (h2SecondDerivL ρ)).ae_eq ?_
    filter_upwards [h2SecondDerivL_ae_eq_of_contDiff_two hρ.contDiff] with s hs
    exact hs
  have h2 : MemLp (fun s : ℝ ↦ 1 - Real.exp (-h2ContCLM ρ s)) 2 volume := by
    refine (Lp.memLp (h2ValueL ρ)).mono'
      (continuous_const.sub (Real.continuous_exp.comp
        (h2ContCLM ρ).continuous.neg)).aestronglyMeasurable ?_
    filter_upwards [(h2ContCLM_ae_eq ρ).symm] with t ht
    have hnn_t : 0 ≤ h2ContCLM ρ t := kazdanWarner_nonneg kwCounterexampleB_nonneg hρ t
    rw [Real.norm_eq_abs, abs_of_nonneg (by
      linarith [Real.exp_le_one_iff.mpr (by linarith : -h2ContCLM ρ t ≤ 0)]), ht]
    linarith [Real.add_one_le_exp (-h2ContCLM ρ t)]
  have heq : kwCounterexampleB = fun s : ℝ ↦
      (1 - Real.exp (-h2ContCLM ρ s)) - iteratedDeriv 2 (h2ContCLM ρ) s := by
    ext s
    linarith [hρ.iteratedDeriv_two s]
  rw [heq]
  exact h2.sub h1

end Counterexample

attribute [nolint defsWithUnderscore]
  IsKazdanWarnerSol
  kazdanWarnerBoundConst
  kazdanWarnerMap
  kazdanWarnerDerivCLM
  kazdanWarnerDerivCLE

end Papers.arxiv_2202_00281

