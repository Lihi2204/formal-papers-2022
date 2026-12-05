module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serena Dipierro, Aram Karakhanyan, Enrico
   Valdinoci, "Classification of global solutions of a free boundary problem in the plane",
   arXiv:2203.11663, https://arxiv.org/abs/2203.11663, DOI: https://doi.org/10.4171/ifb/494.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_11663.SpecialFunctions
public import PaperLib.Analysis.ODE.AnalyticSystem

import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Order.Field

/-!
# ODE Analysis for Planar Homogeneous Alt-Phillips Profiles

This module formalizes Section 7 of Serena Dipierro, Aram Karakhanyan, and Enrico
Valdinoci, *Classification of global solutions of a free boundary problem in the plane*
(`arXiv:2203.11663`), using the real-analytic autonomous ODE uniqueness and analyticity theorems
from `PaperLib.Analysis.ODE.AnalyticSystem`.

## Main declarations and source correspondence

In `namespace Papers.arxiv_2203_11663`:
* Autonomous first-order system (`odeField`, `odeField_def`, `odeField_apply`,
  `analyticAt_odeField`), closed-interval Cauchy uniqueness (`altPhillips_ode_eqOn_Icc`), and
  interior real-analyticity (`altPhillips_ode_analyticOnNhd`) of positive `C^2` solutions.
* Section 7, Lemma 7.1: `lemma_7_1_repaired`, `not_lemma_7_1_literal_unreflected`.
* Section 7, Remark 7.2: `bigPsi_two_eq`, `tStar_two_eq`, `upsilon_two_eq`.
* Section 7, Lemma 7.3: `not_lemma_7_3_literal`,
  `lemma_7_3_repaired`, `lemma_7_3_eq_const_of_kappa_eq`.

## Formalization Notes

* Lemma 7.1: Eq. `(OKMScoiJNSM45e63r8KAS-0)` holds on `[0, min T₀ t_*]`, while on
  `[t_*, T₀]` (when `T₀ > t_*`) symmetry gives `2 t_* - t = bigPsi a m (y t)`.
* Lemma 7.3: The literal claim that every strictly positive
  periodic `C^2` solution is constant is false (`y(t) = √(1/2 + 1/4 cos(2 t))` for `a = 2` is a
  `2π`-periodic counterexample in `not_lemma_7_3_literal`); at the minimum `t₀`, the conserved
  constant satisfies `κ ≤ (1 / a) * ((a - 1) / a)^{a - 1}` (not `≥`).
-/

public section

namespace Papers.arxiv_2203_11663

open Filter MeasureTheory Set
open scoped Topology

/-! ### Autonomous First-Order System, Cauchy Uniqueness, and Analyticity -/

/-- Autonomous vector field `(z₁, z₂) ↦ (z₂, -a z₁ - (a - 1)(z₂² - 1) / z₁)` corresponding to
the second-order ODE `y^2 + y y'' + (a - 1)(y^2 + (y')^2 - 1) = 0` on `{z₁ ≠ 0}`. -/
noncomputable def odeField (a : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.2, -a * z.1 - (a - 1) * (z.2 ^ 2 - 1) / z.1)

/-- Definitional unfolding of `odeField`. -/
theorem odeField_def (a : ℝ) :
    odeField a = fun z : ℝ × ℝ ↦ (z.2, -a * z.1 - (a - 1) * (z.2 ^ 2 - 1) / z.1) := by rfl

/-- Pointwise evaluation of `odeField`. -/
@[simp] theorem odeField_apply (a : ℝ) (z : ℝ × ℝ) :
    odeField a z = (z.2, -a * z.1 - (a - 1) * (z.2 ^ 2 - 1) / z.1) := by rfl

/-- Real-analyticity of `odeField a` away from the singular line `z.1 = 0`. -/
theorem analyticAt_odeField {a : ℝ} {z : ℝ × ℝ} (hz : z.1 ≠ 0) :
    AnalyticAt ℝ (odeField a) z := by
  have hf1 : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ p.1) z := (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt z
  have hf2 : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ p.2) z := (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt z
  exact hf2.prod (((analyticAt_const (v := -a)).mul hf1).sub
    ((analyticAt_const (v := a - 1)).mul ((hf2.pow 2).sub analyticAt_const) |>.div hf1 hz))

private lemma hasDerivAt_pair_odeField {a u v t : ℝ} {y : ℝ → ℝ}
    (hy : ContDiffOn ℝ 2 y (Ioo u v)) (ht : t ∈ Ioo u v) (hy_ne : y t ≠ 0)
    (hode : y t ^ 2 + y t * deriv (deriv y) t +
      (a - 1) * (y t ^ 2 + deriv y t ^ 2 - 1) = 0) :
    HasDerivAt (fun s ↦ (y s, deriv y s)) (odeField a (y t, deriv y t)) t := by
  have hc1 : ContDiffOn ℝ 1 (deriv y) (Ioo u v) := hy.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hdd : deriv (deriv y) t = -a * y t - (a - 1) * (deriv y t ^ 2 - 1) / y t := by
    field_simp [hy_ne]; linarith
  rw [odeField_apply, ← hdd]
  exact ((hy.differentiableOn (by norm_num)).differentiableAt
    (Ioo_mem_nhds ht.1 ht.2)).hasDerivAt.prodMk
    ((hc1.differentiableOn (by norm_num)).differentiableAt (Ioo_mem_nhds ht.1 ht.2)).hasDerivAt

/-- Closed-interval Cauchy uniqueness for positive `C^2` solutions of the Alt-Phillips angular
ODE `y^2 + y y'' + (a - 1)(y^2 + (y')^2 - 1) = 0`. -/
theorem altPhillips_ode_eqOn_Icc {a u v a₀ b₀ t₀ : ℝ} {y₁ y₂ : ℝ → ℝ}
    (h₁ : ContDiffOn ℝ 2 y₁ (Ioo u v)) (h₂ : ContDiffOn ℝ 2 y₂ (Ioo u v))
    (hsub : Icc a₀ b₀ ⊆ Ioo u v)
    (hpos₁ : ∀ t ∈ Icc a₀ b₀, 0 < y₁ t) (hpos₂ : ∀ t ∈ Icc a₀ b₀, 0 < y₂ t)
    (hode₁ : ∀ t ∈ Icc a₀ b₀,
      y₁ t ^ 2 + y₁ t * deriv (deriv y₁) t + (a - 1) * (y₁ t ^ 2 + deriv y₁ t ^ 2 - 1) = 0)
    (hode₂ : ∀ t ∈ Icc a₀ b₀,
      y₂ t ^ 2 + y₂ t * deriv (deriv y₂) t + (a - 1) * (y₂ t ^ 2 + deriv y₂ t ^ 2 - 1) = 0)
    (ht₀ : t₀ ∈ Icc a₀ b₀) (heq : y₁ t₀ = y₂ t₀) (hdeq : deriv y₁ t₀ = deriv y₂ t₀) :
    EqOn y₁ y₂ (Icc a₀ b₀) := by
  let Z₁ : ℝ → ℝ × ℝ := fun t ↦ (y₁ t, deriv y₁ t)
  let Z₂ : ℝ → ℝ × ℝ := fun t ↦ (y₂ t, deriv y₂ t)
  have hZ₁ : ∀ t ∈ Icc a₀ b₀, HasDerivWithinAt Z₁ (odeField a (Z₁ t)) (Icc a₀ b₀) t := fun t ht ↦
    (hasDerivAt_pair_odeField h₁ (hsub ht) (hpos₁ t ht).ne' (hode₁ t ht)).hasDerivWithinAt
  have hZ₂ : ∀ t ∈ Icc a₀ b₀, HasDerivWithinAt Z₂ (odeField a (Z₂ t)) (Icc a₀ b₀) t := fun t ht ↦
    (hasDerivAt_pair_odeField h₂ (hsub ht) (hpos₂ t ht).ne' (hode₂ t ht)).hasDerivWithinAt
  exact fun t ht ↦ congrArg Prod.fst <| ODE.eqOn_Icc_of_hasDerivWithinAt_autonomous_ode ht₀
    (Prod.ext heq hdeq) (fun t ht ↦ (hZ₁ t ht).continuousWithinAt)
    (fun t ht ↦ (hZ₂ t ht).continuousWithinAt) hZ₁ hZ₂
    (fun t ht ↦ analyticAt_odeField (hpos₁ t ht).ne') ht

/-- Interior real-analyticity of positive `C^2` solutions of the Alt-Phillips angular ODE. -/
theorem altPhillips_ode_analyticOnNhd {a u v : ℝ} {y : ℝ → ℝ}
    (hy : ContDiffOn ℝ 2 y (Ioo u v)) (hpos : ∀ t ∈ Ioo u v, 0 < y t)
    (hode : ∀ t ∈ Ioo u v,
      y t ^ 2 + y t * deriv (deriv y) t + (a - 1) * (y t ^ 2 + deriv y t ^ 2 - 1) = 0) :
    AnalyticOnNhd ℝ y (Ioo u v) := by
  intro t ht
  let a₀ : ℝ := (u + t) / 2; let b₀ : ℝ := (t + v) / 2
  have hsub : Icc a₀ b₀ ⊆ Ioo u v := fun s hs ↦
    ⟨lt_of_lt_of_le (by dsimp [a₀]; linarith [ht.1]) hs.1,
     lt_of_le_of_lt hs.2 (by dsimp [b₀]; linarith [ht.2])⟩
  have hZ : AnalyticAt ℝ (fun s ↦ (y s, deriv y s)) t :=
    ODE.analyticOnNhd_Ioo_of_hasDerivWithinAt_Icc
      (fun s hs ↦ (hasDerivAt_pair_odeField hy (hsub hs) (hpos s (hsub hs)).ne'
        (hode s (hsub hs))).hasDerivWithinAt)
      (fun s hs ↦ analyticAt_odeField (hpos s (hsub hs)).ne')
      t ⟨by dsimp [a₀]; linarith [ht.1], by dsimp [b₀]; linarith [ht.2]⟩
  exact AnalyticAt.comp (g := ContinuousLinearMap.fst ℝ ℝ ℝ)
    (f := fun s ↦ (y s, deriv y s))
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt (y t, deriv y t)) hZ

/-! ### Integrating Factor for the Angular ODE -/

private lemma rpow_two_mul_cancel {x a : ℝ} (hx : 0 < x) :
    x ^ (2 * (1 - a)) * x ^ (2 * (a - 1)) = 1 := by
  rw [← Real.rpow_add hx, show 2 * (1 - a) + 2 * (a - 1) = 0 by ring, Real.rpow_zero]

private lemma hasDerivAt_integratingFactor {a t : ℝ} {y : ℝ → ℝ}
    (hy_pos : 0 < y t) (hdy : DifferentiableAt ℝ y t) (hddy : DifferentiableAt ℝ (deriv y) t)
    (hode : y t ^ 2 + y t * deriv (deriv y) t +
      (a - 1) * (y t ^ 2 + deriv y t ^ 2 - 1) = 0) :
    HasDerivAt (fun s ↦ y s ^ (2 * (a - 1)) * (y s ^ 2 + deriv y s ^ 2 - 1)) 0 t := by
  have hrpow : HasDerivAt (fun s ↦ y s ^ (2 * (a - 1)))
      (2 * (a - 1) * y t ^ (2 * (a - 1) - 1) * deriv y t) t :=
    (hdy.hasDerivAt.rpow_const (Or.inl hy_pos.ne')).congr_deriv (by ring)
  have h1 : HasDerivAt (fun s ↦ y s ^ 2) (2 * y t * deriv y t) t := by
    simpa [Nat.cast_ofNat, pow_one, mul_assoc] using hdy.hasDerivAt.fun_pow 2
  have h2 : HasDerivAt (fun s ↦ deriv y s ^ 2) (2 * deriv y t * deriv (deriv y) t) t := by
    simpa [Nat.cast_ofNat, pow_one, mul_assoc] using hddy.hasDerivAt.fun_pow 2
  have hsplit : y t ^ (2 * (a - 1)) = y t ^ (2 * (a - 1) - 1) * y t := by
    rw [← Real.rpow_add_one hy_pos.ne']; congr 1; ring
  refine (hrpow.fun_mul ((h1.fun_add h2).sub_const 1)).congr_deriv ?_
  linear_combination 2 * y t ^ (2 * (a - 1) - 1) * deriv y t * hode +
    (2 * y t * deriv y t + 2 * deriv y t * deriv (deriv y) t) * hsplit

private lemma exists_first_integral_Ioo {a u v : ℝ} {y : ℝ → ℝ}
    (hc2 : ContDiffOn ℝ 2 y (Ioo u v)) (hy_pos : ∀ t ∈ Ioo u v, 0 < y t)
    (hode : ∀ t ∈ Ioo u v,
      y t ^ 2 + y t * deriv (deriv y) t + (a - 1) * (y t ^ 2 + deriv y t ^ 2 - 1) = 0) :
    ∃ m : ℝ, ∀ t ∈ Ioo u v, deriv y t ^ 2 = psi a m (y t) := by
  let F : ℝ → ℝ := fun t ↦ y t ^ (2 * (a - 1)) * (y t ^ 2 + deriv y t ^ 2 - 1)
  have hc1 : ContDiffOn ℝ 1 (deriv y) (Ioo u v) := hc2.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hF_deriv : ∀ t ∈ Ioo u v, HasDerivAt F 0 t := fun t ht ↦
    hasDerivAt_integratingFactor (hy_pos t ht)
      ((hc2.differentiableOn (by norm_num)).differentiableAt (Ioo_mem_nhds ht.1 ht.2))
      ((hc1.differentiableOn (by norm_num)).differentiableAt (Ioo_mem_nhds ht.1 ht.2))
      (hode t ht)
  obtain ⟨m, hm⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t ht ↦ (hF_deriv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hF_deriv t ht).deriv)
  refine ⟨m, fun t ht ↦ ?_⟩
  have hm_t := congrArg (y t ^ (2 * (1 - a)) * ·) (hm t ht)
  dsimp [F] at hm_t; rw [← mul_assoc, rpow_two_mul_cancel (hy_pos t ht), one_mul] at hm_t
  rw [psi_def]; linarith

/-! ### Section 7, Lemma 7.1: Repaired Statement and Disproof -/

private lemma admissible_of_sq_deriv_eq_psi {a T₀ m : ℝ} {y : ℝ → ℝ}
    (ha1 : 1 < a) (hT₀ : 0 < T₀) (hcont : ContinuousOn y (Icc 0 T₀)) (hy0 : y 0 = 0)
    (hy_pos : ∀ t ∈ Ioo 0 T₀, 0 < y t) (hsq : ∀ t ∈ Ioo 0 T₀, deriv y t ^ 2 = psi a m (y t)) :
    0 ≤ m := by
  by_contra! hm_neg
  have hexp : 0 < 2 * (a - 1) := by linarith
  have hlim0 : Tendsto (fun t ↦ y t ^ (2 * (a - 1))) (𝓝[Icc 0 T₀] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ ↦ x ^ (2 * (a - 1))) (y 0) := by
      rw [hy0]; exact Real.continuousAt_rpow_const 0 _ (Or.inr hexp.le)
    have hct := (hc.comp_continuousWithinAt (hcont 0 ⟨le_rfl, hT₀.le⟩)).tendsto
    dsimp only [Function.comp_def] at hct
    rwa [hy0, Real.zero_rpow hexp.ne'] at hct
  obtain ⟨ε, hε, hball⟩ :=
    Metric.mem_nhdsWithin_iff.mp (hlim0.eventually (Iio_mem_nhds (neg_pos.mpr hm_neg)))
  let t : ℝ := min (ε / 2) (T₀ / 2)
  have ht : t ∈ Ioo 0 T₀ := ⟨lt_min (half_pos hε) (half_pos hT₀),
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self hT₀)⟩
  have hlt : y t ^ (2 * (a - 1)) < -m := hball ⟨Metric.mem_ball.mpr (by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)), Ioo_subset_Icc_self ht⟩
  have hnonneg : 0 ≤ 1 + m * y t ^ (2 * (1 - a)) := by
    have := sq_nonneg (deriv y t); rw [hsq t ht, psi_def] at this; nlinarith [sq_nonneg (y t)]
  have hmul := mul_nonneg (Real.rpow_pos_of_pos (hy_pos t ht) (2 * (a - 1))).le hnonneg
  rw [mul_add, mul_left_comm _ m, mul_comm (y t ^ (2 * (a - 1))) (y t ^ (2 * (1 - a))),
    rpow_two_mul_cancel (hy_pos t ht), mul_one, mul_one] at hmul; linarith

private lemma lemma_7_1_upsilon_of_first_integral {a T₀ m : ℝ} {y : ℝ → ℝ}
    (ha : 0 < a) (ha1 : a ≠ 1) (hm : 1 < a → 0 ≤ m) (hT₀ : 0 < T₀)
    (hcont : ContinuousOn y (Icc 0 T₀)) (hc2 : ContDiffOn ℝ 2 y (Ioo 0 T₀))
    (hy0 : y 0 = 0) (hy_pos : ∀ t ∈ Ioo 0 T₀, 0 < y t)
    (hode : ∀ t ∈ Ioo 0 T₀,
      y t ^ 2 + y t * deriv (deriv y) t + (a - 1) * (y t ^ 2 + deriv y t ^ 2 - 1) = 0)
    (hsq : ∀ t ∈ Ioo 0 T₀, deriv y t ^ 2 = psi a m (y t)) :
    T₀ ≤ 2 * tStar a m ∧ EqOn y (upsilon a m) (Icc 0 T₀) := by
  have hys := yStar_pos ha ha1 hm
  have hts := tStar_pos ha ha1 hm
  have hlim : Tendsto y (𝓝[Icc 0 T₀] 0) (𝓝 0) := by
    simpa [hy0] using (hcont 0 ⟨le_rfl, hT₀.le⟩).tendsto
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hlim.eventually (Iio_mem_nhds hys))
  let M : ℝ := min T₀ (2 * tStar a m)
  have hM_pos : 0 < M := lt_min hT₀ (by positivity)
  let η : ℝ := min (ε / 2) (min (M / 2) (tStar a m / 2))
  have hη_pos : 0 < η := lt_min (half_pos hε) (lt_min (half_pos hM_pos) (half_pos hts))
  have hη_lt_T₀ : η < T₀ := lt_of_lt_of_le (lt_of_le_of_lt (min_le_right _ _)
    (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hM_pos))) (min_le_left _ _)
  have hy_lt : ∀ t ∈ Ioc 0 η, y t < yStar a m := fun t ht ↦ hball ⟨Metric.mem_ball.mpr (by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
    exact lt_of_le_of_lt ht.2 (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε))),
    ⟨ht.1.le, ht.2.trans hη_lt_T₀.le⟩⟩
  have hy_mem_Ioo : ∀ t ∈ Ioo 0 η, y t ∈ Ioo 0 (yStar a m) := fun t ht ↦
    ⟨hy_pos t ⟨ht.1, ht.2.trans hη_lt_T₀⟩, hy_lt t ⟨ht.1, ht.2.le⟩⟩
  have hy_mem_Icc : ∀ t ∈ Icc 0 η, y t ∈ Icc 0 (yStar a m) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [hy0]; exact ⟨le_rfl, hys.le⟩
    · exact ⟨(hy_pos t ⟨ht_pos, ht.2.trans_lt hη_lt_T₀⟩).le, (hy_lt t ⟨ht_pos, ht.2⟩).le⟩
  have hdiff_Ioo : ∀ t ∈ Ioo 0 η, HasDerivAt y (deriv y t) t := fun t ht ↦
    ((hc2.differentiableOn (by norm_num)).differentiableAt
      (Ioo_mem_nhds ht.1 (ht.2.trans hη_lt_T₀))).hasDerivAt
  have hcont_dy := hc2.continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)
  obtain ⟨c, hc_mem, hc_slope⟩ := exists_hasDerivAt_eq_slope y (deriv y) hη_pos
    (hcont.mono (Icc_subset_Icc_right hη_lt_T₀.le)) hdiff_Ioo
  have hc_pos : 0 < deriv y c := by
    rw [hc_slope, hy0, sub_zero, sub_zero]; exact div_pos (hy_pos η ⟨hη_pos, hη_lt_T₀⟩) hη_pos
  have hdy_ne : ∀ t ∈ Ioo 0 η, deriv y t ≠ 0 := fun t ht h0 ↦ by
    have hpsi := psi_pos_of_mem_Ioo ha ha1 hm (hy_mem_Ioo t ht)
    have hsq_t := hsq t ⟨ht.1, ht.2.trans hη_lt_T₀⟩
    rw [h0, zero_pow two_ne_zero] at hsq_t; linarith
  have hdy_pos : ∀ t ∈ Ioo 0 η, 0 < deriv y t := fun t ht ↦ by
    by_contra! hle
    have hlt : deriv y t < 0 := lt_of_le_of_ne hle (hdy_ne t ht)
    rcases le_total c t with hct | htc
    · obtain ⟨s, hs_m, hs0⟩ := intermediate_value_Icc' hct (hcont_dy.mono fun s hs ↦
        ⟨hc_mem.1.trans_le hs.1, hs.2.trans_lt (ht.2.trans hη_lt_T₀)⟩) ⟨hlt.le, hc_pos.le⟩
      exact hdy_ne s ⟨hc_mem.1.trans_le hs_m.1, hs_m.2.trans_lt ht.2⟩ hs0
    · obtain ⟨s, hs_m, hs0⟩ := intermediate_value_Icc htc (hcont_dy.mono fun s hs ↦
        ⟨ht.1.trans_le hs.1, hs.2.trans_lt (hc_mem.2.trans hη_lt_T₀)⟩) ⟨hlt.le, hc_pos.le⟩
      exact hdy_ne s ⟨ht.1.trans_le hs_m.1, hs_m.2.trans_lt hc_mem.2⟩ hs0
  have hy_eq_ups_Icc : ∀ t ∈ Icc 0 η, y t = upsilon a m t := fun t ht ↦ by
    have hbp : bigPsi a m (y t) = t := by
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simp [hy0]
      · have hG_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt (fun r ↦ bigPsi a m (y r) - r) 0 s :=
          fun s hs ↦ by
          have hsη : s ∈ Ioo 0 η := ⟨hs.1, hs.2.trans_le ht.2⟩
          have hcomp := (hasDerivAt_bigPsi ha ha1 hm (hy_mem_Ioo s hsη)).comp s (hdiff_Ioo s hsη)
          rw [← hsq s ⟨hsη.1, hsη.2.trans hη_lt_T₀⟩, Real.sqrt_sq (hdy_pos s hsη).le] at hcomp
          exact (hcomp.sub (hasDerivAt_id s)).congr_deriv
            (by rw [one_div_mul_cancel (hdy_ne s hsη), sub_self])
        obtain ⟨_, _, hs_slope⟩ := exists_hasDerivAt_eq_slope (fun r ↦ bigPsi a m (y r) - r)
          (fun _ ↦ 0) ht_pos (((continuousOn_bigPsi ha ha1 hm).comp (hcont.mono
            (Icc_subset_Icc_right (ht.2.trans_lt hη_lt_T₀).le)) fun s hs ↦
            hy_mem_Icc s ⟨hs.1, hs.2.trans ht.2⟩).sub continuousOn_id) hG_deriv
        rcases div_eq_zero_iff.mp hs_slope.symm with hnum | hden
        · simpa [hy0, sub_eq_zero] using hnum
        · linarith
    exact (upsilon_bigPsi ha ha1 hm (hy_mem_Icc t ht)).symm.trans (congrArg (upsilon a m) hbp)
  let a₀ : ℝ := η / 2
  have ha₀_pos : 0 < a₀ := half_pos hη_pos
  have ha₀_lt_η : a₀ < η := half_lt_self hη_pos
  have hy_eq_ups_Ioo : ∀ t ∈ Ioo 0 M, y t = upsilon a m t := fun t ht ↦ by
    rcases le_or_gt t a₀ with hle | hgt
    · exact hy_eq_ups_Icc t ⟨ht.1.le, hle.trans ha₀_lt_η.le⟩
    · have hsub : Icc a₀ t ⊆ Ioo 0 M := fun s hs ↦ ⟨ha₀_pos.trans_le hs.1, hs.2.trans_lt ht.2⟩
      have hev : y =ᶠ[𝓝 a₀] upsilon a m := Filter.mem_of_superset
        (Ioo_mem_nhds ha₀_pos ha₀_lt_η) fun s hs ↦ hy_eq_ups_Icc s ⟨hs.1.le, hs.2.le⟩
      exact altPhillips_ode_eqOn_Icc (a := a) (u := 0) (v := M) (a₀ := a₀) (b₀ := t) (t₀ := a₀)
        (hc2.mono (Ioo_subset_Ioo_right (min_le_left _ _)))
        ((contDiffOn_upsilon ha ha1 hm).mono (Ioo_subset_Ioo_right (min_le_right _ _))) hsub
        (fun s hs ↦ hy_pos s (Ioo_subset_Ioo_right (min_le_left _ _) (hsub hs)))
        (fun s hs ↦ upsilon_pos ha ha1 hm (Ioo_subset_Ioo_right (min_le_right _ _) (hsub hs)))
        (fun s hs ↦ hode s (Ioo_subset_Ioo_right (min_le_left _ _) (hsub hs)))
        (fun s hs ↦ upsilon_ode ha ha1 hm s (Ioo_subset_Ioo_right (min_le_right _ _) (hsub hs)))
        ⟨le_rfl, hgt.le⟩ (hy_eq_ups_Icc a₀ ⟨ha₀_pos.le, ha₀_lt_η.le⟩) hev.deriv_eq
        ⟨hgt.le, le_rfl⟩
  have hM_eq : y M = upsilon a m M := by
    have hle : 𝓝[<] M ≤ 𝓝[Icc 0 M] M :=
      le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Icc_mem_nhdsLT hM_pos))
    exact tendsto_nhds_unique ((hcont.mono (Icc_subset_Icc_right (min_le_left _ _)) M
      ⟨hM_pos.le, le_rfl⟩).mono_left hle) ((((continuousOn_upsilon ha ha1 hm).mono
      (Icc_subset_Icc_right (min_le_right _ _)) M ⟨hM_pos.le, le_rfl⟩).mono_left hle).congr'
      (eventually_of_mem (Ioo_mem_nhdsLT hM_pos) fun s hs ↦ (hy_eq_ups_Ioo s hs).symm))
  have hT_le : T₀ ≤ 2 * tStar a m := by
    by_contra! hgt
    have hpos_end := hy_pos (2 * tStar a m) ⟨by positivity, hgt⟩
    have hzero_end : y (2 * tStar a m) = upsilon a m (2 * tStar a m) := by
      simpa [M, min_eq_right hgt.le] using hM_eq
    rw [upsilon_two_tStar ha ha1 hm] at hzero_end; linarith
  refine ⟨hT_le, fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [hy0, upsilon_zero ha ha1 hm]
  · rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
    · simpa [M, min_eq_left hT_le] using hM_eq
    · exact hy_eq_ups_Ioo t ⟨ht_pos, lt_min ht_lt (ht_lt.trans_le hT_le)⟩

/-- **Repaired Lemma 7.1**: any positive solution `y ∈ C([0, T₀]) ∩ C^2((0, T₀))`
of `y^2 + y y'' + (a - 1)(y^2 + (y')^2 - 1) = 0` with `y(0) = 0` either equals `sin t` (or
`sin t + c (1 - cos t)` when `a = 1 / 2`) or equals `Υ(a, m, t)` for some `m ≠ 0` (with `m > 0`
if `a > 1`) satisfying `T₀ ≤ 2 t_*` and the reflected integral relation across `t_*`. -/
theorem lemma_7_1_repaired {a T₀ : ℝ} {y : ℝ → ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hT₀ : 0 < T₀)
    (hcont : ContinuousOn y (Icc 0 T₀)) (hc2 : ContDiffOn ℝ 2 y (Ioo 0 T₀))
    (hy0 : y 0 = 0) (hy_pos : ∀ t ∈ Ioo 0 T₀, 0 < y t)
    (hode : ∀ t ∈ Ioo 0 T₀,
      y t ^ 2 + y t * deriv (deriv y) t + (a - 1) * (y t ^ 2 + deriv y t ^ 2 - 1) = 0) :
    (a ≠ 1 / 2 ∧ T₀ ≤ Real.pi ∧ ∀ t ∈ Icc 0 T₀, y t = Real.sin t) ∨
    (a = 1 / 2 ∧ ∃ c : ℝ, T₀ ≤ 2 * tStar (1 / 2) (2 * c) ∧
      ∀ t ∈ Icc 0 T₀, y t = Real.sin t + c * (1 - Real.cos t)) ∨
    (∃ m : ℝ, m ≠ 0 ∧ (1 < a → 0 < m) ∧ T₀ ≤ 2 * tStar a m ∧
      (∀ t ∈ Icc 0 T₀, y t = upsilon a m t) ∧
      (∀ t ∈ Icc 0 T₀, if t ≤ tStar a m then t = bigPsi a m (y t)
        else 2 * tStar a m - t = bigPsi a m (y t))) := by
  obtain ⟨m, hsq⟩ := exists_first_integral_Ioo hc2 hy_pos hode
  have hm : 1 < a → 0 ≤ m := fun ha_gt ↦
    admissible_of_sq_deriv_eq_psi ha_gt hT₀ hcont hy0 hy_pos hsq
  obtain ⟨hT_le, heq⟩ :=
    lemma_7_1_upsilon_of_first_integral ha ha1 hm hT₀ hcont hc2 hy0 hy_pos hode hsq
  by_cases ha_half : a = 1 / 2
  · subst ha_half
    refine Or.inr (Or.inl ⟨rfl, m / 2, ?_, fun t ht ↦ ?_⟩)
    · simpa [show 2 * (m / 2) = m by ring] using hT_le
    · rw [heq ht, upsilon_one_half m ⟨ht.1, ht.2.trans hT_le⟩]
  · by_cases hm0 : m = 0
    · subst hm0
      rw [tStar_zero ha ha1, show 2 * (Real.pi / 2) = Real.pi by ring] at hT_le
      exact Or.inl ⟨ha_half, hT_le, fun t ht ↦ by
        rw [heq ht, upsilon_zero_eq_sin ha ha1 ⟨ht.1, ht.2.trans hT_le⟩]⟩
    · refine Or.inr (Or.inr ⟨m, hm0, fun ha_gt ↦ lt_of_le_of_ne (hm ha_gt) (Ne.symm hm0),
        hT_le, fun t ht ↦ heq ht, fun t ht ↦ ?_⟩)
      rw [heq ht]; split_ifs with hle
      · exact (bigPsi_upsilon ha ha1 hm ⟨ht.1, hle⟩).symm
      · exact (bigPsi_upsilon_of_ge_tStar ha ha1 hm ⟨(not_le.mp hle).le, ht.2.trans hT_le⟩).symm

private lemma two_pos : (0 : ℝ) < 2 := by norm_num
private lemma two_ne_one : (2 : ℝ) ≠ 1 := by norm_num
private lemma two_admissible {m : ℝ} (hm : 0 < m) : (1 : ℝ) < 2 → 0 ≤ m := fun _ ↦ hm.le

private lemma one_lt_yStar_two {m : ℝ} (hm : 0 < m) : 1 < yStar 2 m := by
  by_contra! hle
  have hpsi1 : psi 2 m 1 = m := by norm_num [psi_def]
  rcases eq_or_lt_of_le hle with h1 | hlt
  · have h0 := psi_yStar_eq_zero two_pos two_ne_one (two_admissible hm); rw [h1] at h0; linarith
  · linarith [psi_neg_of_gt two_pos two_ne_one (two_admissible hm) hlt]

/-- Disproof of the literal unreflected conclusion of Lemma 7.1: for `a = 2`,
`m = 1`, `T₀ = 2 t_*(2, 1)`, the profile `y = Υ(2, 1)` satisfies all hypotheses of Lemma 7.1, yet
is neither `sin t` nor satisfies `t = Ψ(2, m', y(t))` on `(0, T₀)` for any `m' : ℝ`. -/
theorem not_lemma_7_1_literal_unreflected :
    let a : ℝ := 2
    let T₀ : ℝ := 2 * tStar 2 1
    let y : ℝ → ℝ := upsilon 2 1
    0 < a ∧ a ≠ 1 ∧ 0 < T₀ ∧ ContinuousOn y (Icc 0 T₀) ∧ ContDiffOn ℝ 2 y (Ioo 0 T₀) ∧
      y 0 = 0 ∧ (∀ t ∈ Ioo 0 T₀, 0 < y t) ∧
      (∀ t ∈ Ioo 0 T₀,
        y t ^ 2 + y t * deriv (deriv y) t + (a - 1) * (y t ^ 2 + deriv y t ^ 2 - 1) = 0) ∧
      ¬ (∀ t ∈ Icc 0 T₀, y t = Real.sin t) ∧
      ∀ m' : ℝ, ¬ (∀ t ∈ Ioo 0 T₀, t = bigPsi 2 m' (y t)) := by
  intro a T₀ y
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  have hts : 0 < tStar 2 1 := tStar_pos two_pos two_ne_one (two_admissible h1)
  refine ⟨two_pos, two_ne_one, by positivity, continuousOn_upsilon two_pos two_ne_one
    (two_admissible h1), contDiffOn_upsilon two_pos two_ne_one (two_admissible h1),
    upsilon_zero two_pos two_ne_one (two_admissible h1),
    fun t ht ↦ upsilon_pos two_pos two_ne_one (two_admissible h1) ht,
    fun t ht ↦ upsilon_ode two_pos two_ne_one (two_admissible h1) t ht, ?_, ?_⟩
  · intro hsin
    have hys_eq : yStar 2 1 = Real.sin (tStar 2 1) := by
      simpa [y, upsilon_tStar two_pos two_ne_one (two_admissible h1)] using
        hsin (tStar 2 1) ⟨hts.le, by linarith⟩
    linarith [one_lt_yStar_two h1, Real.sin_le_one (tStar 2 1)]
  · intro m' hall
    have hsym : y (3 * tStar 2 1 / 2) = y (tStar 2 1 / 2) := by
      dsimp [y]
      rw [show (3 * tStar 2 1 / 2 : ℝ) = 2 * tStar 2 1 - tStar 2 1 / 2 by ring, upsilon_symm]
    have h1' := hall (tStar 2 1 / 2) ⟨by linarith, by dsimp [T₀]; linarith⟩
    have h2' := hall (3 * tStar 2 1 / 2) ⟨by linarith, by dsimp [T₀]; linarith⟩
    rw [hsym] at h2'; linarith

/-! ### Section 7, Remark 7.2: Explicit Formulas for `a = 2, m > 0` -/

private lemma rpow_two_sub {y : ℝ} (hy : 0 ≤ y) : y ^ (2 * (1 - (2 : ℝ))) = (y ^ 2)⁻¹ := by
  rw [show 2 * (1 - (2 : ℝ)) = (-2 : ℝ) by ring, Real.rpow_neg hy,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private lemma quad_pos_of_mem_Ico {m y : ℝ} (hm : 0 < m) (hy : y ∈ Ico 0 (yStar 2 m)) :
    0 < m + y ^ 2 - y ^ 4 := by
  rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
  · simpa using hm
  · have hpsi := psi_pos_of_mem_Ioo two_pos two_ne_one (two_admissible hm) ⟨hy_pos, hy.2⟩
    have hq : m + y ^ 2 - y ^ 4 = y ^ 2 * psi 2 m y := by
      rw [psi_def, rpow_two_sub hy_pos.le]; field_simp [hy_pos.ne']; ring
    rw [hq]; exact mul_pos (sq_pos_of_pos hy_pos) hpsi

/-- Explicit evaluation of `bigPsi 2 m y` for `m > 0` and `y ∈ [0, y_*(2, m))`
(Remark 7.2, ). -/
theorem bigPsi_two_eq {m y : ℝ} (hm : 0 < m) (hy : y ∈ Ico 0 (yStar 2 m)) :
    bigPsi 2 m y = (1 / 2) * (Real.arctan (1 / (2 * Real.sqrt m)) -
      Real.arctan ((1 - 2 * y ^ 2) / (2 * Real.sqrt (m + y ^ 2 - y ^ 4)))) := by
  let q : ℝ → ℝ := fun Y ↦ m + Y ^ 2 - Y ^ 4
  let F : ℝ → ℝ := fun Y ↦ (1 / 2) * (Real.arctan (1 / (2 * Real.sqrt m)) -
    Real.arctan ((1 - 2 * Y ^ 2) / (2 * Real.sqrt (q Y))))
  have hq_pos : ∀ Y ∈ Icc 0 y, 0 < q Y := fun Y hY ↦
    quad_pos_of_mem_Ico hm ⟨hY.1, hY.2.trans_lt hy.2⟩
  have hF_cont : ContinuousOn F (Icc 0 y) := by
    have hu : ContinuousOn (fun Y ↦ (1 - 2 * Y ^ 2) / (2 * Real.sqrt (q Y))) (Icc 0 y) :=
      ContinuousOn.div (by fun_prop) ((Real.continuous_sqrt.comp_continuousOn
        (by fun_prop : ContinuousOn q (Icc 0 y))).const_mul 2)
        fun Y hY ↦ mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (hq_pos Y hY)).ne'
    exact (continuousOn_const.sub (Real.continuous_arctan.comp_continuousOn hu)).const_mul _
  have hF_deriv : ∀ Y ∈ Ioo 0 y, HasDerivAt F (1 / Real.sqrt (psi 2 m Y)) Y := by
    intro Y hY
    have hqY : 0 < q Y := hq_pos Y (Ioo_subset_Icc_self hY)
    have hsY : 0 < Real.sqrt (q Y) := Real.sqrt_pos.mpr hqY
    have hq_deriv : HasDerivAt q (2 * Y - 4 * Y ^ 3) Y :=
      (((hasDerivAt_pow 2 Y).const_add m).sub (hasDerivAt_pow 4 Y)).congr_deriv (by simp)
    have hnum_deriv : HasDerivAt (fun Z : ℝ ↦ 1 - 2 * Z ^ 2) (-4 * Y) Y :=
      ((hasDerivAt_const Y (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 Y).const_mul 2)).congr_deriv
        (by simp; ring)
    have hF' := ((hasDerivAt_const Y (Real.arctan (1 / (2 * Real.sqrt m)))).fun_sub
      (hnum_deriv.div ((hq_deriv.sqrt hqY.ne').const_mul 2) (by positivity)).arctan).const_mul
      (1 / 2)
    have hpsi_rel : Real.sqrt (psi 2 m Y) = Real.sqrt (q Y) / Y := by
      have hpsi_q : psi 2 m Y = q Y / Y ^ 2 := by
        rw [psi_def, rpow_two_sub hY.1.le]; dsimp [q]; field_simp [hY.1.ne']; ring
      rw [hpsi_q, Real.sqrt_div hqY.le, Real.sqrt_sq hY.1.le]
    have hsq_s : Real.sqrt (q Y) ^ 2 = q Y := Real.sq_sqrt hqY.le
    have hid : 4 * q Y + (1 - 2 * Y ^ 2) ^ 2 = 1 + 4 * m := by dsimp [q]; ring
    have h1u2 : 1 + ((1 - 2 * Y ^ 2) / (2 * Real.sqrt (q Y))) ^ 2 = (1 + 4 * m) / (4 * q Y) := by
      rw [div_pow, mul_pow, hsq_s]; have : (2 : ℝ) ^ 2 * q Y ≠ 0 := by positivity
      field_simp; linarith [hid]
    refine hF'.congr_deriv ?_; dsimp only [Pi.div_apply]
    rw [h1u2, hpsi_rel, one_div_div, zero_sub]
    have hnum_alg : -4 * Y * (2 * Real.sqrt (q Y)) -
        (1 - 2 * Y ^ 2) * (2 * ((2 * Y - 4 * Y ^ 3) / (2 * Real.sqrt (q Y)))) =
        -(2 * Y * (1 + 4 * m)) / Real.sqrt (q Y) := by
      have hne : Real.sqrt (q Y) ≠ 0 := hsY.ne'
      field_simp; linear_combination -8 * Y * hsq_s - 2 * Y * hid
    rw [hnum_alg, show (2 * Real.sqrt (q Y)) ^ 2 = 4 * q Y by rw [mul_pow, hsq_s]; norm_num]
    field_simp [hsY.ne', show (1 + 4 * m : ℝ) ≠ 0 by positivity, hqY.ne']
  rw [bigPsi_def, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.1 hF_cont hF_deriv
    (intervalIntegrable_inv_sqrt_psi two_pos two_ne_one (two_admissible hm) hy.1 hy.2.le)]
  simp [F, q]

/-- Closed-form half-period `t_*(2, m)` for `m > 0` (Remark 7.2, ). -/
theorem tStar_two_eq {m : ℝ} (hm : 0 < m) :
    tStar 2 m = (1 / 2) * (Real.arctan (1 / (2 * Real.sqrt m)) + Real.pi / 2) := by
  have hys_pos := yStar_pos two_pos two_ne_one (two_admissible hm)
  have hys_gt_one := one_lt_yStar_two hm
  have hq_ys : m + yStar 2 m ^ 2 - yStar 2 m ^ 4 = 0 := by
    have h0 := psi_yStar_eq_zero two_pos two_ne_one (two_admissible hm)
    rw [psi_def, rpow_two_sub hys_pos.le] at h0
    have hmul := congrArg (yStar 2 m ^ 2 * ·) h0; field_simp [hys_pos.ne'] at hmul; linarith
  have hden_lim : Tendsto (fun y ↦ 2 * Real.sqrt (m + y ^ 2 - y ^ 4))
      (𝓝[<] (yStar 2 m)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa [hq_ys] using (by fun_prop : ContinuousAt
        (fun y : ℝ ↦ 2 * Real.sqrt (m + y ^ 2 - y ^ 4)) (yStar 2 m)).tendsto.mono_left
        nhdsWithin_le_nhds,
      by filter_upwards [Ioo_mem_nhdsLT hys_pos] with y hy
         exact mul_pos two_pos (Real.sqrt_pos.mpr (quad_pos_of_mem_Ico hm ⟨hy.1.le, hy.2⟩))⟩
  have hnum_tend : Tendsto (fun y : ℝ ↦ 1 - 2 * y ^ 2)
      (𝓝[<] (yStar 2 m)) (𝓝 (1 - 2 * yStar 2 m ^ 2)) :=
    (Continuous.continuousAt (by fun_prop)).tendsto.mono_left nhdsWithin_le_nhds
  have hratio_bot :=
    (hnum_tend.neg_mul_atTop (by nlinarith) hden_lim.inv_tendsto_nhdsGT_zero).congr
      fun _ ↦ (div_eq_mul_inv _ _).symm
  have harctan_lim : Tendsto (fun y ↦ (1 / 2) * (Real.arctan (1 / (2 * Real.sqrt m)) -
      Real.arctan ((1 - 2 * y ^ 2) / (2 * Real.sqrt (m + y ^ 2 - y ^ 4)))))
      (𝓝[<] (yStar 2 m)) (𝓝 ((1 / 2) * (Real.arctan (1 / (2 * Real.sqrt m)) + Real.pi / 2))) := by
    have harc := (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp hratio_bot
    have hlim := ((tendsto_const_nhds (x := Real.arctan (1 / (2 * Real.sqrt m)))).sub
      harc).const_mul (1 / 2)
    rwa [sub_neg_eq_add] at hlim
  exact tendsto_nhds_unique (tendsto_bigPsi_yStar two_pos two_ne_one (two_admissible hm))
    (harctan_lim.congr' (by
      filter_upwards [Ioo_mem_nhdsLT hys_pos] with y hy
      exact (bigPsi_two_eq hm ⟨hy.1.le, hy.2⟩).symm))

/-- Explicit closed-form profile `Υ(2, m, t)` for `m > 0` on `[0, 2 t_*(2, m)]`
(Remark 7.2, ). -/
theorem upsilon_two_eq {m t : ℝ} (hm : 0 < m) (ht : t ∈ Icc 0 (2 * tStar 2 m)) :
    upsilon 2 m t = Real.sqrt ((1 - Real.cos (2 * t)) / 2 + Real.sqrt m * Real.sin (2 * t)) := by
  let α : ℝ := Real.arctan (1 / (2 * Real.sqrt m))
  have hα_lt : α < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hts_eq : tStar 2 m = (α + Real.pi / 2) / 2 := by rw [tStar_two_eq hm]; dsimp [α]; ring
  have hrad_eq : Real.sqrt (1 + (1 / (2 * Real.sqrt m)) ^ 2) =
      Real.sqrt (4 * m + 1) / (2 * Real.sqrt m) := by
    rw [show 1 + (1 / (2 * Real.sqrt m)) ^ 2 = (4 * m + 1) / (2 * Real.sqrt m) ^ 2 by
      field_simp; nlinarith [Real.sq_sqrt hm.le], Real.sqrt_div (by positivity),
      Real.sqrt_sq (by positivity)]
  have hsinα : Real.sin α = 1 / Real.sqrt (4 * m + 1) := by
    rw [Real.sin_arctan, hrad_eq]; field_simp
  have hcosα : Real.cos α = 2 * Real.sqrt m / Real.sqrt (4 * m + 1) := by
    rw [Real.cos_arctan, hrad_eq]; field_simp
  have hsinα_pos : 0 < Real.sin α := by rw [hsinα]; positivity
  let h : ℝ → ℝ := fun s ↦ (1 - Real.cos (2 * s)) / 2 + Real.sqrt m * Real.sin (2 * s)
  have hh_rel : ∀ s, 2 * Real.sin α * h s = Real.sin α + Real.sin (2 * s - α) := fun s ↦ by
    rw [Real.sin_sub, show Real.cos α = 2 * Real.sqrt m * Real.sin α by rw [hsinα, hcosα]; ring]
    dsimp [h]; ring
  have hh_symm : ∀ s, h (2 * tStar 2 m - s) = h s := fun s ↦
    mul_left_cancel₀ (mul_ne_zero two_ne_zero hsinα_pos.ne') <| by
      rw [hh_rel, hh_rel, hts_eq,
        show 2 * (2 * ((α + Real.pi / 2) / 2) - s) - α = Real.pi - (2 * s - α) by ring,
        Real.sin_pi_sub]
  have hys_sq : yStar 2 m ^ 2 = (1 + Real.sqrt (4 * m + 1)) / 2 := by
    let y₀ : ℝ := Real.sqrt ((1 + Real.sqrt (4 * m + 1)) / 2)
    have hy₀_pos : 0 < y₀ := Real.sqrt_pos.mpr (by positivity)
    have hy₀_sq : y₀ ^ 2 = (1 + Real.sqrt (4 * m + 1)) / 2 := Real.sq_sqrt (by positivity)
    have hy₀_4 : y₀ ^ 4 = m + y₀ ^ 2 := by
      rw [show y₀ ^ 4 = (y₀ ^ 2) ^ 2 by ring, hy₀_sq]
      linear_combination (1 / 4 : ℝ) * Real.sq_sqrt (show 0 ≤ 4 * m + 1 by positivity)
    have hpsi0 : psi 2 m y₀ = 0 := by
      rw [psi_def, rpow_two_sub hy₀_pos.le]; field_simp [hy₀_pos.ne']; linarith
    rwa [← (psi_eq_zero_iff_eq_yStar two_pos two_ne_one (two_admissible hm) hy₀_pos).mp hpsi0]
  have hh_half : ∀ s ∈ Ico 0 (tStar 2 m), upsilon 2 m s = Real.sqrt (h s) := by
    intro s hs
    have hcos_pos : 0 < Real.cos (2 * s - α) := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hs.1, hα_lt], by rw [hts_eq] at hs; linarith [hs.2]⟩
    have hh_nonneg : 0 ≤ h s := by
      have hsin_ge : -Real.sin α ≤ Real.sin (2 * s - α) := by
        rw [← Real.sin_neg]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hα_lt])
          (by linarith [hs.2, hts_eq]) (by linarith [hs.1])
      have := hh_rel s; nlinarith
    have hh_lt : h s < yStar 2 m ^ 2 := by
      have hsin_lt : Real.sin (2 * s - α) < 1 := by
        nlinarith [Real.sin_sq_add_cos_sq (2 * s - α), sq_pos_of_pos hcos_pos]
      have hys_mul : 2 * Real.sin α * yStar 2 m ^ 2 = Real.sin α + 1 := by
        rw [hys_sq, hsinα]; field_simp
      have := hh_rel s; nlinarith
    have hg_mem : Real.sqrt (h s) ∈ Ico 0 (yStar 2 m) := ⟨Real.sqrt_nonneg _,
      (Real.sqrt_lt' (yStar_pos two_pos two_ne_one (two_admissible hm))).mpr hh_lt⟩
    have hg_sq : Real.sqrt (h s) ^ 2 = h s := Real.sq_sqrt hh_nonneg
    have hnum_eq : 1 - 2 * Real.sqrt (h s) ^ 2 = Real.sin (α - 2 * s) / Real.sin α := by
      rw [hg_sq, Real.sin_sub, show Real.sin α * Real.cos (2 * s) -
        Real.cos α * Real.sin (2 * s) = -Real.sin (2 * s - α) by rw [Real.sin_sub]; ring]
      have := hh_rel s; field_simp [hsinα_pos.ne']; linarith
    have hden_sq : 4 * (m + Real.sqrt (h s) ^ 2 - Real.sqrt (h s) ^ 4) =
        (Real.cos (α - 2 * s) / Real.sin α) ^ 2 := by
      have hsinα_sq : (4 * m + 1) * Real.sin α ^ 2 = 1 := by
        rw [hsinα, div_pow, one_pow, Real.sq_sqrt (by positivity)]; field_simp
      rw [hg_sq, show Real.sqrt (h s) ^ 4 = h s ^ 2 by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hg_sq], div_pow]
      have hid : (4 * (m + h s - h s ^ 2) + (1 - 2 * h s) ^ 2) * Real.sin α ^ 2 =
          (4 * m + 1) * Real.sin α ^ 2 := by ring
      rw [show 1 - 2 * h s = Real.sin (α - 2 * s) / Real.sin α by rwa [← hg_sq],
        hsinα_sq, div_pow] at hid
      have hdiv : Real.sin (α - 2 * s) ^ 2 / Real.sin α ^ 2 * Real.sin α ^ 2 =
          Real.sin (α - 2 * s) ^ 2 := div_mul_cancel₀ _ (pow_ne_zero 2 hsinα_pos.ne')
      rw [eq_div_iff (pow_ne_zero 2 hsinα_pos.ne')]
      linear_combination hid - hdiv - Real.sin_sq_add_cos_sq (α - 2 * s)
    have hcos_pos' : 0 < Real.cos (α - 2 * s) := by
      rwa [← Real.cos_neg, show -(α - 2 * s) = 2 * s - α by ring]
    have hden_eq : 2 * Real.sqrt (m + Real.sqrt (h s) ^ 2 - Real.sqrt (h s) ^ 4) =
        Real.cos (α - 2 * s) / Real.sin α := by
      rw [← sq_eq_sq₀ (by positivity) (div_nonneg hcos_pos'.le hsinα_pos.le), mul_pow,
        Real.sq_sqrt (by nlinarith [sq_nonneg (Real.cos (α - 2 * s) / Real.sin α), hden_sq])]
      linarith [hden_sq]
    have harctan_eq : Real.arctan ((1 - 2 * Real.sqrt (h s) ^ 2) /
        (2 * Real.sqrt (m + Real.sqrt (h s) ^ 2 - Real.sqrt (h s) ^ 4))) = α - 2 * s := by
      rw [hnum_eq, hden_eq, div_div_div_cancel_right₀ hsinα_pos.ne', ← Real.tan_eq_sin_div_cos]
      exact Real.arctan_tan (by rw [hts_eq] at hs; linarith [hs.2]) (by linarith [hs.1, hα_lt])
    have hbp := bigPsi_two_eq hm hg_mem; rw [harctan_eq] at hbp
    nth_rw 1 [← show bigPsi 2 m (Real.sqrt (h s)) = s by dsimp [α] at hbp; linarith]
    rw [upsilon_bigPsi two_pos two_ne_one (two_admissible hm) ⟨hg_mem.1, hg_mem.2.le⟩]
  rcases lt_trichotomy t (tStar 2 m) with hlt | rfl | hgt
  · exact hh_half t ⟨ht.1, hlt⟩
  · have hh_ts : h (tStar 2 m) = yStar 2 m ^ 2 := mul_left_cancel₀
      (mul_ne_zero two_ne_zero hsinα_pos.ne') <| by
        rw [hh_rel, hts_eq, show 2 * ((α + Real.pi / 2) / 2) - α = Real.pi / 2 by ring,
          Real.sin_pi_div_two, hys_sq, hsinα]; field_simp
    rw [upsilon_tStar two_pos two_ne_one (two_admissible hm)]
    change yStar 2 m = Real.sqrt (h (tStar 2 m))
    rw [hh_ts, Real.sqrt_sq (yStar_pos two_pos two_ne_one (two_admissible hm)).le]
  · rw [← upsilon_symm 2 m t, hh_half (2 * tStar 2 m - t) ⟨by linarith [ht.2], by linarith [hgt]⟩,
      hh_symm]

/-! ### Section 7, Lemma 7.3: Disproof and Sharp Theorem -/

/-- Counterexample refuting the literal statement of Lemma 7.3:
for `a = 2`, `y(t) = √(1/2 + 1/4 cos(2 t))` is `C^2`, `2π`-periodic, bounded below by `1/2 > 0`,
and solves the angular ODE on all of `ℝ`, yet `y(0) ≠ √((a - 1) / a)`. -/
theorem not_lemma_7_3_literal :
    let a : ℝ := 2
    let y : ℝ → ℝ := fun t ↦ Real.sqrt (1 / 2 + 1 / 4 * Real.cos (2 * t))
    0 < a ∧ ContDiff ℝ 2 y ∧ (∀ t, y (t + 2 * Real.pi) = y t) ∧ (∀ t, 1 / 2 ≤ y t) ∧
      (∀ t, y t ^ 2 + y t * deriv (deriv y) t +
        (a - 1) * (y t ^ 2 + deriv y t ^ 2 - 1) = 0) ∧
      y 0 ≠ Real.sqrt ((a - 1) / a) := by
  intro a y
  have hg : ∀ t : ℝ, 1 / 4 ≤ 1 / 2 + 1 / 4 * Real.cos (2 * t) := fun t ↦ by
    linarith [Real.neg_one_le_cos (2 * t)]
  have hy_c2 : ContDiff ℝ 2 y := (contDiff_const.add (contDiff_const.mul
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))).sqrt
    fun t ↦ by dsimp only [Function.comp_def, id_eq]; linarith [hg t]
  have hy_sq : ∀ t : ℝ, y t ^ 2 = 1 / 2 + 1 / 4 * Real.cos (2 * t) := fun t ↦
    Real.sq_sqrt (by linarith [hg t])
  have hy_prod1 : ∀ t : ℝ, y t * deriv y t = -(1 / 4) * Real.sin (2 * t) := fun t ↦ by
    have hd_y2 : HasDerivAt (fun s ↦ y s ^ 2) (2 * y t * deriv y t) t := by
      simpa [Nat.cast_ofNat, pow_one, mul_assoc] using
        ((hy_c2.differentiable (by norm_num)) t).hasDerivAt.fun_pow 2
    rw [show (fun s ↦ y s ^ 2) = fun s ↦ 1 / 2 + 1 / 4 * Real.cos (2 * s) from
      funext hy_sq] at hd_y2
    linarith [hd_y2.unique ((((Real.hasDerivAt_cos (2 * t)).comp t
      ((hasDerivAt_id t).const_mul 2)).const_mul (1 / 4 : ℝ)).const_add (1 / 2))]
  have hy_prod2 : ∀ t : ℝ,
      deriv y t ^ 2 + y t * deriv (deriv y) t = -(1 / 2) * Real.cos (2 * t) := fun t ↦ by
    have hd_lhs := ((hy_c2.differentiable (by norm_num)) t).hasDerivAt.fun_mul
      (hy_c2.differentiable_deriv_two t).hasDerivAt
    rw [show (fun s ↦ y s * deriv y s) = fun s ↦ -(1 / 4) * Real.sin (2 * s) from
      funext hy_prod1] at hd_lhs
    linarith [hd_lhs.unique (((Real.hasDerivAt_sin (2 * t)).comp t
      ((hasDerivAt_id t).const_mul 2)).const_mul (-(1 / 4 : ℝ)))]
  refine ⟨by norm_num, hy_c2, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun heq ↦ ?_⟩
  · dsimp [y]; rw [show 2 * (t + 2 * Real.pi) = 2 * t + 2 * Real.pi + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_add_two_pi]
  · calc (1 / 2 : ℝ) = Real.sqrt ((1 / 2) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ y t := Real.sqrt_le_sqrt (by norm_num; exact hg t)
  · linear_combination 2 * hy_sq t + hy_prod2 t
  · have hsq := congrArg (· ^ 2) heq
    rw [hy_sq 0, Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq

private lemma periodic_global_min_max {P : ℝ} {y : ℝ → ℝ} (hP : 0 < P)
    (hcont : Continuous y) (hper : ∀ t, y (t + P) = y t) :
    (∃ t₀ ∈ Icc 0 P, ∀ t, y t₀ ≤ y t) ∧ (∃ t₁ ∈ Icc 0 P, ∀ t, y t ≤ y t₁) := by
  have hne : (Icc 0 P).Nonempty := ⟨0, le_rfl, hP.le⟩
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := isCompact_Icc.exists_isMinOn hne hcont.continuousOn
  obtain ⟨t₁, ht₁_mem, ht₁_max⟩ := isCompact_Icc.exists_isMaxOn hne hcont.continuousOn
  have hmod : ∀ t : ℝ, ∃ s ∈ Icc 0 P, y s = y t := fun t ↦ by
    let k : ℤ := Int.floor (t / P)
    refine ⟨t - k * P, ⟨by nlinarith [(le_div_iff₀ hP).mp (Int.floor_le (t / P))],
      by nlinarith [(div_lt_iff₀ hP).mp (Int.lt_floor_add_one (t / P))]⟩, ?_⟩
    have hp := Function.Periodic.int_mul hper k (t - k * P)
    rw [sub_add_cancel] at hp; exact hp.symm
  exact ⟨⟨t₀, ht₀_mem, fun t ↦ by obtain ⟨s, hs, h⟩ := hmod t; exact h ▸ ht₀_min hs⟩,
    ⟨t₁, ht₁_mem, fun t ↦ by obtain ⟨s, hs, h⟩ := hmod t; exact h ▸ ht₁_max hs⟩⟩

private lemma second_deriv_nonneg_of_isMin {y : ℝ → ℝ} {t₀ : ℝ}
    (hy_c2 : ContDiff ℝ 2 y) (hmin : ∀ t, y t₀ ≤ y t) :
    deriv y t₀ = 0 ∧ 0 ≤ deriv (deriv y) t₀ := by
  have hloc : IsLocalMin y t₀ := Filter.Eventually.of_forall hmin
  refine ⟨hloc.deriv_eq_zero, ?_⟩
  by_contra! hneg
  have hslope : Tendsto (slope (deriv y) t₀) (𝓝[≠] t₀) (𝓝 (deriv (deriv y) t₀)) :=
    (hy_c2.differentiable_deriv_two t₀).hasDerivAt.tendsto_slope
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hslope.eventually (Iio_mem_nhds hneg))
  have hslope_neg : ∀ s ∈ Ioo t₀ (t₀ + δ), deriv y s < 0 := fun s hs ↦ by
    have hlt := hball ⟨Metric.mem_ball.mpr (by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]; linarith [hs.2]), hs.1.ne'⟩
    change slope (deriv y) t₀ s < 0 at hlt
    rw [slope_def_field, hloc.deriv_eq_zero, sub_zero] at hlt
    exact (div_neg_iff.mp hlt).resolve_left (fun h ↦ by linarith [h.2, hs.1]) |>.1
  obtain ⟨c, hc_mem, hc_slope⟩ := exists_hasDerivAt_eq_slope y (deriv y)
    (by linarith : t₀ < t₀ + δ / 2) hy_c2.continuous.continuousOn
    (fun s _ ↦ ((hy_c2.differentiable (by norm_num)) s).hasDerivAt)
  have hc_neg : (y (t₀ + δ / 2) - y t₀) / (t₀ + δ / 2 - t₀) < 0 :=
    hc_slope ▸ hslope_neg c ⟨hc_mem.1, by linarith [hc_mem.2]⟩
  have hdiff_y := (div_neg_iff.mp hc_neg).resolve_left (fun h ↦ by linarith [h.2]) |>.1
  linarith [hmin (t₀ + δ / 2)]

private lemma second_deriv_nonpos_of_isMax {y : ℝ → ℝ} {t₁ : ℝ}
    (hy_c2 : ContDiff ℝ 2 y) (hmax : ∀ t, y t ≤ y t₁) :
    deriv y t₁ = 0 ∧ deriv (deriv y) t₁ ≤ 0 := by
  have ⟨hd1, hd2⟩ := second_deriv_nonneg_of_isMin hy_c2.neg fun t ↦ neg_le_neg (hmax t)
  change deriv (-y) t₁ = 0 at hd1; change 0 ≤ deriv (deriv (-y)) t₁ at hd2
  rw [deriv.neg] at hd1
  rw [show deriv (-y) = -deriv y from funext fun _ ↦ deriv.neg, deriv.neg] at hd2
  exact ⟨neg_eq_zero.mp hd1, neg_nonneg.mp hd2⟩

private lemma strictMonoOn_kappa_fn {a : ℝ} (ha : 1 < a) :
    StrictMonoOn (fun x : ℝ ↦ (1 - x) * x ^ (a - 1)) (Ioc 0 ((a - 1) / a)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 ((a - 1) / a))
    ((continuousOn_const.sub continuousOn_id).mul
      (continuousOn_id.rpow_const fun x hx ↦ Or.inl hx.1.ne')) ?_
  rw [interior_Ioc]; intro x hx
  have hx_pos : 0 < x := hx.1
  have hderiv : HasDerivAt (fun x : ℝ ↦ (1 - x) * x ^ (a - 1))
      (x ^ (a - 2) * ((a - 1) - a * x)) x := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) x :=
      ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ (a - 1)) ((a - 1) * x ^ (a - 2)) x := by
      simpa [show a - 1 - 1 = a - 2 by ring] using
        Real.hasDerivAt_rpow_const (x := x) (p := a - 1) (Or.inl hx_pos.ne')
    have hsplit : x ^ (a - 1) = x ^ (a - 2) * x := by
      rw [← Real.rpow_add_one hx_pos.ne']; congr 1; ring
    refine (h1.mul h2).congr_deriv ?_; linear_combination -hsplit
  rw [hderiv.deriv]
  exact mul_pos (Real.rpow_pos_of_pos hx_pos _) (by linarith [(lt_div_iff₀' (by linarith)).mp hx.2])

private lemma periodic_min_analysis {a P : ℝ} {y : ℝ → ℝ} (ha : 0 < a) (hP : 0 < P)
    (hy_c2 : ContDiff ℝ 2 y) (hper : ∀ t, y (t + P) = y t) (hy_pos : ∀ t, 0 < y t)
    (hode : ∀ t, y t ^ 2 + y t * deriv (deriv y) t +
      (a - 1) * (y t ^ 2 + deriv y t ^ 2 - 1) = 0) :
    1 < a ∧ ∃ t₀ t₁, deriv y t₀ = 0 ∧ y t₀ ^ 2 ≤ (a - 1) / a ∧ (a - 1) / a ≤ y t₁ ^ 2 := by
  obtain ⟨⟨t₀, _, ht₀_min⟩, ⟨t₁, _, ht₁_max⟩⟩ := periodic_global_min_max hP hy_c2.continuous hper
  obtain ⟨ht₀_dy, ht₀_ddy⟩ := second_deriv_nonneg_of_isMin hy_c2 ht₀_min
  obtain ⟨ht₁_dy, ht₁_ddy⟩ := second_deriv_nonpos_of_isMax hy_c2 ht₁_max
  have hode_t₀ := hode t₀; rw [ht₀_dy] at hode_t₀
  have hode_t₁ := hode t₁; rw [ht₁_dy] at hode_t₁
  have hprod0 := mul_nonneg (hy_pos t₀).le ht₀_ddy
  have hprod1 := mul_nonpos_of_nonneg_of_nonpos (hy_pos t₁).le ht₁_ddy
  have ha_gt : 1 < a := by have := mul_pos ha (sq_pos_of_pos (hy_pos t₀)); linarith
  exact ⟨ha_gt, t₀, t₁, ht₀_dy, (le_div_iff₀ (by linarith)).mpr (by linarith),
    (div_le_iff₀ (by linarith)).mpr (by linarith)⟩

/-- **Sharp Repaired Lemma 7.3**: any strictly positive periodic
`C^2` solution `y` of `y^2 + y y'' + (a - 1)(y^2 + (y')^2 - 1) = 0` on `ℝ` satisfies:
1. `a > 1`; 2. `y` straddles `√((a - 1) / a)`;
3. `(y')^2 = 1 - y^2 - κ y^{2(1-a)}` globally on `ℝ` for `0 < κ ≤ (1 / a) * ((a - 1) / a)^{a - 1}`;
4. if `y` meets `(√((a - 1) / a), 0)` in phase space, then `y` is constantly `√((a - 1) / a)`. -/
theorem lemma_7_3_repaired {a P : ℝ} {y : ℝ → ℝ} (ha : 0 < a) (hP : 0 < P)
    (hy_c2 : ContDiff ℝ 2 y) (hper : ∀ t, y (t + P) = y t) (hc₀ : ∃ c₀ > 0, ∀ t, c₀ ≤ y t)
    (hode : ∀ t, y t ^ 2 + y t * deriv (deriv y) t +
      (a - 1) * (y t ^ 2 + deriv y t ^ 2 - 1) = 0) :
    1 < a ∧
    (∃ t₀ t₁, y t₀ ≤ Real.sqrt ((a - 1) / a) ∧ Real.sqrt ((a - 1) / a) ≤ y t₁) ∧
    (∃ κ > 0, κ ≤ (1 / a) * ((a - 1) / a) ^ (a - 1) ∧
      ∀ t, deriv y t ^ 2 = 1 - y t ^ 2 - κ * y t ^ (2 * (1 - a))) ∧
    ((∃ t₀, y t₀ = Real.sqrt ((a - 1) / a) ∧ deriv y t₀ = 0) →
      ∀ t, y t = Real.sqrt ((a - 1) / a)) := by
  obtain ⟨c₀, hc₀_pos, hc₀_le⟩ := hc₀
  have hy_pos : ∀ t, 0 < y t := fun t ↦ lt_of_lt_of_le hc₀_pos (hc₀_le t)
  obtain ⟨ha_gt, t₀, t₁, ht₀_dy, ht₀_sq, ht₁_sq⟩ :=
    periodic_min_analysis ha hP hy_c2 hper hy_pos hode
  let F : ℝ → ℝ := fun t ↦ y t ^ (2 * (a - 1)) * (y t ^ 2 + deriv y t ^ 2 - 1)
  have hF_deriv : ∀ t, HasDerivAt F 0 t := fun t ↦ hasDerivAt_integratingFactor (hy_pos t)
    (hy_c2.differentiable (by norm_num) t) (hy_c2.differentiable_deriv_two t) (hode t)
  have hF_const : ∀ t, F t = F t₀ := fun t ↦ is_const_of_deriv_eq_zero
    (fun s ↦ (hF_deriv s).differentiableAt) (fun s ↦ (hF_deriv s).deriv) t t₀
  let κ : ℝ := -F t₀
  have hκ_eq : κ = (1 - y t₀ ^ 2) * (y t₀ ^ 2) ^ (a - 1) := by
    dsimp [κ, F]; rw [ht₀_dy, zero_pow two_ne_zero, add_zero, ← Real.rpow_natCast (y t₀) 2,
      ← Real.rpow_mul (hy_pos t₀).le, show (2 : ℝ) * (a - 1) = ((2 : ℕ) : ℝ) * (a - 1) by norm_num]
    ring
  have hκ_pos : 0 < κ := by
    rw [hκ_eq]
    have hfrac : (a - 1) / a < 1 := by rw [div_lt_one (by linarith)]; linarith
    exact mul_pos (by linarith) (Real.rpow_pos_of_pos (sq_pos_of_pos (hy_pos t₀)) _)
  have hκ_le : κ ≤ (1 / a) * ((a - 1) / a) ^ (a - 1) := by
    rw [hκ_eq]
    have hle := (strictMonoOn_kappa_fn ha_gt).monotoneOn
      ⟨sq_pos_of_pos (hy_pos t₀), ht₀_sq⟩ ⟨div_pos (by linarith) (by linarith), le_rfl⟩ ht₀_sq
    rwa [show (1 - (a - 1) / a) = 1 / a by field_simp; ring] at hle
  have hfirst_int : ∀ t, deriv y t ^ 2 = 1 - y t ^ 2 - κ * y t ^ (2 * (1 - a)) := fun t ↦ by
    have hmul := congrArg (y t ^ (2 * (1 - a)) * ·) (hF_const t)
    rw [show F t₀ = -κ by simp [κ]] at hmul
    change y t ^ (2 * (1 - a)) * (y t ^ (2 * (a - 1)) * (y t ^ 2 + deriv y t ^ 2 - 1)) =
      y t ^ (2 * (1 - a)) * (-κ) at hmul
    rw [← mul_assoc, rpow_two_mul_cancel (hy_pos t), one_mul] at hmul; linarith
  refine ⟨ha_gt, ⟨t₀, t₁, Real.le_sqrt_of_sq_le ht₀_sq,
    Real.sqrt_le_iff.mpr ⟨(hy_pos t₁).le, ht₁_sq⟩⟩, ⟨κ, hκ_pos, hκ_le, hfirst_int⟩, ?_⟩
  rintro ⟨t₂, ht₂_val, ht₂_dy⟩ t
  let c : ℝ := Real.sqrt ((a - 1) / a)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))
  have hc_sq : c ^ 2 = (a - 1) / a := Real.sq_sqrt (div_nonneg (by linarith) (by linarith))
  let a₀ : ℝ := min t₂ t - 1; let b₀ : ℝ := max t₂ t + 1
  have hconst_ode : ∀ s, c ^ 2 + c * deriv (deriv (fun _ : ℝ ↦ c)) s +
      (a - 1) * (c ^ 2 + deriv (fun _ : ℝ ↦ c) s ^ 2 - 1) = 0 := fun s ↦ by
    simp only [deriv_const', mul_zero, add_zero, zero_pow two_ne_zero]; rw [hc_sq]; field_simp; ring
  exact altPhillips_ode_eqOn_Icc (a := a) (u := a₀ - 1) (v := b₀ + 1) (a₀ := a₀) (b₀ := b₀)
    (t₀ := t₂) hy_c2.contDiffOn contDiff_const.contDiffOn
    (fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    (fun s _ ↦ hy_pos s) (fun _ _ ↦ hc_pos) (fun s _ ↦ hode s) (fun s _ ↦ hconst_ode s)
    ⟨by dsimp [a₀]; linarith [min_le_left t₂ t], by dsimp [b₀]; linarith [le_max_left t₂ t]⟩
    ht₂_val (by simp [ht₂_dy])
    ⟨by dsimp [a₀]; linarith [min_le_right t₂ t], by dsimp [b₀]; linarith [le_max_right t₂ t]⟩

/-- Sharp parameter criterion for Lemma 7.3: if the conserved
first-integral constant attains its upper bound `κ = (1 / a) * ((a - 1) / a)^{a - 1}`, then `y`
is constantly `√((a - 1) / a)`. -/
theorem lemma_7_3_eq_const_of_kappa_eq {a P : ℝ} {y : ℝ → ℝ} (ha : 0 < a) (hP : 0 < P)
    (hy_c2 : ContDiff ℝ 2 y) (hper : ∀ t, y (t + P) = y t) (hc₀ : ∃ c₀ > 0, ∀ t, c₀ ≤ y t)
    (hode : ∀ t, y t ^ 2 + y t * deriv (deriv y) t +
      (a - 1) * (y t ^ 2 + deriv y t ^ 2 - 1) = 0)
    (hκ : ∀ t, deriv y t ^ 2 =
      1 - y t ^ 2 - (1 / a) * ((a - 1) / a) ^ (a - 1) * y t ^ (2 * (1 - a))) :
    ∀ t, y t = Real.sqrt ((a - 1) / a) := by
  obtain ⟨_, _, _, huniq⟩ := lemma_7_3_repaired ha hP hy_c2 hper hc₀ hode
  obtain ⟨c₀, hc₀_pos, hc₀_le⟩ := hc₀
  have hy_pos : ∀ t, 0 < y t := fun t ↦ lt_of_lt_of_le hc₀_pos (hc₀_le t)
  obtain ⟨ha_gt, t₀, _, ht₀_dy, ht₀_sq, _⟩ := periodic_min_analysis ha hP hy_c2 hper hy_pos hode
  have hκ_eq := hκ t₀; rw [ht₀_dy, zero_pow two_ne_zero] at hκ_eq
  have hpow2 : y t₀ ^ (2 * (a - 1)) = (y t₀ ^ 2) ^ (a - 1) := by
    rw [← Real.rpow_natCast (y t₀) 2, ← Real.rpow_mul (hy_pos t₀).le]; congr 1
  have hmul : (1 - y t₀ ^ 2) * (y t₀ ^ 2) ^ (a - 1) = (1 / a) * ((a - 1) / a) ^ (a - 1) := by
    rw [show 1 - y t₀ ^ 2 = (1 / a) * ((a - 1) / a) ^ (a - 1) * y t₀ ^ (2 * (1 - a)) by linarith,
      ← hpow2, mul_assoc, rpow_two_mul_cancel (hy_pos t₀), mul_one]
  rw [show (1 / a : ℝ) = 1 - (a - 1) / a by field_simp; ring] at hmul
  have hsq_eq : y t₀ ^ 2 = (a - 1) / a := (strictMonoOn_kappa_fn ha_gt).injOn
    ⟨sq_pos_of_pos (hy_pos t₀), ht₀_sq⟩ ⟨div_pos (by linarith) (by linarith), le_rfl⟩ hmul
  refine huniq ⟨t₀, ?_, ht₀_dy⟩; rw [← Real.sqrt_sq (hy_pos t₀).le, hsq_eq]

end Papers.arxiv_2203_11663
