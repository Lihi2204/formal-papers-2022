module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mateusz Krukowski, "From Schwartz space to Mellin transform", arXiv:2207.10706 (v1),
https://arxiv.org/abs/2207.10706. Original paper copyright (c) 2022 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2207_10706.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2207_10706.FrechetSpace
import TauCeti.Analysis.Convolution.Young

/-!
# Mellin Convolution on the Positive-Real Schwartz Space

This module defines the Mellin convolution operator $(f \star g)(x) = \int_0^\infty y^{-1}
f(x / y) g(y) \, dy$ on $\mathcal{S}(\mathbb{R}_+)$, proves that $f \star g$ is well-defined,
smooth, and rapidly decreasing on $(0, \infty)$ (hence defines an element of `SchwartzPos`),
establishes that `SchwartzPos` equipped with Mellin convolution is a commutative Fréchet algebra,
and proves the Mellin–Young convolution inequality.

## Main declarations

* `Papers.arxiv_2207_10706.mellinConvFun`,
  `Papers.arxiv_2207_10706.integrableOn_zpow_mul_iteratedDeriv_div_mul`,
  `Papers.arxiv_2207_10706.hasDerivAt_integral_zpow_mul_iteratedDeriv_div_mul`,
  `Papers.arxiv_2207_10706.iteratedDeriv_mellinConvFun`,
  `Papers.arxiv_2207_10706.contDiffOn_mellinConvFun`: pointwise Mellin convolution,
  differentiation under the integral sign, and $C^\infty((0, \infty))$ regularity.
* `Papers.arxiv_2207_10706.mellinConv`: Mellin convolution as a binary operator
  `SchwartzPos → SchwartzPos → SchwartzPos`.
* `Papers.arxiv_2207_10706.mellinConv_smul_left`,
  `Papers.arxiv_2207_10706.mellinConv_smul_right`,
  `Papers.arxiv_2207_10706.mellinConv_add_left`,
  `Papers.arxiv_2207_10706.mellinConv_add_right`,
  `Papers.arxiv_2207_10706.mellinConv_assoc`,
  `Papers.arxiv_2207_10706.mellinConv_comm`,
  `Papers.arxiv_2207_10706.instNonUnitalCommRing`,
  `Papers.arxiv_2207_10706.continuous_mellinConv`,
  `Papers.arxiv_2207_10706.instContinuousMul`: commutative Fréchet algebra structure on
  `SchwartzPos`.
* `Papers.arxiv_2207_10706.mellin_young_inequality`: the Mellin–Young convolution inequality on
  `SchwartzPos`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2207.10706`, Section 3,
lines 443–655):

* Section 3 (`\label{Mellinconvolution}`, lines 446–506):
  `Papers.arxiv_2207_10706.mellinConvFun`,
  `Papers.arxiv_2207_10706.integrableOn_zpow_mul_iteratedDeriv_div_mul`,
  `Papers.arxiv_2207_10706.hasDerivAt_integral_zpow_mul_iteratedDeriv_div_mul`,
  `Papers.arxiv_2207_10706.iteratedDeriv_mellinConvFun`,
  `Papers.arxiv_2207_10706.contDiffOn_mellinConvFun`.
* Section 3 (Corollary, lines 509–528): `Papers.arxiv_2207_10706.mellinConv`.
* Section 3 (Theorem, lines 552–615): `Papers.arxiv_2207_10706.mellinConv_assoc`,
  `Papers.arxiv_2207_10706.mellinConv_comm`,
  `Papers.arxiv_2207_10706.instNonUnitalCommRing`,
  `Papers.arxiv_2207_10706.continuous_mellinConv`,
  `Papers.arxiv_2207_10706.instContinuousMul`.
* Section 3 (`\label{mellinyoung}`, lines 621–655):
  `Papers.arxiv_2207_10706.mellin_young_inequality`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_10706

open Filter Set Topology
open scoped ContDiff Convolution ENNReal NNReal Topology

/-! ### Definition and smoothness of Mellin convolution -/

/-- Pointwise Mellin convolution `(f ⋆ g)(x) = ∫ y in (0, ∞), y⁻¹ * f (x / y) * g y` for
`0 < x`, extended canonically by `0` on `(-∞, 0]`. -/
noncomputable def mellinConvFun (f g : SchwartzPos) (x : ℝ) : ℝ :=
  if 0 < x then ∫ y : ℝ in Set.Ioi 0, y⁻¹ * f (x / y) * g y else 0

/-- Unfolding formula for `Papers.arxiv_2207_10706.mellinConvFun`. -/
theorem mellinConvFun_def (f g : SchwartzPos) (x : ℝ) :
    mellinConvFun f g x =
      if 0 < x then ∫ y : ℝ in Set.Ioi 0, y⁻¹ * f (x / y) * g y else 0 := by
  rfl

/-- Evaluation of `mellinConvFun` at positive real numbers. -/
@[simp]
theorem mellinConvFun_apply_of_pos (f g : SchwartzPos) {x : ℝ} (hx : 0 < x) :
    mellinConvFun f g x = ∫ y : ℝ in Set.Ioi 0, y⁻¹ * f (x / y) * g y := by
  rw [mellinConvFun_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- Evaluation of `mellinConvFun` on `(-∞, 0]`. -/
@[simp]
theorem mellinConvFun_apply_of_nonpos (f g : SchwartzPos) {x : ℝ} (hx : x ≤ 0) :
    mellinConvFun f g x = 0 := by
  rw [mellinConvFun_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)

private theorem abs_iteratedDeriv_le_mul_zpow (f : SchwartzPos) (α : ℤ) (β : ℕ) :
    ∃ M > 0, ∀ {z : ℝ}, 0 < z → |iteratedDeriv β f z| ≤ M * z ^ (-α) := by
  obtain ⟨M, hM, hdec⟩ := f.decay_lt_pos α β
  refine ⟨M, hM, fun {z} hz ↦ ?_⟩
  have h1 : |z ^ α * iteratedDeriv β f z| ≤ M := (hdec z hz).le
  rw [abs_mul, abs_of_pos (zpow_pos hz α)] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (zpow_pos hz (-α)).le
  rw [← mul_assoc, ← zpow_add₀ hz.ne', neg_add_cancel, zpow_zero, one_mul, mul_comm (z ^ (-α)) M]
    at h2
  exact h2

private theorem norm_zpow_mul_iteratedDeriv_div_mul_le (f g : SchwartzPos) (α : ℤ) (β : ℕ) :
    ∃ M > 0, ∀ {x y : ℝ}, 0 < x → 0 < y →
      ‖y ^ (-(α + 1)) * iteratedDeriv β f (x / y) * g y‖ ≤
        (M * x ^ (-(α + 1))) * |g y| := by
  obtain ⟨M, hM, hdec⟩ := abs_iteratedDeriv_le_mul_zpow f (α + 1) β
  refine ⟨M, hM, fun {x y} hx hy ↦ ?_⟩
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (zpow_pos hy _)]
  have hdiv : |iteratedDeriv β f (x / y)| ≤ M * (x / y) ^ (-(α + 1)) :=
    hdec (div_pos hx hy)
  have hcalc : y ^ (-(α + 1)) * (M * (x / y) ^ (-(α + 1))) = M * x ^ (-(α + 1)) := by
    rw [div_zpow, div_eq_mul_inv, ← zpow_neg y (-(α + 1)), neg_neg]
    calc
      y ^ (-(α + 1)) * (M * (x ^ (-(α + 1)) * y ^ (α + 1)))
          = M * x ^ (-(α + 1)) * (y ^ (-(α + 1)) * y ^ (α + 1)) := by ring
      _ = M * x ^ (-(α + 1)) := by
          rw [← zpow_add₀ hy.ne', neg_add_cancel, zpow_zero, mul_one]
  calc
    y ^ (-(α + 1)) * |iteratedDeriv β f (x / y)| * |g y|
        ≤ y ^ (-(α + 1)) * (M * (x / y) ^ (-(α + 1))) * |g y| := by gcongr
    _ = (M * x ^ (-(α + 1))) * |g y| := by rw [hcalc]

/-- For all `f, g : SchwartzPos`, `α : ℤ`, `β : ℕ`, and `x > 0`, the weighted convolution
integrand `y ↦ y ^ (-(α + 1)) * iteratedDeriv β f (x / y) * g y` is integrable on `(0, ∞)`. -/
theorem integrableOn_zpow_mul_iteratedDeriv_div_mul (f g : SchwartzPos) (α : ℤ) (β : ℕ)
    {x : ℝ} (hx : 0 < x) :
    MeasureTheory.IntegrableOn
      (fun y : ℝ ↦ y ^ (-(α + 1)) * iteratedDeriv β f (x / y) * g y) (Set.Ioi 0) := by
  obtain ⟨M, _, hbound⟩ := norm_zpow_mul_iteratedDeriv_div_mul_le f g α β
  have hg_int : MeasureTheory.IntegrableOn (fun y : ℝ ↦ |g y|) (Set.Ioi 0) :=
    (g.integrableOn_zpow_mul_iteratedDeriv 0 0).norm.congr
      (Filter.Eventually.of_forall fun y ↦ by simp)
  have hdom : MeasureTheory.IntegrableOn (fun y : ℝ ↦ (M * x ^ (-(α + 1))) * |g y|)
      (Set.Ioi 0) :=
    hg_int.const_mul (M * x ^ (-(α + 1)))
  have hcont : ContinuousOn
      (fun y : ℝ ↦ y ^ (-(α + 1)) * iteratedDeriv β f (x / y) * g y) (Set.Ioi 0) := by
    have hz : ContinuousOn (fun y : ℝ ↦ y ^ (-(α + 1))) (Set.Ioi 0) :=
      continuousOn_id.zpow₀ _ fun y hy ↦ Or.inl (Set.mem_Ioi.mp hy).ne'
    have hf' : ContinuousOn (fun y : ℝ ↦ iteratedDeriv β f (x / y)) (Set.Ioi 0) :=
      (f.continuousOn_iteratedDeriv β).comp
        (continuousOn_const.div continuousOn_id fun _ hy ↦ (Set.mem_Ioi.mp hy).ne')
        fun _ hy ↦ div_pos hx hy
    exact (hz.mul hf').mul g.continuousOn
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with y hy
  exact hbound hx hy

/-- Differentiation under the integral sign for the weighted Mellin convolution integrals on
`(0, ∞)`. -/
theorem hasDerivAt_integral_zpow_mul_iteratedDeriv_div_mul (f g : SchwartzPos) (α : ℤ) (β : ℕ)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt
      (fun t : ℝ ↦ ∫ y : ℝ in Set.Ioi 0, y ^ (-(α + 1)) * iteratedDeriv β f (t / y) * g y)
      (∫ y : ℝ in Set.Ioi 0, y ^ (-(α + 2)) * iteratedDeriv (β + 1) f (x / y) * g y) x := by
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioi 0)
  let s : Set ℝ := Set.Ioo (x / 2) (2 * x)
  let F : ℝ → ℝ → ℝ := fun t y ↦ y ^ (-(α + 1)) * iteratedDeriv β f (t / y) * g y
  let F' : ℝ → ℝ → ℝ := fun t y ↦ y ^ (-(α + 2)) * iteratedDeriv (β + 1) f (t / y) * g y
  obtain ⟨M, hM, hbound⟩ := norm_zpow_mul_iteratedDeriv_div_mul_le f g (α + 1) (β + 1)
  have hneg : -(α + 1 + 1) = -(α + 2) := by ring
  let C₀ : ℝ := M * max ((x / 2) ^ (-(α + 2))) ((2 * x) ^ (-(α + 2)))
  let bound : ℝ → ℝ := fun y ↦ C₀ * |g y|
  have hs : s ∈ 𝓝 x := isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
  have hF_meas : ∀ᶠ t in 𝓝 x, MeasureTheory.AEStronglyMeasurable (F t) μ := by
    filter_upwards [hs] with t ht
    exact (integrableOn_zpow_mul_iteratedDeriv_div_mul f g α β
      (by linarith [ht.1])).aestronglyMeasurable
  have hF_int : MeasureTheory.Integrable (F x) μ :=
    integrableOn_zpow_mul_iteratedDeriv_div_mul f g α β hx
  have hF'_meas : MeasureTheory.AEStronglyMeasurable (F' x) μ := by
    have h1 := integrableOn_zpow_mul_iteratedDeriv_div_mul f g (α + 1) (β + 1) hx
    have heq : F' x = fun y ↦ y ^ (-(α + 1 + 1)) * iteratedDeriv (β + 1) f (x / y) * g y := by
      ext y; simp [F', hneg]
    rw [heq]
    exact h1.aestronglyMeasurable
  have h_bound : ∀ᵐ y ∂μ, ∀ t ∈ s, ‖F' t y‖ ≤ bound y := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with y hy t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hstep : ‖F' t y‖ ≤ (M * t ^ (-(α + 2))) * |g y| := by
      simpa [F', hneg] using hbound ht0 hy
    have htpow : t ^ (-(α + 2)) ≤ max ((x / 2) ^ (-(α + 2))) ((2 * x) ^ (-(α + 2))) := by
      rw [← Real.rpow_intCast t, ← Real.rpow_intCast (x / 2), ← Real.rpow_intCast (2 * x)]
      rcases le_or_gt (0 : ℝ) ((-(α + 2) : ℤ) : ℝ) with hexp | hexp
      · exact (Real.rpow_le_rpow ht0.le ht.2.le hexp).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos (by positivity) ht.1.le hexp.le).trans
          (le_max_left _ _)
    have hmul : M * t ^ (-(α + 2)) ≤ C₀ :=
      mul_le_mul_of_nonneg_left htpow hM.le
    exact hstep.trans (mul_le_mul_of_nonneg_right hmul (abs_nonneg _))
  have bound_integrable : MeasureTheory.Integrable bound μ := by
    have h0 := (g.integrableOn_zpow_mul_iteratedDeriv 0 0).norm.const_mul C₀
    simpa only [zpow_zero, one_mul, iteratedDeriv_zero, Real.norm_eq_abs] using h0
  have h_diff : ∀ᵐ y ∂μ, ∀ t ∈ s, HasDerivAt (fun t ↦ F t y) (F' t y) t := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with y hy t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hy0 : 0 < y := Set.mem_Ioi.mp hy
    have hdiv : HasDerivAt (fun u : ℝ ↦ u / y) y⁻¹ t := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id t).div_const y
    have hcomp : HasDerivAt ((iteratedDeriv β f) ∘ fun u : ℝ ↦ u / y)
        (iteratedDeriv (β + 1) f (t / y) * y⁻¹) t :=
      (f.hasDerivAt_iteratedDeriv β (div_pos ht0 hy0)).comp t hdiv
    have hfull := (hcomp.const_mul (y ^ (-(α + 1)))).mul_const (g y)
    have hval : y ^ (-(α + 1)) * (iteratedDeriv (β + 1) f (t / y) * y⁻¹) * g y = F' t y := by
      have hyexp : y ^ (-(α + 1)) * y⁻¹ = y ^ (-(α + 2)) := by
        rw [← zpow_neg_one, ← zpow_add₀ hy0.ne']
        congr 1
        ring
      dsimp only [F']
      calc
        y ^ (-(α + 1)) * (iteratedDeriv (β + 1) f (t / y) * y⁻¹) * g y
            = (y ^ (-(α + 1)) * y⁻¹) * iteratedDeriv (β + 1) f (t / y) * g y := by ring
        _ = y ^ (-(α + 2)) * iteratedDeriv (β + 1) f (t / y) * g y := by rw [hyexp]
    exact hval ▸ hfull
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
    h_bound bound_integrable h_diff).2

private theorem hasDerivAt_and_iteratedDeriv_mellinConvFun (f g : SchwartzPos) (β : ℕ) :
    (∀ {x : ℝ}, 0 < x →
      iteratedDeriv β (mellinConvFun f g) x =
        ∫ y : ℝ in Set.Ioi 0, y ^ (-((β : ℤ) + 1)) * iteratedDeriv β f (x / y) * g y) ∧
    (∀ {x : ℝ}, 0 < x →
      HasDerivAt (iteratedDeriv β (mellinConvFun f g))
        (∫ y : ℝ in Set.Ioi 0,
          y ^ (-((β : ℤ) + 2)) * iteratedDeriv (β + 1) f (x / y) * g y) x) := by
  induction β with
  | zero =>
    have heq : ∀ {x : ℝ}, 0 < x →
        iteratedDeriv 0 (mellinConvFun f g) x =
          ∫ y : ℝ in Set.Ioi 0, y ^ (-((0 : ℤ) + 1)) * iteratedDeriv 0 f (x / y) * g y := by
      intro x hx
      rw [iteratedDeriv_zero, mellinConvFun_apply_of_pos f g hx]
      simp [iteratedDeriv_zero]
    refine ⟨heq, fun {x} hx ↦ ?_⟩
    have hd := hasDerivAt_integral_zpow_mul_iteratedDeriv_div_mul f g 0 0 hx
    have hev : iteratedDeriv 0 (mellinConvFun f g) =ᶠ[𝓝 x]
        fun t : ℝ ↦
          ∫ y : ℝ in Set.Ioi 0, y ^ (-((0 : ℤ) + 1)) * iteratedDeriv 0 f (t / y) * g y :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) fun t ht ↦ heq ht
    exact hd.congr_of_eventuallyEq hev
  | succ β ih =>
    have heq : ∀ {x : ℝ}, 0 < x →
        iteratedDeriv (β + 1) (mellinConvFun f g) x =
          ∫ y : ℝ in Set.Ioi 0,
            y ^ (-(((β + 1 : ℕ) : ℤ) + 1)) * iteratedDeriv (β + 1) f (x / y) * g y := by
      intro x hx
      rw [iteratedDeriv_succ, (ih.2 hx).deriv]
      congr 1 with y
    refine ⟨heq, fun {x} hx ↦ ?_⟩
    have hd := hasDerivAt_integral_zpow_mul_iteratedDeriv_div_mul f g (β + 1) (β + 1) hx
    have hcast : ∀ (t : ℝ),
        (∫ y : ℝ in Set.Ioi 0, y ^ (-((β + 1 : ℤ) + 1)) * iteratedDeriv (β + 1) f (t / y) * g y) =
        (∫ y : ℝ in Set.Ioi 0,
          y ^ (-(((β + 1 : ℕ) : ℤ) + 1)) * iteratedDeriv (β + 1) f (t / y) * g y) := by
      intro t; congr 1 with y
    have hcast2 :
        (∫ y : ℝ in Set.Ioi 0, y ^ (-((β + 1 : ℤ) + 2)) * iteratedDeriv (β + 2) f (x / y) * g y) =
        (∫ y : ℝ in Set.Ioi 0,
          y ^ (-(((β + 1 : ℕ) : ℤ) + 2)) * iteratedDeriv (β + 2) f (x / y) * g y) := by
      congr 1 with y
    rw [hcast2] at hd
    have hev : iteratedDeriv (β + 1) (mellinConvFun f g) =ᶠ[𝓝 x]
        fun t : ℝ ↦ ∫ y : ℝ in Set.Ioi 0,
          y ^ (-((β + 1 : ℤ) + 1)) * iteratedDeriv (β + 1) f (t / y) * g y :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) fun t ht ↦ (heq ht).trans (hcast t).symm
    exact hd.congr_of_eventuallyEq hev

/-- Formula for the `β`-th derivative of `mellinConvFun f g` on `(0, ∞)`. -/
theorem iteratedDeriv_mellinConvFun (f g : SchwartzPos) (β : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv β (mellinConvFun f g) x =
      ∫ y : ℝ in Set.Ioi 0, y ^ (-((β : ℤ) + 1)) * iteratedDeriv β f (x / y) * g y :=
  (hasDerivAt_and_iteratedDeriv_mellinConvFun f g β).1 hx

/-- Pointwise Mellin convolution of two functions in `SchwartzPos` is `C^∞` on `(0, ∞)`. -/
theorem contDiffOn_mellinConvFun (f g : SchwartzPos) :
    ContDiffOn ℝ (⊤ : ℕ∞) (mellinConvFun f g) (Set.Ioi 0) := by
  rw [contDiffOn_iff_continuousOn_differentiableOn_deriv (uniqueDiffOn_Ioi 0)]
  refine ⟨fun m _ ↦ ?_, fun m _ ↦ ?_⟩
  · have hdiff : DifferentiableOn ℝ (iteratedDeriv m (mellinConvFun f g)) (Set.Ioi 0) :=
      fun x hx ↦ ((hasDerivAt_and_iteratedDeriv_mellinConvFun f g m).2 hx).differentiableAt
        |>.differentiableWithinAt
    refine hdiff.continuousOn.congr fun x hx ↦ ?_
    exact iteratedDerivWithin_of_isOpen isOpen_Ioi hx
  · have hdiff : DifferentiableOn ℝ (iteratedDeriv m (mellinConvFun f g)) (Set.Ioi 0) :=
      fun x hx ↦ ((hasDerivAt_and_iteratedDeriv_mellinConvFun f g m).2 hx).differentiableAt
        |>.differentiableWithinAt
    refine DifferentiableOn.congr hdiff (fun x hx ↦ ?_)
    exact iteratedDerivWithin_of_isOpen isOpen_Ioi hx

/-! ### Mellin convolution as a binary operator on `SchwartzPos` -/

private theorem decay_mellinConvFun (f g : SchwartzPos) (α : ℤ) (β : ℕ) :
    ∃ C : ℝ, ∀ x ∈ Set.Ioi (0 : ℝ), |x ^ α * iteratedDeriv β (mellinConvFun f g) x| ≤ C := by
  obtain ⟨M, _, hdec⟩ := abs_iteratedDeriv_le_mul_zpow f α β
  have hg_int : MeasureTheory.IntegrableOn
      (fun y : ℝ ↦ y ^ (α - ((β : ℤ) + 1)) * |g y|) (Set.Ioi 0) := by
    have h0 := (g.integrableOn_zpow_mul_iteratedDeriv (α - ((β : ℤ) + 1)) 0).norm
    refine h0.congr ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with y hy
    rw [Real.norm_eq_abs, abs_mul, iteratedDeriv_zero,
      abs_of_pos (zpow_pos (Set.mem_Ioi.mp hy) _)]
  refine ⟨M * ∫ y : ℝ in Set.Ioi 0, y ^ (α - ((β : ℤ) + 1)) * |g y|, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := Set.mem_Ioi.mp hx
  rw [iteratedDeriv_mellinConvFun f g β hx0, abs_mul, abs_of_pos (zpow_pos hx0 α)]
  have hnorm_le :
      ‖∫ y : ℝ in Set.Ioi 0, y ^ (-((β : ℤ) + 1)) * iteratedDeriv β f (x / y) * g y‖ ≤
        ∫ y : ℝ in Set.Ioi 0, x ^ (-α) * (M * (y ^ (α - ((β : ℤ) + 1)) * |g y|)) := by
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    refine MeasureTheory.integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((hg_int.const_mul M).const_mul (x ^ (-α))) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 < y := Set.mem_Ioi.mp hy
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (zpow_pos hy0 _)]
    have hdiv : |iteratedDeriv β f (x / y)| ≤ M * (x / y) ^ (-α) := hdec (div_pos hx0 hy0)
    have hcalc : y ^ (-((β : ℤ) + 1)) * (M * (x / y) ^ (-α)) * |g y| =
        x ^ (-α) * (M * (y ^ (α - ((β : ℤ) + 1)) * |g y|)) := by
      rw [div_zpow, div_eq_mul_inv, ← zpow_neg y (-α), neg_neg]
      have hyexp : y ^ (-((β : ℤ) + 1)) * y ^ α = y ^ (α - ((β : ℤ) + 1)) := by
        rw [← zpow_add₀ hy0.ne']
        congr 1
        ring
      calc
        y ^ (-((β : ℤ) + 1)) * (M * (x ^ (-α) * y ^ α)) * |g y|
            = x ^ (-α) * (M * ((y ^ (-((β : ℤ) + 1)) * y ^ α) * |g y|)) := by ring
        _ = x ^ (-α) * (M * (y ^ (α - ((β : ℤ) + 1)) * |g y|)) := by rw [hyexp]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdiv (zpow_pos hy0 _).le) (abs_nonneg _)).trans_eq hcalc
  rw [Real.norm_eq_abs, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    at hnorm_le
  have hmul := mul_le_mul_of_nonneg_left hnorm_le (zpow_pos hx0 α).le
  rw [← mul_assoc, ← zpow_add₀ hx0.ne', add_neg_cancel, zpow_zero, one_mul] at hmul
  exact hmul

/-- Mellin convolution `(f, g) ↦ f ⋆ g` as a binary operator on `SchwartzPos`. -/
noncomputable def mellinConv (f g : SchwartzPos) : SchwartzPos where
  toFun := mellinConvFun f g
  eq_zero_of_nonpos' _ hx := mellinConvFun_apply_of_nonpos f g hx
  smoothOn' := contDiffOn_mellinConvFun f g
  decay' := decay_mellinConvFun f g

/-- Pointwise evaluation of `mellinConv f g` agrees with `mellinConvFun f g`. -/
@[simp]
theorem mellinConv_apply (f g : SchwartzPos) (x : ℝ) :
    mellinConv f g x = mellinConvFun f g x := by
  rfl

/-- Pointwise evaluation of `mellinConv f g` at positive reals. -/
theorem mellinConv_apply_of_pos (f g : SchwartzPos) {x : ℝ} (hx : 0 < x) :
    mellinConv f g x = ∫ y : ℝ in Set.Ioi 0, y⁻¹ * f (x / y) * g y :=
  mellinConvFun_apply_of_pos f g hx

/-- Formula for the `β`-th derivative of `mellinConv f g` on `(0, ∞)`. -/
theorem iteratedDeriv_mellinConv (f g : SchwartzPos) (β : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv β (mellinConv f g) x =
      ∫ y : ℝ in Set.Ioi 0, y ^ (-((β : ℤ) + 1)) * iteratedDeriv β f (x / y) * g y :=
  iteratedDeriv_mellinConvFun f g β hx

/-! ### Commutative Fréchet algebra structure on `SchwartzPos` -/

/-- Left homogeneity of Mellin convolution under real scalar multiplication. -/
theorem mellinConv_smul_left (c : ℝ) (f g : SchwartzPos) :
    mellinConv (c • f) g = c • mellinConv f g := by
  ext x hx
  have hx0 : 0 < x := Set.mem_Ioi.mp hx
  rw [SchwartzPos.smul_apply, mellinConv_apply_of_pos _ _ hx0, mellinConv_apply_of_pos _ _ hx0,
    ← MeasureTheory.integral_const_mul]
  congr 1 with y
  rw [SchwartzPos.smul_apply]
  ring

/-- Right homogeneity of Mellin convolution under real scalar multiplication. -/
theorem mellinConv_smul_right (c : ℝ) (f g : SchwartzPos) :
    mellinConv f (c • g) = c • mellinConv f g := by
  ext x hx
  have hx0 : 0 < x := Set.mem_Ioi.mp hx
  rw [SchwartzPos.smul_apply, mellinConv_apply_of_pos _ _ hx0, mellinConv_apply_of_pos _ _ hx0,
    ← MeasureTheory.integral_const_mul]
  congr 1 with y
  rw [SchwartzPos.smul_apply]
  ring

/-- Left additivity (right distributivity) of Mellin convolution. -/
theorem mellinConv_add_left (f₁ f₂ g : SchwartzPos) :
    mellinConv (f₁ + f₂) g = mellinConv f₁ g + mellinConv f₂ g := by
  ext x hx
  have hx0 : 0 < x := Set.mem_Ioi.mp hx
  have hi₁ : MeasureTheory.IntegrableOn (fun y : ℝ ↦ y⁻¹ * f₁ (x / y) * g y) (Set.Ioi 0) := by
    simpa [iteratedDeriv_zero] using integrableOn_zpow_mul_iteratedDeriv_div_mul f₁ g 0 0 hx0
  have hi₂ : MeasureTheory.IntegrableOn (fun y : ℝ ↦ y⁻¹ * f₂ (x / y) * g y) (Set.Ioi 0) := by
    simpa [iteratedDeriv_zero] using integrableOn_zpow_mul_iteratedDeriv_div_mul f₂ g 0 0 hx0
  rw [SchwartzPos.add_apply, mellinConv_apply_of_pos _ _ hx0, mellinConv_apply_of_pos _ _ hx0,
    mellinConv_apply_of_pos _ _ hx0, ← MeasureTheory.integral_add hi₁ hi₂]
  congr 1 with y
  rw [SchwartzPos.add_apply]
  ring

/-- Right additivity (left distributivity) of Mellin convolution. -/
theorem mellinConv_add_right (f g₁ g₂ : SchwartzPos) :
    mellinConv f (g₁ + g₂) = mellinConv f g₁ + mellinConv f g₂ := by
  ext x hx
  have hx0 : 0 < x := Set.mem_Ioi.mp hx
  have hi₁ : MeasureTheory.IntegrableOn (fun y : ℝ ↦ y⁻¹ * f (x / y) * g₁ y) (Set.Ioi 0) := by
    simpa [iteratedDeriv_zero] using integrableOn_zpow_mul_iteratedDeriv_div_mul f g₁ 0 0 hx0
  have hi₂ : MeasureTheory.IntegrableOn (fun y : ℝ ↦ y⁻¹ * f (x / y) * g₂ y) (Set.Ioi 0) := by
    simpa [iteratedDeriv_zero] using integrableOn_zpow_mul_iteratedDeriv_div_mul f g₂ 0 0 hx0
  rw [SchwartzPos.add_apply, mellinConv_apply_of_pos _ _ hx0, mellinConv_apply_of_pos _ _ hx0,
    mellinConv_apply_of_pos _ _ hx0, ← MeasureTheory.integral_add hi₁ hi₂]
  congr 1 with y
  rw [SchwartzPos.add_apply]
  ring

/-- Left annihilation of `0` under Mellin convolution. -/
@[simp]
theorem zero_mellinConv (g : SchwartzPos) : mellinConv 0 g = 0 := by
  ext x hx
  rw [mellinConv_apply_of_pos _ _ (Set.mem_Ioi.mp hx), SchwartzPos.zero_apply]
  simp

/-- Right annihilation of `0` under Mellin convolution. -/
@[simp]
theorem mellinConv_zero (f : SchwartzPos) : mellinConv f 0 = 0 := by
  ext x hx
  rw [mellinConv_apply_of_pos _ _ (Set.mem_Ioi.mp hx), SchwartzPos.zero_apply]
  simp

private theorem integrableOn_inv_mul_abs_div (f : SchwartzPos) {x : ℝ} (hx : 0 < x) :
    MeasureTheory.IntegrableOn (fun u : ℝ ↦ u⁻¹ * |f (x / u)|) (Set.Ioi 0) := by
  obtain ⟨M₁, _, hdec₁⟩ := abs_iteratedDeriv_le_mul_zpow f 1 0
  obtain ⟨M₂, _, hdec₂⟩ := abs_iteratedDeriv_le_mul_zpow f (-1) 0
  have hcont : ContinuousOn (fun u : ℝ ↦ u⁻¹ * |f (x / u)|) (Set.Ioi 0) :=
    (continuousOn_id.inv₀ fun _ hu ↦ (Set.mem_Ioi.mp hu).ne').mul
      (f.continuousOn.comp
        (continuousOn_const.div continuousOn_id fun _ hu ↦ (Set.mem_Ioi.mp hu).ne')
        fun _ hu ↦ div_pos hx hu).abs
  have hIoc : MeasureTheory.IntegrableOn (fun u : ℝ ↦ u⁻¹ * |f (x / u)|) (Set.Ioc 0 1) := by
    have hdom : MeasureTheory.IntegrableOn (fun _ : ℝ ↦ M₁ * x⁻¹) (Set.Ioc 0 1) :=
      MeasureTheory.integrableOn_const
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    refine hdom.mono'
      ((hcont.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with u hu
    have hu0 : 0 < u := hu.1
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hu0.le) (abs_nonneg _))]
    have h1 : |f (x / u)| ≤ M₁ * (x / u) ^ (-1 : ℤ) := by
      simpa [iteratedDeriv_zero] using hdec₁ (div_pos hx hu0)
    rw [zpow_neg_one, inv_div, div_eq_mul_inv] at h1
    calc
      u⁻¹ * |f (x / u)| ≤ u⁻¹ * (M₁ * (u * x⁻¹)) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hu0.le)
      _ = (u⁻¹ * u) * (M₁ * x⁻¹) := by ring
      _ = M₁ * x⁻¹ := by rw [inv_mul_cancel₀ hu0.ne', one_mul]
  have hIoi1 : MeasureTheory.IntegrableOn (fun u : ℝ ↦ u⁻¹ * |f (x / u)|) (Set.Ioi 1) := by
    have hdom : MeasureTheory.IntegrableOn (fun u : ℝ ↦ (M₂ * x) * u ^ (-2 : ℝ)) (Set.Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul (M₂ * x)
    refine hdom.mono'
      ((hcont.mono (Set.Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := zero_lt_one.trans hu
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hu0.le) (abs_nonneg _))]
    have h2 : |f (x / u)| ≤ M₂ * (x / u) ^ (-(-1 : ℤ)) := by
      simpa [iteratedDeriv_zero] using hdec₂ (div_pos hx hu0)
    rw [neg_neg, zpow_one, div_eq_mul_inv] at h2
    have hpow2 : u ^ (-2 : ℝ) = u⁻¹ * u⁻¹ := by
      rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast,
        show (-2 : ℤ) = -1 + -1 by ring, zpow_add₀ hu0.ne', zpow_neg_one]
    calc
      u⁻¹ * |f (x / u)| ≤ u⁻¹ * (M₂ * (x * u⁻¹)) :=
        mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hu0.le)
      _ = (M₂ * x) * (u⁻¹ * u⁻¹) := by ring
      _ = (M₂ * x) * u ^ (-2 : ℝ) := by rw [hpow2]
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact hIoc.union hIoi1

/-- Associativity of Mellin convolution on `SchwartzPos`. -/
theorem mellinConv_assoc (f g h : SchwartzPos) :
    mellinConv (mellinConv f g) h = mellinConv f (mellinConv g h) := by
  ext x hx
  have hx0 : 0 < x := Set.mem_Ioi.mp hx
  let μ₀ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioi 0)
  rw [mellinConv_apply_of_pos _ _ hx0, mellinConv_apply_of_pos _ _ hx0]
  have hstep1 :
      (∫ y : ℝ in Set.Ioi 0, y⁻¹ * mellinConv f g (x / y) * h y) =
        ∫ y : ℝ in Set.Ioi 0, ∫ u : ℝ in Set.Ioi 0,
          u⁻¹ * f (x / u) * (y⁻¹ * g (u / y) * h y) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    have hy0 : 0 < y := Set.mem_Ioi.mp hy
    rw [mellinConv_apply_of_pos f g (div_pos hx0 hy0)]
    have hsub := MeasureTheory.integral_comp_mul_left_Ioi
      (fun u : ℝ ↦ y * u⁻¹ * f (x / u) * g (u / y) * h y) 0 hy0
    rw [mul_zero] at hsub
    have hinner :
        (∫ z : ℝ in Set.Ioi 0, z⁻¹ * f ((x / y) / z) * g z) * h y =
          ∫ z : ℝ in Set.Ioi 0, y * (y * z)⁻¹ * f (x / (y * z)) * g ((y * z) / y) * h y := by
      rw [← MeasureTheory.integral_mul_const]
      congr 1 with z
      rw [div_div, mul_inv, mul_div_cancel_left₀ z hy0.ne']
      calc
        z⁻¹ * f (x / (y * z)) * g z * h y
            = (y * y⁻¹) * z⁻¹ * f (x / (y * z)) * g z * h y := by
                rw [mul_inv_cancel₀ hy0.ne', one_mul]
        _ = y * (y⁻¹ * z⁻¹) * f (x / (y * z)) * g z * h y := by ring
    calc
      y⁻¹ * (∫ z : ℝ in Set.Ioi 0, z⁻¹ * f ((x / y) / z) * g z) * h y
          = y⁻¹ * ((∫ z : ℝ in Set.Ioi 0, z⁻¹ * f ((x / y) / z) * g z) * h y) := by ring
      _ = y⁻¹ * (y⁻¹ * ∫ u : ℝ in Set.Ioi 0, y * u⁻¹ * f (x / u) * g (u / y) * h y) := by
          rw [hinner, hsub, smul_eq_mul]
      _ = ∫ u : ℝ in Set.Ioi 0, y⁻¹ * (y⁻¹ * (y * u⁻¹ * f (x / u) * g (u / y) * h y)) := by
          rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
      _ = ∫ u : ℝ in Set.Ioi 0, u⁻¹ * f (x / u) * (y⁻¹ * g (u / y) * h y) := by
          congr 1 with u
          calc
            y⁻¹ * (y⁻¹ * (y * u⁻¹ * f (x / u) * g (u / y) * h y))
                = (y⁻¹ * y) * (u⁻¹ * f (x / u) * (y⁻¹ * g (u / y) * h y)) := by ring
            _ = u⁻¹ * f (x / u) * (y⁻¹ * g (u / y) * h y) := by
                rw [inv_mul_cancel₀ hy0.ne', one_mul]
  have hjoint : MeasureTheory.Integrable
      (Function.uncurry fun y u : ℝ ↦ u⁻¹ * f (x / u) * (y⁻¹ * g (u / y) * h y))
      (μ₀.prod μ₀) := by
    obtain ⟨Mg, _, hdecg⟩ := abs_iteratedDeriv_le_mul_zpow g 0 0
    have hy_int : MeasureTheory.Integrable (fun y : ℝ ↦ y⁻¹ * |h y|) μ₀ := by
      have h0 := (h.integrableOn_zpow_mul_iteratedDeriv (-1) 0).norm
      refine h0.congr ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with y hy
      rw [Real.norm_eq_abs, abs_mul, zpow_neg_one, iteratedDeriv_zero,
        abs_of_pos (inv_pos.mpr (Set.mem_Ioi.mp hy))]
    have hu_int : MeasureTheory.Integrable (fun u : ℝ ↦ u⁻¹ * |f (x / u)|) μ₀ :=
      integrableOn_inv_mul_abs_div f hx0
    have hdom : MeasureTheory.Integrable
        (fun p : ℝ × ℝ ↦ Mg * ((p.1⁻¹ * |h p.1|) * (p.2⁻¹ * |f (x / p.2)|))) (μ₀.prod μ₀) :=
      (hy_int.mul_prod hu_int).const_mul Mg
    have hcont : ContinuousOn
        (Function.uncurry fun y u : ℝ ↦ u⁻¹ * f (x / u) * (y⁻¹ * g (u / y) * h y))
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
      have hu1 : ContinuousOn (fun p : ℝ × ℝ ↦ p.2⁻¹) (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
        continuousOn_snd.inv₀ fun _ hp ↦ (Set.mem_Ioi.mp hp.2).ne'
      have hf1 : ContinuousOn (fun p : ℝ × ℝ ↦ f (x / p.2))
          (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
        f.continuousOn.comp
          (continuousOn_const.div continuousOn_snd fun _ hp ↦ (Set.mem_Ioi.mp hp.2).ne')
          fun _ hp ↦ div_pos hx0 hp.2
      have hy1 : ContinuousOn (fun p : ℝ × ℝ ↦ p.1⁻¹) (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
        continuousOn_fst.inv₀ fun _ hp ↦ (Set.mem_Ioi.mp hp.1).ne'
      have hg1 : ContinuousOn (fun p : ℝ × ℝ ↦ g (p.2 / p.1))
          (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
        g.continuousOn.comp
          (continuousOn_snd.div continuousOn_fst fun _ hp ↦ (Set.mem_Ioi.mp hp.1).ne')
          fun _ hp ↦ div_pos hp.2 hp.1
      have hh1 : ContinuousOn (fun p : ℝ × ℝ ↦ h p.1) (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
        h.continuousOn.comp continuousOn_fst fun _ hp ↦ hp.1
      exact (hu1.mul hf1).mul ((hy1.mul hg1).mul hh1)
    have hmeas : MeasureTheory.AEStronglyMeasurable
        (Function.uncurry fun y u : ℝ ↦ u⁻¹ * f (x / u) * (y⁻¹ * g (u / y) * h y))
        (μ₀.prod μ₀) := by
      rw [MeasureTheory.Measure.prod_restrict]
      exact hcont.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)
    refine hdom.mono' hmeas ?_
    rw [MeasureTheory.Measure.prod_restrict]
    filter_upwards [MeasureTheory.ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)]
      with p hp
    have hp1 : 0 < p.1 := Set.mem_Ioi.mp hp.1
    have hp2 : 0 < p.2 := Set.mem_Ioi.mp hp.2
    have hg_le : |g (p.2 / p.1)| ≤ Mg := by
      simpa [iteratedDeriv_zero] using hdecg (div_pos hp2 hp1)
    dsimp only [Function.uncurry]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_pos (inv_pos.mpr hp2), abs_of_pos (inv_pos.mpr hp1)]
    calc
      p.2⁻¹ * |f (x / p.2)| * (p.1⁻¹ * |g (p.2 / p.1)| * |h p.1|)
          ≤ p.2⁻¹ * |f (x / p.2)| * (p.1⁻¹ * Mg * |h p.1|) := by gcongr
      _ = Mg * ((p.1⁻¹ * |h p.1|) * (p.2⁻¹ * |f (x / p.2)|)) := by ring
  rw [hstep1, MeasureTheory.integral_integral_swap hjoint]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  have hu0 : 0 < u := Set.mem_Ioi.mp hu
  rw [MeasureTheory.integral_const_mul, mellinConv_apply_of_pos g h hu0]

/-- Commutativity of Mellin convolution on `SchwartzPos`. -/
theorem mellinConv_comm (f g : SchwartzPos) :
    mellinConv f g = mellinConv g f := by
  ext x hx
  have hx0 : 0 < x := Set.mem_Ioi.mp hx
  rw [mellinConv_apply_of_pos f g hx0, mellinConv_apply_of_pos g f hx0]
  let φ : ℝ → ℝ := fun u ↦ x / u
  have himg : φ '' Set.Ioi 0 = Set.Ioi 0 := by
    ext y
    simp only [Set.mem_image, Set.mem_Ioi, φ]
    refine ⟨fun ⟨u, hu, hy⟩ ↦ hy ▸ div_pos hx0 hu, fun hy ↦ ⟨x / y, div_pos hx0 hy, ?_⟩⟩
    rw [div_div_cancel₀ hx0.ne']
  have hinj : Set.InjOn φ (Set.Ioi 0) := by
    intro u₁ hu₁ u₂ hu₂ h
    dsimp only [φ] at h
    rw [div_eq_div_iff (Set.mem_Ioi.mp hu₁).ne' (Set.mem_Ioi.mp hu₂).ne'] at h
    exact ((mul_right_inj' hx0.ne').mp h).symm
  have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt φ (-(x / u ^ 2)) (Set.Ioi 0) u := by
    intro u hu
    have hu0 : 0 < u := Set.mem_Ioi.mp hu
    have hd : HasDerivAt (fun t : ℝ ↦ x * t⁻¹) (-(x / u ^ 2)) u := by
      have h1 := (hasDerivAt_inv hu0.ne').const_mul x
      convert h1 using 1
      ring
    simpa [φ, div_eq_mul_inv] using hd.hasDerivWithinAt
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    hderiv hinj (fun y : ℝ ↦ y⁻¹ * f (x / y) * g y)
  rw [himg] at hsub
  rw [hsub]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  have hu0 : 0 < u := Set.mem_Ioi.mp hu
  dsimp only [φ]
  rw [smul_eq_mul, abs_neg, abs_of_pos (div_pos hx0 (sq_pos_of_pos hu0)), inv_div,
    div_div_cancel₀ hx0.ne']
  field_simp [hx0.ne', hu0.ne']

/-- Multiplication on `SchwartzPos` given by Mellin convolution. -/
noncomputable instance instMul : Mul SchwartzPos := ⟨mellinConv⟩

/-- Pointwise evaluation of multiplication in `SchwartzPos` at positive reals. -/
theorem mul_apply_of_pos (f g : SchwartzPos) {x : ℝ} (hx : 0 < x) :
    (f * g) x = ∫ y : ℝ in Set.Ioi 0, y⁻¹ * f (x / y) * g y :=
  mellinConv_apply_of_pos f g hx

/-- `SchwartzPos` equipped with Mellin convolution is a non-unital commutative ring. -/
noncomputable instance instNonUnitalCommRing : NonUnitalCommRing SchwartzPos where
  mul := mellinConv
  left_distrib := mellinConv_add_right
  right_distrib := mellinConv_add_left
  zero_mul := zero_mellinConv
  mul_zero := mellinConv_zero
  mul_assoc := mellinConv_assoc
  mul_comm := mellinConv_comm

/-- Scalar multiplication by `ℝ` associates with Mellin convolution on the left. -/
instance instIsScalarTower : IsScalarTower ℝ SchwartzPos SchwartzPos :=
  ⟨fun c f g ↦ mellinConv_smul_left c f g⟩

/-- Scalar multiplication by `ℝ` commutes with Mellin convolution on the right. -/
instance instSMulCommClass : SMulCommClass ℝ SchwartzPos SchwartzPos :=
  ⟨fun c f g ↦ (mellinConv_smul_right c f g).symm⟩

private theorem integrableOn_zpow_mul_abs_iteratedDeriv_inv (f : SchwartzPos) (α : ℤ) (β : ℕ) :
    MeasureTheory.IntegrableOn
      (fun z : ℝ ↦ z ^ (-(α + 1)) * |iteratedDeriv β f z⁻¹|) (Set.Ioi 0) := by
  obtain ⟨M₁, _, hdec₁⟩ := abs_iteratedDeriv_le_mul_zpow f (α - 1) β
  obtain ⟨M₂, _, hdec₂⟩ := abs_iteratedDeriv_le_mul_zpow f (α + 1) β
  have hcont : ContinuousOn (fun z : ℝ ↦ z ^ (-(α + 1)) * |iteratedDeriv β f z⁻¹|)
      (Set.Ioi 0) :=
    (continuousOn_id.zpow₀ _ fun _ hz ↦ Or.inl (Set.mem_Ioi.mp hz).ne').mul
      ((f.continuousOn_iteratedDeriv β).comp
        (continuousOn_id.inv₀ fun _ hz ↦ (Set.mem_Ioi.mp hz).ne')
        fun _ hz ↦ inv_pos.mpr (Set.mem_Ioi.mp hz)).abs
  have hIoc : MeasureTheory.IntegrableOn
      (fun z : ℝ ↦ z ^ (-(α + 1)) * |iteratedDeriv β f z⁻¹|) (Set.Ioc 0 1) := by
    have hdom : MeasureTheory.IntegrableOn (fun _ : ℝ ↦ M₂) (Set.Ioc 0 1) :=
      MeasureTheory.integrableOn_const
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    refine hdom.mono'
      ((hcont.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with z hz
    have hz0 : 0 < z := hz.1
    rw [Real.norm_of_nonneg (mul_nonneg (zpow_pos hz0 _).le (abs_nonneg _))]
    have h2 := hdec₂ (inv_pos.mpr hz0)
    rw [inv_zpow, ← zpow_neg z (-(α + 1)), neg_neg] at h2
    calc
      z ^ (-(α + 1)) * |iteratedDeriv β f z⁻¹|
          ≤ z ^ (-(α + 1)) * (M₂ * z ^ (α + 1)) :=
            mul_le_mul_of_nonneg_left h2 (zpow_pos hz0 _).le
      _ = M₂ * (z ^ (-(α + 1)) * z ^ (α + 1)) := by ring
      _ = M₂ := by rw [← zpow_add₀ hz0.ne', neg_add_cancel, zpow_zero, mul_one]
  have hIoi1 : MeasureTheory.IntegrableOn
      (fun z : ℝ ↦ z ^ (-(α + 1)) * |iteratedDeriv β f z⁻¹|) (Set.Ioi 1) := by
    have hdom : MeasureTheory.IntegrableOn (fun z : ℝ ↦ M₁ * z ^ (-2 : ℝ)) (Set.Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul M₁
    refine hdom.mono'
      ((hcont.mono (Set.Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with z hz
    have hz0 : 0 < z := zero_lt_one.trans hz
    rw [Real.norm_of_nonneg (mul_nonneg (zpow_pos hz0 _).le (abs_nonneg _))]
    have h1 := hdec₁ (inv_pos.mpr hz0)
    rw [inv_zpow, ← zpow_neg z (-(α - 1)), neg_neg] at h1
    have hpow2 : z ^ (-2 : ℝ) = z ^ (-2 : ℤ) := by
      rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    calc
      z ^ (-(α + 1)) * |iteratedDeriv β f z⁻¹|
          ≤ z ^ (-(α + 1)) * (M₁ * z ^ (α - 1)) :=
            mul_le_mul_of_nonneg_left h1 (zpow_pos hz0 _).le
      _ = M₁ * (z ^ (-(α + 1)) * z ^ (α - 1)) := by ring
      _ = M₁ * z ^ (-2 : ℤ) := by
          rw [← zpow_add₀ hz0.ne']; congr 2; ring
      _ = M₁ * z ^ (-2 : ℝ) := by rw [hpow2]
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact hIoc.union hIoi1

private theorem abs_zpow_mul_iteratedDeriv_mellinConv_right_le (f g : SchwartzPos) (α : ℤ)
    (β : ℕ) {x : ℝ} (hx0 : 0 < x) :
    |x ^ α * iteratedDeriv β (mellinConv f g) x| ≤
      (∫ z : ℝ in Set.Ioi 0, z ^ (-(α + 1)) * |iteratedDeriv β f z⁻¹|) *
        seminorm (α - (β : ℤ)) 0 g := by
  have hf_int := integrableOn_zpow_mul_abs_iteratedDeriv_inv f α β
  rw [iteratedDeriv_mellinConv f g β hx0, abs_mul, abs_of_pos (zpow_pos hx0 α)]
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun y : ℝ ↦ y ^ (-((β : ℤ) + 1)) * iteratedDeriv β f (x / y) * g y) 0 hx0
  rw [mul_zero] at hsub
  have hint_eq :
      (∫ y : ℝ in Set.Ioi 0, y ^ (-((β : ℤ) + 1)) * iteratedDeriv β f (x / y) * g y) =
        x ^ (-(β : ℤ)) * ∫ z : ℝ in Set.Ioi 0,
          z ^ (-((β : ℤ) + 1)) * iteratedDeriv β f z⁻¹ * g (x * z) := by
    have h1 : (∫ y : ℝ in Set.Ioi 0,
        y ^ (-((β : ℤ) + 1)) * iteratedDeriv β f (x / y) * g y) =
          x * ∫ z : ℝ in Set.Ioi 0,
            (x * z) ^ (-((β : ℤ) + 1)) * iteratedDeriv β f (x / (x * z)) * g (x * z) := by
      rw [hsub, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hx0.ne', one_mul]
    rw [h1, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
    congr 1 with z
    rw [mul_zpow, div_mul_cancel_left₀ hx0.ne', inv_eq_one_div]
    have hxexp : x * x ^ (-((β : ℤ) + 1)) = x ^ (-(β : ℤ)) := by
      conv_lhs => lhs; rw [← zpow_one x]
      rw [← zpow_add₀ hx0.ne']
      congr 1
      ring
    calc
      x * (x ^ (-((β : ℤ) + 1)) * z ^ (-((β : ℤ) + 1)) *
          iteratedDeriv β f (1 / z) * g (x * z))
          = (x * x ^ (-((β : ℤ) + 1))) *
              (z ^ (-((β : ℤ) + 1)) * iteratedDeriv β f (1 / z) * g (x * z)) := by ring
      _ = x ^ (-(β : ℤ)) *
              (z ^ (-((β : ℤ) + 1)) * iteratedDeriv β f (1 / z) * g (x * z)) := by
            rw [hxexp]
  rw [hint_eq, abs_mul, abs_of_pos (zpow_pos hx0 (-(β : ℤ))), ← mul_assoc,
    ← zpow_add₀ hx0.ne', ← sub_eq_add_neg]
  have hnorm :
      ‖∫ z : ℝ in Set.Ioi 0,
          z ^ (-((β : ℤ) + 1)) * iteratedDeriv β f z⁻¹ * g (x * z)‖ ≤
        ∫ z : ℝ in Set.Ioi 0,
          x ^ (-(α - (β : ℤ))) *
            (seminorm (α - (β : ℤ)) 0 g * (z ^ (-(α + 1)) * |iteratedDeriv β f z⁻¹|)) := by
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    refine MeasureTheory.integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((hf_int.const_mul (seminorm (α - (β : ℤ)) 0 g)).const_mul
        (x ^ (-(α - (β : ℤ))))) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with z hz
    have hz0 : 0 < z := Set.mem_Ioi.mp hz
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (zpow_pos hz0 _)]
    have hsem := le_seminorm (α - (β : ℤ)) 0 g (mul_pos hx0 hz0)
    rw [iteratedDeriv_zero, abs_mul, abs_of_pos (zpow_pos (mul_pos hx0 hz0) _), mul_zpow] at hsem
    have hxz : |g (x * z)| ≤
        seminorm (α - (β : ℤ)) 0 g *
          (x ^ (-(α - (β : ℤ))) * z ^ (-(α - (β : ℤ)))) := by
      have hpos := mul_pos (zpow_pos hx0 (-(α - (β : ℤ)))) (zpow_pos hz0 (-(α - (β : ℤ))))
      have h2 := mul_le_mul_of_nonneg_left hsem hpos.le
      have hcancel :
          (x ^ (-(α - (β : ℤ))) * z ^ (-(α - (β : ℤ)))) *
            (x ^ (α - (β : ℤ)) * z ^ (α - (β : ℤ))) = 1 := by
        calc
          (x ^ (-(α - (β : ℤ))) * z ^ (-(α - (β : ℤ)))) *
              (x ^ (α - (β : ℤ)) * z ^ (α - (β : ℤ)))
              = (x ^ (-(α - (β : ℤ))) * x ^ (α - (β : ℤ))) *
                  (z ^ (-(α - (β : ℤ))) * z ^ (α - (β : ℤ))) := by ring
          _ = 1 := by
              rw [← zpow_add₀ hx0.ne', ← zpow_add₀ hz0.ne', neg_add_cancel, zpow_zero,
                one_mul, zpow_zero]
      rw [← mul_assoc, hcancel, one_mul,
        mul_comm (x ^ (-(α - (β : ℤ))) * z ^ (-(α - (β : ℤ))))] at h2
      exact h2
    have hzexp : z ^ (-((β : ℤ) + 1)) * z ^ (-(α - (β : ℤ))) = z ^ (-(α + 1)) := by
      rw [← zpow_add₀ hz0.ne']
      congr 1
      ring
    calc
      z ^ (-((β : ℤ) + 1)) * |iteratedDeriv β f z⁻¹| * |g (x * z)|
          ≤ z ^ (-((β : ℤ) + 1)) * |iteratedDeriv β f z⁻¹| *
              (seminorm (α - (β : ℤ)) 0 g *
                (x ^ (-(α - (β : ℤ))) * z ^ (-(α - (β : ℤ))))) :=
            mul_le_mul_of_nonneg_left hxz
              (mul_nonneg (zpow_pos hz0 _).le (abs_nonneg _))
      _ = x ^ (-(α - (β : ℤ))) *
            (seminorm (α - (β : ℤ)) 0 g *
              ((z ^ (-((β : ℤ) + 1)) * z ^ (-(α - (β : ℤ)))) * |iteratedDeriv β f z⁻¹|)) := by
            ring
      _ = x ^ (-(α - (β : ℤ))) *
            (seminorm (α - (β : ℤ)) 0 g *
              (z ^ (-(α + 1)) * |iteratedDeriv β f z⁻¹|)) := by
            rw [hzexp]
  rw [Real.norm_eq_abs, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    at hnorm
  have hmul := mul_le_mul_of_nonneg_left hnorm (zpow_pos hx0 (α - (β : ℤ))).le
  rw [← mul_assoc, ← zpow_add₀ hx0.ne', add_neg_cancel, zpow_zero, one_mul,
    mul_comm (seminorm (α - (β : ℤ)) 0 g)] at hmul
  exact hmul

private theorem seminorm_mellinConv_sub_le (α : ℤ) (β : ℕ) (f f' g g' : SchwartzPos) :
    seminorm α β (mellinConv f' g' - mellinConv f g) ≤
      (∫ y : ℝ in Set.Ioi 0, y ^ (α - ((β : ℤ) + 1)) * |g' y|) * seminorm α β (f' - f) +
      (∫ z : ℝ in Set.Ioi 0, z ^ (-(α + 1)) * |iteratedDeriv β f z⁻¹|) *
        seminorm (α - (β : ℤ)) 0 (g' - g) := by
  have hg'_int : MeasureTheory.IntegrableOn
      (fun y : ℝ ↦ y ^ (α - ((β : ℤ) + 1)) * |g' y|) (Set.Ioi 0) := by
    have h0 := (g'.integrableOn_zpow_mul_iteratedDeriv (α - ((β : ℤ) + 1)) 0).norm
    refine h0.congr ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with y hy
    rw [Real.norm_eq_abs, abs_mul, iteratedDeriv_zero,
      abs_of_pos (zpow_pos (Set.mem_Ioi.mp hy) _)]
  rw [seminorm_le_iff]
  intro x hx
  have hx0 : 0 < x := Set.mem_Ioi.mp hx
  have hdiff : mellinConv f' g' - mellinConv f g =
      mellinConv (f' - f) g' + mellinConv f (g' - g) := by
    have h1 : mellinConv f' g' = mellinConv (f' - f) g' + mellinConv f g' := by
      rw [← mellinConv_add_left, sub_add_cancel]
    have h2 : mellinConv f g' = mellinConv f (g' - g) + mellinConv f g := by
      rw [← mellinConv_add_right, sub_add_cancel]
    rw [h1, h2]
    abel
  rw [hdiff, SchwartzPos.iteratedDeriv_add_apply _ _ β hx, mul_add]
  have hterm1 :
      |x ^ α * iteratedDeriv β (mellinConv (f' - f) g') x| ≤
        (∫ y : ℝ in Set.Ioi 0, y ^ (α - ((β : ℤ) + 1)) * |g' y|) * seminorm α β (f' - f) := by
    rw [iteratedDeriv_mellinConv (f' - f) g' β hx0, abs_mul, abs_of_pos (zpow_pos hx0 α)]
    have hnorm :
        ‖∫ y : ℝ in Set.Ioi 0, y ^ (-((β : ℤ) + 1)) * iteratedDeriv β (f' - f) (x / y) * g' y‖ ≤
          ∫ y : ℝ in Set.Ioi 0,
            x ^ (-α) * (seminorm α β (f' - f) * (y ^ (α - ((β : ℤ) + 1)) * |g' y|)) := by
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      refine MeasureTheory.integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((hg'_int.const_mul (seminorm α β (f' - f))).const_mul (x ^ (-α))) ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with y hy
      have hy0 : 0 < y := Set.mem_Ioi.mp hy
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (zpow_pos hy0 _)]
      have hsem := le_seminorm α β (f' - f) (div_pos hx0 hy0)
      rw [abs_mul, abs_of_pos (zpow_pos (div_pos hx0 hy0) α)] at hsem
      have hdiv : |iteratedDeriv β (f' - f) (x / y)| ≤
          seminorm α β (f' - f) * (x / y) ^ (-α) := by
        have h2 := mul_le_mul_of_nonneg_left hsem (zpow_pos (div_pos hx0 hy0) (-α)).le
        rw [← mul_assoc, ← zpow_add₀ (div_pos hx0 hy0).ne', neg_add_cancel, zpow_zero, one_mul,
          mul_comm] at h2
        exact h2
      have hcalc : y ^ (-((β : ℤ) + 1)) * (seminorm α β (f' - f) * (x / y) ^ (-α)) * |g' y| =
          x ^ (-α) * (seminorm α β (f' - f) * (y ^ (α - ((β : ℤ) + 1)) * |g' y|)) := by
        rw [div_zpow, div_eq_mul_inv, ← zpow_neg y (-α), neg_neg]
        have hyexp : y ^ (-((β : ℤ) + 1)) * y ^ α = y ^ (α - ((β : ℤ) + 1)) := by
          rw [← zpow_add₀ hy0.ne']; congr 1; ring
        calc
          y ^ (-((β : ℤ) + 1)) * (seminorm α β (f' - f) * (x ^ (-α) * y ^ α)) * |g' y|
              = x ^ (-α) *
                  (seminorm α β (f' - f) * ((y ^ (-((β : ℤ) + 1)) * y ^ α) * |g' y|)) := by ring
          _ = x ^ (-α) *
                  (seminorm α β (f' - f) * (y ^ (α - ((β : ℤ) + 1)) * |g' y|)) := by rw [hyexp]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdiv (zpow_pos hy0 _).le) (abs_nonneg _)).trans_eq hcalc
    rw [Real.norm_eq_abs, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      at hnorm
    have hmul := mul_le_mul_of_nonneg_left hnorm (zpow_pos hx0 α).le
    rw [← mul_assoc, ← zpow_add₀ hx0.ne', add_neg_cancel, zpow_zero, one_mul,
      mul_comm (seminorm α β (f' - f))] at hmul
    exact hmul
  exact (abs_add_le _ _).trans (add_le_add hterm1
    (abs_zpow_mul_iteratedDeriv_mellinConv_right_le f (g' - g) α β hx0))

/-- Joint continuity of Mellin convolution on `SchwartzPos × SchwartzPos`. -/
theorem continuous_mellinConv :
    Continuous (fun p : SchwartzPos × SchwartzPos ↦ mellinConv p.1 p.2) := by
  refine continuous_iff_seqContinuous.mpr fun u p hu ↦ ?_
  rw [tendsto_iff_forall_seminorm_tendsto]
  intro α β
  have hfu : Tendsto (fun n ↦ (u n).1) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hu
  have hgu : Tendsto (fun n ↦ (u n).2) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hu
  have hsem_f : Tendsto (fun n ↦ seminorm α β ((u n).1 - p.1)) atTop (𝓝 0) :=
    (tendsto_iff_forall_seminorm_tendsto _ _).mp hfu α β
  have hsem_g : Tendsto (fun n ↦ seminorm (α - (β : ℤ)) 0 ((u n).2 - p.2)) atTop (𝓝 0) :=
    (tendsto_iff_forall_seminorm_tendsto _ _).mp hgu (α - (β : ℤ)) 0
  have hB : Bornology.IsVonNBounded ℝ (Set.range fun n ↦ (u n).2) := by
    rw [withSeminorms_schwartzSeminormFamily.isVonNBounded_iff_seminorm_bounded]
    rintro ⟨a, b⟩
    have hsub : Tendsto (fun n ↦ seminorm a b ((u n).2 - p.2)) atTop (𝓝 0) :=
      (tendsto_iff_forall_seminorm_tendsto _ _).mp hgu a b
    have hlim : Tendsto (fun n ↦ seminorm a b (u n).2) atTop (𝓝 (seminorm a b p.2)) := by
      rw [Metric.tendsto_nhds] at hsub ⊢
      intro ε hε
      filter_upwards [hsub ε hε] with n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (seminorm_nonneg a b _)] at hn
      rw [Real.dist_eq]
      have htri1 : seminorm a b (u n).2 ≤ seminorm a b ((u n).2 - p.2) + seminorm a b p.2 := by
        simpa using map_add_le_add (seminorm a b) ((u n).2 - p.2) p.2
      have htri2 : seminorm a b p.2 ≤ seminorm a b ((u n).2 - p.2) + seminorm a b (u n).2 := by
        have h1 := map_add_le_add (seminorm a b) (p.2 - (u n).2) (u n).2
        rw [sub_add_cancel, ← neg_sub (u n).2 p.2, map_neg_eq_map] at h1
        exact h1
      rw [abs_lt]
      constructor <;> linarith
    rw [Metric.tendsto_nhds] at hlim
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim 1 zero_lt_one)
    let B₀ : ℝ := seminorm a b p.2 + 1 + ∑ i ∈ Finset.range N, seminorm a b (u i).2
    refine ⟨B₀ + 1, by positivity, ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [schwartzSeminormFamily_apply]
    have hleB₀ : seminorm a b (u n).2 ≤ B₀ := by
      by_cases hnN : n < N
      · have hmem : n ∈ Finset.range N := Finset.mem_range.mpr hnN
        have hsum := Finset.single_le_sum
          (fun i _ ↦ seminorm_nonneg a b (u i).2) hmem
        linarith [seminorm_nonneg a b p.2]
      · have hdist := hN n (Nat.not_lt.mp hnN)
        rw [Real.dist_eq, abs_lt] at hdist
        have hsum_nn : 0 ≤ ∑ i ∈ Finset.range N, seminorm a b (u i).2 :=
          Finset.sum_nonneg fun i _ ↦ seminorm_nonneg a b (u i).2
        linarith
    linarith
  obtain ⟨M₁, hM₁, hgun⟩ :=
    integrableOn_and_integral_lt_of_isVonNBounded (Set.range fun n ↦ (u n).2) hB
      (α - ((β : ℤ) + 1)) 0 le_rfl
  let If : ℝ := ∫ z : ℝ in Set.Ioi 0, z ^ (-(α + 1)) * |iteratedDeriv β p.1 z⁻¹|
  have hlim : Tendsto
      (fun n ↦ (2 * M₁) * seminorm α β ((u n).1 - p.1) +
        If * seminorm (α - (β : ℤ)) 0 ((u n).2 - p.2)) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (hsem_f.const_mul (2 * M₁)).add (hsem_g.const_mul If)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n ↦ seminorm_nonneg α β _) (fun n ↦ ?_)
  have hstep := seminorm_mellinConv_sub_le α β p.1 (u n).1 p.2 (u n).2
  have hg_lt : (∫ y : ℝ in Set.Ioi 0, y ^ (α - ((β : ℤ) + 1)) * |(u n).2 y|) < 2 * M₁ := by
    have hg0 := (hgun (u n).2 ⟨n, rfl⟩).2
    rw [Real.rpow_one] at hg0
    have heq : (∫ y : ℝ in Set.Ioi 0, y ^ (α - ((β : ℤ) + 1)) * |(u n).2 y|) =
        ∫ y : ℝ in Set.Ioi 0,
          |y ^ (α - ((β : ℤ) + 1)) * iteratedDeriv 0 (u n).2 y| ^ (1 : ℝ) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
      rw [Real.rpow_one, iteratedDeriv_zero, abs_mul,
        abs_of_pos (zpow_pos (Set.mem_Ioi.mp hy) _)]
    rwa [heq]
  exact hstep.trans (add_le_add_left
    (mul_le_mul_of_nonneg_right hg_lt.le (seminorm_nonneg α β _)) _)

/-- Mellin convolution makes `SchwartzPos` a topological semigroup (`ContinuousMul`). -/
instance instContinuousMul : ContinuousMul SchwartzPos := ⟨continuous_mellinConv⟩

/-! ### Mellin–Young convolution inequality -/

private theorem integrableOn_inv_mul_abs_rpow (f : SchwartzPos) {p : ℝ} (hp : 1 ≤ p) :
    MeasureTheory.IntegrableOn (fun y : ℝ ↦ y⁻¹ * |f y| ^ p) (Set.Ioi 0) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  obtain ⟨M₁, _, hdec₁⟩ := abs_iteratedDeriv_le_mul_zpow f (-1) 0
  obtain ⟨M₂, _, hdec₂⟩ := abs_iteratedDeriv_le_mul_zpow f 1 0
  have hcont : ContinuousOn (fun y : ℝ ↦ y⁻¹ * |f y| ^ p) (Set.Ioi 0) :=
    (continuousOn_id.inv₀ fun _ hy ↦ (Set.mem_Ioi.mp hy).ne').mul
      ((continuous_id.rpow_const fun _ ↦ Or.inr hp0.le).comp_continuousOn f.continuousOn.abs)
  have hIoc : MeasureTheory.IntegrableOn (fun y : ℝ ↦ y⁻¹ * |f y| ^ p) (Set.Ioc 0 1) := by
    have hdom : MeasureTheory.IntegrableOn (fun _ : ℝ ↦ M₁ ^ p) (Set.Ioc 0 1) :=
      MeasureTheory.integrableOn_const
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    refine hdom.mono'
      ((hcont.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with y hy
    have hy0 : 0 < y := hy.1
    rw [Real.norm_of_nonneg
      (mul_nonneg (inv_nonneg.mpr hy0.le) (Real.rpow_nonneg (abs_nonneg _) _))]
    have h1 : |f y| ≤ M₁ * y := by
      simpa [iteratedDeriv_zero] using hdec₁ hy0
    have h1p : |f y| ^ p ≤ M₁ ^ p * y ^ p := by
      calc
        |f y| ^ p ≤ (M₁ * y) ^ p := Real.rpow_le_rpow (abs_nonneg _) h1 hp0.le
        _ = M₁ ^ p * y ^ p := Real.mul_rpow (by linarith [abs_nonneg (f y)]) hy0.le
    have hpow : y⁻¹ * y ^ p ≤ 1 := by
      have hsplit : y⁻¹ * y ^ p = y ^ (p - 1) := by
        rw [Real.rpow_sub hy0, Real.rpow_one, div_eq_inv_mul]
      rw [hsplit]
      exact Real.rpow_le_one hy0.le hy.2 (by linarith)
    calc
      y⁻¹ * |f y| ^ p ≤ y⁻¹ * (M₁ ^ p * y ^ p) :=
        mul_le_mul_of_nonneg_left h1p (inv_nonneg.mpr hy0.le)
      _ = M₁ ^ p * (y⁻¹ * y ^ p) := by ring
      _ ≤ M₁ ^ p * 1 := mul_le_mul_of_nonneg_left hpow
          (Real.rpow_nonneg (by linarith [abs_nonneg (f y)]) _)
      _ = M₁ ^ p := mul_one _
  have hIoi1 : MeasureTheory.IntegrableOn (fun y : ℝ ↦ y⁻¹ * |f y| ^ p) (Set.Ioi 1) := by
    have hp_lt : -(p + 1) < -1 := by linarith
    have hdom : MeasureTheory.IntegrableOn (fun y : ℝ ↦ M₂ ^ p * y ^ (-(p + 1))) (Set.Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt hp_lt zero_lt_one).const_mul (M₂ ^ p)
    refine hdom.mono'
      ((hcont.mono (Set.Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 < y := zero_lt_one.trans hy
    rw [Real.norm_of_nonneg
      (mul_nonneg (inv_nonneg.mpr hy0.le) (Real.rpow_nonneg (abs_nonneg _) _))]
    have h2 : |f y| ≤ M₂ * y⁻¹ := by
      simpa [iteratedDeriv_zero] using hdec₂ hy0
    have h2p : |f y| ^ p ≤ M₂ ^ p * (y⁻¹) ^ p := by
      calc
        |f y| ^ p ≤ (M₂ * y⁻¹) ^ p := Real.rpow_le_rpow (abs_nonneg _) h2 hp0.le
        _ = M₂ ^ p * (y⁻¹) ^ p :=
            Real.mul_rpow (by linarith [abs_nonneg (f y)]) (inv_nonneg.mpr hy0.le)
    have hpow : y⁻¹ * (y⁻¹) ^ p = y ^ (-(p + 1)) := by
      rw [Real.inv_rpow hy0.le, ← Real.rpow_neg hy0.le]
      conv_lhs => lhs; rw [← Real.rpow_neg_one y]
      rw [← Real.rpow_add hy0]
      congr 1
      ring
    calc
      y⁻¹ * |f y| ^ p ≤ y⁻¹ * (M₂ ^ p * (y⁻¹) ^ p) :=
        mul_le_mul_of_nonneg_left h2p (inv_nonneg.mpr hy0.le)
      _ = M₂ ^ p * (y⁻¹ * (y⁻¹) ^ p) := by ring
      _ = M₂ ^ p * y ^ (-(p + 1)) := by rw [hpow]
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact hIoc.union hIoi1

private theorem integral_Ioi_inv_mul_abs_rpow_eq_exp (f : SchwartzPos) (p : ℝ) :
    (∫ y : ℝ in Set.Ioi 0, y⁻¹ * |f y| ^ p) = ∫ x : ℝ, |f (Real.exp x)| ^ p := by
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn
    (fun y : ℝ ↦ y⁻¹ * |f y| ^ p)
  rw [Set.image_univ, Real.range_exp, MeasureTheory.setIntegral_univ] at hsub
  rw [hsub]
  congr 1 with x
  rw [smul_eq_mul, abs_of_pos (Real.exp_pos x), ← mul_assoc,
    mul_inv_cancel₀ (Real.exp_pos x).ne', one_mul]

private theorem integrable_abs_exp_rpow (f : SchwartzPos) {p : ℝ} (hp : 1 ≤ p) :
    MeasureTheory.Integrable (fun x : ℝ ↦ |f (Real.exp x)| ^ p) := by
  have hint := integrableOn_inv_mul_abs_rpow f hp
  rw [← Real.range_exp, ← Set.image_univ] at hint
  have hsub :=
    (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
      (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn
      (fun y : ℝ ↦ y⁻¹ * |f y| ^ p)).mp hint
  rw [MeasureTheory.integrableOn_univ] at hsub
  refine hsub.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, abs_of_pos (Real.exp_pos x), ← mul_assoc,
    mul_inv_cancel₀ (Real.exp_pos x).ne', one_mul]

private theorem mellinConv_exp_eq_convolution (f g : SchwartzPos) (x : ℝ) :
    mellinConv f g (Real.exp x) =
      ((fun t : ℝ ↦ f (Real.exp t)) ⋆[ContinuousLinearMap.mul ℝ ℝ]
        (fun t : ℝ ↦ g (Real.exp t))) x := by
  rw [mellinConv_comm f g, mellinConv_apply_of_pos g f (Real.exp_pos x),
    MeasureTheory.convolution_def]
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun z _ ↦ (Real.hasDerivAt_exp z).hasDerivWithinAt) Real.exp_injective.injOn
    (fun y : ℝ ↦ y⁻¹ * g (Real.exp x / y) * f y)
  rw [Set.image_univ, Real.range_exp, MeasureTheory.setIntegral_univ] at hsub
  rw [hsub]
  congr 1 with z
  rw [smul_eq_mul, abs_of_pos (Real.exp_pos z), ← mul_assoc, ← mul_assoc,
    mul_inv_cancel₀ (Real.exp_pos z).ne', one_mul, ← Real.exp_sub,
    ContinuousLinearMap.mul_apply', mul_comm]

private theorem eLpNorm_comp_exp_eq_ofReal (f : SchwartzPos) {p : ℝ} (hp : 1 ≤ p) :
    MeasureTheory.eLpNorm (fun x : ℝ ↦ f (Real.exp x)) (ENNReal.ofReal p) =
      ENNReal.ofReal ((∫ y : ℝ in Set.Ioi 0, y⁻¹ * |f y| ^ p) ^ (1 / p)) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmeas : MeasureTheory.AEStronglyMeasurable (fun x : ℝ ↦ f (Real.exp x)) :=
    (f.continuousOn.comp_continuous Real.continuous_exp Real.exp_pos).aestronglyMeasurable
  rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_top hmeas,
    ENNReal.toReal_ofReal hp0.le]
  have hint := integrable_abs_exp_rpow f hp
  have hnonneg :
      0 ≤ᶠ[MeasureTheory.ae MeasureTheory.volume] fun x : ℝ ↦ |f (Real.exp x)| ^ p :=
    Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hlint : (∫⁻ x : ℝ, ‖f (Real.exp x)‖ₑ ^ p) =
      ENNReal.ofReal (∫ x : ℝ, |f (Real.exp x)| ^ p) := by
    calc
      (∫⁻ x : ℝ, ‖f (Real.exp x)‖ₑ ^ p)
          = ∫⁻ x : ℝ, ENNReal.ofReal (|f (Real.exp x)| ^ p) :=
            MeasureTheory.lintegral_congr fun x ↦ by
              rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
      _ = ENNReal.ofReal (∫ x : ℝ, |f (Real.exp x)| ^ p) :=
            (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnonneg).symm
  have hint_nn : 0 ≤ ∫ x : ℝ, |f (Real.exp x)| ^ p :=
    MeasureTheory.integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  calc
    (∫⁻ x : ℝ, ‖f (Real.exp x)‖ₑ ^ p) ^ (1 / p)
        = ENNReal.ofReal (∫ x : ℝ, |f (Real.exp x)| ^ p) ^ (1 / p) := by rw [hlint]
    _ = ENNReal.ofReal ((∫ x : ℝ, |f (Real.exp x)| ^ p) ^ (1 / p)) :=
          ENNReal.ofReal_rpow_of_nonneg hint_nn (one_div_nonneg.mpr hp0.le)
    _ = ENNReal.ofReal ((∫ y : ℝ in Set.Ioi 0, y⁻¹ * |f y| ^ p) ^ (1 / p)) := by
          rw [integral_Ioi_inv_mul_abs_rpow_eq_exp]

/-- **Mellin–Young convolution inequality**: for `p, q, r ∈ [1, ∞)` with
`1 / r = 1 / p + 1 / q - 1` and `f, g : SchwartzPos`,
`‖f ⋆ g‖_{L^r((0, ∞), dy/y)} ≤ ‖f‖_{L^p((0, ∞), dy/y)} * ‖g‖_{L^q((0, ∞), dy/y)}`. -/
theorem mellin_young_inequality {p q r : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hpqr : 1 / r = 1 / p + 1 / q - 1) (f g : SchwartzPos) :
    (∫ y : ℝ in Set.Ioi 0, y⁻¹ * |mellinConv f g y| ^ r) ^ (1 / r) ≤
      (∫ y : ℝ in Set.Ioi 0, y⁻¹ * |f y| ^ p) ^ (1 / p) *
        (∫ y : ℝ in Set.Ioi 0, y⁻¹ * |g y| ^ q) ^ (1 / q) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  let F : ℝ → ℝ := fun x ↦ f (Real.exp x)
  let G : ℝ → ℝ := fun x ↦ g (Real.exp x)
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hF_meas : MeasureTheory.AEStronglyMeasurable F :=
    (f.continuousOn.comp_continuous Real.continuous_exp Real.exp_pos).aestronglyMeasurable
  have hG_meas : MeasureTheory.AEStronglyMeasurable G :=
    (g.continuousOn.comp_continuous Real.continuous_exp Real.exp_pos).aestronglyMeasurable
  have hp_enn : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hq_enn : 1 ≤ ENNReal.ofReal q := by simpa using ENNReal.ofReal_le_ofReal hq
  have hpqr_enn :
      (ENNReal.ofReal p)⁻¹ + (ENNReal.ofReal q)⁻¹ = 1 + (ENNReal.ofReal r)⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos hp0, ← ENNReal.ofReal_inv_of_pos hq0,
      ← ENNReal.ofReal_inv_of_pos hr0, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (inv_nonneg.mpr hp0.le) (inv_nonneg.mpr hq0.le),
      ← ENNReal.ofReal_add zero_le_one (inv_nonneg.mpr hr0.le)]
    congr 1
    linarith [show 1 / r = r⁻¹ from one_div r, show 1 / p = p⁻¹ from one_div p,
      show 1 / q = q⁻¹ from one_div q]
  have hyoung := MeasureTheory.eLpNorm_convolution_le_of_inv_add_inv_eq
    L hp_enn hq_enn hpqr_enn hF_meas hG_meas
  have hL : ‖L‖ₑ ≤ 1 := by
    rw [show (1 : ℝ≥0∞) = ‖(1 : ℝ)‖ₑ by simp, eNorm_le_iff_norm_le, Real.norm_eq_abs, abs_one]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b ↦ by
        simp [L]
  have hconv_eq : MeasureTheory.eLpNorm (F ⋆[L] G) (ENNReal.ofReal r) =
      MeasureTheory.eLpNorm (fun x : ℝ ↦ mellinConv f g (Real.exp x)) (ENNReal.ofReal r) :=
    MeasureTheory.eLpNorm_congr_ae
      (Filter.Eventually.of_forall fun x ↦ (mellinConv_exp_eq_convolution f g x).symm)
  rw [hconv_eq, eLpNorm_comp_exp_eq_ofReal (mellinConv f g) hr,
    eLpNorm_comp_exp_eq_ofReal f hp, eLpNorm_comp_exp_eq_ofReal g hq] at hyoung
  have hp_nonneg : 0 ≤ (∫ y : ℝ in Set.Ioi 0, y⁻¹ * |f y| ^ p) ^ (1 / p) :=
    Real.rpow_nonneg (MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun y hy ↦
      mul_nonneg (inv_nonneg.mpr (Set.mem_Ioi.mp hy).le)
        (Real.rpow_nonneg (abs_nonneg _) _)) _
  have hq_nonneg : 0 ≤ (∫ y : ℝ in Set.Ioi 0, y⁻¹ * |g y| ^ q) ^ (1 / q) :=
    Real.rpow_nonneg (MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun y hy ↦
      mul_nonneg (inv_nonneg.mpr (Set.mem_Ioi.mp hy).le)
        (Real.rpow_nonneg (abs_nonneg _) _)) _
  have hle_prod :
      ENNReal.ofReal ((∫ y : ℝ in Set.Ioi 0, y⁻¹ * |mellinConv f g y| ^ r) ^ (1 / r)) ≤
        ENNReal.ofReal
          ((∫ y : ℝ in Set.Ioi 0, y⁻¹ * |f y| ^ p) ^ (1 / p) *
            (∫ y : ℝ in Set.Ioi 0, y⁻¹ * |g y| ^ q) ^ (1 / q)) := by
    rw [ENNReal.ofReal_mul hp_nonneg]
    calc
      ENNReal.ofReal ((∫ y : ℝ in Set.Ioi 0, y⁻¹ * |mellinConv f g y| ^ r) ^ (1 / r))
          ≤ ‖L‖ₑ * ENNReal.ofReal ((∫ y : ℝ in Set.Ioi 0, y⁻¹ * |f y| ^ p) ^ (1 / p)) *
              ENNReal.ofReal ((∫ y : ℝ in Set.Ioi 0, y⁻¹ * |g y| ^ q) ^ (1 / q)) := hyoung
      _ ≤ 1 * ENNReal.ofReal ((∫ y : ℝ in Set.Ioi 0, y⁻¹ * |f y| ^ p) ^ (1 / p)) *
              ENNReal.ofReal ((∫ y : ℝ in Set.Ioi 0, y⁻¹ * |g y| ^ q) ^ (1 / q)) := by
            gcongr
      _ = ENNReal.ofReal ((∫ y : ℝ in Set.Ioi 0, y⁻¹ * |f y| ^ p) ^ (1 / p)) *
              ENNReal.ofReal ((∫ y : ℝ in Set.Ioi 0, y⁻¹ * |g y| ^ q) ^ (1 / q)) := by
            rw [one_mul]
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hp_nonneg hq_nonneg)).mp hle_prod

end Papers.arxiv_2207_10706
