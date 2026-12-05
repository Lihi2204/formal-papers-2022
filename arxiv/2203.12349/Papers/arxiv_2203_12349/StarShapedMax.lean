module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksei Kulikov, "Functionals with extrema
   at reproducing kernels", arXiv:2203.12349, https://arxiv.org/abs/2203.12349, DOI:
   https://doi.org/10.1007/s00039-022-00608-5. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.MeasureTheory.Integral.SecondMeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Star-Shaped Integral Maximization and Bergman Extremal Profiles

Real-variable core of Section 4 of Kulikov, *Functionals with extrema at reproducing kernels*
(`arXiv:2203.12349`):

## Main declarations

All declarations live in `namespace Papers.«arxiv-2203.12349»`:

- Mean-dominance maximization and star-shaped primitive inequality:
  `intervalIntegrable_mul_of_antitoneOn`, `integral_mul_le_const_of_mul_integral_le`,
  `integral_mul_le_div_mul_of_mul_integral_le`, `integral_mul_eq_const_div_of_eqOn`,
  `monotoneOn_integral_div_of_intervalIntegrable`, `mul_integral_le_of_intervalIntegrable`,
  `integral_mul_le_const_of_intervalIntegrable`, `monotoneOn_integral_div_of_integral_le_mul_self`,
  `integral_mul_le_const_of_integral_le_mul_self`, `integral_le_mul_self_of_monotoneOn`,
  `mul_integral_le_of_monotoneOn`, `integral_mul_le_const_of_monotoneOn`.
- Bergman extremal profiles $C(x_0)$ and $A(x_0)$:
  `bergmanConstProfile`, `bergmanMaxProfile`, `hasDerivAt_bergmanConstProfile`,
  `mul_deriv_add_bergmanConstProfile_eq_rpow`, `strictAntiOn_bergmanConstProfile`,
  `bergmanMaxProfile_sub_eq_integral`, `monotoneOn_bergmanMaxProfile`, `bergmanMaxProfile_le_one`,
  `bergmanMaxProfile_lt_one_of_strictMonoOn`, `integral_sub_rpow_mul_le_bergmanMaxProfile`,
  `integral_sub_rpow_mul_le_bergmanMaxProfile_one`.
- Non-vacuity and sharpness witnesses:
  `starShaped_not_monotoneOn_witness`, `not_integral_mul_le_const_of_not_starShaped`,
  `bergmanMaxProfile_strictMono_witness`.

## Source correspondence

- `main.tex` (`arXiv:2203.12349`), Section 4 (lines 356--416):
  - Lines 372--393 (`\label{decreasing lemma}`, `\eqref{weaker}`, `\eqref{temp4}`):
    `integral_mul_le_const_of_mul_integral_le`, `monotoneOn_integral_div_of_integral_le_mul_self`,
    `integral_mul_le_const_of_integral_le_mul_self`, `integral_mul_le_const_of_monotoneOn`.
  - Lines 394--410 (`\eqref{temp5}`, `\eqref{temp6}`):
    `bergmanConstProfile`, `bergmanMaxProfile`, `hasDerivAt_bergmanConstProfile`,
    `mul_deriv_add_bergmanConstProfile_eq_rpow`, `strictAntiOn_bergmanConstProfile`,
    `bergmanMaxProfile_sub_eq_integral`, `monotoneOn_bergmanMaxProfile`,
    `bergmanMaxProfile_le_one`, `integral_sub_rpow_mul_le_bergmanMaxProfile`,
    `integral_sub_rpow_mul_le_bergmanMaxProfile_one`.
  - Lines 411--416 (`\label{rem}`, Remark 4.3):
    `starShaped_not_monotoneOn_witness`, `bergmanMaxProfile_lt_one_of_strictMonoOn`,
    `bergmanMaxProfile_strictMono_witness`.

## Formalization notes

None.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped Interval

namespace Papers.arxiv_2203_12349

private lemma intervalIntegrable_mono_Icc {a b c d : ℝ} {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) (hab : a ≤ b) (hcd : c ≤ d)
    (hac : a ≤ c) (hdb : d ≤ b) : IntervalIntegrable f volume c d :=
  hf.mono_set (by rw [uIcc_of_le hcd, uIcc_of_le hab]; exact Icc_subset_Icc hac hdb)

/-! ### 1. Mean-Dominance Maximization and Star-Shaped Primitive Inequality -/

/-- Multiplying an interval-integrable function `s` on `[a, b]` by an antitone function `h` on
`Set.Icc a b` preserves interval integrability. -/
theorem intervalIntegrable_mul_of_antitoneOn {a b : ℝ} {s h : ℝ → ℝ} (hab : a ≤ b)
    (hs : IntervalIntegrable s volume a b) (hh : AntitoneOn h (Set.Icc a b)) :
    IntervalIntegrable (fun x ↦ s x * h x) volume a b := by
  simpa only [mul_comm] using hs.antitoneOn_mul (by rwa [uIcc_of_le hab])

/-- **Mean-dominance maximization**: if `0 < x₀`, `s` is interval-integrable on `[0, x₀]`, and
its averages satisfy `x₀ * ∫ x in (0 : ℝ)..X, s x ≤ X * ∫ x in (0 : ℝ)..x₀, s x` for all
`X ∈ Set.Icc 0 x₀`, then for every antitone function `h` on `Set.Icc 0 x₀` with
`∫ x in (0 : ℝ)..x₀, h x = c`,
`∫ x in (0 : ℝ)..x₀, s x * h x ≤ ∫ x in (0 : ℝ)..x₀, s x * (c / x₀)`. -/
theorem integral_mul_le_const_of_mul_integral_le {x₀ c : ℝ} {s h : ℝ → ℝ}
    (hx₀ : 0 < x₀) (hs : IntervalIntegrable s volume 0 x₀)
    (hmean : ∀ X ∈ Set.Icc 0 x₀,
      x₀ * (∫ x in (0 : ℝ)..X, s x) ≤ X * (∫ x in (0 : ℝ)..x₀, s x))
    (hh : AntitoneOn h (Set.Icc 0 x₀)) (hc : ∫ x in (0 : ℝ)..x₀, h x = c) :
    ∫ x in (0 : ℝ)..x₀, s x * h x ≤ ∫ x in (0 : ℝ)..x₀, s x * (c / x₀) := by
  set S₀ : ℝ := ∫ t in (0 : ℝ)..x₀, s t
  let s₀ : ℝ → ℝ := fun x ↦ s x - S₀ / x₀
  have hs₀ : IntervalIntegrable s₀ volume 0 x₀ := hs.sub intervalIntegrable_const
  have hs₀_full : ∫ x in (0 : ℝ)..x₀, s₀ x = 0 := by
    rw [intervalIntegral.integral_sub hs intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_div_cancel₀ _ hx₀.ne', sub_self]
  have hs₀_le : ∀ ξ ∈ Set.Icc 0 x₀, ∫ x in (0 : ℝ)..ξ, s₀ x ≤ 0 := fun ξ hξ ↦ by
    rw [intervalIntegral.integral_sub (intervalIntegrable_mono_Icc hs hx₀.le hξ.1 le_rfl hξ.2)
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, sub_zero, sub_nonpos]
    calc ξ * (S₀ / x₀) = (ξ * S₀) / x₀ := by ring
      _ ≥ (x₀ * ∫ x in (0 : ℝ)..ξ, s x) / x₀ := div_le_div_of_nonneg_right (hmean ξ hξ) hx₀.le
      _ = ∫ x in (0 : ℝ)..ξ, s x := mul_div_cancel_left₀ _ hx₀.ne'
  obtain ⟨ξ, hξ, hξ_eq⟩ :=
    intervalIntegral.exists_Icc_integral_mul_eq_of_antitoneOn hx₀.le hh hs₀
  have hsplit : ∫ x in ξ..x₀, s₀ x = -∫ x in (0 : ℝ)..ξ, s₀ x := by
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_mono_Icc hs₀ hx₀.le hξ.1 le_rfl hξ.2)
      (intervalIntegrable_mono_Icc hs₀ hx₀.le hξ.2 hξ.1 le_rfl), hs₀_full]
  have hprod_le : ∫ x in (0 : ℝ)..x₀, h x * s₀ x ≤ 0 := by
    rw [hξ_eq, hsplit]
    have hdiff := sub_nonneg.mpr (hh (left_mem_Icc.mpr hx₀.le) (right_mem_Icc.mpr hx₀.le) hx₀.le)
    nlinarith [hs₀_le ξ hξ]
  have hh_int : IntervalIntegrable h volume 0 x₀ :=
    (hh.mono (by rw [uIcc_of_le hx₀.le])).intervalIntegrable
  have hexpand : ∫ x in (0 : ℝ)..x₀, h x * s₀ x =
      (∫ x in (0 : ℝ)..x₀, s x * h x) - (S₀ / x₀) * c := by
    rw [show (fun x ↦ h x * s₀ x) = fun x ↦ s x * h x - (S₀ / x₀) * h x by
      ext x; simp [s₀]; ring,
      intervalIntegral.integral_sub (intervalIntegrable_mul_of_antitoneOn hx₀.le hs hh)
        (hh_int.const_mul _), intervalIntegral.integral_const_mul, hc]
  rw [hexpand, sub_nonpos] at hprod_le
  rw [intervalIntegral.integral_mul_const]
  linarith [show (S₀ / x₀) * c = S₀ * (c / x₀) by ring]

/-- Mean-dominance maximization written with the factor `c / x₀` pulled outside the integral. -/
theorem integral_mul_le_div_mul_of_mul_integral_le {x₀ c : ℝ} {s h : ℝ → ℝ}
    (hx₀ : 0 < x₀) (hs : IntervalIntegrable s volume 0 x₀)
    (hmean : ∀ X ∈ Set.Icc 0 x₀,
      x₀ * (∫ x in (0 : ℝ)..X, s x) ≤ X * (∫ x in (0 : ℝ)..x₀, s x))
    (hh : AntitoneOn h (Set.Icc 0 x₀)) (hc : ∫ x in (0 : ℝ)..x₀, h x = c) :
    ∫ x in (0 : ℝ)..x₀, s x * h x ≤ (c / x₀) * ∫ x in (0 : ℝ)..x₀, s x := by
  have hle := integral_mul_le_const_of_mul_integral_le hx₀ hs hmean hh hc
  rwa [intervalIntegral.integral_mul_const, mul_comm] at hle

/-- Equality case for mean-dominance maximization: a function equal to `c / x₀` on `Set.Icc 0 x₀`
is antitone, has integral `c`, and achieves the constant-function bound. -/
theorem integral_mul_eq_const_div_of_eqOn {x₀ c : ℝ} {s h : ℝ → ℝ} (hx₀ : 0 < x₀)
    (heq : Set.EqOn h (fun _ ↦ c / x₀) (Set.Icc 0 x₀)) :
    AntitoneOn h (Set.Icc 0 x₀) ∧ ∫ x in (0 : ℝ)..x₀, h x = c ∧
      ∫ x in (0 : ℝ)..x₀, s x * h x = ∫ x in (0 : ℝ)..x₀, s x * (c / x₀) ∧
      ∫ x in (0 : ℝ)..x₀, s x * (c / x₀) = (c / x₀) * ∫ x in (0 : ℝ)..x₀, s x := by
  refine ⟨fun x hx y hy _ ↦ by rw [heq hx, heq hy], ?_, ?_, ?_⟩
  · rw [intervalIntegral.integral_congr (by rw [uIcc_of_le hx₀.le]; exact heq),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_div_cancel₀ _ hx₀.ne']
  · exact intervalIntegral.integral_congr fun x hx ↦ by
      rw [uIcc_of_le hx₀.le] at hx; rw [heq hx]
  · rw [intervalIntegral.integral_mul_const, mul_comm]

/-- Monotonicity of the integral average `X ↦ (∫ x in (0 : ℝ)..X, s x) / X` on `Set.Ioc 0 x₀` for
any interval-integrable `s` satisfying the star-shaped primitive inequality
`∫ x in (0 : ℝ)..X, s x ≤ X * s X` on `Set.Icc 0 x₀`. -/
theorem monotoneOn_integral_div_of_intervalIntegrable {x₀ : ℝ} {s : ℝ → ℝ} (hx₀ : 0 < x₀)
    (hs : IntervalIntegrable s volume 0 x₀)
    (hstar : ∀ X ∈ Set.Icc 0 x₀, ∫ x in (0 : ℝ)..X, s x ≤ X * s X) :
    MonotoneOn (fun X ↦ (∫ x in (0 : ℝ)..X, s x) / X) (Set.Ioc 0 x₀) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le hab with rfl | _
  · rfl
  let S : ℝ → ℝ := fun X ↦ ∫ x in (0 : ℝ)..X, s x
  let Q : ℝ → ℝ := fun X ↦ S X * X⁻¹
  have hS_ac : AbsolutelyContinuousOnInterval S a b :=
    (hs.absolutelyContinuousOnInterval_intervalIntegral
      (by rw [uIcc_of_le hx₀.le]; exact left_mem_Icc.mpr hx₀.le)).mono
      (by rw [uIcc_of_le hab, uIcc_of_le hx₀.le]; exact Icc_subset_Icc ha.1.le hb.2)
  have hinv_cd : ContDiffOn ℝ 1 (fun X : ℝ ↦ X⁻¹) (uIcc a b) := fun x hx ↦ by
    rw [uIcc_of_le hab] at hx
    exact (contDiffAt_id.inv (ha.1.trans_le hx.1).ne').contDiffWithinAt
  have hQ_ac : AbsolutelyContinuousOnInterval Q a b :=
    hS_ac.mul hinv_cd.absolutelyContinuousOnInterval
  have hQ_deriv : ∀ᵐ x ∂volume.restrict (Icc a b), 0 ≤ deriv Q x := by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
    filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hs] with x hx_ae hx_mem
    have hx_Icc : x ∈ Icc 0 x₀ := ⟨ha.1.le.trans hx_mem.1, hx_mem.2.trans hb.2⟩
    have hx_pos : 0 < x := ha.1.trans_le hx_mem.1
    have hS_at := hx_ae (by rw [uIcc_of_le hx₀.le]; exact hx_Icc) 0
      (by rw [uIcc_of_le hx₀.le]; exact left_mem_Icc.mpr hx₀.le)
    have hQ_at : HasDerivAt Q (s x * x⁻¹ + S x * -(x ^ 2)⁻¹) x :=
      hS_at.mul (hasDerivAt_inv hx_pos.ne')
    rw [hQ_at.deriv, show s x * x⁻¹ + S x * -(x ^ 2)⁻¹ = (x * s x - S x) / x ^ 2 by
      field_simp [hx_pos.ne']; ring]
    exact div_nonneg (sub_nonneg.mpr (hstar x hx_Icc)) (sq_nonneg x)
  have hsub : 0 ≤ Q b - Q a := by
    rw [← hQ_ac.integral_deriv_eq_sub]
    exact intervalIntegral.integral_nonneg_of_ae_restrict hab hQ_deriv
  simpa only [Q, div_eq_mul_inv] using sub_nonneg.mp hsub

/-- Average dominance `x₀ * ∫ x in (0 : ℝ)..X, s x ≤ X * ∫ x in (0 : ℝ)..x₀, s x` for any
interval-integrable `s` satisfying `∫ x in (0 : ℝ)..X, s x ≤ X * s X` on `Set.Icc 0 x₀`. -/
theorem mul_integral_le_of_intervalIntegrable {x₀ : ℝ} {s : ℝ → ℝ} (hx₀ : 0 < x₀)
    (hs : IntervalIntegrable s volume 0 x₀)
    (hstar : ∀ X ∈ Set.Icc 0 x₀, ∫ x in (0 : ℝ)..X, s x ≤ X * s X) :
    ∀ X ∈ Set.Icc 0 x₀, x₀ * (∫ x in (0 : ℝ)..X, s x) ≤ X * (∫ x in (0 : ℝ)..x₀, s x) := by
  intro X hX
  rcases eq_or_lt_of_le hX.1 with rfl | hX_pos
  · simp
  have hdiv := monotoneOn_integral_div_of_intervalIntegrable hx₀ hs hstar
    ⟨hX_pos, hX.2⟩ ⟨hx₀, le_rfl⟩ hX.2
  rw [div_le_div_iff₀ hX_pos hx₀] at hdiv
  linarith

/-- Constant maximization for an interval-integrable function `s` satisfying the star-shaped
primitive inequality `∫ x in (0 : ℝ)..X, s x ≤ X * s X` on `Set.Icc 0 x₀`. -/
theorem integral_mul_le_const_of_intervalIntegrable {x₀ c : ℝ} {s h : ℝ → ℝ}
    (hx₀ : 0 < x₀) (hs : IntervalIntegrable s volume 0 x₀)
    (hstar : ∀ X ∈ Set.Icc 0 x₀, ∫ x in (0 : ℝ)..X, s x ≤ X * s X)
    (hh : AntitoneOn h (Set.Icc 0 x₀)) (hc : ∫ x in (0 : ℝ)..x₀, h x = c) :
    ∫ x in (0 : ℝ)..x₀, s x * h x ≤ ∫ x in (0 : ℝ)..x₀, s x * (c / x₀) :=
  integral_mul_le_const_of_mul_integral_le hx₀ hs
    (mul_integral_le_of_intervalIntegrable hx₀ hs hstar) hh hc

/-- Monotonicity of the integral average `X ↦ (∫ x in (0 : ℝ)..X, s x) / X` on `Set.Ioc 0 x₀`
for continuous `s` satisfying `∫ x in (0 : ℝ)..X, s x ≤ X * s X` on `Set.Icc 0 x₀`. -/
theorem monotoneOn_integral_div_of_integral_le_mul_self {x₀ : ℝ} {s : ℝ → ℝ} (hx₀ : 0 < x₀)
    (hs_cont : ContinuousOn s (Set.Icc 0 x₀))
    (hstar : ∀ X ∈ Set.Icc 0 x₀, ∫ x in (0 : ℝ)..X, s x ≤ X * s X) :
    MonotoneOn (fun X ↦ (∫ x in (0 : ℝ)..X, s x) / X) (Set.Ioc 0 x₀) := by
  have hs_int : IntervalIntegrable s volume 0 x₀ := hs_cont.intervalIntegrable_of_Icc hx₀.le
  let S : ℝ → ℝ := fun X ↦ ∫ x in (0 : ℝ)..X, s x
  have hS_cont : ContinuousOn S (Set.Icc 0 x₀) :=
    uIcc_of_le hx₀.le ▸ intervalIntegral.continuousOn_primitive_interval' hs_int left_mem_uIcc
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun X ↦ (X * s X - S X) / X ^ 2)
    (convex_Ioc 0 x₀)
    ((hS_cont.mono Ioc_subset_Icc_self).div continuousOn_id fun X hX ↦ hX.1.ne') ?_ ?_
  · intro X hX
    rw [interior_Ioc] at hX
    have hX_Icc : X ∈ Icc 0 x₀ := Ioo_subset_Icc_self hX
    have hs_X := intervalIntegrable_mono_Icc hs_int hx₀.le hX.1.le le_rfl hX.2.le
    have : Fact (X ∈ Icc 0 x₀) := ⟨hX_Icc⟩
    have hS_within : HasDerivWithinAt S (s X) (Icc 0 x₀) X :=
      intervalIntegral.integral_hasDerivWithinAt_right hs_X
        (hs_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc X)
        (hs_cont X hX_Icc)
    have hS_at : HasDerivAt S (s X) X := hS_within.hasDerivAt (Icc_mem_nhds hX.1 hX.2)
    refine (hS_at.fun_div (hasDerivAt_id X) hX.1.ne').hasDerivWithinAt.congr_deriv ?_
    dsimp only [id_eq]; ring
  · intro X hX
    rw [interior_Ioc] at hX
    exact div_nonneg (sub_nonneg.mpr (hstar X (Ioo_subset_Icc_self hX))) (sq_nonneg X)

/-- Constant maximization for continuous `s` satisfying `∫ x in (0 : ℝ)..X, s x ≤ X * s X` on
`Set.Icc 0 x₀`. -/
theorem integral_mul_le_const_of_integral_le_mul_self {x₀ c : ℝ} {s h : ℝ → ℝ}
    (hx₀ : 0 < x₀) (hs_cont : ContinuousOn s (Set.Icc 0 x₀))
    (hstar : ∀ X ∈ Set.Icc 0 x₀, ∫ x in (0 : ℝ)..X, s x ≤ X * s X)
    (hh : AntitoneOn h (Set.Icc 0 x₀)) (hc : ∫ x in (0 : ℝ)..x₀, h x = c) :
    ∫ x in (0 : ℝ)..x₀, s x * h x ≤ ∫ x in (0 : ℝ)..x₀, s x * (c / x₀) :=
  integral_mul_le_const_of_intervalIntegrable hx₀ (hs_cont.intervalIntegrable_of_Icc hx₀.le)
    hstar hh hc

/-- Every monotone function `s` on `Set.Icc 0 x₀` (without any continuity assumption) satisfies the
star-shaped primitive inequality `∫ x in (0 : ℝ)..X, s x ≤ X * s X` on `Set.Icc 0 x₀`. -/
theorem integral_le_mul_self_of_monotoneOn {x₀ : ℝ} {s : ℝ → ℝ} (hx₀ : 0 < x₀)
    (hs_mono : MonotoneOn s (Set.Icc 0 x₀)) :
    ∀ X ∈ Set.Icc 0 x₀, ∫ x in (0 : ℝ)..X, s x ≤ X * s X := fun X hX ↦ by
  have hs_int : IntervalIntegrable s volume 0 x₀ :=
    (hs_mono.mono (by rw [uIcc_of_le hx₀.le])).intervalIntegrable
  have hs_X := intervalIntegrable_mono_Icc hs_int hx₀.le hX.1 le_rfl hX.2
  calc ∫ x in (0 : ℝ)..X, s x
      ≤ ∫ _ in (0 : ℝ)..X, s X :=
        intervalIntegral.integral_mono_on hX.1 hs_X intervalIntegrable_const fun x hx ↦
          hs_mono ⟨hx.1, hx.2.trans hX.2⟩ hX hx.2
    _ = X * s X := by simp

/-- Direct average dominance `x₀ * ∫ x in (0 : ℝ)..X, s x ≤ X * ∫ x in (0 : ℝ)..x₀, s x` for any
monotone function `s` on `Set.Icc 0 x₀` without continuity hypotheses. -/
theorem mul_integral_le_of_monotoneOn {x₀ : ℝ} {s : ℝ → ℝ} (hx₀ : 0 < x₀)
    (hs_mono : MonotoneOn s (Set.Icc 0 x₀)) :
    ∀ X ∈ Set.Icc 0 x₀,
      x₀ * (∫ x in (0 : ℝ)..X, s x) ≤ X * (∫ x in (0 : ℝ)..x₀, s x) := fun X hX ↦ by
  have hs_int : IntervalIntegrable s volume 0 x₀ :=
    (hs_mono.mono (by rw [uIcc_of_le hx₀.le])).intervalIntegrable
  have hs_0X := intervalIntegrable_mono_Icc hs_int hx₀.le hX.1 le_rfl hX.2
  have hs_Xx₀ := intervalIntegrable_mono_Icc hs_int hx₀.le hX.2 hX.1 le_rfl
  have hleft := integral_le_mul_self_of_monotoneOn hx₀ hs_mono X hX
  have hright : (x₀ - X) * s X ≤ ∫ x in X..x₀, s x :=
    (by simp : (x₀ - X) * s X = ∫ _ in X..x₀, s X).trans_le
      (intervalIntegral.integral_mono_on hX.2 intervalIntegrable_const hs_Xx₀ fun x hx ↦
        hs_mono hX ⟨hX.1.trans hx.1, hx.2⟩ hx.1)
  rw [← intervalIntegral.integral_add_adjacent_intervals hs_0X hs_Xx₀]
  nlinarith [mul_le_mul_of_nonneg_left hleft (sub_nonneg.mpr hX.2),
    mul_le_mul_of_nonneg_left hright hX.1]

/-- Continuity-free constant maximization for any monotone function `s` on `Set.Icc 0 x₀`. -/
theorem integral_mul_le_const_of_monotoneOn {x₀ c : ℝ} {s h : ℝ → ℝ}
    (hx₀ : 0 < x₀) (hs_mono : MonotoneOn s (Set.Icc 0 x₀))
    (hh : AntitoneOn h (Set.Icc 0 x₀)) (hc : ∫ x in (0 : ℝ)..x₀, h x = c) :
    ∫ x in (0 : ℝ)..x₀, s x * h x ≤ ∫ x in (0 : ℝ)..x₀, s x * (c / x₀) :=
  integral_mul_le_const_of_mul_integral_le hx₀
    ((hs_mono.mono (by rw [uIcc_of_le hx₀.le])).intervalIntegrable)
    (mul_integral_le_of_monotoneOn hx₀ hs_mono) hh hc

/-! ### 2. Bergman Extremal Profiles `C(x₀)` and `A(x₀)` -/

/-- The constant-profile function
`C(x₀) = ((1 / α) + ((α - 1) / α) * x₀ ^ (α / (α - 1))) / x₀`. -/
def bergmanConstProfile (α x₀ : ℝ) : ℝ :=
  ((1 / α) + ((α - 1) / α) * x₀ ^ (α / (α - 1))) / x₀

theorem bergmanConstProfile_def (α x₀ : ℝ) :
    bergmanConstProfile α x₀ = ((1 / α) + ((α - 1) / α) * x₀ ^ (α / (α - 1))) / x₀ := rfl

@[simp] theorem bergmanConstProfile_zero (α : ℝ) : bergmanConstProfile α 0 = 0 := by
  simp [bergmanConstProfile_def]

@[simp] theorem bergmanConstProfile_one {α : ℝ} (hα : α ≠ 0) :
    bergmanConstProfile α 1 = 1 := by
  rw [bergmanConstProfile_def, Real.one_rpow, mul_one, div_one]
  field_simp [hα]; ring

/-- The Bergman extremal profile functional
`A(x₀) = C(x₀) * ∫ x in (0 : ℝ)..x₀, s x - ∫ x in (0 : ℝ)..x₀, x ^ (1 / (α - 1)) * s x`. -/
def bergmanMaxProfile (α : ℝ) (s : ℝ → ℝ) (x₀ : ℝ) : ℝ :=
  bergmanConstProfile α x₀ * (∫ x in (0 : ℝ)..x₀, s x) -
    ∫ x in (0 : ℝ)..x₀, x ^ (1 / (α - 1)) * s x

theorem bergmanMaxProfile_def (α : ℝ) (s : ℝ → ℝ) (x₀ : ℝ) :
    bergmanMaxProfile α s x₀ = bergmanConstProfile α x₀ * (∫ x in (0 : ℝ)..x₀, s x) -
      ∫ x in (0 : ℝ)..x₀, x ^ (1 / (α - 1)) * s x := rfl

@[simp] theorem bergmanMaxProfile_zero (α : ℝ) (s : ℝ → ℝ) : bergmanMaxProfile α s 0 = 0 := by
  simp [bergmanMaxProfile_def]

@[simp] theorem bergmanMaxProfile_one {α : ℝ} (hα : α ≠ 0) (s : ℝ → ℝ) :
    bergmanMaxProfile α s 1 =
      (∫ x in (0 : ℝ)..1, s x) - ∫ x in (0 : ℝ)..1, x ^ (1 / (α - 1)) * s x := by
  rw [bergmanMaxProfile_def, bergmanConstProfile_one hα, one_mul]

private lemma rpow_exp_mul_self {α x : ℝ} (hα : 1 < α) (hx : 0 < x) :
    x ^ (1 / (α - 1)) * x = x ^ (α / (α - 1)) := by
  have hα1 : α - 1 ≠ 0 := sub_ne_zero.mpr hα.ne'
  conv_lhs => arg 2; rw [← Real.rpow_one x]
  rw [← Real.rpow_add hx]
  congr 1; field_simp [hα1]; ring

/-- Derivative of `bergmanConstProfile α` at any `0 < x₀` for `1 < α`. -/
theorem hasDerivAt_bergmanConstProfile {α x₀ : ℝ} (hα : 1 < α) (hx₀ : 0 < x₀) :
    HasDerivAt (bergmanConstProfile α) ((x₀ ^ (α / (α - 1)) - 1) / (α * x₀ ^ 2)) x₀ := by
  have hα0 : α ≠ 0 := (zero_lt_one.trans hα).ne'
  have hα1 : α - 1 ≠ 0 := sub_ne_zero.mpr hα.ne'
  have hrpow := Real.hasDerivAt_rpow_const (p := α / (α - 1)) (Or.inl hx₀.ne')
  have hnum : HasDerivAt (fun x ↦ (1 / α) + ((α - 1) / α) * x ^ (α / (α - 1)))
      (x₀ ^ (1 / (α - 1))) x₀ := by
    convert (hasDerivAt_const x₀ (1 / α)).add (hrpow.const_mul ((α - 1) / α)) using 1
    have hexp : α / (α - 1) - 1 = 1 / (α - 1) := by field_simp [hα1]; ring
    rw [zero_add, hexp]; field_simp [hα0, hα1]
  refine (hnum.div (hasDerivAt_id x₀) hx₀.ne').congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ (bergmanConstProfile_def α x).symm) |>.congr_deriv ?_
  dsimp only [id_eq]
  rw [mul_one, rpow_exp_mul_self hα hx₀]
  field_simp [hα0, hx₀.ne']; ring

/-- Exact cancellation identity
`x₀ * ((x₀ ^ (α / (α - 1)) - 1) / (α * x₀ ^ 2)) + bergmanConstProfile α x₀ = x₀ ^ (1 / (α - 1))`
for `1 < α` and `0 < x₀`. -/
theorem mul_deriv_add_bergmanConstProfile_eq_rpow {α x₀ : ℝ} (hα : 1 < α) (hx₀ : 0 < x₀) :
    x₀ * ((x₀ ^ (α / (α - 1)) - 1) / (α * x₀ ^ 2)) + bergmanConstProfile α x₀ =
      x₀ ^ (1 / (α - 1)) := by
  have hα0 : α ≠ 0 := (zero_lt_one.trans hα).ne'
  rw [bergmanConstProfile_def, ← rpow_exp_mul_self hα hx₀]
  field_simp [hα0, hx₀.ne']; ring

/-- `bergmanConstProfile α` is strictly decreasing on `Set.Ioc 0 1` for `1 < α`. -/
theorem strictAntiOn_bergmanConstProfile {α : ℝ} (hα : 1 < α) :
    StrictAntiOn (bergmanConstProfile α) (Set.Ioc 0 1) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hcont : ContinuousOn (bergmanConstProfile α) (Set.Ioc 0 1) := fun x hx ↦
    (hasDerivAt_bergmanConstProfile hα hx.1).continuousAt.continuousWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 1) hcont fun x hx ↦ ?_
  rw [interior_Ioc] at hx
  rw [(hasDerivAt_bergmanConstProfile hα hx.1).deriv]
  have hrpow : x ^ (α / (α - 1)) < 1 := Real.rpow_lt_one hx.1.le hx.2 (div_pos hα0 hα1)
  exact div_neg_of_neg_of_pos (sub_neg.mpr hrpow) (mul_pos hα0 (sq_pos_of_pos hx.1))

private lemma intervalIntegrable_rpow_mul {α x₂ : ℝ} {s : ℝ → ℝ} (hα : 1 < α)
    (hs : IntervalIntegrable s volume 0 x₂) :
    IntervalIntegrable (fun x ↦ x ^ (1 / (α - 1)) * s x) volume 0 x₂ :=
  hs.continuousOn_mul (continuousOn_id.rpow_const fun _ _ ↦
    Or.inr (div_nonneg zero_le_one (sub_pos.mpr hα).le))

/-- Exact integral difference identity for `bergmanMaxProfile`: for `1 < α`, `0 < x₁ ≤ x₂`, and
`s` interval-integrable on `[0, x₂]`,
`A(x₂) - A(x₁)` equals the integral over `x₁..x₂` of
`((1 - x ^ (α / (α - 1))) / (α * x ^ 2)) * (x * s x - ∫ u in (0 : ℝ)..x, s u)`. -/
theorem bergmanMaxProfile_sub_eq_integral {α x₁ x₂ : ℝ} {s : ℝ → ℝ} (hα : 1 < α)
    (hx₁ : 0 < x₁) (hx₁₂ : x₁ ≤ x₂) (hs : IntervalIntegrable s volume 0 x₂) :
    bergmanMaxProfile α s x₂ - bergmanMaxProfile α s x₁ =
      ∫ x in x₁..x₂,
        ((1 - x ^ (α / (α - 1))) / (α * x ^ 2)) * (x * s x - ∫ u in (0 : ℝ)..x, s u) := by
  have hx₂ : 0 ≤ x₂ := hx₁.le.trans hx₁₂
  let C : ℝ → ℝ := bergmanConstProfile α
  let C' : ℝ → ℝ := fun x ↦ (x ^ (α / (α - 1)) - 1) / (α * x ^ 2)
  let S : ℝ → ℝ := fun x ↦ ∫ u in (0 : ℝ)..x, s u
  have hC_cd : ContDiffOn ℝ 1 C (uIcc x₁ x₂) := fun x hx ↦ by
    rw [uIcc_of_le hx₁₂] at hx
    have hx_ne : x ≠ 0 := (hx₁.trans_le hx.1).ne'
    have hnum : ContDiffAt ℝ 1 (fun y : ℝ ↦ 1 / α + (α - 1) / α * y ^ (α / (α - 1))) x :=
      contDiffAt_const.add (contDiffAt_const.mul (Real.contDiffAt_rpow_const_of_ne hx_ne))
    exact ((hnum.div contDiffAt_id hx_ne).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ (bergmanConstProfile_def α y).symm)).contDiffWithinAt
  have hC_ac := hC_cd.absolutelyContinuousOnInterval
  have hS_ac : AbsolutelyContinuousOnInterval S x₁ x₂ :=
    (hs.absolutelyContinuousOnInterval_intervalIntegral
      (by rw [uIcc_of_le hx₂]; exact left_mem_Icc.mpr hx₂)).mono
      (by rw [uIcc_of_le hx₁₂, uIcc_of_le hx₂]; exact Icc_subset_Icc_left hx₁.le)
  have hCS := (hC_ac.integral_deriv_mul_eq_sub hS_ac).symm
  have hrpow_0x₂ := intervalIntegrable_rpow_mul hα hs
  have hrpow_x₁x₂ := intervalIntegrable_mono_Icc hrpow_0x₂ hx₂ hx₁₂ hx₁.le le_rfl
  have hrpow_sub : (∫ x in (0 : ℝ)..x₂, x ^ (1 / (α - 1)) * s x) -
      ∫ x in (0 : ℝ)..x₁, x ^ (1 / (α - 1)) * s x =
      ∫ x in x₁..x₂, x ^ (1 / (α - 1)) * s x := sub_eq_of_eq_add'
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_mono_Icc hrpow_0x₂ hx₂ hx₁.le le_rfl hx₁₂) hrpow_x₁x₂).symm
  have hint_prod : IntervalIntegrable (fun x ↦ deriv C x * S x + C x * deriv S x) volume x₁ x₂ :=
    (hC_ac.intervalIntegrable_deriv.mul_continuousOn hS_ac.continuousOn).add
      (hS_ac.intervalIntegrable_deriv.continuousOn_mul hC_ac.continuousOn)
  have hae : (fun x ↦ (deriv C x * S x + C x * deriv S x) - x ^ (1 / (α - 1)) * s x) =ᵐ[
      volume.restrict (uIoc x₁ x₂)]
      fun x ↦ ((1 - x ^ (α / (α - 1))) / (α * x ^ 2)) * (x * s x - S x) := by
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hs] with x hx_ae hx_mem
    have hx_Icc : x ∈ Icc x₁ x₂ := uIcc_of_le hx₁₂ ▸ uIoc_subset_uIcc hx_mem
    have hx_pos : 0 < x := hx₁.trans_le hx_Icc.1
    have hS_at : deriv S x = s x := (hx_ae (by rw [uIcc_of_le hx₂]; exact ⟨hx_pos.le, hx_Icc.2⟩)
      0 (by rw [uIcc_of_le hx₂]; exact left_mem_Icc.mpr hx₂)).deriv
    rw [(hasDerivAt_bergmanConstProfile hα hx_pos).deriv, hS_at,
      show (1 - x ^ (α / (α - 1))) / (α * x ^ 2) = -C' x by dsimp [C']; ring]
    change C' x * S x + bergmanConstProfile α x * s x - x ^ (1 / (α - 1)) * s x =
      -C' x * (x * s x - S x)
    linear_combination s x * mul_deriv_add_bergmanConstProfile_eq_rpow hα hx_pos
  rw [bergmanMaxProfile_def, bergmanMaxProfile_def]
  calc C x₂ * S x₂ - (∫ x in (0 : ℝ)..x₂, x ^ (1 / (α - 1)) * s x) -
        (C x₁ * S x₁ - ∫ x in (0 : ℝ)..x₁, x ^ (1 / (α - 1)) * s x)
      = ∫ x in x₁..x₂, ((deriv C x * S x + C x * deriv S x) - x ^ (1 / (α - 1)) * s x) := by
        rw [intervalIntegral.integral_sub hint_prod hrpow_x₁x₂, ← hCS, ← hrpow_sub]; ring
    _ = ∫ x in x₁..x₂, ((1 - x ^ (α / (α - 1))) / (α * x ^ 2)) * (x * s x - S x) :=
        intervalIntegral.integral_congr_ae_restrict hae

/-- Monotonicity of `bergmanMaxProfile α s` on `Set.Ioc 0 1` whenever `1 < α`, `s` is
interval-integrable on `[0, 1]`, and `∫ x in (0 : ℝ)..X, s x ≤ X * s X` on `Set.Icc 0 1`. -/
theorem monotoneOn_bergmanMaxProfile {α : ℝ} {s : ℝ → ℝ} (hα : 1 < α)
    (hs : IntervalIntegrable s volume 0 1)
    (hstar : ∀ X ∈ Set.Icc 0 1, ∫ x in (0 : ℝ)..X, s x ≤ X * s X) :
    MonotoneOn (bergmanMaxProfile α s) (Set.Ioc 0 1) := by
  intro x₁ hx₁ x₂ hx₂ hx₁₂
  have hs_x₂ := intervalIntegrable_mono_Icc hs zero_le_one hx₂.1.le le_rfl hx₂.2
  rw [← sub_nonneg, bergmanMaxProfile_sub_eq_integral hα hx₁.1 hx₁₂ hs_x₂]
  refine intervalIntegral.integral_nonneg hx₁₂ fun x hx ↦ mul_nonneg ?_ ?_
  · have hpow : x ^ (α / (α - 1)) ≤ 1 := Real.rpow_le_one (hx₁.1.trans_le hx.1).le
      (hx.2.trans hx₂.2) (div_pos (zero_lt_one.trans hα) (sub_pos.mpr hα)).le
    exact div_nonneg (sub_nonneg.mpr hpow) (mul_nonneg (zero_lt_one.trans hα).le (sq_nonneg x))
  · exact sub_nonneg.mpr (hstar x ⟨hx₁.1.le.trans hx.1, hx.2.trans hx₂.2⟩)

/-- Upper bound `bergmanMaxProfile α s x₀ ≤ bergmanMaxProfile α s 1` for `x₀ ∈ Set.Ioc 0 1`. -/
theorem bergmanMaxProfile_le_one {α x₀ : ℝ} {s : ℝ → ℝ} (hα : 1 < α)
    (hx₀ : x₀ ∈ Set.Ioc 0 1) (hs : IntervalIntegrable s volume 0 1)
    (hstar : ∀ X ∈ Set.Icc 0 1, ∫ x in (0 : ℝ)..X, s x ≤ X * s X) :
    bergmanMaxProfile α s x₀ ≤ bergmanMaxProfile α s 1 :=
  monotoneOn_bergmanMaxProfile hα hs hstar hx₀ (right_mem_Ioc.mpr zero_lt_one) hx₀.2

private lemma intervalIntegrable_bergman_integrand {α a b : ℝ} {s : ℝ → ℝ} (hα : 1 < α)
    (ha : 0 < a) (hab : a ≤ b) (hs : IntervalIntegrable s volume 0 b) :
    IntervalIntegrable (fun x ↦
      ((1 - x ^ (α / (α - 1))) / (α * x ^ 2)) * (x * s x - ∫ u in (0 : ℝ)..x, s u))
      volume a b := by
  have hα0 : α ≠ 0 := (zero_lt_one.trans hα).ne'
  have hs_ab := intervalIntegrable_mono_Icc hs (ha.le.trans hab) hab ha.le le_rfl
  have hS_cont : ContinuousOn (fun x ↦ ∫ u in (0 : ℝ)..x, s u) (uIcc a b) :=
    (uIcc_of_le (ha.le.trans hab) ▸
      intervalIntegral.continuousOn_primitive_interval' hs left_mem_uIcc).mono
      (by rw [uIcc_of_le hab]; exact Icc_subset_Icc_left ha.le)
  have hw_cont : ContinuousOn (fun x : ℝ ↦ (1 - x ^ (α / (α - 1))) / (α * x ^ 2)) (uIcc a b) := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    have hx_ne : x ≠ 0 := (ha.trans_le hx.1).ne'
    exact ((continuousAt_const.sub (continuousAt_id.rpow_const (Or.inl hx_ne))).div
      (continuousAt_const.mul (continuousAt_id.pow 2))
      (mul_ne_zero hα0 (pow_ne_zero 2 hx_ne))).continuousWithinAt
  exact ((hs_ab.continuousOn_mul continuousOn_id).sub hS_cont.intervalIntegrable).continuousOn_mul
    hw_cont

/-- Strict inequality `bergmanMaxProfile α s x₀ < bergmanMaxProfile α s 1` for strictly monotone
`s` on `Set.Icc 0 1` (without continuity assumptions) and `x₀ ∈ Set.Ioo 0 1`. -/
theorem bergmanMaxProfile_lt_one_of_strictMonoOn {α x₀ : ℝ} {s : ℝ → ℝ} (hα : 1 < α)
    (hx₀ : x₀ ∈ Set.Ioo 0 1) (hs_smono : StrictMonoOn s (Set.Icc 0 1)) :
    bergmanMaxProfile α s x₀ < bergmanMaxProfile α s 1 := by
  rcases hx₀ with ⟨hx₀_pos, hx₀_lt⟩
  have hs_mono : MonotoneOn s (Set.Icc 0 1) := hs_smono.monotoneOn
  have hs_int : IntervalIntegrable s volume 0 1 :=
    (hs_mono.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
  have hstar := integral_le_mul_self_of_monotoneOn zero_lt_one hs_mono
  set m₀ : ℝ := (3 * x₀ + 1) / 4
  set m₁ : ℝ := (x₀ + 1) / 2
  set m₂ : ℝ := (x₀ + 3) / 4
  have hx₀m₀ : x₀ < m₀ := by dsimp [m₀]; linarith
  have hm₀m₁ : m₀ < m₁ := by dsimp [m₀, m₁]; linarith
  have hm₁m₂ : m₁ < m₂ := by dsimp [m₁, m₂]; linarith
  have hm₂1 : m₂ < 1 := by dsimp [m₂]; linarith
  have hm₀ : m₀ ∈ Set.Icc 0 1 := ⟨by linarith, by linarith⟩
  have hm₁ : m₁ ∈ Set.Icc 0 1 := ⟨by linarith, by linarith⟩
  have hm₂_pos : 0 < m₂ := by linarith
  let g : ℝ → ℝ := fun x ↦
    ((1 - x ^ (α / (α - 1))) / (α * x ^ 2)) * (x * s x - ∫ u in (0 : ℝ)..x, s u)
  have hg_int := intervalIntegrable_bergman_integrand hα hx₀_pos hx₀_lt.le hs_int
  have hα_exp : 0 < α / (α - 1) := div_pos (zero_lt_one.trans hα) (sub_pos.mpr hα)
  have hg_nonneg : ∀ x ∈ Set.Icc x₀ 1, 0 ≤ g x := fun x hx ↦
    mul_nonneg (div_nonneg (sub_nonneg.mpr (Real.rpow_le_one (hx₀_pos.trans_le hx.1).le hx.2
      hα_exp.le)) (mul_nonneg (zero_lt_one.trans hα).le (sq_nonneg x)))
      (sub_nonneg.mpr (hstar x ⟨(hx₀_pos.trans_le hx.1).le, hx.2⟩))
  set c₀ : ℝ := ((1 - m₂ ^ (α / (α - 1))) / α) * (m₀ * (s m₁ - s m₀))
  have hm₂_pow_lt : m₂ ^ (α / (α - 1)) < 1 := Real.rpow_lt_one hm₂_pos.le hm₂1 hα_exp
  have hc₀_pos : 0 < c₀ := mul_pos (div_pos (sub_pos.mpr hm₂_pow_lt) (zero_lt_one.trans hα))
    (mul_pos (hx₀_pos.trans hx₀m₀) (sub_pos.mpr (hs_smono hm₀ hm₁ hm₀m₁)))
  have hc₀_le : ∀ x ∈ Set.Icc m₁ m₂, c₀ ≤ g x := fun x hx ↦ by
    have hx_pos : 0 < x := (hx₀_pos.trans hx₀m₀ |>.trans hm₀m₁).trans_le hx.1
    have hx_Icc : x ∈ Set.Icc 0 1 := ⟨hx_pos.le, hx.2.trans hm₂1.le⟩
    have hm₀x : m₀ ≤ x := hm₀m₁.le.trans hx.1
    have hs_0m₀ := intervalIntegrable_mono_Icc hs_int zero_le_one hm₀.1 le_rfl hm₀.2
    have hs_m₀x := intervalIntegrable_mono_Icc hs_int zero_le_one hm₀x hm₀.1 hx_Icc.2
    have h_m₀x : ∫ u in m₀..x, s u ≤ (x - m₀) * s x := by
      calc ∫ u in m₀..x, s u ≤ ∫ _ in m₀..x, s x :=
            intervalIntegral.integral_mono_on hm₀x hs_m₀x intervalIntegrable_const fun u hu ↦
              hs_mono ⟨hm₀.1.trans hu.1, hu.2.trans hx_Icc.2⟩ hx_Icc hu.2
        _ = (x - m₀) * s x := by simp
    have h_inner_ge : m₀ * (s m₁ - s m₀) ≤ x * s x - ∫ u in (0 : ℝ)..x, s u := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hs_0m₀ hs_m₀x]
      have h_m₀ := hstar m₀ hm₀
      have hs_m₁x := hs_mono hm₁ hx_Icc hx.1
      nlinarith
    have hpow_le := Real.rpow_le_rpow hx_pos.le hx.2 hα_exp.le
    have h_wt_ge : (1 - m₂ ^ (α / (α - 1))) / α ≤ (1 - x ^ (α / (α - 1))) / (α * x ^ 2) := by
      have hden_le : α * x ^ 2 ≤ α := by
        have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx_Icc.2]
        nlinarith [zero_lt_one.trans hα]
      exact (div_le_div_of_nonneg_right (sub_le_sub_left hpow_le 1) (zero_lt_one.trans hα).le).trans
        (div_le_div_of_nonneg_left (sub_nonneg.mpr (hpow_le.trans hm₂_pow_lt.le))
          (mul_pos (zero_lt_one.trans hα) (sq_pos_of_pos hx_pos)) hden_le)
    exact mul_le_mul h_wt_ge h_inner_ge
      (mul_nonneg hm₀.1 (sub_nonneg.mpr (hs_mono hm₀ hm₁ hm₀m₁.le)))
      (div_nonneg (sub_nonneg.mpr (hpow_le.trans hm₂_pow_lt.le))
        (mul_nonneg (zero_lt_one.trans hα).le (sq_nonneg x)))
  have hg_x₀m₁ := intervalIntegrable_mono_Icc hg_int hx₀_lt.le (hx₀m₀.trans hm₀m₁).le
    le_rfl (hm₁m₂.trans hm₂1).le
  have hg_m₁1 := intervalIntegrable_mono_Icc hg_int hx₀_lt.le (hm₁m₂.trans hm₂1).le
    (hx₀m₀.trans hm₀m₁).le le_rfl
  have hg_m₁m₂ := intervalIntegrable_mono_Icc hg_m₁1 (hm₁m₂.trans hm₂1).le hm₁m₂.le le_rfl hm₂1.le
  have hg_m₂1 := intervalIntegrable_mono_Icc hg_m₁1 (hm₁m₂.trans hm₂1).le hm₂1.le hm₁m₂.le le_rfl
  have hint_x₀m₁ : 0 ≤ ∫ x in x₀..m₁, g x := intervalIntegral.integral_nonneg
    (hx₀m₀.trans hm₀m₁).le fun x hx ↦ hg_nonneg x ⟨hx.1, hx.2.trans (hm₁m₂.trans hm₂1).le⟩
  have hint_m₂1 : 0 ≤ ∫ x in m₂..1, g x := intervalIntegral.integral_nonneg hm₂1.le fun x hx ↦
    hg_nonneg x ⟨(hx₀m₀.trans hm₀m₁ |>.trans hm₁m₂).le.trans hx.1, hx.2⟩
  have hint_m₁m₂ : 0 < ∫ x in m₁..m₂, g x :=
    (show 0 < ∫ _ in m₁..m₂, c₀ by
      rw [intervalIntegral.integral_const, smul_eq_mul]; exact mul_pos (sub_pos.mpr hm₁m₂) hc₀_pos)
    |>.trans_le (intervalIntegral.integral_mono_on hm₁m₂.le intervalIntegrable_const hg_m₁m₂ hc₀_le)
  rw [← sub_pos, bergmanMaxProfile_sub_eq_integral hα hx₀_pos hx₀_lt.le hs_int]
  change 0 < ∫ x in x₀..1, g x
  rw [← intervalIntegral.integral_add_adjacent_intervals hg_x₀m₁ hg_m₁1,
    ← intervalIntegral.integral_add_adjacent_intervals hg_m₁m₂ hg_m₂1]
  linarith

/-- Fixed-`x₀` Bergman reduction: if `1 < α`, `x₀ ∈ Set.Ioc 0 1`, `h` is antitone on
`Set.Icc 0 x₀` with `∫ x in (0 : ℝ)..x₀, (h x - x ^ (1 / (α - 1))) = 1 / α`, `s` is
interval-integrable on `[0, 1]`, and `∫ x in (0 : ℝ)..X, s x ≤ X * s X` on `Set.Icc 0 1`, then
`∫ x in (0 : ℝ)..x₀, (h x - x ^ (1 / (α - 1))) * s x ≤ bergmanMaxProfile α s x₀`. -/
theorem integral_sub_rpow_mul_le_bergmanMaxProfile {α x₀ : ℝ} {s h : ℝ → ℝ}
    (hα : 1 < α) (hx₀ : x₀ ∈ Set.Ioc 0 1) (hh : AntitoneOn h (Set.Icc 0 x₀))
    (hnorm : ∫ x in (0 : ℝ)..x₀, (h x - x ^ (1 / (α - 1))) = 1 / α)
    (hs : IntervalIntegrable s volume 0 1)
    (hstar : ∀ X ∈ Set.Icc 0 1, ∫ x in (0 : ℝ)..X, s x ≤ X * s X) :
    ∫ x in (0 : ℝ)..x₀, (h x - x ^ (1 / (α - 1))) * s x ≤ bergmanMaxProfile α s x₀ := by
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hα0 : α ≠ 0 := (zero_lt_one.trans hα).ne'
  have hp_pos : 0 < 1 / (α - 1) := div_pos zero_lt_one hα1
  have hs_x₀ := intervalIntegrable_mono_Icc hs zero_le_one hx₀.1.le le_rfl hx₀.2
  have hh_int : IntervalIntegrable h volume 0 x₀ :=
    (hh.mono (by rw [uIcc_of_le hx₀.1.le])).intervalIntegrable
  have hrpow_int : IntervalIntegrable (fun x : ℝ ↦ x ^ (1 / (α - 1))) volume 0 x₀ :=
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp_pos.le).intervalIntegrable
  have hrpow_val : ∫ x in (0 : ℝ)..x₀, x ^ (1 / (α - 1)) =
      ((α - 1) / α) * x₀ ^ (α / (α - 1)) := by
    rw [integral_rpow (Or.inl (by linarith))]
    have hexp : 1 / (α - 1) + 1 = α / (α - 1) := by field_simp [hα1.ne']; ring
    rw [hexp, Real.zero_rpow (div_pos (zero_lt_one.trans hα) hα1).ne', sub_zero]
    field_simp [hα0, hα1.ne']
  have hc : ∫ x in (0 : ℝ)..x₀, h x = (1 / α) + ((α - 1) / α) * x₀ ^ (α / (α - 1)) := by
    rw [intervalIntegral.integral_sub hh_int hrpow_int, hrpow_val] at hnorm; linarith
  have hmax := integral_mul_le_const_of_intervalIntegrable hx₀.1 hs_x₀
    (fun X hX ↦ hstar X (Icc_subset_Icc_right hx₀.2 hX)) hh hc
  rw [intervalIntegral.integral_mul_const, mul_comm] at hmax
  have hsh_int : IntervalIntegrable (fun x ↦ h x * s x) volume 0 x₀ :=
    hs_x₀.antitoneOn_mul (by rwa [uIcc_of_le hx₀.1.le])
  have hsr_int := intervalIntegrable_rpow_mul hα hs_x₀
  have hsplit : ∫ x in (0 : ℝ)..x₀, (h x - x ^ (1 / (α - 1))) * s x =
      (∫ x in (0 : ℝ)..x₀, s x * h x) - ∫ x in (0 : ℝ)..x₀, x ^ (1 / (α - 1)) * s x := by
    simp_rw [sub_mul]
    rw [intervalIntegral.integral_sub hsh_int hsr_int]
    congr 1; exact intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
  rw [hsplit, bergmanMaxProfile_def, bergmanConstProfile_def]
  exact sub_le_sub_right hmax _

/-- Global `A(1)` Bergman upper bound for `∫ x in (0 : ℝ)..x₀, (h x - x ^ (1 / (α - 1))) * s x`. -/
theorem integral_sub_rpow_mul_le_bergmanMaxProfile_one {α x₀ : ℝ} {s h : ℝ → ℝ}
    (hα : 1 < α) (hx₀ : x₀ ∈ Set.Ioc 0 1) (hh : AntitoneOn h (Set.Icc 0 x₀))
    (hnorm : ∫ x in (0 : ℝ)..x₀, (h x - x ^ (1 / (α - 1))) = 1 / α)
    (hs : IntervalIntegrable s volume 0 1)
    (hstar : ∀ X ∈ Set.Icc 0 1, ∫ x in (0 : ℝ)..X, s x ≤ X * s X) :
    ∫ x in (0 : ℝ)..x₀, (h x - x ^ (1 / (α - 1))) * s x ≤ bergmanMaxProfile α s 1 :=
  (integral_sub_rpow_mul_le_bergmanMaxProfile hα hx₀ hh hnorm hs hstar).trans
    (bergmanMaxProfile_le_one hα hx₀ hs hstar)

/-! ### 3. Non-Vacuity and Sharpness Witnesses -/

private lemma integral_quad_zero (f : ℝ → ℝ) (a₀ a₁ a₂ b : ℝ)
    (hf : ∀ x, f x = a₀ + a₁ * x + a₂ * x ^ 2) :
    ∫ x in (0 : ℝ)..b, f x = a₀ * b + a₁ * (b ^ 2 / 2) + a₂ * (b ^ 3 / 3) := by
  have hfun : f = fun x : ℝ ↦ a₀ + a₁ * x + a₂ * x ^ 2 := funext hf
  have hi₁ : IntervalIntegrable (fun x : ℝ ↦ a₀ + a₁ * x) volume 0 b :=
    intervalIntegrable_const.add ((continuous_id'.intervalIntegrable 0 b).const_mul a₁)
  have hi₂ : IntervalIntegrable (fun x : ℝ ↦ a₂ * x ^ 2) volume 0 b :=
    ((continuous_id'.pow 2).intervalIntegrable 0 b).const_mul a₂
  rw [hfun, intervalIntegral.integral_add hi₁ hi₂,
    intervalIntegral.integral_add intervalIntegrable_const
      ((continuous_id'.intervalIntegrable 0 b).const_mul a₁),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, integral_id, integral_pow]
  ring

/-- Positive non-vacuity witness showing that the star-shaped primitive condition
`∫ x in (0 : ℝ)..X, s x ≤ X * s X` is strictly weaker than monotonicity:
`s(x) = 2 * x - (3/2) * x^2` is continuous on `[0, 1]` and satisfies
`∫ x in (0 : ℝ)..X, s x ≤ X * s X` for all `X ∈ Set.Icc 0 1`, yet
`¬ MonotoneOn s (Set.Icc 0 1)`. -/
theorem starShaped_not_monotoneOn_witness :
    let s : ℝ → ℝ := fun x ↦ 2 * x - (3 / 2) * x ^ 2
    ContinuousOn s (Set.Icc 0 1) ∧
      (∀ X ∈ Set.Icc 0 1, ∫ x in (0 : ℝ)..X, s x ≤ X * s X) ∧
      ¬ MonotoneOn s (Set.Icc 0 1) := by
  intro s
  have hcont : ContinuousOn s (Set.Icc 0 1) :=
    ((continuous_const.mul continuous_id).sub
      (continuous_const.mul (continuous_id.pow 2))).continuousOn
  have hstar : ∀ X ∈ Set.Icc 0 1, ∫ x in (0 : ℝ)..X, s x ≤ X * s X := fun X hX ↦ by
    have hint : ∫ x in (0 : ℝ)..X, s x = X ^ 2 - (1 / 2) * X ^ 3 := by
      linarith [integral_quad_zero s 0 2 (-3 / 2) X fun _ ↦ by dsimp [s]; ring]
    rw [hint, ← sub_nonneg, show X * s X - (X ^ 2 - 1 / 2 * X ^ 3) = X ^ 2 * (1 - X) by
      dsimp only [s]; ring]
    exact mul_nonneg (sq_nonneg X) (sub_nonneg.mpr hX.2)
  have hnot_mono : ¬ MonotoneOn s (Set.Icc 0 1) := fun hmono ↦ by
    have hle := hmono ⟨by norm_num, by norm_num⟩ ⟨zero_le_one, le_rfl⟩
      (by norm_num : (2 / 3 : ℝ) ≤ 1)
    dsimp only [s] at hle; norm_num at hle
  exact ⟨hcont, hstar, hnot_mono⟩

/-- Sharpness counterexample showing that the star-shaped primitive hypothesis cannot be omitted:
for `s(x) = 1 - 2 * x` and `h(x) = 1 - x` on `[0, 1]`, `h` is antitone with integral `c = 1 / 2`,
yet `∫ x in (0 : ℝ)..1, s x * h x = 1 / 6 > 0 = ∫ x in (0 : ℝ)..1, s x * (c / 1)`. -/
theorem not_integral_mul_le_const_of_not_starShaped :
    let s : ℝ → ℝ := fun x ↦ 1 - 2 * x
    let h : ℝ → ℝ := fun x ↦ 1 - x
    let c : ℝ := ∫ x in (0 : ℝ)..1, h x
    IntervalIntegrable s volume 0 1 ∧ AntitoneOn h (Set.Icc 0 1) ∧ c = 1 / 2 ∧
      ¬ (∫ x in (0 : ℝ)..1, s x * h x ≤ ∫ x in (0 : ℝ)..1, s x * (c / 1)) := by
  intro s h c
  have hs_int : IntervalIntegrable s volume 0 1 :=
    (continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hh_anti : AntitoneOn h (Set.Icc 0 1) := fun x _ y _ hxy ↦ by dsimp only [h]; linarith
  have hc : c = 1 / 2 := by
    linarith [integral_quad_zero h 1 (-1) 0 1 fun _ ↦ by dsimp [h]; ring]
  have hnot : ¬ (∫ x in (0 : ℝ)..1, s x * h x ≤ ∫ x in (0 : ℝ)..1, s x * (c / 1)) := by
    have hlhs : ∫ x in (0 : ℝ)..1, s x * h x = 1 / 6 := by
      linarith [integral_quad_zero (fun x ↦ s x * h x) 1 (-3) 2 1 fun _ ↦ by dsimp [s, h]; ring]
    have hrhs : ∫ x in (0 : ℝ)..1, s x * (c / 1) = 0 := by
      have hs0 : ∫ x in (0 : ℝ)..1, s x = 0 := by
        linarith [integral_quad_zero s 1 (-2) 0 1 fun _ ↦ by dsimp [s]; ring]
      rw [hc, intervalIntegral.integral_mul_const, hs0, zero_mul]
    rw [hlhs, hrhs]; norm_num
  exact ⟨hs_int, hh_anti, hc, hnot⟩

/-- Concrete positive witness for strict monotonicity of `bergmanMaxProfile`: for `α = 2` and
`s(x) = x`, `bergmanMaxProfile 2 id (1 / 2) < bergmanMaxProfile 2 id 1`. -/
theorem bergmanMaxProfile_strictMono_witness :
    bergmanMaxProfile 2 id (1 / 2) < bergmanMaxProfile 2 id 1 :=
  bergmanMaxProfile_lt_one_of_strictMonoOn one_lt_two ⟨by norm_num, by norm_num⟩
    (fun _ _ _ _ hxy ↦ hxy)

end Papers.arxiv_2203_12349
