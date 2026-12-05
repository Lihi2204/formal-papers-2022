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

import PaperLib.Analysis.Convex.Majorization
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Fintype.EquivFin
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Order.Compact

/-!
# Support Reduction for Sawin's Entropy Inequality (`arxiv-2212.12500`)

Formalizes the independent and dependent mass-splitting support reductions off `(1/2, 1)` and
Karamata concavity/submodularity for `x ↦ h(min(x, 1/2))` of Cambie (2022),
`arXiv:2212.12500v1`, under standard Lean axioms.

## Main declarations

* `red1Kernel`, `red1Kernel_strictMonoOn`, `red1Kernel_concaveOn`, `red1Kernel_bound`,
  `lem_red1_finite`: independent mass-splitting kernel and redistribution lemma on `(1/2, 1)`.
* `lem_red_part2_finite`, `reduction_to_no_half_one`: dependent mass-splitting lemma and iterative
  support reduction from `[0, 1]` to `[0, 1/2] ∪ {1}`.
* `minHalfBinEntropy`, `minHalfBinEntropy_concaveOn`, `minHalfBinEntropy_submodular_swap`:
  concavity and Karamata submodularity of `x ↦ h(min(x, 1/2))`.

## Source correspondence

* `UCconj.tex:260-299`: `red1Kernel`, `lem_red1_finite`.
* `UCconj.tex:301-326`: `lem_red_part2_finite`,
  `reduction_to_no_half_one`.
* `UCconj.tex:347-357` (`Claim`): `minHalfBinEntropy_concaveOn`,
  `minHalfBinEntropy_submodular_swap`.
-/

public section

namespace Papers.arxiv_2212_12500

section Red1

/-- Kernel `g_y(x) = (2 - 2y) h((1 - x) / 2) - h((1 - y)(1 - x))` governing the first-order
change of `E[h(p + q - pq)]` when probability mass at `y ∈ (1/2, 1)` is split over `1/2` and `1`.
-/
noncomputable def red1Kernel (y x : ℝ) : ℝ :=
  (2 - 2 * y) * binEntropy₂ ((1 - x) / 2) - binEntropy₂ ((1 - y) * (1 - x))

theorem red1Kernel_def (y x : ℝ) :
    red1Kernel y x =
      (2 - 2 * y) * binEntropy₂ ((1 - x) / 2) - binEntropy₂ ((1 - y) * (1 - x)) := by
  unfold red1Kernel; rfl

@[simp] theorem red1Kernel_one_right (y : ℝ) : red1Kernel y 1 = 0 := by
  simp [red1Kernel_def]

theorem red1Kernel_zero_right (y : ℝ) :
    red1Kernel y 0 = (2 - 2 * y) * binEntropy₂ (1 / 2) - binEntropy₂ (1 - y) := by
  simp [red1Kernel_def]

@[fun_prop] theorem red1Kernel_continuous (y : ℝ) : Continuous (red1Kernel y) := by
  rw [show red1Kernel y = fun x ↦
      (2 - 2 * y) * binEntropy₂ ((1 - x) / 2) - binEntropy₂ ((1 - y) * (1 - x)) from
    funext (red1Kernel_def y)]
  fun_prop

theorem red1Kernel_continuousOn (y : ℝ) : ContinuousOn (red1Kernel y) (Set.Icc 0 1) :=
  (red1Kernel_continuous y).continuousOn

theorem red1Kernel_zero_neg {y : ℝ} (hy₀ : 1 / 2 < y) (hy₁ : y < 1) :
    red1Kernel y 0 < 0 := by
  rw [red1Kernel_zero_right, binEntropy₂_one_sub]
  have hconv := strictConcave_binEntropy₂.2
    (show (1 / 2 : ℝ) ∈ Set.Icc 0 1 by norm_num)
    (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num)
    (by norm_num) (show 0 < 2 - 2 * y by linarith) (show 0 < 2 * y - 1 by linarith) (by ring)
  simp only [smul_eq_mul, binEntropy₂_one, mul_zero, add_zero] at hconv
  have hcomb : (2 - 2 * y) * (1 / 2 : ℝ) + (2 * y - 1) * 1 = y := by ring
  rw [hcomb] at hconv
  linarith

/-- Exact first derivative of `red1Kernel y` on `[0, 1)`. -/
theorem hasDerivAt_red1Kernel {y x : ℝ} (hy₀ : 1 / 2 < y) (hy₁ : y < 1)
    (hx₀ : 0 ≤ x) (hx₁ : x < 1) :
    HasDerivAt (red1Kernel y)
      ((y - 1) * Real.log (((1 - y) * (1 + x)) / (x + y - x * y)) / Real.log 2) x := by
  have h1x : 0 < 1 - x := sub_pos.2 hx₁
  have h1y : 0 < 1 - y := sub_pos.2 hy₁
  have hu0 : (1 - x) / 2 ≠ 0 := by positivity
  have hu1 : (1 - x) / 2 ≠ 1 := by linarith
  have hv0 : (1 - y) * (1 - x) ≠ 0 := by positivity
  have hv1 : (1 - y) * (1 - x) ≠ 1 := by nlinarith
  have hd_u : HasDerivAt (fun t : ℝ ↦ (1 - t) / 2) (-1 / 2) x := by
    simpa using ((hasDerivAt_id x).const_sub 1).div_const 2
  have hd_v : HasDerivAt (fun t : ℝ ↦ (1 - y) * (1 - t)) (-(1 - y)) x := by
    simpa using ((hasDerivAt_id x).const_sub 1).const_mul (1 - y)
  have hd1 := ((hasDerivAt_binEntropy₂ hu0 hu1).comp x hd_u).const_mul (2 - 2 * y)
  have hd2 := (hasDerivAt_binEntropy₂ hv0 hv1).comp x hd_v
  have hd := hd1.sub hd2
  have heq : red1Kernel y = fun t ↦
      (2 - 2 * y) * binEntropy₂ ((1 - t) / 2) - binEntropy₂ ((1 - y) * (1 - t)) :=
    funext (red1Kernel_def y)
  rw [heq]
  refine hd.congr_deriv ?_
  have hp3 : 0 < x + y - x * y := by nlinarith
  have h_sub1 : 1 - (1 - x) / 2 = (1 + x) / 2 := by ring
  have h_sub2 : 1 - (1 - y) * (1 - x) = x + y - x * y := by ring
  rw [h_sub1, h_sub2]
  have hl1 : Real.log ((1 + x) / 2) - Real.log ((1 - x) / 2) =
      Real.log (1 + x) - Real.log (1 - x) := by
    rw [Real.log_div (by linarith) (by norm_num), Real.log_div (by linarith) (by norm_num)]
    ring
  have hl2 : Real.log ((1 - y) * (1 - x)) = Real.log (1 - y) + Real.log (1 - x) :=
    Real.log_mul h1y.ne' h1x.ne'
  have hl3 : Real.log (((1 - y) * (1 + x)) / (x + y - x * y)) =
      Real.log (1 - y) + Real.log (1 + x) - Real.log (x + y - x * y) := by
    rw [Real.log_div (by positivity) hp3.ne', Real.log_mul h1y.ne' (by linarith)]
  rw [hl1, hl2, hl3]
  ring

theorem deriv_red1Kernel_pos {y x : ℝ} (hy₀ : 1 / 2 < y) (hy₁ : y < 1)
    (hx₀ : 0 ≤ x) (hx₁ : x < 1) :
    0 < deriv (red1Kernel y) x := by
  rw [(hasDerivAt_red1Kernel hy₀ hy₁ hx₀ hx₁).deriv]
  have hnum : 0 < (1 - y) * (1 + x) := by nlinarith
  have hden : (1 - y) * (1 + x) < x + y - x * y := by nlinarith
  have hdiv_pos : 0 < ((1 - y) * (1 + x)) / (x + y - x * y) :=
    div_pos hnum (hnum.trans hden)
  have hdiv_lt : ((1 - y) * (1 + x)) / (x + y - x * y) < 1 :=
    (div_lt_one (hnum.trans hden)).2 hden
  have hlog_neg : Real.log (((1 - y) * (1 + x)) / (x + y - x * y)) < 0 :=
    Real.log_neg hdiv_pos hdiv_lt
  have hmul_pos : 0 < (y - 1) * Real.log (((1 - y) * (1 + x)) / (x + y - x * y)) :=
    mul_pos_of_neg_of_neg (by linarith) hlog_neg
  exact div_pos hmul_pos (Real.log_pos one_lt_two)

/-- `red1Kernel y` is strictly increasing on `[0, 1]` for `y ∈ (1/2, 1)`. -/
theorem red1Kernel_strictMonoOn {y : ℝ} (hy₀ : 1 / 2 < y) (hy₁ : y < 1) :
    StrictMonoOn (red1Kernel y) (Set.Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (red1Kernel_continuousOn y) ?_
  rw [interior_Icc]
  intro x hx
  exact deriv_red1Kernel_pos hy₀ hy₁ hx.1.le hx.2

/-- Exact second derivative of `red1Kernel y` on `(0, 1)`. -/
theorem hasDerivAt_deriv_red1Kernel {y x : ℝ} (hy₀ : 1 / 2 < y) (hy₁ : y < 1)
    (hx₀ : 0 < x) (hx₁ : x < 1) :
    HasDerivAt (deriv (red1Kernel y))
      (-(1 - y) * (2 * y - 1) / ((x + 1) * (x + y - x * y)) / Real.log 2) x := by
  have hnhds : Set.Ioo (0 : ℝ) 1 ∈ nhds x := Ioo_mem_nhds hx₀ hx₁
  have heq : deriv (red1Kernel y) =ᶠ[nhds x] fun t ↦
      (y - 1) * Real.log (((1 - y) * (1 + t)) / (t + y - t * y)) / Real.log 2 := by
    filter_upwards [hnhds] with t ht
    exact (hasDerivAt_red1Kernel hy₀ hy₁ ht.1.le ht.2).deriv
  have hp1 : 0 < x + 1 := by linarith
  have hp2 : 0 < x + y - x * y := by nlinarith
  have hd_l1 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) ((x + 1)⁻¹) x := by
    have hl := ((hasDerivAt_id x).add_const 1).log hp1.ne'
    simpa [add_comm] using hl
  have hd_lin : HasDerivAt (fun t : ℝ ↦ t + y - t * y) (1 - y) x := by
    have h1 := HasDerivAt.sub ((hasDerivAt_id x).add_const y) ((hasDerivAt_id x).mul_const y)
    exact h1.congr_deriv (by ring)
  have hd_l2 : HasDerivAt (fun t : ℝ ↦ Real.log (t + y - t * y)) ((1 - y) / (x + y - x * y)) x :=
    hd_lin.log hp2.ne'
  have hd_comb : HasDerivAt
      (fun t : ℝ ↦ (y - 1) * (Real.log (1 - y) + Real.log (1 + t) - Real.log (t + y - t * y)) /
        Real.log 2)
      ((y - 1) * ((x + 1)⁻¹ - (1 - y) / (x + y - x * y)) / Real.log 2) x := by
    have hsub :=
      HasDerivAt.const_mul (y - 1) (HasDerivAt.sub (hd_l1.const_add (Real.log (1 - y))) hd_l2)
    exact hsub.div_const (Real.log 2)
  have heq2 : (fun t : ℝ ↦
      (y - 1) * (Real.log (1 - y) + Real.log (1 + t) - Real.log (t + y - t * y)) / Real.log 2)
      =ᶠ[nhds x] deriv (red1Kernel y) := by
    filter_upwards [hnhds, heq] with t ht ht_eq
    rw [ht_eq]
    have htp1 : 0 < 1 + t := by linarith [ht.1]
    have htp2 : 0 < t + y - t * y := by nlinarith [ht.1, ht.2]
    have h1y : 0 < 1 - y := by linarith
    rw [Real.log_div (by positivity) htp2.ne', Real.log_mul h1y.ne' htp1.ne']
  refine (hd_comb.congr_of_eventuallyEq heq2.symm).congr_deriv ?_
  have hne1 : x + 1 ≠ 0 := hp1.ne'
  have hne2 : x + y - x * y ≠ 0 := hp2.ne'
  rw [inv_eq_one_div, div_sub_div _ _ hne1 hne2, ← mul_div_assoc, div_div, div_div]
  congr 1
  ring

/-- `red1Kernel y` is concave on `[0, 1]` for `y ∈ (1/2, 1)`. -/
theorem red1Kernel_concaveOn {y : ℝ} (hy₀ : 1 / 2 < y) (hy₁ : y < 1) :
    ConcaveOn ℝ (Set.Icc 0 1) (red1Kernel y) := by
  refine concaveOn_of_deriv2_nonpos (convex_Icc 0 1) (red1Kernel_continuousOn y) ?_ ?_ ?_
  · rw [interior_Icc]
    intro x hx
    exact (hasDerivAt_red1Kernel hy₀ hy₁ hx.1.le hx.2).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx
    exact (hasDerivAt_deriv_red1Kernel hy₀ hy₁ hx.1 hx.2).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx
    simp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp, Function.comp_apply]
    rw [(hasDerivAt_deriv_red1Kernel hy₀ hy₁ hx.1 hx.2).deriv]
    have hnum : -(1 - y) * (2 * y - 1) ≤ 0 := by nlinarith
    have hden1 : 0 ≤ (x + 1) * (x + y - x * y) := by
      have hp1 : 0 ≤ x + 1 := by linarith [hx.1]
      have hp2 : 0 ≤ x + y - x * y := by nlinarith [hx.1, hx.2, hy₀, hy₁]
      exact mul_nonneg hp1 hp2
    exact div_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hnum hden1)
      (Real.log_nonneg one_le_two)

/-- Auxiliary function `(2 * red1Kernel (1 - u) (39 / 100) - (1044 / 1000) * red1Kernel (1 - u) 0)
* Real.log 2` for `u = 1 - y ∈ [0, 1/2]`. -/
private noncomputable def red1Phi (u : ℝ) : ℝ :=
  2 * (2 * u * Real.binEntropy (61 / 200) - Real.binEntropy ((61 / 100) * u)) -
    (1044 / 1000) * (2 * u * Real.binEntropy (1 / 2) - Real.binEntropy u)

private lemma red1Phi_eq (y : ℝ) :
    red1Phi (1 - y) =
      (2 * red1Kernel y (39 / 100) - (1044 / 1000) * red1Kernel y 0) * Real.log 2 := by
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [red1Phi, red1Kernel_def, red1Kernel_def, binEntropy₂_def, binEntropy₂_def,
    binEntropy₂_def, binEntropy₂_def]
  have h1 : (1 - (39 / 100 : ℝ)) / 2 = 61 / 200 := by norm_num
  have h2 : (1 - y) * (1 - (39 / 100 : ℝ)) = (61 / 100) * (1 - y) := by ring
  have h3 : (1 - (0 : ℝ)) / 2 = 1 / 2 := by norm_num
  have h4 : (1 - y) * (1 - (0 : ℝ)) = 1 - y := by ring
  rw [h1, h2, h3, h4]
  field_simp [hlog]

private lemma hasDerivAt_red1Phi {u : ℝ} (hu₀ : 0 < u) (hu₁ : u ≤ 1 / 2) :
    HasDerivAt red1Phi
      (4 * Real.binEntropy (61 / 200) -
        (61 / 50) * (Real.log (1 - (61 / 100) * u) - Real.log ((61 / 100) * u)) -
        (2088 / 1000) * Real.binEntropy (1 / 2) +
        (1044 / 1000) * (Real.log (1 - u) - Real.log u)) u := by
  have ha0 : (61 / 100 : ℝ) * u ≠ 0 := by positivity
  have ha1 : (61 / 100 : ℝ) * u ≠ 1 := by linarith
  have hb0 : u ≠ 0 := hu₀.ne'
  have hb1 : u ≠ 1 := by linarith
  have hd_au : HasDerivAt (fun t : ℝ ↦ (61 / 100) * t) (61 / 100) u := by
    simpa using (hasDerivAt_id u).const_mul (61 / 100 : ℝ)
  have hd_h1 := (Real.hasDerivAt_binEntropy ha0 ha1).comp u hd_au
  have hd_h2 := Real.hasDerivAt_binEntropy hb0 hb1
  have hd_lin1 : HasDerivAt (fun t : ℝ ↦ 2 * t * Real.binEntropy (61 / 200))
      (2 * Real.binEntropy (61 / 200)) u := by
    have h := ((hasDerivAt_id u).const_mul (2 : ℝ)).mul_const (Real.binEntropy (61 / 200))
    exact h.congr_deriv (by ring)
  have hd_lin2 : HasDerivAt (fun t : ℝ ↦ 2 * t * Real.binEntropy (1 / 2))
      (2 * Real.binEntropy (1 / 2)) u := by
    have h := ((hasDerivAt_id u).const_mul (2 : ℝ)).mul_const (Real.binEntropy (1 / 2))
    exact h.congr_deriv (by ring)
  have hd := HasDerivAt.sub
    (HasDerivAt.const_mul 2 (HasDerivAt.sub hd_lin1 hd_h1))
    (HasDerivAt.const_mul (1044 / 1000) (HasDerivAt.sub hd_lin2 hd_h2))
  exact hd.congr_deriv (by ring)

private lemma hasDerivAt_red1Phi' {u : ℝ} (hu₀ : 0 < u) (hu₁ : u ≤ 1 / 2) :
    HasDerivAt
      (fun t : ℝ ↦
        4 * Real.binEntropy (61 / 200) -
          (61 / 50) * (Real.log (1 - (61 / 100) * t) - Real.log ((61 / 100) * t)) -
          (2088 / 1000) * Real.binEntropy (1 / 2) +
          (1044 / 1000) * (Real.log (1 - t) - Real.log t))
      (((44 / 250) - (14579 / 25000) * u) / (u * (1 - u) * (1 - (61 / 100) * u))) u := by
  have hp1 : 0 < 1 - (61 / 100) * u := by linarith
  have hp2 : 0 < (61 / 100) * u := by positivity
  have hp3 : 0 < 1 - u := by linarith
  have hd1 : HasDerivAt (fun t : ℝ ↦ Real.log (1 - (61 / 100) * t))
      (-(61 / 100) / (1 - (61 / 100) * u)) u := by
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 - (61 / 100) * t) (-(61 / 100)) u := by
      simpa using ((hasDerivAt_id u).const_mul (61 / 100 : ℝ)).const_sub 1
    exact hlin.log hp1.ne'
  have hd2 : HasDerivAt (fun t : ℝ ↦ Real.log ((61 / 100) * t)) (u⁻¹) u := by
    have hlin : HasDerivAt (fun t : ℝ ↦ (61 / 100) * t) (61 / 100) u := by
      simpa using (hasDerivAt_id u).const_mul (61 / 100 : ℝ)
    refine (hlin.log hp2.ne').congr_deriv ?_
    have hu_ne : u ≠ 0 := hu₀.ne'
    field_simp [hu_ne]
  have hd3 : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) (-1 / (1 - u)) u := by
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub 1
    simpa [neg_div] using hlin.log hp3.ne'
  have hd4 : HasDerivAt Real.log (u⁻¹) u := Real.hasDerivAt_log hu₀.ne'
  have hdc1 : HasDerivAt (fun _ : ℝ ↦ 4 * Real.binEntropy (61 / 200)) 0 u := hasDerivAt_const u _
  have hdc2 : HasDerivAt (fun _ : ℝ ↦ (2088 / 1000) * Real.binEntropy (1 / 2)) 0 u :=
    hasDerivAt_const u _
  have hd := HasDerivAt.add
    (HasDerivAt.sub
      (HasDerivAt.sub hdc1 (HasDerivAt.const_mul (61 / 50) (HasDerivAt.sub hd1 hd2)))
      hdc2)
    (HasDerivAt.const_mul (1044 / 1000) (HasDerivAt.sub hd3 hd4))
  refine hd.congr_deriv ?_
  have hu_ne : u ≠ 0 := hu₀.ne'
  have h1_ne : 1 - u ≠ 0 := hp3.ne'
  have h2_ne : 1 - (61 / 100) * u ≠ 0 := hp1.ne'
  have hD : u * (1 - u) * (1 - (61 / 100) * u) ≠ 0 := mul_ne_zero (mul_ne_zero hu_ne h1_ne) h2_ne
  rw [eq_div_iff hD]
  have hinv_u : u⁻¹ * u = 1 := inv_mul_cancel₀ hu_ne
  have hinv_1 : (1 - u)⁻¹ * (1 - u) = 1 := inv_mul_cancel₀ h1_ne
  have hinv_2 : (1 - (61 / 100) * u)⁻¹ * (1 - (61 / 100) * u) = 1 := inv_mul_cancel₀ h2_ne
  have hid : (0 - (61 / 50) * (-(61 / 100) / (1 - (61 / 100) * u) - u⁻¹) - 0 +
      (1044 / 1000) * (-1 / (1 - u) - u⁻¹)) * (u * (1 - u) * (1 - (61 / 100) * u)) =
      (3721 / 5000) * u * (1 - u) * ((1 - (61 / 100) * u)⁻¹ * (1 - (61 / 100) * u)) +
        (176 / 1000) * (1 - u) * (1 - (61 / 100) * u) * (u⁻¹ * u) -
        (1044 / 1000) * u * (1 - (61 / 100) * u) * ((1 - u)⁻¹ * (1 - u)) := by
    simp only [div_eq_mul_inv]
    ring
  rw [hid, hinv_2, hinv_u, hinv_1]
  ring

/-- Key negativity inequality `2 g_y(0.39) - 1.044 g_y(0) < 0` for all `y ∈ (1/2, 1)`. -/
theorem red1Kernel_bound_39 {y : ℝ} (hy₀ : 1 / 2 < y) (hy₁ : y < 1) :
    2 * red1Kernel y (39 / 100) - (1044 / 1000) * red1Kernel y 0 < 0 := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  suffices hphi : red1Phi (1 - y) < 0 by
    by_contra hnot
    have hnn : 0 ≤ red1Phi (1 - y) := by
      rw [red1Phi_eq]
      exact mul_nonneg (not_lt.1 hnot) hlog.le
    linarith
  let u : ℝ := 1 - y
  have hu₀ : 0 < u := by dsimp [u]; linarith
  have hu₁ : u < 1 / 2 := by dsimp [u]; linarith
  let φ' : ℝ → ℝ := fun t ↦
    4 * Real.binEntropy (61 / 200) -
      (61 / 50) * (Real.log (1 - (61 / 100) * t) - Real.log ((61 / 100) * t)) -
      (2088 / 1000) * Real.binEntropy (1 / 2) +
      (1044 / 1000) * (Real.log (1 - t) - Real.log t)
  have hφ0 : red1Phi 0 = 0 := by simp [red1Phi]
  have hφ_half : red1Phi (1 / 2) = 0 := by
    simp only [red1Phi]
    have h1 : 2 * (1 / 2 : ℝ) = 1 := by norm_num
    have h2 : (61 / 100 : ℝ) * (1 / 2) = 61 / 200 := by norm_num
    rw [h1, h2]
    ring
  have hφ_cont : Continuous red1Phi := by
    unfold red1Phi
    fun_prop
  have hφ'_half_pos : 0 < φ' (1 / 2) := by
    have hbin : Real.binEntropy (61 / 200) =
        -((61 / 200 : ℝ) * Real.log (61 / 200) + (139 / 200) * Real.log (139 / 200)) := by
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
      norm_num
      ring
    have hb2 : Real.binEntropy (1 / 2) = Real.log 2 := by simp [one_div]
    have hval : φ' (1 / 2) = 4 * Real.log (200 / 139) - (2088 / 1000) * Real.log 2 := by
      dsimp only [φ']
      rw [hbin, hb2]
      have h1 : 1 - (61 / 100 : ℝ) * (1 / 2) = 139 / 200 := by norm_num
      have h2 : (61 / 100 : ℝ) * (1 / 2) = 61 / 200 := by norm_num
      have h3 : 1 - (1 / 2 : ℝ) = 1 / 2 := by norm_num
      have h4 : Real.log (200 / 139 : ℝ) = -Real.log (139 / 200) := by
        rw [← Real.log_inv]; norm_num
      rw [h1, h2, h3, h4]
      ring
    rw [hval]
    have hser1 := Real.sum_range_le_log_div (x := (61 / 339 : ℝ)) (by norm_num) (by norm_num) 3
    have hdiv1 : (1 + (61 / 339 : ℝ)) / (1 - 61 / 339) = 200 / 139 := by norm_num
    rw [hdiv1] at hser1
    have hser2 := Real.log_div_le_sum_range_add (x := (1 / 3 : ℝ)) (by norm_num) (by norm_num) 3
    have hdiv2 : (1 + (1 / 3 : ℝ)) / (1 - 1 / 3) = 2 := by norm_num
    rw [hdiv2] at hser2
    norm_num [Finset.sum_range_succ] at hser1 hser2
    linarith
  let uStar : ℝ := 4400 / 14579
  have huStar_pos : 0 < uStar := by norm_num [uStar]
  have huStar_lt : uStar < 1 / 2 := by norm_num [uStar]
  have hφ'_anti : StrictAntiOn φ' (Set.Icc uStar (1 / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc uStar (1 / 2)) ?_ ?_
    · intro t ht
      exact (hasDerivAt_red1Phi' (huStar_pos.trans_le ht.1) ht.2).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hasDerivAt_red1Phi' (huStar_pos.trans ht.1) ht.2.le).deriv]
      have hnum : (44 / 250 : ℝ) - (14579 / 25000) * t < 0 := by
        have ht1 : (4400 / 14579 : ℝ) < t := ht.1
        linarith
      have hden : 0 < t * (1 - t) * (1 - (61 / 100) * t) := by
        have ht0 : 0 < t := huStar_pos.trans ht.1
        have ht1 : 0 < 1 - t := by linarith [ht.2]
        have ht2 : 0 < 1 - (61 / 100) * t := by linarith [ht.2]
        positivity
      exact div_neg_of_neg_of_pos hnum hden
  have hφ_mono_right : StrictMonoOn red1Phi (Set.Icc uStar (1 / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc uStar (1 / 2)) hφ_cont.continuousOn ?_
    rw [interior_Icc]
    intro t ht
    rw [(hasDerivAt_red1Phi (huStar_pos.trans ht.1) ht.2.le).deriv]
    have hlt := hφ'_anti ⟨ht.1.le, ht.2.le⟩ ⟨huStar_lt.le, le_rfl⟩ ht.2
    exact hφ'_half_pos.trans hlt
  have hφ_uStar_neg : red1Phi uStar < 0 := by
    have h := hφ_mono_right ⟨le_rfl, huStar_lt.le⟩ ⟨huStar_lt.le, le_rfl⟩ huStar_lt
    linarith
  rcases le_or_gt uStar u with hu_ge | hu_lt
  · have h := hφ_mono_right ⟨hu_ge, hu₁.le⟩ ⟨huStar_lt.le, le_rfl⟩ hu₁
    linarith
  · by_contra hnot
    have hu_nonneg : 0 ≤ red1Phi u := not_lt.1 hnot
    obtain ⟨ξ₁, hξ₁, hd₁⟩ := exists_hasDerivAt_eq_slope red1Phi φ' hu₀
      (hφ_cont.continuousOn)
      (fun t ht ↦ hasDerivAt_red1Phi ht.1 (ht.2.le.trans (hu_lt.le.trans huStar_lt.le)))
    obtain ⟨ξ₂, hξ₂, hd₂⟩ := exists_hasDerivAt_eq_slope red1Phi φ' hu_lt
      (hφ_cont.continuousOn)
      (fun t ht ↦ hasDerivAt_red1Phi (hu₀.trans ht.1) (ht.2.le.trans huStar_lt.le))
    have hξ₁_ge : 0 ≤ φ' ξ₁ := by
      rw [hd₁, hφ0, sub_zero, sub_zero]
      exact div_nonneg hu_nonneg hu₀.le
    have hξ₂_neg : φ' ξ₂ < 0 := by
      rw [hd₂]
      exact div_neg_of_neg_of_pos (by linarith) (by linarith)
    have hξ_lt : ξ₁ < ξ₂ := hξ₁.2.trans hξ₂.1
    obtain ⟨η, hη, hdη⟩ := exists_hasDerivAt_eq_slope φ'
      (fun t ↦ ((44 / 250) - (14579 / 25000) * t) / (t * (1 - t) * (1 - (61 / 100) * t)))
      hξ_lt
      (fun t ht ↦ (hasDerivAt_red1Phi' (hξ₁.1.trans_le ht.1)
        (ht.2.trans (hξ₂.2.le.trans huStar_lt.le))).continuousAt.continuousWithinAt)
      (fun t ht ↦ hasDerivAt_red1Phi' (hξ₁.1.trans ht.1)
        (ht.2.le.trans (hξ₂.2.le.trans huStar_lt.le)))
    have hη_pos : 0 < ((44 / 250) - (14579 / 25000) * η) /
        (η * (1 - η) * (1 - (61 / 100) * η)) := by
      have hη_lt : η < 4400 / 14579 := hη.2.trans hξ₂.2
      have hη0 : 0 < η := hξ₁.1.trans hη.1
      have hnum : 0 < (44 / 250 : ℝ) - (14579 / 25000) * η := by linarith
      have hden : 0 < η * (1 - η) * (1 - (61 / 100) * η) := by
        have h1 : 0 < 1 - η := by linarith
        have h2 : 0 < 1 - (61 / 100) * η := by linarith
        positivity
      exact div_pos hnum hden
    have hslope_neg : (φ' ξ₂ - φ' ξ₁) / (ξ₂ - ξ₁) < 0 :=
      div_neg_of_neg_of_pos (by linarith) (by linarith)
    linarith

/-- Specialization of `red1Kernel_bound_39` to `c₀ = 0.3823455 ≤ 0.39`. -/
theorem red1Kernel_bound {y : ℝ} (hy₀ : 1 / 2 < y) (hy₁ : y < 1) :
    2 * red1Kernel y (c₀ : ℝ) - (1044 / 1000) * red1Kernel y 0 < 0 := by
  have hc_le : (c₀ : ℝ) ≤ 39 / 100 := by
    have hc_eq : c₀ = 3823455 / 10000000 := rfl
    rw [hc_eq]
    norm_num
  have hle : red1Kernel y (c₀ : ℝ) ≤ red1Kernel y (39 / 100) :=
    (red1Kernel_strictMonoOn hy₀ hy₁).monotoneOn
      ⟨c₀_pos.le, hc_le.trans (by norm_num)⟩ (by norm_num) hc_le
  linarith [red1Kernel_bound_39 hy₀ hy₁]

/-- Weight multiplier splitting mass at `y ∈ (1/2, 1)` into `2y - 1` (`true`) and `2 - 2y`
(`false`). -/
def splitFactor (y : ℝ) : Bool → ℝ
  | true => 2 * y - 1
  | false => 2 - 2 * y

/-- Value map replacing `y` by `1` (`true`) and `1/2` (`false`), leaving all other values fixed. -/
noncomputable def splitVal (y x : ℝ) : Bool → ℝ :=
  fun b ↦ if x = y then (if b then 1 else 1 / 2) else x

private lemma sum_split_linear {ι : Type*} [Fintype ι] (y : ℝ) (w p : ι → ℝ) (f : ℝ → ℝ) :
    (∑ jb : ι × Bool, (splitFactor y jb.2 * w jb.1) * f (splitVal y (p jb.1) jb.2)) =
      (∑ i : ι, w i * f (p i)) +
        ((Finset.univ.filter fun i ↦ p i = y).sum w) *
          ((2 * y - 1) * f 1 + (2 - 2 * y) * f (1 / 2) - f y) := by
  classical
  rw [Fintype.sum_prod_type]
  have hbool : ∀ i : ι,
      (∑ b : Bool, (splitFactor y b * w i) * f (splitVal y (p i) b)) =
        w i * f (p i) +
          (if p i = y then w i * ((2 * y - 1) * f 1 + (2 - 2 * y) * f (1 / 2) - f y) else 0) := by
    intro i
    rw [Fintype.sum_bool]
    dsimp only [splitFactor, splitVal]
    by_cases hp : p i = y <;> simp [hp] <;> ring
  simp_rw [hbool, Finset.sum_add_distrib]
  congr 1
  rw [← Finset.sum_filter, Finset.sum_mul]

/-- Finite-support mass-splitting lemma (`lem:red1`): redistributing positive probability mass at
`y ∈ (1/2, 1)` over `1` and `1/2` preserves the expectation and strictly increases
`w_ent * E[h(p)] - E[h(p + q - pq)]` for all `w_ent ≤ 1.044` when `E[p] ≤ 0.39`. -/
theorem lem_red1_finite {ι : Type*} [Fintype ι] {w p : ι → ℝ} {y w_ent : ℝ}
    (hw₀ : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (hc : ∑ i, w i * p i ≤ 39 / 100)
    (hy₀ : 1 / 2 < y) (hy₁ : y < 1)
    (hm_pos : 0 < (Finset.univ.filter fun i ↦ p i = y).sum w)
    (hw_ent : w_ent ≤ 1044 / 1000) :
    let w' : ι × Bool → ℝ := fun jb ↦ splitFactor y jb.2 * w jb.1
    let p' : ι × Bool → ℝ := fun jb ↦ splitVal y (p jb.1) jb.2
    (∑ jb, w' jb = 1) ∧
    (∑ jb, w' jb * p' jb = ∑ i, w i * p i) ∧
    w_ent * (∑ i, w i * binEntropy₂ (p i)) -
      (∑ i, ∑ j, w i * w j * binEntropy₂ (sawinIndepArg (p i) (p j))) <
    w_ent * (∑ jb, w' jb * binEntropy₂ (p' jb)) -
      (∑ jb₁, ∑ jb₂, w' jb₁ * w' jb₂ * binEntropy₂ (sawinIndepArg (p' jb₁) (p' jb₂))) := by
  classical
  intro w' p'
  set m := (Finset.univ.filter fun i ↦ p i = y).sum w
  have hsum_w' : ∑ jb, w' jb = 1 := by
    have h := sum_split_linear y w p (fun _ ↦ (1 : ℝ))
    simp only [mul_one] at h
    rw [h, hw₁]
    ring
  have hexp_p' : ∑ jb, w' jb * p' jb = ∑ i, w i * p i := by
    have h := sum_split_linear y w p id
    simp only [id_eq] at h
    rw [h]
    ring
  refine ⟨hsum_w', hexp_p', ?_⟩
  have hent_diff : (∑ jb, w' jb * binEntropy₂ (p' jb)) =
      (∑ i, w i * binEntropy₂ (p i)) + m * red1Kernel y 0 := by
    dsimp only [m]
    rw [sum_split_linear y w p binEntropy₂, red1Kernel_zero_right, binEntropy₂_one_sub]
    simp only [binEntropy₂_one, mul_zero, zero_add]
  have hK_delta : ∀ x : ℝ,
      (2 * y - 1) * binEntropy₂ (sawinIndepArg 1 x) +
        (2 - 2 * y) * binEntropy₂ (sawinIndepArg (1 / 2) x) -
        binEntropy₂ (sawinIndepArg y x) = red1Kernel y x := by
    intro x
    rw [sawinIndepArg_one_left, binEntropy₂_one, mul_zero, zero_add,
      sawinIndepArg_eq_one_sub (1 / 2) x, sawinIndepArg_eq_one_sub y x,
      binEntropy₂_one_sub, binEntropy₂_one_sub, red1Kernel_def]
    have hhalf : (1 - (1 / 2 : ℝ)) * (1 - x) = (1 - x) / 2 := by ring
    rw [hhalf]
  have hindep_diff :
      (∑ jb₁, ∑ jb₂, w' jb₁ * w' jb₂ * binEntropy₂ (sawinIndepArg (p' jb₁) (p' jb₂))) =
        (∑ i, ∑ j, w i * w j * binEntropy₂ (sawinIndepArg (p i) (p j))) +
          2 * m * (∑ i, w i * red1Kernel y (p i)) +
          m ^ 2 * ((2 * y - 1) * red1Kernel y 1 + (2 - 2 * y) * red1Kernel y (1 / 2) -
            red1Kernel y y) := by
    have h1 : ∀ jb₁ : ι × Bool,
        (∑ jb₂, w' jb₁ * w' jb₂ * binEntropy₂ (sawinIndepArg (p' jb₁) (p' jb₂))) =
          w' jb₁ * ((∑ j, w j * binEntropy₂ (sawinIndepArg (p' jb₁) (p j))) +
            m * red1Kernel y (p' jb₁)) := by
      intro jb₁
      simp_rw [mul_assoc (w' jb₁), ← Finset.mul_sum]
      congr 1
      have hs := sum_split_linear y w p (fun z ↦ binEntropy₂ (sawinIndepArg (p' jb₁) z))
      simp_rw [sawinIndepArg_comm (p' jb₁) 1, sawinIndepArg_comm (p' jb₁) (1 / 2),
        sawinIndepArg_comm (p' jb₁) y] at hs
      rw [hs, hK_delta]
    simp_rw [h1, mul_add, Finset.sum_add_distrib]
    have h2 : (∑ jb₁, w' jb₁ * (∑ j, w j * binEntropy₂ (sawinIndepArg (p' jb₁) (p j)))) =
        (∑ i, ∑ j, w i * w j * binEntropy₂ (sawinIndepArg (p i) (p j))) +
          m * (∑ j, w j * red1Kernel y (p j)) := by
      have hs := sum_split_linear y w p
        (fun x ↦ ∑ j, w j * binEntropy₂ (sawinIndepArg x (p j)))
      rw [hs]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      · congr 1
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hk := hK_delta (p j)
        rw [← hk]
        ring
    have h3 : (∑ jb₁, w' jb₁ * (m * red1Kernel y (p' jb₁))) =
        m * ((∑ i, w i * red1Kernel y (p i)) +
          m * ((2 * y - 1) * red1Kernel y 1 + (2 - 2 * y) * red1Kernel y (1 / 2) -
            red1Kernel y y)) := by
      simp_rw [show ∀ jb₁, w' jb₁ * (m * red1Kernel y (p' jb₁)) =
        m * (w' jb₁ * red1Kernel y (p' jb₁)) by intro _; ring, ← Finset.mul_sum]
      rw [sum_split_linear y w p (red1Kernel y)]
    rw [h2, h3]
    ring
  have hquad_le : (2 * y - 1) * red1Kernel y 1 + (2 - 2 * y) * red1Kernel y (1 / 2) -
      red1Kernel y y ≤ 0 := by
    have hconc := (red1Kernel_concaveOn hy₀ hy₁).2
      (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num)
      (show (1 / 2 : ℝ) ∈ Set.Icc 0 1 by norm_num)
      (show 0 ≤ 2 * y - 1 by linarith) (show 0 ≤ 2 - 2 * y by linarith) (by ring)
    simp only [smul_eq_mul] at hconc
    have hy_eq : (2 * y - 1) * (1 : ℝ) + (2 - 2 * y) * (1 / 2) = y := by ring
    rw [hy_eq] at hconc
    linarith
  have hjensen : (∑ i, w i * red1Kernel y (p i)) ≤ red1Kernel y (∑ i, w i * p i) := by
    have hj := (red1Kernel_concaveOn hy₀ hy₁).le_map_sum
      (t := Finset.univ) (w := w) (p := p)
      (fun i _ ↦ hw₀ i) hw₁ (fun i _ ↦ hp i)
    simpa only [smul_eq_mul] using hj
  have hexp_nonneg : 0 ≤ ∑ i, w i * p i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw₀ i) (hp i).1
  have hmono : red1Kernel y (∑ i, w i * p i) ≤ red1Kernel y (39 / 100) :=
    (red1Kernel_strictMonoOn hy₀ hy₁).monotoneOn
      ⟨hexp_nonneg, hc.trans (by norm_num)⟩ (by norm_num) hc
  have hm2_le : m ^ 2 * ((2 * y - 1) * red1Kernel y 1 + (2 - 2 * y) * red1Kernel y (1 / 2) -
      red1Kernel y y) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg m) hquad_le
  have hk0_neg : red1Kernel y 0 < 0 := red1Kernel_zero_neg hy₀ hy₁
  have hw_mul : (1044 / 1000) * red1Kernel y 0 ≤ w_ent * red1Kernel y 0 :=
    mul_le_mul_of_nonpos_right hw_ent hk0_neg.le
  have hstrict := red1Kernel_bound_39 hy₀ hy₁
  rw [hent_diff, hindep_diff]
  nlinarith [mul_pos hm_pos (sub_pos.2 hstrict)]

end Red1

section RedPart2

private lemma split_sawinDepArg_le {y p₀ r₀ : ℝ} (hy₀ : 1 / 2 < y) (hy₁ : y < 1)
    (hp₀ : p₀ ∈ Set.Icc (0 : ℝ) 1) (hr₀ : r₀ ∈ Set.Icc (0 : ℝ) 1) :
    (2 * y - 1) * binEntropy₂ (sawinDepArg (splitVal y p₀ true) (splitVal y r₀ true)) +
      (2 - 2 * y) * binEntropy₂ (sawinDepArg (splitVal y p₀ false) (splitVal y r₀ false)) ≤
      binEntropy₂ (sawinDepArg p₀ r₀) := by
  have hy_conc : (2 * y - 1) * binEntropy₂ 1 + (2 - 2 * y) * binEntropy₂ (1 / 2) ≤
      binEntropy₂ y := by
    have hconc := concave_binEntropy₂.2
      (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num)
      (show (1 / 2 : ℝ) ∈ Set.Icc 0 1 by norm_num)
      (show 0 ≤ 2 * y - 1 by linarith) (show 0 ≤ 2 - 2 * y by linarith) (by ring)
    simp only [smul_eq_mul] at hconc
    have hy_eq : (2 * y - 1) * (1 : ℝ) + (2 - 2 * y) * (1 / 2) = y := by ring
    rwa [hy_eq] at hconc
  have haux : ∀ z : ℝ, z ∈ Set.Icc (0 : ℝ) 1 →
      (2 * y - 1) * binEntropy₂ (sawinDepArg 1 z) +
        (2 - 2 * y) * binEntropy₂ (sawinDepArg (1 / 2) z) ≤
        binEntropy₂ (sawinDepArg y z) := by
    intro z hz
    rw [sawinDepArg_one_left hz.2, binEntropy₂_one, mul_zero, zero_add]
    have hdep_yz : sawinDepArg y z = max y z := by
      rw [sawinDepArg_def]
      rcases le_or_gt z y with hzy | hzy
      · have hmin : min (y + z) (1 / 2) ≤ y := (min_le_right _ _).trans hy₀.le
        rw [max_eq_left (max_le hzy hmin), max_eq_left hzy]
      · have hmin : min (y + z) (1 / 2) ≤ z := (min_le_right _ _).trans (hy₀.le.trans hzy.le)
        rw [max_eq_left hmin, max_eq_right hzy.le]
    rw [hdep_yz]
    rcases le_or_gt z y with hzy | hzy
    · rw [max_eq_left hzy]
      have hle1 : binEntropy₂ (sawinDepArg (1 / 2) z) ≤ binEntropy₂ (1 / 2) := by
        rw [one_div, binEntropy₂_two_inv]
        exact binEntropy₂_le_one _
      have hmul : (2 - 2 * y) * binEntropy₂ (sawinDepArg (1 / 2) z) ≤
          (2 - 2 * y) * binEntropy₂ (1 / 2) :=
        mul_le_mul_of_nonneg_left hle1 (by linarith)
      simp only [binEntropy₂_one, mul_zero, zero_add] at hy_conc
      exact hmul.trans hy_conc
    · rw [max_eq_right hzy.le]
      have hdep_half : sawinDepArg (1 / 2) z = z := by
        rw [sawinDepArg_def]
        have hmin : min (1 / 2 + z) (1 / 2) ≤ z :=
          (min_le_right _ _).trans (hy₀.le.trans hzy.le)
        rw [max_eq_left hmin, max_eq_right (hy₀.le.trans hzy.le)]
      rw [hdep_half]
      have hnn : 0 ≤ binEntropy₂ z := binEntropy₂_nonneg hz.1 hz.2
      nlinarith
  by_cases hp : p₀ = y <;> by_cases hr : r₀ = y
  · rw [hp, hr]
    simp only [splitVal, Bool.false_eq_true, ↓reduceIte]
    have hd1 : sawinDepArg 1 1 = 1 := sawinDepArg_one_left le_rfl
    have hd2 : sawinDepArg (1 / 2) (1 / 2) = 1 / 2 :=
      (sawinDepArg_eq_min_of_le_half (by norm_num) le_rfl (by norm_num) le_rfl).trans
        (min_eq_right (by norm_num))
    have hdy : sawinDepArg y y = y := by
      rw [sawinDepArg_def, max_eq_left (max_le le_rfl ((min_le_right _ _).trans hy₀.le))]
    rw [hd1, hd2, hdy]
    exact hy_conc
  · rw [hp]
    simp only [splitVal, Bool.false_eq_true, ↓reduceIte, hr]
    exact haux r₀ hr₀
  · rw [hr]
    simp only [splitVal, Bool.false_eq_true, ↓reduceIte, hp]
    rw [sawinDepArg_comm p₀ 1, sawinDepArg_comm p₀ (1 / 2), sawinDepArg_comm p₀ y]
    exact haux p₀ hp₀
  · simp only [splitVal, hp, hr, ↓reduceIte]
    linarith

/-- Dependent mass-splitting lemma (`lem:red_part2`) for a single level `y ∈ (1/2, 1)`:
splitting probability mass at `y` in both marginals over `1` and `1/2` preserves equal marginals
and expectation and does not increase `E[h(sawinDepArg p r)]`. -/
theorem lem_red_part2_finite {ι : Type*} [Fintype ι] {w p r : ι → ℝ} {y : ℝ}
    (hw₀ : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (hr : ∀ i, r i ∈ Set.Icc (0 : ℝ) 1)
    (hmarg : ∀ x : ℝ, (Finset.univ.filter fun i ↦ p i = x).sum w =
      (Finset.univ.filter fun i ↦ r i = x).sum w)
    (hy₀ : 1 / 2 < y) (hy₁ : y < 1) :
    let w' : ι × Bool → ℝ := fun jb ↦ splitFactor y jb.2 * w jb.1
    let p' : ι × Bool → ℝ := fun jb ↦ splitVal y (p jb.1) jb.2
    let r' : ι × Bool → ℝ := fun jb ↦ splitVal y (r jb.1) jb.2
    (∀ jb, 0 ≤ w' jb) ∧
    (∑ jb, w' jb = 1) ∧
    (∀ jb, p' jb ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ jb, r' jb ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ x : ℝ, (Finset.univ.filter fun jb ↦ p' jb = x).sum w' =
      (Finset.univ.filter fun jb ↦ r' jb = x).sum w') ∧
    (∑ jb, w' jb * p' jb = ∑ i, w i * p i) ∧
    (∑ jb, w' jb * binEntropy₂ (sawinDepArg (p' jb) (r' jb))) ≤
      (∑ i, w i * binEntropy₂ (sawinDepArg (p i) (r i))) := by
  classical
  intro w' p' r'
  have hw'₀ : ∀ jb : ι × Bool, 0 ≤ w' jb := by
    rintro ⟨i, (_ | _)⟩ <;> dsimp only [w', splitFactor]
    · exact mul_nonneg (by linarith) (hw₀ i)
    · exact mul_nonneg (by linarith) (hw₀ i)
  have hw'₁ : ∑ jb, w' jb = 1 := by
    have h := sum_split_linear y w p (fun _ ↦ (1 : ℝ))
    simp only [mul_one] at h
    dsimp only [w']
    rw [h, hw₁]
    ring
  have hp'_mem : ∀ jb, p' jb ∈ Set.Icc (0 : ℝ) 1 := by
    rintro ⟨i, (_ | _)⟩ <;> by_cases h : p i = y
    · simp [p', splitVal, h]; norm_num
    · simp [p', splitVal, h, hp i]
    · simp [p', splitVal, h]
    · simp [p', splitVal, h, hp i]
  have hr'_mem : ∀ jb, r' jb ∈ Set.Icc (0 : ℝ) 1 := by
    rintro ⟨i, (_ | _)⟩ <;> by_cases h : r i = y
    · simp [r', splitVal, h]; norm_num
    · simp [r', splitVal, h, hr i]
    · simp [r', splitVal, h]
    · simp [r', splitVal, h, hr i]
  have hmarg_fn : ∀ f : ℝ → ℝ, (∑ i, w i * f (p i)) = (∑ i, w i * f (r i)) := by
    intro f
    have hp_fib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
      (t := Finset.univ.image p ∪ Finset.univ.image r) (g := p)
      (fun i _ ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem p (Finset.mem_univ i)))
      (fun i ↦ w i * f (p i))
    have hr_fib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
      (t := Finset.univ.image p ∪ Finset.univ.image r) (g := r)
      (fun i _ ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem r (Finset.mem_univ i)))
      (fun i ↦ w i * f (r i))
    rw [← hp_fib, ← hr_fib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have h1 : (∑ i ∈ Finset.univ.filter (fun i ↦ p i = x), w i * f (p i)) =
        ((Finset.univ.filter fun i ↦ p i = x).sum w) * f x := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.1 hi).2]
    have h2 : (∑ i ∈ Finset.univ.filter (fun i ↦ r i = x), w i * f (r i)) =
        ((Finset.univ.filter fun i ↦ r i = x).sum w) * f x := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.1 hi).2]
    rw [h1, h2, hmarg x]
  have hmarg' : ∀ x : ℝ, (Finset.univ.filter fun jb ↦ p' jb = x).sum w' =
      (Finset.univ.filter fun jb ↦ r' jb = x).sum w' := by
    intro x
    let ind : ℝ → ℝ := fun z ↦ if z = x then 1 else 0
    have hp_ind : (Finset.univ.filter fun jb ↦ p' jb = x).sum w' =
        ∑ jb, w' jb * ind (p' jb) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun jb _ ↦ ?_
      dsimp only [w']
      by_cases hp : p' jb = x <;> simp [ind, hp]
    have hr_ind : (Finset.univ.filter fun jb ↦ r' jb = x).sum w' =
        ∑ jb, w' jb * ind (r' jb) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun jb _ ↦ ?_
      dsimp only [w']
      by_cases hr : r' jb = x <;> simp [ind, hr]
    rw [hp_ind, hr_ind, sum_split_linear y w p ind, sum_split_linear y w r ind,
      hmarg_fn ind, hmarg y]
  have hexp' : ∑ jb, w' jb * p' jb = ∑ i, w i * p i := by
    have h := sum_split_linear y w p id
    simp only [id_eq] at h
    dsimp only [w', p']
    rw [h]
    ring
  have hdep_le : (∑ jb, w' jb * binEntropy₂ (sawinDepArg (p' jb) (r' jb))) ≤
      (∑ i, w i * binEntropy₂ (sawinDepArg (p i) (r i))) := by
    dsimp only [w', p', r']
    rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Fintype.sum_bool]
    dsimp only [splitFactor]
    have hpt := split_sawinDepArg_le hy₀ hy₁ (hp i) (hr i)
    have hrw : ((2 * y - 1) * w i) *
        binEntropy₂ (sawinDepArg (splitVal y (p i) true) (splitVal y (r i) true)) +
        ((2 - 2 * y) * w i) *
        binEntropy₂ (sawinDepArg (splitVal y (p i) false) (splitVal y (r i) false)) =
        w i * ((2 * y - 1) *
          binEntropy₂ (sawinDepArg (splitVal y (p i) true) (splitVal y (r i) true)) +
          (2 - 2 * y) *
          binEntropy₂ (sawinDepArg (splitVal y (p i) false) (splitVal y (r i) false))) := by
      ring
    rw [hrw]
    exact mul_le_mul_of_nonneg_left hpt (hw₀ i)
  exact ⟨hw'₀, hw'₁, hp'_mem, hr'_mem, hmarg', hexp', hdep_le⟩

/-- Iterative support reduction (`subsec:reduction`): for `0 ≤ α < 1` with
`(1 - α)⁻¹ ≤ 1044 / 1000` and expectation at most `0.39`, any finite distribution `(w, p, r)` on
`[0, 1]` admits a finite distribution `(w', p', r')` supported in `[0, 1/2] ∪ {1}` with the same
expectation and no larger `discreteSawinGap`. -/
theorem reduction_to_no_half_one {ι : Type*} [Fintype ι] {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hαw : (1 - α)⁻¹ ≤ 1044 / 1000)
    (w p r : ι → ℝ)
    (hw₀ : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (hr : ∀ i, r i ∈ Set.Icc (0 : ℝ) 1)
    (hmarg : ∀ x : ℝ, (Finset.univ.filter fun i ↦ p i = x).sum w =
      (Finset.univ.filter fun i ↦ r i = x).sum w)
    (hc : ∑ i, w i * p i ≤ 39 / 100) :
    ∃ (n : ℕ) (w' p' r' : Fin n → ℝ),
      (∀ j, 0 ≤ w' j) ∧ (∑ j, w' j = 1) ∧
      (∀ j, p' j ∈ Set.Icc (0 : ℝ) (1 / 2) ∪ {1}) ∧
      (∀ j, r' j ∈ Set.Icc (0 : ℝ) (1 / 2) ∪ {1}) ∧
      (∀ x : ℝ, (Finset.univ.filter fun j ↦ p' j = x).sum w' =
        (Finset.univ.filter fun j ↦ r' j = x).sum w') ∧
      (∑ j, w' j * p' j = ∑ i, w i * p i) ∧
      discreteSawinGap α w' p' r' ≤ discreteSawinGap α w p r := by
  classical
  have h1α : 0 < 1 - α := sub_pos.2 hα₁
  let e := Fintype.equivFin ι
  suffices hfin : ∀ (k : ℕ) {m : ℕ} (w₀ p₀ r₀ : Fin m → ℝ),
      (∀ i, 0 ≤ w₀ i) → (∑ i, w₀ i = 1) →
      (∀ i, p₀ i ∈ Set.Icc (0 : ℝ) 1) → (∀ i, r₀ i ∈ Set.Icc (0 : ℝ) 1) →
      (∀ x : ℝ, (Finset.univ.filter fun i ↦ p₀ i = x).sum w₀ =
        (Finset.univ.filter fun i ↦ r₀ i = x).sum w₀) →
      (∑ i, w₀ i * p₀ i ≤ 39 / 100) →
      ((Finset.univ.image p₀).filter fun x ↦
        1 / 2 < x ∧ x < 1 ∧ 0 < (Finset.univ.filter fun i ↦ p₀ i = x).sum w₀).card ≤ k →
      ∃ (n : ℕ) (w' p' r' : Fin n → ℝ),
        (∀ j, 0 ≤ w' j) ∧ (∑ j, w' j = 1) ∧
        (∀ j, p' j ∈ Set.Icc (0 : ℝ) (1 / 2) ∪ {1}) ∧
        (∀ j, r' j ∈ Set.Icc (0 : ℝ) (1 / 2) ∪ {1}) ∧
        (∀ x : ℝ, (Finset.univ.filter fun j ↦ p' j = x).sum w' =
          (Finset.univ.filter fun j ↦ r' j = x).sum w') ∧
        (∑ j, w' j * p' j = ∑ i, w₀ i * p₀ i) ∧
        discreteSawinGap α w' p' r' ≤ discreteSawinGap α w₀ p₀ r₀ by
    let w₀ : Fin (Fintype.card ι) → ℝ := w ∘ e.symm
    let p₀ : Fin (Fintype.card ι) → ℝ := p ∘ e.symm
    let r₀ : Fin (Fintype.card ι) → ℝ := r ∘ e.symm
    have hsum_eq : ∀ f : ι → ℝ, (∑ i, f (e.symm i)) = ∑ i, f i := fun f ↦ e.symm.sum_comp f
    have hfilt_eq : ∀ (q : ι → ℝ) (x : ℝ),
        (Finset.univ.filter fun i ↦ (q ∘ e.symm) i = x).sum w₀ =
          (Finset.univ.filter fun i ↦ q i = x).sum w := by
      intro q x
      rw [Finset.sum_filter, Finset.sum_filter]
      exact e.symm.sum_comp (fun i ↦ if q i = x then w i else 0)
    have hexp_eq : (∑ i, w₀ i * p₀ i) = ∑ i, w i * p i :=
      e.symm.sum_comp (fun i ↦ w i * p i)
    have hgap_eq : discreteSawinGap α w₀ p₀ r₀ = discreteSawinGap α w p r := by
      rw [discreteSawinGap_def, discreteSawinGap_def]
      congr 1
      · congr 1
        · congr 1
          have h1 : (∑ i, ∑ j, w₀ i * w₀ j * binEntropy₂ (sawinIndepArg (p₀ i) (p₀ j))) =
              ∑ i, (∑ j, w (e.symm i) * w j *
                binEntropy₂ (sawinIndepArg (p (e.symm i)) (p j))) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            exact e.symm.sum_comp
              (fun j ↦ w (e.symm i) * w j * binEntropy₂ (sawinIndepArg (p (e.symm i)) (p j)))
          rw [h1]
          exact e.symm.sum_comp
            (fun i ↦ ∑ j, w i * w j * binEntropy₂ (sawinIndepArg (p i) (p j)))
        · congr 1
          exact e.symm.sum_comp (fun i ↦ w i * binEntropy₂ (sawinDepArg (p i) (r i)))
      · exact e.symm.sum_comp (fun i ↦ w i * binEntropy₂ (p i))
    obtain ⟨n, w', p', r', hw'₀, hw'₁, hp', hr', hmarg', hexp', hgap'⟩ :=
      hfin _ w₀ p₀ r₀ (fun i ↦ hw₀ _) ((hsum_eq w).trans hw₁)
        (fun i ↦ hp _) (fun i ↦ hr _)
        (fun x ↦ by dsimp only [p₀, r₀]; rw [hfilt_eq p x, hfilt_eq r x, hmarg x])
        (hexp_eq.le.trans hc) le_rfl
    exact ⟨n, w', p', r', hw'₀, hw'₁, hp', hr', hmarg', hexp'.trans hexp_eq,
      hgap'.trans_eq hgap_eq⟩
  intro k
  induction k with
  | zero =>
    intro m w₀ p₀ r₀ hw₀_nn hw₀_sum hp₀ hr₀ hmarg₀ hc₀ hcard
    have hempty : ((Finset.univ.image p₀).filter fun x ↦
        1 / 2 < x ∧ x < 1 ∧ 0 < (Finset.univ.filter fun i ↦ p₀ i = x).sum w₀) = ∅ :=
      Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hcard)
    let p' : Fin m → ℝ := fun i ↦ if w₀ i = 0 then 0 else p₀ i
    let r' : Fin m → ℝ := fun i ↦ if w₀ i = 0 then 0 else r₀ i
    have hp_no_mid : ∀ i, w₀ i ≠ 0 → p₀ i ∈ Set.Icc (0 : ℝ) (1 / 2) ∪ {1} := by
      intro i hwi
      have hw_pos : 0 < w₀ i := (hw₀_nn i).lt_of_ne (Ne.symm hwi)
      rcases le_or_gt (p₀ i) (1 / 2) with hle | hgt
      · exact Or.inl ⟨(hp₀ i).1, hle⟩
      · rcases eq_or_lt_of_le (hp₀ i).2 with heq | hlt
        · exact Or.inr heq
        · exfalso
          have hsum_pos : 0 < (Finset.univ.filter fun j ↦ p₀ j = p₀ i).sum w₀ := by
            have hmem : i ∈ Finset.univ.filter (fun j ↦ p₀ j = p₀ i) := by simp
            exact lt_of_lt_of_le hw_pos
              (Finset.single_le_sum (fun j _ ↦ hw₀_nn j) hmem)
          have hmem_filt : p₀ i ∈ ((Finset.univ.image p₀).filter fun x ↦
              1 / 2 < x ∧ x < 1 ∧ 0 < (Finset.univ.filter fun j ↦ p₀ j = x).sum w₀) := by
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_image_of_mem p₀ (Finset.mem_univ i), hgt, hlt, hsum_pos⟩
          rw [hempty] at hmem_filt
          exact Finset.notMem_empty _ hmem_filt
    have hr_no_mid : ∀ i, w₀ i ≠ 0 → r₀ i ∈ Set.Icc (0 : ℝ) (1 / 2) ∪ {1} := by
      intro i hwi
      have hw_pos : 0 < w₀ i := (hw₀_nn i).lt_of_ne (Ne.symm hwi)
      rcases le_or_gt (r₀ i) (1 / 2) with hle | hgt
      · exact Or.inl ⟨(hr₀ i).1, hle⟩
      · rcases eq_or_lt_of_le (hr₀ i).2 with heq | hlt
        · exact Or.inr heq
        · exfalso
          have hr_pos : 0 < (Finset.univ.filter fun j ↦ r₀ j = r₀ i).sum w₀ :=
            lt_of_lt_of_le hw_pos (Finset.single_le_sum (fun j _ ↦ hw₀_nn j) (by simp))
          rw [← hmarg₀ (r₀ i)] at hr_pos
          obtain ⟨j, hj, _⟩ := Finset.exists_lt_of_sum_lt
            (by simpa using hr_pos : ∑ x ∈ Finset.univ.filter (fun j ↦ p₀ j = r₀ i), (0 : ℝ) < _)
          have hjp : p₀ j = r₀ i := (Finset.mem_filter.1 hj).2
          have hmem_filt : r₀ i ∈ ((Finset.univ.image p₀).filter fun x ↦
              1 / 2 < x ∧ x < 1 ∧ 0 < (Finset.univ.filter fun l ↦ p₀ l = x).sum w₀) := by
            rw [Finset.mem_filter]
            exact ⟨hjp ▸ Finset.mem_image_of_mem p₀ (Finset.mem_univ j), hgt, hlt, hr_pos⟩
          rw [hempty] at hmem_filt
          exact Finset.notMem_empty _ hmem_filt
    refine ⟨m, w₀, p', r', hw₀_nn, hw₀_sum, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; dsimp only [p']; split_ifs with h
      · exact Or.inl (by norm_num)
      · exact hp_no_mid i h
    · intro i; dsimp only [r']; split_ifs with h
      · exact Or.inl (by norm_num)
      · exact hr_no_mid i h
    · intro x
      have hp_eq : (Finset.univ.filter fun j ↦ p' j = x).sum w₀ =
          (Finset.univ.filter fun j ↦ p₀ j = x).sum w₀ := by
        rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : w₀ j = 0 <;> simp [p', hj]
      have hr_eq : (Finset.univ.filter fun j ↦ r' j = x).sum w₀ =
          (Finset.univ.filter fun j ↦ r₀ j = x).sum w₀ := by
        rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : w₀ j = 0 <;> simp [r', hj]
      rw [hp_eq, hr_eq, hmarg₀ x]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : w₀ i = 0 <;> simp [p', hi]
    · refine le_of_eq ?_
      rw [discreteSawinGap_def, discreteSawinGap_def]
      congr 1
      · congr 1
        · congr 1
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hi : w₀ i = 0 <;> by_cases hj : w₀ j = 0 <;> simp [p', hi, hj]
        · congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hi : w₀ i = 0 <;> simp [p', r', hi]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : w₀ i = 0 <;> simp [p', hi]
  | succ k ih =>
    intro m w₀ p₀ r₀ hw₀_nn hw₀_sum hp₀ hr₀ hmarg₀ hc₀ hcard
    let S := (Finset.univ.image p₀).filter fun x ↦
      1 / 2 < x ∧ x < 1 ∧ 0 < (Finset.univ.filter fun i ↦ p₀ i = x).sum w₀
    rcases S.eq_empty_or_nonempty with hS_emp | ⟨y, hyS⟩
    · refine ih w₀ p₀ r₀ hw₀_nn hw₀_sum hp₀ hr₀ hmarg₀ hc₀ ?_
      change S.card ≤ k
      rw [hS_emp]
      exact Nat.zero_le k
    · obtain ⟨_, hy₀, hy₁, hm_pos⟩ := Finset.mem_filter.1 hyS
      obtain ⟨_, _, hind_lt⟩ := lem_red1_finite hw₀_nn hw₀_sum hp₀ hc₀ hy₀ hy₁ hm_pos hαw
      obtain ⟨hw₁_nn, hw₁_sum, hp₁_mem, hr₁_mem, hmarg₁, hexp₁, hdep_le⟩ :=
        lem_red_part2_finite hw₀_nn hw₀_sum hp₀ hr₀ hmarg₀ hy₀ hy₁
      let w₁ : Fin m × Bool → ℝ := fun jb ↦ splitFactor y jb.2 * w₀ jb.1
      let p₁ : Fin m × Bool → ℝ := fun jb ↦ splitVal y (p₀ jb.1) jb.2
      let r₁ : Fin m × Bool → ℝ := fun jb ↦ splitVal y (r₀ jb.1) jb.2
      have hgap₁ : discreteSawinGap α w₁ p₁ r₁ ≤ discreteSawinGap α w₀ p₀ r₀ := by
        rw [discreteSawinGap_def, discreteSawinGap_def]
        have hmul := mul_lt_mul_of_pos_left hind_lt h1α
        have hinv : (1 - α) * (1 - α)⁻¹ = 1 := mul_inv_cancel₀ h1α.ne'
        have hind_part : (1 - α) *
            (∑ jb₁, ∑ jb₂, w₁ jb₁ * w₁ jb₂ * binEntropy₂ (sawinIndepArg (p₁ jb₁) (p₁ jb₂))) -
            (∑ jb, w₁ jb * binEntropy₂ (p₁ jb)) <
            (1 - α) *
            (∑ i, ∑ j, w₀ i * w₀ j * binEntropy₂ (sawinIndepArg (p₀ i) (p₀ j))) -
            (∑ i, w₀ i * binEntropy₂ (p₀ i)) := by
          have hrw1 : (1 - α) * ((1 - α)⁻¹ * (∑ i, w₀ i * binEntropy₂ (p₀ i)) -
              (∑ i, ∑ j, w₀ i * w₀ j * binEntropy₂ (sawinIndepArg (p₀ i) (p₀ j)))) =
              (∑ i, w₀ i * binEntropy₂ (p₀ i)) -
              (1 - α) * (∑ i, ∑ j, w₀ i * w₀ j * binEntropy₂ (sawinIndepArg (p₀ i) (p₀ j))) := by
            rw [mul_sub, ← mul_assoc, hinv, one_mul]
          have hrw2 : (1 - α) * ((1 - α)⁻¹ * (∑ jb, w₁ jb * binEntropy₂ (p₁ jb)) -
              (∑ jb₁, ∑ jb₂, w₁ jb₁ * w₁ jb₂ * binEntropy₂ (sawinIndepArg (p₁ jb₁) (p₁ jb₂)))) =
              (∑ jb, w₁ jb * binEntropy₂ (p₁ jb)) -
              (1 - α) * (∑ jb₁, ∑ jb₂, w₁ jb₁ * w₁ jb₂ *
                binEntropy₂ (sawinIndepArg (p₁ jb₁) (p₁ jb₂))) := by
            rw [mul_sub, ← mul_assoc, hinv, one_mul]
          dsimp only [w₁, p₁] at hrw2 ⊢
          rw [hrw1, hrw2] at hmul
          linarith
        have hdep_part : α * (∑ jb, w₁ jb * binEntropy₂ (sawinDepArg (p₁ jb) (r₁ jb))) ≤
            α * (∑ i, w₀ i * binEntropy₂ (sawinDepArg (p₀ i) (r₀ i))) :=
          mul_le_mul_of_nonneg_left hdep_le hα₀
        linarith
      let e₁ := Fintype.equivFin (Fin m × Bool)
      let w₂ := w₁ ∘ e₁.symm
      let p₂ := p₁ ∘ e₁.symm
      let r₂ := r₁ ∘ e₁.symm
      have hfilt₂ : ∀ (q : Fin m × Bool → ℝ) (x : ℝ),
          (Finset.univ.filter fun i ↦ (q ∘ e₁.symm) i = x).sum w₂ =
            (Finset.univ.filter fun jb ↦ q jb = x).sum w₁ := by
        intro q x
        rw [Finset.sum_filter, Finset.sum_filter]
        exact e₁.symm.sum_comp (fun jb ↦ if q jb = x then w₁ jb else 0)
      have hS₂_sub : ((Finset.univ.image p₂).filter fun x ↦
          1 / 2 < x ∧ x < 1 ∧ 0 < (Finset.univ.filter fun i ↦ p₂ i = x).sum w₂) ⊆
          S.erase y := by
        intro x hx
        rw [Finset.mem_filter] at hx
        obtain ⟨_, hx₀, hx₁, hx_pos⟩ := hx
        dsimp only [p₂] at hx_pos
        rw [hfilt₂ p₁ x] at hx_pos
        have hxy : x ≠ y := by
          intro hxy_eq
          subst hxy_eq
          have hzero : (Finset.univ.filter fun jb ↦ p₁ jb = x).sum w₁ = 0 := by
            refine Finset.sum_eq_zero fun jb hjb ↦ ?_
            have hpjb : p₁ jb = x := (Finset.mem_filter.1 hjb).2
            rcases jb with ⟨i, (_ | _)⟩ <;> by_cases hpi : p₀ i = x
            · simp only [p₁, splitVal, hpi, ite_true, ite_false, Bool.false_eq_true] at hpjb
              linarith
            · simp only [p₁, splitVal, hpi, ite_false] at hpjb
            · simp only [p₁, splitVal, hpi, ite_true] at hpjb
              linarith
            · simp only [p₁, splitVal, hpi, ite_false] at hpjb
          linarith
        have hx_old_pos : 0 < (Finset.univ.filter fun i ↦ p₀ i = x).sum w₀ := by
          have heq_x : (Finset.univ.filter fun jb ↦ p₁ jb = x).sum w₁ =
              (Finset.univ.filter fun i ↦ p₀ i = x).sum w₀ := by
            let ind : ℝ → ℝ := fun z ↦ if z = x then 1 else 0
            have h1 : (Finset.univ.filter fun jb ↦ p₁ jb = x).sum w₁ =
                ∑ jb, w₁ jb * ind (p₁ jb) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun jb _ ↦ ?_
              dsimp only [w₁]
              by_cases hp : p₁ jb = x <;> simp [ind, hp]
            have h2 : (Finset.univ.filter fun i ↦ p₀ i = x).sum w₀ =
                ∑ i, w₀ i * ind (p₀ i) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              by_cases hp : p₀ i = x <;> simp [ind, hp]
            rw [h1, h2, sum_split_linear y w₀ p₀ ind]
            have hi1 : ind 1 = 0 := ite_eq_right_iff.2 fun h ↦ absurd h hx₁.ne'
            have hi2 : ind (1 / 2) = 0 := ite_eq_right_iff.2 fun h ↦ absurd h hx₀.ne
            have hiy : ind y = 0 := ite_eq_right_iff.2 fun h ↦ absurd h hxy.symm
            rw [hi1, hi2, hiy]
            ring
          rwa [← heq_x]
        obtain ⟨i, hi, _⟩ := Finset.exists_lt_of_sum_lt
          (by simpa using hx_old_pos : ∑ j ∈ Finset.univ.filter (fun i ↦ p₀ i = x), (0 : ℝ) < _)
        have hip : p₀ i = x := (Finset.mem_filter.1 hi).2
        exact Finset.mem_erase.2 ⟨hxy, Finset.mem_filter.2
          ⟨hip ▸ Finset.mem_image_of_mem p₀ (Finset.mem_univ i), hx₀, hx₁, hx_old_pos⟩⟩
      have hcard₂ : ((Finset.univ.image p₂).filter fun x ↦
          1 / 2 < x ∧ x < 1 ∧ 0 < (Finset.univ.filter fun i ↦ p₂ i = x).sum w₂).card ≤ k := by
        have hc1 := Finset.card_le_card hS₂_sub
        have hc2 : (S.erase y).card + 1 = S.card := Finset.card_erase_add_one hyS
        have hc3 : S.card ≤ k + 1 := hcard
        omega
      have hexp₂ : ∑ i, w₂ i * p₂ i = ∑ i, w₀ i * p₀ i :=
        (e₁.symm.sum_comp (fun jb ↦ w₁ jb * p₁ jb)).trans hexp₁
      have hgap₂ : discreteSawinGap α w₂ p₂ r₂ = discreteSawinGap α w₁ p₁ r₁ := by
        rw [discreteSawinGap_def, discreteSawinGap_def]
        congr 1
        · congr 1
          · congr 1
            have h1 : (∑ i, ∑ j, w₂ i * w₂ j * binEntropy₂ (sawinIndepArg (p₂ i) (p₂ j))) =
                ∑ i, (∑ jb, w₁ (e₁.symm i) * w₁ jb *
                  binEntropy₂ (sawinIndepArg (p₁ (e₁.symm i)) (p₁ jb))) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              exact e₁.symm.sum_comp (fun jb ↦ w₁ (e₁.symm i) * w₁ jb *
                binEntropy₂ (sawinIndepArg (p₁ (e₁.symm i)) (p₁ jb)))
            rw [h1]
            exact e₁.symm.sum_comp (fun jb₁ ↦ ∑ jb₂, w₁ jb₁ * w₁ jb₂ *
              binEntropy₂ (sawinIndepArg (p₁ jb₁) (p₁ jb₂)))
          · congr 1
            exact e₁.symm.sum_comp (fun jb ↦ w₁ jb * binEntropy₂ (sawinDepArg (p₁ jb) (r₁ jb)))
        · exact e₁.symm.sum_comp (fun jb ↦ w₁ jb * binEntropy₂ (p₁ jb))
      obtain ⟨n, w', p', r', hw'₀, hw'₁, hp', hr', hmarg', hexp', hgap'⟩ :=
        ih w₂ p₂ r₂ (fun i ↦ hw₁_nn _) (by simpa [w₂] using (e₁.symm.sum_comp w₁).trans hw₁_sum)
          (fun i ↦ hp₁_mem _) (fun i ↦ hr₁_mem _)
          (fun x ↦ by dsimp only [p₂, r₂]; rw [hfilt₂ p₁ x, hfilt₂ r₁ x, hmarg₁ x])
          (hexp₂.le.trans hc₀) hcard₂
      exact ⟨n, w', p', r', hw'₀, hw'₁, hp', hr', hmarg', hexp'.trans hexp₂,
        hgap'.trans (hgap₂.le.trans hgap₁)⟩

end RedPart2

section QuantileCoupling

/-- Clamped binary entropy `x ↦ h(min(x, 1/2))` from the submodularity claim in Section 3.2. -/
noncomputable def minHalfBinEntropy (x : ℝ) : ℝ :=
  binEntropy₂ (min x (1 / 2))

theorem minHalfBinEntropy_def (x : ℝ) :
    minHalfBinEntropy x = binEntropy₂ (min x (1 / 2)) := by
  unfold minHalfBinEntropy; rfl

@[fun_prop] theorem minHalfBinEntropy_continuous : Continuous minHalfBinEntropy := by
  rw [show minHalfBinEntropy = fun x ↦ binEntropy₂ (min x (1 / 2)) from
    funext minHalfBinEntropy_def]
  fun_prop

theorem minHalfBinEntropy_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ minHalfBinEntropy x := by
  rw [minHalfBinEntropy_def]
  exact binEntropy₂_nonneg (le_min hx (by norm_num)) ((min_le_right _ _).trans (by norm_num))

theorem minHalfBinEntropy_monoOn : MonotoneOn minHalfBinEntropy (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [minHalfBinEntropy_def, minHalfBinEntropy_def]
  refine binEntropy₂_monoOn ?_ ?_ (min_le_min_right (1 / 2) hxy)
  · exact ⟨le_min hx (by norm_num), (min_le_right _ _).trans (by norm_num)⟩
  · exact ⟨le_min hy (by norm_num), (min_le_right _ _).trans (by norm_num)⟩

theorem minHalfBinEntropy_strictMonoOn :
    StrictMonoOn minHalfBinEntropy (Set.Icc 0 (1 / 2)) := by
  intro x hx y hy hxy
  rw [minHalfBinEntropy_def, minHalfBinEntropy_def, min_eq_left hx.2, min_eq_left hy.2]
  exact binEntropy₂_strictMonoOn ⟨hx.1, by linarith [hx.2]⟩ ⟨hy.1, by linarith [hy.2]⟩ hxy

/-- Concavity of `x ↦ h(min(x, 1/2))` on `[0, 1]` (`Claim`, part 1). -/
theorem minHalfBinEntropy_concaveOn : ConcaveOn ℝ (Set.Icc 0 1) minHalfBinEntropy := by
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [minHalfBinEntropy_def, smul_eq_mul]
  have h1 : a * binEntropy₂ (min x (1 / 2)) + b * binEntropy₂ (min y (1 / 2)) ≤
      binEntropy₂ (a * min x (1 / 2) + b * min y (1 / 2)) := by
    have hc := concave_binEntropy₂.2
      (x := min x (1 / 2)) (y := min y (1 / 2))
      ⟨le_min hx.1 (by norm_num), (min_le_right _ _).trans (by norm_num)⟩
      ⟨le_min hy.1 (by norm_num), (min_le_right _ _).trans (by norm_num)⟩ ha hb hab
    simpa only [smul_eq_mul] using hc
  have hle_min : a * min x (1 / 2) + b * min y (1 / 2) ≤ min (a * x + b * y) (1 / 2) := by
    refine le_min ?_ ?_
    · exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hb)
    · calc a * min x (1 / 2) + b * min y (1 / 2)
          ≤ a * (1 / 2) + b * (1 / 2) :=
            add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) ha)
              (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)
        _ = 1 / 2 := by linear_combination (1 / 2 : ℝ) * hab
  have h2 : binEntropy₂ (a * min x (1 / 2) + b * min y (1 / 2)) ≤
      binEntropy₂ (min (a * x + b * y) (1 / 2)) := by
    refine binEntropy₂_monoOn ?_ ?_ hle_min
    · have hmin_x : 0 ≤ min x (1 / 2) := le_min hx.1 (by norm_num)
      have hmin_y : 0 ≤ min y (1 / 2) := le_min hy.1 (by norm_num)
      exact ⟨by positivity, hle_min.trans ((min_le_right _ _).trans (by norm_num))⟩
    · have haxy : 0 ≤ a * x + b * y := add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1)
      exact ⟨le_min haxy (by norm_num), (min_le_right _ _).trans (by norm_num)⟩
  exact h1.trans h2

/-- Karamata submodularity inequality `g(x + y') + g(x' + y) ≤ g(x + y) + g(x' + y')` for
`0 ≤ x ≤ x' ≤ 1/2` and `0 ≤ y' ≤ y ≤ 1/2` (`Claim`, part 2). -/
theorem minHalfBinEntropy_submodular_swap {x x' y y' : ℝ}
    (hx₀ : 0 ≤ x) (hxx' : x ≤ x') (hx'₁ : x' ≤ 1 / 2)
    (hy'₀ : 0 ≤ y') (hy'y : y' ≤ y) (hy₁ : y ≤ 1 / 2) :
    minHalfBinEntropy (x + y') + minHalfBinEntropy (x' + y) ≤
      minHalfBinEntropy (x + y) + minHalfBinEntropy (x' + y') := by
  have hmaj : TauCeti.MajorizedBy ![x + y, x' + y'] ![x + y', x' + y] := by
    rw [TauCeti.majorizedBy_fin2_iff]
    refine ⟨?_, by ring⟩
    have hm1 : min (x + y') (x' + y) = x + y' := min_eq_left (add_le_add hxx' hy'y)
    rw [hm1]
    exact le_min (by linarith) (by linarith)
  have hmem : ∀ i : Fin 2, (![x + y', x' + y] : Fin 2 → ℝ) i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i
    fin_cases i <;> simp <;> constructor <;> linarith
  have hsum := hmaj.sum_comp_ge_of_concaveOn minHalfBinEntropy_concaveOn hmem
  simpa [Fin.sum_univ_two] using hsum

end QuantileCoupling

end Papers.arxiv_2212_12500
