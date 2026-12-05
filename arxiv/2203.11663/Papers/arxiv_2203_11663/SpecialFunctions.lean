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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Special Functions for Planar Homogeneous Alt-Phillips Profiles

This module constructs and analyzes the one-dimensional special functions governing homogeneous
planar solutions of the Alt-Phillips equation with negative powers, following Serena Dipierro,
Aram Karakhanyan, and Enrico Valdinoci, *Classification of global solutions of a free boundary
problem in the plane* (`arXiv:2203.11663`).

For `0 < a`, `a ≠ 1`, and `m : ℝ` satisfying `1 < a → 0 ≤ m`, we formalize the auxiliary potential
`ψ(y) = 1 + m y^{2(1 - a)} - y^2` and its unique positive root `y_* > 0` with `ψ'(y_*) < 0`, the
improper integral `Ψ(y) = ∫_0^y (ψ(Y))^{-1/2} dY` and finite positive half-period `t_* = Ψ(y_*)`,
the symmetric `C^2` inverse profile `Υ : [0, 2 t_*] → [0, y_*]` and its autonomous second-order
ODE, and the closed-form evaluations for `m = 0` and `a = 1 / 2`.

## Main declarations

In `namespace Papers.arxiv_2203_11663`:
* `psi`, `hasDerivAt_psi`, `deriv_psi`, `yStar`, `yStar_pos`, `psi_yStar_eq_zero`,
  `psi_pos_of_mem_Ioo`, `psi_neg_of_gt`, `psi_eq_zero_iff_eq_yStar`, `deriv_psi_yStar_lt_zero`.
* `bigPsi`, `tStar`, `intervalIntegrable_inv_sqrt_psi`, `continuousOn_bigPsi`,
  `strictMonoOn_bigPsi`, `tStar_pos`, `hasDerivAt_bigPsi`, `bijOn_bigPsi`,
  `tendsto_bigPsi_yStar`.
* `upsilon`, `bigPsi_upsilon`, `upsilon_bigPsi`, `upsilon_symm`, `continuousOn_upsilon`,
  `contDiffOn_upsilon`, `deriv_upsilon_of_lt_tStar`, `deriv_upsilon_tStar`,
  `deriv_upsilon_of_gt_tStar`, `sq_deriv_upsilon`, `deriv_deriv_upsilon`, `upsilon_ode`.
* `yStar_zero`, `tStar_zero`, `exists_admissible_m_upsilon`,
  `not_forall_Icc_two_tStar_eq_bigPsi`, `upsilon_zero_eq_sin`, `yStar_one_half`, `tStar_one_half`,
  `upsilon_one_half`.

## Source correspondence

* Section 4, Eqs.  and
  , Lemma 4.1, and Lemma 4.2: `psi`, `yStar`, `deriv_psi_yStar_lt_zero`, `bigPsi`, `tStar`,
  `intervalIntegrable_inv_sqrt_psi`, `tendsto_bigPsi_yStar`.
* Section 5, Proposition 5.1, Lemma 5.2, and Corollary 5.3: `upsilon`,
  `contDiffOn_upsilon`, `upsilon_ode`, `yStar_zero`, `tStar_zero`, `exists_admissible_m_upsilon`,
  `not_forall_Icc_two_tStar_eq_bigPsi`.
* Section 6, Proposition 6.1 (, `m = 0` and `a = 1 / 2`,
  Eq. ): `upsilon_zero_eq_sin`, `yStar_one_half`, `tStar_one_half`,
  `upsilon_one_half`.

## Formalization Notes

* In Corollary 5.3, the displayed integral relation
  `t = ∫_0^{Υ(t)} (1 + m Y^{2(1 - a)} - Y^2)^{-1/2} dY` is written for all `t ∈ [0, 2 t_*]`.
  Since `Υ(2 t_* - t) = Υ(t)` with `Υ(2 t_*) = 0` and `t_* > 0`, the integral equals `t` on
  `[0, t_*]` and `2 t_* - t` on `[t_*, 2 t_*]`. Both the disproof on `[0, 2 t_*]`
  (`not_forall_Icc_two_tStar_eq_bigPsi`) and the piecewise identity
  (`exists_admissible_m_upsilon`) are proved below.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2203_11663

/-! ### Section 4: Auxiliary Potential `ψ` and Positive Root `y_*` -/

/-- Auxiliary potential `ψ(y) = 1 + m y^{2(1 - a)} - y^2` of the angular Alt-Phillips ODE. -/
noncomputable def psi (a m y : ℝ) : ℝ := 1 + m * y ^ (2 * (1 - a)) - y ^ 2
/-- Definitional unfolding of `psi`. -/
theorem psi_def (a m y : ℝ) : psi a m y = 1 + m * y ^ (2 * (1 - a)) - y ^ 2 := by rfl

@[simp] theorem psi_zero_param (a y : ℝ) : psi a 0 y = 1 - y ^ 2 := by simp [psi]

/-- Derivative formula `ψ'(y) = 2(1 - a) m y^{1 - 2a} - 2y` for `y > 0`. -/
theorem hasDerivAt_psi {a m y : ℝ} (hy : 0 < y) :
    HasDerivAt (psi a m) (2 * (1 - a) * m * y ^ (1 - 2 * a) - 2 * y) y := by
  have hrpow : HasDerivAt (fun z : ℝ ↦ z ^ (2 * (1 - a)))
      (2 * (1 - a) * y ^ (2 * (1 - a) - 1)) y := by
    simpa using (Real.hasDerivAt_rpow_const (p := 2 * (1 - a)) (Or.inl hy.ne'))
  have hsq : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
  refine (((hrpow.const_mul m).const_add 1).fun_sub hsq).congr_deriv ?_
  rw [show 2 * (1 - a) - 1 = 1 - 2 * a by ring]; ring

/-- Pointwise derivative of `psi a m` on `(0, ∞)`. -/
theorem deriv_psi {a m y : ℝ} (hy : 0 < y) :
    deriv (psi a m) y = 2 * (1 - a) * m * y ^ (1 - 2 * a) - 2 * y := (hasDerivAt_psi hy).deriv

private lemma continuousOn_psi_Ioi (a m : ℝ) : ContinuousOn (psi a m) (Ioi 0) :=
  fun _ hy ↦ (hasDerivAt_psi hy).continuousAt.continuousWithinAt

private lemma deriv_psi_factored {a m y : ℝ} (hy : 0 < y) :
    deriv (psi a m) y = 2 * y ^ (1 - 2 * a) * ((1 - a) * m - y ^ (2 * a)) := by
  rw [deriv_psi hy]
  have hy_split : y ^ (1 - 2 * a) * y ^ (2 * a) = y := by
    rw [← Real.rpow_add hy, show 1 - 2 * a + 2 * a = (1 : ℝ) by ring, Real.rpow_one]
  linear_combination 2 * hy_split

private lemma exists_root_psi {a m : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hm : 1 < a → 0 ≤ m) :
    ∃ y₀ > 0, psi a m y₀ = 0 ∧ (∀ y ∈ Ioo 0 y₀, 0 < psi a m y) ∧
      (∀ y, y₀ < y → psi a m y < 0) ∧ deriv (psi a m) y₀ < 0 := by
  by_cases hcoef : (1 - a) * m ≤ 0
  · have hderiv_neg : ∀ y > 0, deriv (psi a m) y < 0 := fun y hy ↦ by
      rw [deriv_psi_factored hy]
      exact mul_neg_of_pos_of_neg (by positivity) (by linarith [Real.rpow_pos_of_pos hy (2 * a)])
    have hanti : StrictAntiOn (psi a m) (Ioi 0) :=
      strictAntiOn_of_deriv_neg (convex_Ioi 0) (continuousOn_psi_Ioi a m)
        (by simpa [interior_Ioi] using fun y hy ↦ hderiv_neg y hy)
    have hex_pos : ∃ u > 0, 0 < psi a m u := by
      rcases lt_trichotomy a 1 with ha_lt | rfl | ha_gt
      · have hexp : 0 < 2 * (1 - a) := by linarith
        have hcont0 : ContinuousAt (psi a m) 0 :=
          (((Real.continuousAt_rpow_const 0 _ (Or.inr hexp.le)).const_mul m).const_add 1).sub
            (continuous_pow 2).continuousAt
        have hval0 : psi a m 0 = 1 := by simp [psi, Real.zero_rpow hexp.ne']
        rcases Metric.eventually_nhds_iff.mp
            (hcont0.eventually (hval0 ▸ Ioi_mem_nhds zero_lt_one)) with ⟨δ, hδ, hball⟩
        refine ⟨δ / 2, by positivity, hball ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith
      · exact absurd rfl ha1
      · refine ⟨1 / 2, by norm_num, ?_⟩
        have := mul_nonneg (hm ha_gt) (Real.rpow_nonneg (x := 1 / 2) (by norm_num) (2 * (1 - a)))
        rw [psi_def]; nlinarith
    have hex_neg : ∃ v > 0, psi a m v < 0 := by
      rcases lt_trichotomy a 1 with ha_lt | rfl | ha_gt
      · refine ⟨2, by norm_num, ?_⟩
        have := mul_nonpos_of_nonpos_of_nonneg (nonpos_of_mul_nonpos_right hcoef (by linarith))
          (Real.rpow_nonneg (x := 2) (by norm_num) (2 * (1 - a)))
        rw [psi_def]; nlinarith
      · exact absurd rfl ha1
      · have hm0 : 0 ≤ m := hm ha_gt
        refine ⟨m + 2, by positivity, ?_⟩
        have := Real.rpow_le_one_of_one_le_of_nonpos (x := m + 2) (z := 2 * (1 - a))
          (by linarith) (by linarith)
        rw [psi_def]; nlinarith
    rcases hex_pos, hex_neg with ⟨⟨u, hu0, hpsi_u⟩, ⟨v, hv0, hpsi_v⟩⟩
    have huv : u < v := by
      by_contra! hle
      rcases hle.eq_or_lt with rfl | hlt <;> [linarith; linarith [hanti hv0 hu0 hlt]]
    rcases intermediate_value_Icc' huv.le
        ((continuousOn_psi_Ioi a m).mono ((Icc_subset_Ioi_iff huv.le).mpr hu0))
        ⟨hpsi_v.le, hpsi_u.le⟩ with ⟨y₀, hy₀_mem, hy₀_zero⟩
    have hy₀_pos : 0 < y₀ := lt_of_lt_of_le hu0 hy₀_mem.1
    exact ⟨y₀, hy₀_pos, hy₀_zero, fun y hy ↦ by linarith [hanti hy.1 hy₀_pos hy.2],
      fun y hy ↦ by linarith [hanti hy₀_pos (hy₀_pos.trans hy) hy], hderiv_neg y₀ hy₀_pos⟩
  · push Not at hcoef
    have ha_lt : a < 1 := by
      by_contra! ha_ge
      linarith [mul_nonpos_of_nonpos_of_nonneg (show 1 - a ≤ 0 by linarith)
        (hm (lt_of_le_of_ne ha_ge ha1.symm))]
    have hm_pos : 0 < m := pos_of_mul_pos_right hcoef (by linarith)
    let yc : ℝ := ((1 - a) * m) ^ (1 / (2 * a))
    have hyc_pos : 0 < yc := Real.rpow_pos_of_pos hcoef _
    have hyc_pow : yc ^ (2 * a) = (1 - a) * m := by
      dsimp [yc]; rw [← Real.rpow_mul hcoef.le, div_mul_cancel₀ 1 (by positivity), Real.rpow_one]
    have hpsi_gt_one : ∀ y ∈ Ioc 0 yc, 1 < psi a m y := by
      intro y ⟨hy0, hy_le⟩
      have hypow : y ^ (2 * a) ≤ (1 - a) * m :=
        hyc_pow ▸ Real.rpow_le_rpow hy0.le hy_le (by positivity)
      have hmul := mul_lt_mul_of_pos_right (show y ^ (2 * a) < m by nlinarith)
        (Real.rpow_pos_of_pos hy0 (2 * (1 - a)))
      have hsq : y ^ (2 * a) * y ^ (2 * (1 - a)) = y ^ 2 := by
        rw [← Real.rpow_add hy0, show 2 * a + 2 * (1 - a) = (2 : ℝ) by ring, Real.rpow_two]
      rw [psi_def]; linarith
    have hderiv_neg : ∀ y > yc, deriv (psi a m) y < 0 := fun y hy ↦ by
      have hy0 : 0 < y := hyc_pos.trans hy
      rw [deriv_psi_factored hy0]
      have h2 : (1 - a) * m < y ^ (2 * a) :=
        hyc_pow ▸ Real.rpow_lt_rpow hyc_pos.le hy (by positivity)
      exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
    have hanti : StrictAntiOn (psi a m) (Ici yc) :=
      strictAntiOn_of_deriv_neg (convex_Ici yc)
        ((continuousOn_psi_Ioi a m).mono (Ici_subset_Ioi.mpr hyc_pos))
        (by simpa [interior_Ici] using fun y hy ↦ hderiv_neg y hy)
    let v : ℝ := max (yc + 1) (max 2 ((2 * m) ^ (1 / (2 * a))))
    have hv_gt_yc : yc < v := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hv_ge_two : 2 ≤ v := le_trans (le_max_left _ _) (le_max_right _ _)
    have hv_ge_m : (2 * m) ^ (1 / (2 * a)) ≤ v := le_trans (le_max_right _ _) (le_max_right _ _)
    have hv_pos : 0 < v := hyc_pos.trans hv_gt_yc
    have hpsi_v : psi a m v < 0 := by
      have hv_pow : 2 * m ≤ v ^ (2 * a) := by
        have hb : ((2 * m) ^ (1 / (2 * a))) ^ (2 * a) = 2 * m := by
          rw [← Real.rpow_mul (by positivity), div_mul_cancel₀ 1 (by positivity), Real.rpow_one]
        exact hb ▸ Real.rpow_le_rpow (by positivity) hv_ge_m (by positivity)
      have hsplit : m * v ^ (2 * (1 - a)) = m * v ^ 2 / v ^ (2 * a) := by
        rw [eq_div_iff (by positivity), mul_assoc, ← Real.rpow_add hv_pos,
          show 2 * (1 - a) + 2 * a = (2 : ℝ) by ring, Real.rpow_two]
      have hdiv_le : m * v ^ 2 / v ^ (2 * a) ≤ (1 / 2) * v ^ 2 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      rw [psi_def, hsplit]; nlinarith
    rcases intermediate_value_Icc' hv_gt_yc.le
        ((continuousOn_psi_Ioi a m).mono ((Icc_subset_Ioi_iff hv_gt_yc.le).mpr hyc_pos))
        ⟨hpsi_v.le, (zero_lt_one.trans (hpsi_gt_one yc ⟨hyc_pos, le_rfl⟩)).le⟩ with
      ⟨y₀, hy₀_mem, hy₀_zero⟩
    have hy₀_gt_yc : yc < y₀ := lt_of_le_of_ne hy₀_mem.1 fun h ↦ by
      linarith [h ▸ hy₀_zero, hpsi_gt_one yc ⟨hyc_pos, le_rfl⟩]
    refine ⟨y₀, hyc_pos.trans hy₀_gt_yc, hy₀_zero, fun y ⟨hy0, hy_lt⟩ ↦ ?_,
      fun y hy ↦ by linarith [hanti hy₀_gt_yc.le (hy₀_gt_yc.trans hy).le hy],
      hderiv_neg y₀ hy₀_gt_yc⟩
    by_cases hy_le : y ≤ yc
    · linarith [hpsi_gt_one y ⟨hy0, hy_le⟩]
    · push Not at hy_le; linarith [hanti hy_le.le hy₀_gt_yc.le hy_lt]

/-- Unique positive zero `y_*` of `psi a m`, defined as `inf {y > 0 | ψ(y) ≤ 0}`. -/
noncomputable def yStar (a m : ℝ) : ℝ := sInf {y : ℝ | 0 < y ∧ psi a m y ≤ 0}
/-- Definitional unfolding of `yStar`. -/
theorem yStar_def (a m : ℝ) : yStar a m = sInf {y : ℝ | 0 < y ∧ psi a m y ≤ 0} := by rfl

private lemma yStar_spec {a m : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hm : 1 < a → 0 ≤ m) :
    0 < yStar a m ∧ psi a m (yStar a m) = 0 ∧ (∀ y ∈ Ioo 0 (yStar a m), 0 < psi a m y) ∧
      (∀ y, yStar a m < y → psi a m y < 0) ∧ deriv (psi a m) (yStar a m) < 0 := by
  rcases exists_root_psi ha ha1 hm with ⟨y₀, hy₀_pos, hy₀_zero, hpos, hneg, hderiv⟩
  have hleast : IsLeast {y : ℝ | 0 < y ∧ psi a m y ≤ 0} y₀ :=
    ⟨⟨hy₀_pos, hy₀_zero.le⟩, fun y ⟨hy0, _⟩ ↦ by by_contra! hlt; linarith [hpos y ⟨hy0, hlt⟩]⟩
  rw [show yStar a m = y₀ from hleast.csInf_eq]
  exact ⟨hy₀_pos, hy₀_zero, hpos, hneg, hderiv⟩

/-- Strict positivity `y_* > 0` of the root `yStar a m`. -/
theorem yStar_pos {a m : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hm : 1 < a → 0 ≤ m) : 0 < yStar a m :=
  (yStar_spec ha ha1 hm).1

/-- The root `yStar a m` satisfies `ψ(y_*) = 0`. -/
theorem psi_yStar_eq_zero {a m : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hm : 1 < a → 0 ≤ m) :
    psi a m (yStar a m) = 0 := (yStar_spec ha ha1 hm).2.1

/-- Strict positivity `ψ(y) > 0` on the open interval `(0, y_*)`. -/
theorem psi_pos_of_mem_Ioo {a m : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hm : 1 < a → 0 ≤ m) {y : ℝ}
    (hy : y ∈ Ioo 0 (yStar a m)) : 0 < psi a m y := (yStar_spec ha ha1 hm).2.2.1 y hy

/-- Strict negativity `ψ(y) < 0` on `(y_*, ∞)`. -/
theorem psi_neg_of_gt {a m : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hm : 1 < a → 0 ≤ m) {y : ℝ}
    (hy : yStar a m < y) : psi a m y < 0 := (yStar_spec ha ha1 hm).2.2.2.1 y hy

/-- Uniqueness characterization of `yStar a m` as the sole zero of `psi a m` on `(0, ∞)`. -/
theorem psi_eq_zero_iff_eq_yStar {a m : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hm : 1 < a → 0 ≤ m)
    {y : ℝ} (hy : 0 < y) : psi a m y = 0 ↔ y = yStar a m := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ psi_yStar_eq_zero ha ha1 hm⟩
  rcases lt_trichotomy y (yStar a m) with hlt | rfl | hgt <;>
    [linarith [psi_pos_of_mem_Ioo ha ha1 hm ⟨hy, hlt⟩]; rfl;
     linarith [psi_neg_of_gt ha ha1 hm hgt]]

/-- Nondegeneracy `ψ'(y_*) < 0` of `psi a m` at its positive zero `y_*`. -/
theorem deriv_psi_yStar_lt_zero {a m : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hm : 1 < a → 0 ≤ m) :
    deriv (psi a m) (yStar a m) < 0 := (yStar_spec ha ha1 hm).2.2.2.2

/-! ### Section 4: Improper Integral `Ψ` and Half-Period `t_*` -/

/-- Improper integral `Ψ(y) = ∫_0^y (ψ(Y))^{-1/2} dY`. -/
noncomputable def bigPsi (a m y : ℝ) : ℝ := ∫ Y in (0 : ℝ)..y, 1 / Real.sqrt (psi a m Y)
/-- Definitional unfolding of `bigPsi`. -/
theorem bigPsi_def (a m y : ℝ) :
    bigPsi a m y = ∫ Y in (0 : ℝ)..y, 1 / Real.sqrt (psi a m Y) := by rfl

/-- Half-period `t_* = Ψ(y_*)` of the planar homogeneous Alt-Phillips profile. -/
noncomputable def tStar (a m : ℝ) : ℝ := bigPsi a m (yStar a m)
/-- Definitional unfolding of `tStar`. -/
theorem tStar_def (a m : ℝ) : tStar a m = bigPsi a m (yStar a m) := by rfl

@[simp] theorem bigPsi_zero (a m : ℝ) : bigPsi a m 0 = 0 := by simp [bigPsi]

private lemma continuousAt_inv_sqrt_psi {a m y : ℝ} (ha : 0 < a) (ha1 : a ≠ 1)
    (hm : 1 < a → 0 ≤ m) (hy : y ∈ Ioo 0 (yStar a m)) :
    ContinuousAt (fun Y ↦ 1 / Real.sqrt (psi a m Y)) y :=
  continuousAt_const.div (Real.continuous_sqrt.continuousAt.comp (hasDerivAt_psi hy.1).continuousAt)
    (Real.sqrt_pos.mpr (psi_pos_of_mem_Ioo ha ha1 hm hy)).ne'

/-- Interval integrability of `(ψ(Y))^{-1/2}` on `[0, y]` for every `y ∈ [0, y_*]`. -/
theorem intervalIntegrable_inv_sqrt_psi {a m : ℝ} (ha : 0 < a) (ha1 : a ≠ 1)
    (hm : 1 < a → 0 ≤ m) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ yStar a m) :
    IntervalIntegrable (fun Y ↦ 1 / Real.sqrt (psi a m Y)) volume 0 y := by
  suffices hint_full :
      IntervalIntegrable (fun Y ↦ 1 / Real.sqrt (psi a m Y)) volume 0 (yStar a m) by
    refine hint_full.mono_set ?_
    rw [uIcc_of_le hy0, uIcc_of_le (hy0.trans hy1)]; exact Icc_subset_Icc_right hy1
  let ys := yStar a m
  have hys_pos : 0 < ys := yStar_pos ha ha1 hm
  have hys_zero : psi a m ys = 0 := psi_yStar_eq_zero ha ha1 hm
  let L := -deriv (psi a m) ys
  have hL_pos : 0 < L := neg_pos.mpr (deriv_psi_yStar_lt_zero ha ha1 hm)
  have hslope : Tendsto (slope (psi a m) ys) (𝓝[<] ys) (𝓝 (-L)) := by
    have hd : HasDerivAt (psi a m) (-L) ys := by
      simpa [L, ys, ← deriv_psi hys_pos] using hasDerivAt_psi hys_pos (a := a) (m := m)
    exact hd.tendsto_slope.mono_left (nhdsWithin_mono _ fun _ h ↦ ne_of_lt h)
  have hratio : ∀ᶠ Y in 𝓝[<] ys, L / 2 < psi a m Y / (ys - Y) := by
    filter_upwards [hslope.eventually (gt_mem_nhds (show -L < -(L / 2) by linarith)),
      self_mem_nhdsWithin] with Y hY _
    rw [slope_def_field, hys_zero, sub_zero, ← neg_sub ys Y, div_neg] at hY; linarith
  rcases mem_nhdsLT_iff_exists_Ico_subset.mp hratio with ⟨c₀, hc₀_lt, hc₀_sub⟩
  let c := max (ys / 2) c₀
  have hc_pos : 0 < c := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hc_lt : c < ys := max_lt (by linarith) hc₀_lt
  have hcont_ioo : ContinuousOn (fun Y ↦ 1 / Real.sqrt (psi a m Y)) (Ioo 0 ys) :=
    fun z hz ↦ (continuousAt_inv_sqrt_psi ha ha1 hm hz).continuousWithinAt
  have hint_left : IntervalIntegrable (fun Y ↦ 1 / Real.sqrt (psi a m Y)) volume 0 c := by
    rcases lt_trichotomy a 1 with ha_lt | rfl | ha_gt
    · have hexp : 0 < 2 * (1 - a) := by linarith
      have hcont_psi : ContinuousOn (psi a m) (Icc 0 c) :=
        ((((continuous_id.rpow_const fun _ ↦ Or.inr hexp.le).const_mul m).const_add 1).sub
          (continuous_pow 2)).continuousOn
      refine (continuousOn_const.div (Real.continuous_sqrt.comp_continuousOn hcont_psi)
        fun Y hY ↦ (Real.sqrt_pos.mpr ?_).ne').intervalIntegrable_of_Icc hc_pos.le
      rcases eq_or_lt_of_le hY.1 with rfl | hY_pos
      · simp [psi, Real.zero_rpow hexp.ne']
      · exact psi_pos_of_mem_Ioo ha ha1 hm ⟨hY_pos, hY.2.trans_lt hc_lt⟩
    · exact absurd rfl ha1
    · have hm0 : 0 ≤ m := hm ha_gt
      have hanti : AntitoneOn (psi a m) (Ioc 0 c) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 c)
          ((continuousOn_psi_Ioi a m).mono Ioc_subset_Ioi_self)
          (fun Y hY ↦
            (hasDerivAt_psi (interior_subset hY).1).differentiableAt.differentiableWithinAt)
          fun Y hY ↦ ?_
        have hY_pos : 0 < Y := (interior_subset hY).1
        rw [deriv_psi_factored hY_pos]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (by linarith [mul_nonpos_of_nonpos_of_nonneg (show 1 - a ≤ 0 by linarith) hm0,
            Real.rpow_pos_of_pos hY_pos (2 * a)])
      have hsub_left : Ioc 0 c ⊆ Ioo 0 ys := fun Y hY ↦ ⟨hY.1, hY.2.trans_lt hc_lt⟩
      have hmeas : AEStronglyMeasurable (fun Y ↦ 1 / Real.sqrt (psi a m Y))
          (volume.restrict (uIoc 0 c)) := by
        rw [uIoc_of_le hc_pos.le]
        exact (hcont_ioo.mono hsub_left).aestronglyMeasurable measurableSet_Ioc
      refine (intervalIntegrable_const (c := 1 / Real.sqrt (psi a m c))).mono_fun' hmeas ?_
      rw [uIoc_of_le hc_pos.le]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with Y hY
      rw [Real.norm_of_nonneg (by positivity)]
      exact one_div_le_one_div_of_le
        (Real.sqrt_pos.mpr (psi_pos_of_mem_Ioo ha ha1 hm ⟨hc_pos, hc_lt⟩))
        (Real.sqrt_le_sqrt (hanti hY ⟨hc_pos, le_rfl⟩ hY.2))
  have hint_right : IntervalIntegrable (fun Y ↦ 1 / Real.sqrt (psi a m Y)) volume c ys := by
    have hrpow : IntervalIntegrable (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) volume (ys - ys) (ys - c) :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hrpow_sub : IntervalIntegrable (fun Y : ℝ ↦ (ys - Y) ^ (-(1 / 2 : ℝ))) volume c ys := by
      simpa using (hrpow.comp_sub_left ys).symm
    have hsub_right : Ioo c ys ⊆ Ioo 0 ys := fun Y hY ↦ ⟨hc_pos.trans hY.1, hY.2⟩
    have hmeas : AEStronglyMeasurable (fun Y ↦ 1 / Real.sqrt (psi a m Y))
        (volume.restrict (uIoc c ys)) := by
      rw [uIoc_of_le hc_lt.le, ← restrict_Ioo_eq_restrict_Ioc]
      exact (hcont_ioo.mono hsub_right).aestronglyMeasurable measurableSet_Ioo
    refine (hrpow_sub.const_mul (1 / Real.sqrt (L / 2))).mono_fun' hmeas ?_
    rw [uIoc_of_le hc_lt.le, ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with Y hY
    rw [Real.norm_of_nonneg (by positivity)]
    have hY_sub : 0 < ys - Y := sub_pos.mpr hY.2
    have hlow : L / 2 * (ys - Y) ≤ psi a m Y :=
      ((lt_div_iff₀ hY_sub).mp (hc₀_sub ⟨(le_max_right _ _).trans hY.1.le, hY.2⟩)).le
    rw [Real.rpow_neg hY_sub.le, ← Real.sqrt_eq_rpow, ← one_div, div_mul_div_comm, one_mul]
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [← Real.sqrt_mul (by positivity)]; exact Real.sqrt_le_sqrt hlow
  exact hint_left.trans hint_right

/-- Continuity of `bigPsi a m` on the closed interval `[0, y_*]`. -/
theorem continuousOn_bigPsi {a m : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hm : 1 < a → 0 ≤ m) :
    ContinuousOn (bigPsi a m) (Icc 0 (yStar a m)) := by
  have hpos : 0 ≤ yStar a m := (yStar_pos ha ha1 hm).le
  rw [← uIcc_of_le hpos]
  exact intervalIntegral.continuousOn_primitive_interval'
    (intervalIntegrable_inv_sqrt_psi (y := yStar a m) ha ha1 hm hpos le_rfl) left_mem_uIcc

private lemma hasStrictDerivAt_bigPsi {a m : ℝ} (ha : 0 < a) (ha1 : a ≠ 1)
    (hm : 1 < a → 0 ≤ m) {y : ℝ} (hy : y ∈ Ioo 0 (yStar a m)) :
    HasStrictDerivAt (bigPsi a m) (1 / Real.sqrt (psi a m y)) y := by
  have hopen : ContinuousOn (fun Y ↦ 1 / Real.sqrt (psi a m Y)) (Ioo 0 (yStar a m)) :=
    fun z hz ↦ (continuousAt_inv_sqrt_psi ha ha1 hm hz).continuousWithinAt
  exact intervalIntegral.integral_hasStrictDerivAt_right
    (intervalIntegrable_inv_sqrt_psi ha ha1 hm hy.1.le hy.2.le)
    ⟨Ioo 0 (yStar a m), Ioo_mem_nhds hy.1 hy.2, hopen.aestronglyMeasurable measurableSet_Ioo⟩
    (continuousAt_inv_sqrt_psi ha ha1 hm hy)

/-- Derivative `(ψ(y))^{-1/2}` of `bigPsi a m` at every `y ∈ (0, y_*)`. -/
theorem hasDerivAt_bigPsi {a m : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hm : 1 < a → 0 ≤ m)
    {y : ℝ} (hy : y ∈ Ioo 0 (yStar a m)) :
    HasDerivAt (bigPsi a m) (1 / Real.sqrt (psi a m y)) y :=
  (hasStrictDerivAt_bigPsi ha ha1 hm hy).hasDerivAt

/-- Strict monotonicity of `bigPsi a m` on `[0, y_*]`. -/
theorem strictMonoOn_bigPsi {a m : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hm : 1 < a → 0 ≤ m) :
    StrictMonoOn (bigPsi a m) (Icc 0 (yStar a m)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (yStar a m)) (continuousOn_bigPsi ha ha1 hm) ?_
  rw [interior_Icc]; intro y hy; rw [(hasDerivAt_bigPsi ha ha1 hm hy).deriv]
  exact one_div_pos.mpr (Real.sqrt_pos.mpr (psi_pos_of_mem_Ioo ha ha1 hm hy))

/-- Strict positivity `t_* > 0` of the half-period `tStar a m`. -/
theorem tStar_pos {a m : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hm : 1 < a → 0 ≤ m) : 0 < tStar a m := by
  have hy := yStar_pos ha ha1 hm
  simpa [tStar, bigPsi_zero] using strictMonoOn_bigPsi ha ha1 hm ⟨le_rfl, hy.le⟩ ⟨hy.le, le_rfl⟩ hy

/-- Bijectivity of `bigPsi a m` from `[0, y_*]` onto `[0, t_*]`. -/
theorem bijOn_bigPsi {a m : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hm : 1 < a → 0 ≤ m) :
    BijOn (bigPsi a m) (Icc 0 (yStar a m)) (Icc 0 (tStar a m)) := by
  have hmono := strictMonoOn_bigPsi ha ha1 hm
  have hys := (yStar_pos ha ha1 hm).le
  refine ⟨fun y hy ↦ ⟨by simpa [bigPsi_zero] using hmono.monotoneOn ⟨le_rfl, hys⟩ hy hy.1,
    by simpa [tStar] using hmono.monotoneOn hy ⟨hys, le_rfl⟩ hy.2⟩, hmono.injOn, fun t ht ↦ ?_⟩
  exact intermediate_value_Icc hys (continuousOn_bigPsi ha ha1 hm)
    (by simpa [bigPsi_zero, tStar] using ht)

/-- Left-hand limit `lim_{y → y_*⁻} Ψ(y) = t_*`, establishing finiteness of the half-period. -/
theorem tendsto_bigPsi_yStar {a m : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hm : 1 < a → 0 ≤ m) :
    Tendsto (bigPsi a m) (𝓝[<] (yStar a m)) (𝓝 (tStar a m)) := by
  have hys := yStar_pos ha ha1 hm
  refine (continuousOn_bigPsi ha ha1 hm (yStar a m) ⟨hys.le, le_rfl⟩).tendsto.mono_left
    (nhdsWithin_le_iff.mpr ?_)
  filter_upwards [Ioo_mem_nhdsLT hys] with y hy using ⟨hy.1.le, hy.2.le⟩

/-! ### Section 5: Symmetric Inverse Profile `Υ` and Second-Order ODE -/

/-- Symmetric inverse profile `Υ(t)` of `Ψ` on `[0, 2 t_*]`, defined by inverting `bigPsi a m` at
`t_* - |t - t_*|` so that `Ψ(Υ(t)) = t` on `[0, t_*]` and `Υ(2 t_* - t) = Υ(t)`. -/
noncomputable def upsilon (a m t : ℝ) : ℝ :=
  Function.invFunOn (bigPsi a m) (Icc 0 (yStar a m)) (tStar a m - |t - tStar a m|)
/-- Definitional unfolding of `upsilon`. -/
theorem upsilon_def (a m t : ℝ) : upsilon a m t =
    Function.invFunOn (bigPsi a m) (Icc 0 (yStar a m)) (tStar a m - |t - tStar a m|) := by rfl

/-- Even reflection symmetry `Υ(2 t_* - t) = Υ(t)` around `t_*`. -/
theorem upsilon_symm (a m t : ℝ) : upsilon a m (2 * tStar a m - t) = upsilon a m t := by
  have habs : |2 * tStar a m - t - tStar a m| = |t - tStar a m| := by
    rw [show 2 * tStar a m - t - tStar a m = -(t - tStar a m) by ring, abs_neg]
  simp only [upsilon, habs]

private lemma fold_mem_Icc {ts t : ℝ} (ht : t ∈ Icc 0 (2 * ts)) : ts - |t - ts| ∈ Icc 0 ts := by
  rcases le_total t ts with hle | hge <;>
    [rw [abs_of_nonpos (by linarith)]; rw [abs_of_nonneg (by linarith)]] <;>
    exact ⟨by linarith [ht.1, ht.2], by linarith⟩

private lemma upsilon_eq_invFunOn_of_le {a m t : ℝ} (ht : t ≤ tStar a m) :
    upsilon a m t = Function.invFunOn (bigPsi a m) (Icc 0 (yStar a m)) t := by
  rw [upsilon]; congr 1; linarith [abs_of_nonpos (sub_nonpos.mpr ht)]

/-- Right-inverse identity `Ψ(Υ(t)) = t` on `[0, t_*]`. -/
theorem bigPsi_upsilon {a m : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hm : 1 < a → 0 ≤ m)
    {t : ℝ} (ht : t ∈ Icc 0 (tStar a m)) : bigPsi a m (upsilon a m t) = t := by
  rw [upsilon_eq_invFunOn_of_le ht.2]; exact (bijOn_bigPsi ha ha1 hm).surjOn.rightInvOn_invFunOn ht

/-- Reflected right-inverse identity `Ψ(Υ(t)) = 2 t_* - t` on `[t_*, 2 t_*]`. -/
theorem bigPsi_upsilon_of_ge_tStar {a m : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hm : 1 < a → 0 ≤ m)
    {t : ℝ} (ht : t ∈ Icc (tStar a m) (2 * tStar a m)) :
    bigPsi a m (upsilon a m t) = 2 * tStar a m - t := by
  rw [← upsilon_symm a m t]; exact bigPsi_upsilon ha ha1 hm ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- Left-inverse identity `Υ(Ψ(y)) = y` on `[0, y_*]`. -/
theorem upsilon_bigPsi {a m : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hm : 1 < a → 0 ≤ m)
    {y : ℝ} (hy : y ∈ Icc 0 (yStar a m)) : upsilon a m (bigPsi a m y) = y := by
  have hbij := bijOn_bigPsi ha ha1 hm
  rw [upsilon_eq_invFunOn_of_le (hbij.mapsTo hy).2]; exact hbij.injOn.leftInvOn_invFunOn hy

private lemma upsilon_mem_Icc {a m : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hm : 1 < a → 0 ≤ m)
    {t : ℝ} (ht : t ∈ Icc 0 (2 * tStar a m)) : upsilon a m t ∈ Icc 0 (yStar a m) :=
  (bijOn_bigPsi ha ha1 hm).surjOn.mapsTo_invFunOn (fold_mem_Icc ht)

/-- Nonnegativity `0 ≤ Υ(t)` on `[0, 2 t_*]`. -/
theorem upsilon_nonneg {a m : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hm : 1 < a → 0 ≤ m)
    {t : ℝ} (ht : t ∈ Icc 0 (2 * tStar a m)) : 0 ≤ upsilon a m t := (upsilon_mem_Icc ha ha1 hm ht).1

/-- Upper bound `Υ(t) ≤ y_*` on `[0, 2 t_*]`. -/
theorem upsilon_le_yStar {a m : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hm : 1 < a → 0 ≤ m)
    {t : ℝ} (ht : t ∈ Icc 0 (2 * tStar a m)) : upsilon a m t ≤ yStar a m :=
  (upsilon_mem_Icc ha ha1 hm ht).2

/-- Boundary value `Υ(0) = 0`. -/
theorem upsilon_zero {a m : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hm : 1 < a → 0 ≤ m) :
    upsilon a m 0 = 0 := by
  simpa [bigPsi_zero] using upsilon_bigPsi ha ha1 hm ⟨le_rfl, (yStar_pos ha ha1 hm).le⟩

/-- Peak value `Υ(t_*) = y_*` at the half-period. -/
theorem upsilon_tStar {a m : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hm : 1 < a → 0 ≤ m) :
    upsilon a m (tStar a m) = yStar a m := by
  simpa [tStar] using upsilon_bigPsi ha ha1 hm ⟨(yStar_pos ha ha1 hm).le, le_rfl⟩

/-- Boundary value `Υ(2 t_*) = 0` at the full period. -/
theorem upsilon_two_tStar {a m : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hm : 1 < a → 0 ≤ m) :
    upsilon a m (2 * tStar a m) = 0 := by
  have h := upsilon_symm a m (2 * tStar a m)
  rw [sub_self] at h; rw [← h, upsilon_zero ha ha1 hm]

/-- Strict monotonicity of `upsilon a m` on `[0, t_*]`. -/
theorem strictMonoOn_upsilon {a m : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hm : 1 < a → 0 ≤ m) :
    StrictMonoOn (upsilon a m) (Icc 0 (tStar a m)) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have hts : 0 ≤ tStar a m := (tStar_pos ha ha1 hm).le
  have hy₁ := upsilon_mem_Icc ha ha1 hm ⟨ht₁.1, by linarith [ht₁.2]⟩
  have hy₂ := upsilon_mem_Icc ha ha1 hm ⟨ht₂.1, by linarith [ht₂.2]⟩
  by_contra! hge
  have hpsi_ge := (strictMonoOn_bigPsi ha ha1 hm).monotoneOn hy₂ hy₁ hge
  rw [bigPsi_upsilon ha ha1 hm ht₁, bigPsi_upsilon ha ha1 hm ht₂] at hpsi_ge; linarith

/-- Strict antitonicity of `upsilon a m` on `[t_*, 2 t_*]`. -/
theorem strictAntiOn_upsilon {a m : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hm : 1 < a → 0 ≤ m) :
    StrictAntiOn (upsilon a m) (Icc (tStar a m) (2 * tStar a m)) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  rw [← upsilon_symm a m t₁, ← upsilon_symm a m t₂]
  exact strictMonoOn_upsilon ha ha1 hm ⟨by linarith [ht₂.2], by linarith [ht₂.1]⟩
    ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩ (by linarith)

/-- Strict positivity `0 < Υ(t)` on `(0, 2 t_*)`. -/
theorem upsilon_pos {a m : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hm : 1 < a → 0 ≤ m)
    {t : ℝ} (ht : t ∈ Ioo 0 (2 * tStar a m)) : 0 < upsilon a m t := by
  have hts := tStar_pos ha ha1 hm
  rcases le_total t (tStar a m) with hle | hge
  · simpa [upsilon_zero ha ha1 hm] using
      strictMonoOn_upsilon ha ha1 hm ⟨le_rfl, hts.le⟩ ⟨ht.1.le, hle⟩ ht.1
  · simpa [upsilon_two_tStar ha ha1 hm] using
      strictAntiOn_upsilon ha ha1 hm ⟨hge, ht.2.le⟩ ⟨by linarith, le_rfl⟩ ht.2

/-- Strict upper bound `Υ(t) < y_*` away from the midpoint `t_*`. -/
theorem upsilon_lt_yStar {a m : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hm : 1 < a → 0 ≤ m)
    {t : ℝ} (ht : t ∈ Ioo 0 (2 * tStar a m) \ {tStar a m}) : upsilon a m t < yStar a m := by
  have hts := tStar_pos ha ha1 hm
  rcases lt_trichotomy t (tStar a m) with hlt | rfl | hgt
  · simpa [upsilon_tStar ha ha1 hm] using
      strictMonoOn_upsilon ha ha1 hm ⟨ht.1.1.le, hlt.le⟩ ⟨hts.le, le_rfl⟩ hlt
  · exact absurd (mem_singleton _) ht.2
  · simpa [upsilon_tStar ha ha1 hm] using
      strictAntiOn_upsilon ha ha1 hm ⟨le_rfl, by linarith⟩ ⟨hgt.le, ht.1.2.le⟩ hgt

/-- Continuity of `upsilon a m` on the closed interval `[0, 2 t_*]`. -/
theorem continuousOn_upsilon {a m : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hm : 1 < a → 0 ≤ m) :
    ContinuousOn (upsilon a m) (Icc 0 (2 * tStar a m)) := by
  let g := Function.invFunOn (bigPsi a m) (Icc 0 (yStar a m))
  have hbij := bijOn_bigPsi ha ha1 hm
  have hcont_g : ContinuousOn g (Icc 0 (tStar a m)) := by
    rw [continuousOn_iff_isClosed]; intro C hC
    have himg : IsCompact (bigPsi a m '' (Icc 0 (yStar a m) ∩ C)) :=
      (isCompact_Icc.inter_right hC).image_of_continuousOn
        ((continuousOn_bigPsi ha ha1 hm).mono inter_subset_left)
    refine ⟨bigPsi a m '' (Icc 0 (yStar a m) ∩ C), himg.isClosed, ?_⟩
    ext s; simp only [mem_inter_iff, mem_preimage, mem_image]
    refine ⟨fun ⟨hgs, hs_mem⟩ ↦ ⟨⟨g s, ⟨hbij.surjOn.mapsTo_invFunOn hs_mem, hgs⟩,
      hbij.surjOn.rightInvOn_invFunOn hs_mem⟩, hs_mem⟩, ?_⟩
    rintro ⟨⟨y, ⟨hy_mem, hyC⟩, rfl⟩, hs_mem⟩
    exact ⟨by dsimp [g]; rwa [hbij.injOn.leftInvOn_invFunOn hy_mem], hs_mem⟩
  have hfold : Continuous fun t : ℝ ↦ tStar a m - |t - tStar a m| :=
    continuous_const.sub (continuous_id.sub continuous_const).abs
  exact hcont_g.comp hfold.continuousOn fun _ ht ↦ fold_mem_Icc ht

private lemma hasDerivAt_upsilon_of_lt_tStar {a m : ℝ} (ha : 0 < a) (ha1 : a ≠ 1)
    (hm : 1 < a → 0 ≤ m) {t : ℝ} (ht : t ∈ Ioo 0 (tStar a m)) :
    HasDerivAt (upsilon a m) (Real.sqrt (psi a m (upsilon a m t))) t := by
  have hts := tStar_pos ha ha1 hm
  let y := upsilon a m t
  have hy_mem : y ∈ Ioo 0 (yStar a m) :=
    ⟨upsilon_pos ha ha1 hm ⟨ht.1, by linarith [ht.2]⟩,
     upsilon_lt_yStar ha ha1 hm ⟨⟨ht.1, by linarith [ht.2]⟩, ht.2.ne⟩⟩
  have hne : (1 / Real.sqrt (psi a m y)) ≠ 0 :=
    one_div_ne_zero (Real.sqrt_pos.mpr (psi_pos_of_mem_Ioo ha ha1 hm hy_mem)).ne'
  have hleft : ∀ᶠ z in 𝓝 y, upsilon a m (bigPsi a m z) = z := by
    filter_upwards [Ioo_mem_nhds hy_mem.1 hy_mem.2] with z hz
    exact upsilon_bigPsi ha ha1 hm ⟨hz.1.le, hz.2.le⟩
  have hsd := hasStrictDerivAt_bigPsi ha ha1 hm hy_mem
  have hinv := (hsd.to_local_left_inverse hne hleft).hasDerivAt
  rwa [bigPsi_upsilon ha ha1 hm ⟨ht.1.le, ht.2.le⟩, one_div, inv_inv] at hinv

/-- First derivative `Υ'(t) = √(ψ(Υ(t)))` on `(0, t_*)`. -/
theorem deriv_upsilon_of_lt_tStar {a m : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hm : 1 < a → 0 ≤ m)
    {t : ℝ} (ht : t ∈ Ioo 0 (tStar a m)) :
    deriv (upsilon a m) t = Real.sqrt (psi a m (upsilon a m t)) :=
  (hasDerivAt_upsilon_of_lt_tStar ha ha1 hm ht).deriv

private lemma hasDerivAt_upsilon_of_gt_tStar {a m : ℝ} (ha : 0 < a) (ha1 : a ≠ 1)
    (hm : 1 < a → 0 ≤ m) {t : ℝ} (ht : t ∈ Ioo (tStar a m) (2 * tStar a m)) :
    HasDerivAt (upsilon a m) (-Real.sqrt (psi a m (upsilon a m t))) t := by
  have hsub : 2 * tStar a m - t ∈ Ioo 0 (tStar a m) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hd := (hasDerivAt_upsilon_of_lt_tStar ha ha1 hm hsub).comp t
    ((hasDerivAt_id t).const_sub (2 * tStar a m))
  have hfun : (upsilon a m ∘ fun s ↦ 2 * tStar a m - s) = upsilon a m :=
    funext fun s ↦ upsilon_symm a m s
  rwa [hfun, upsilon_symm a m t, mul_neg, mul_one] at hd

/-- First derivative `Υ'(t) = -√(ψ(Υ(t)))` on `(t_*, 2 t_*)`. -/
theorem deriv_upsilon_of_gt_tStar {a m : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hm : 1 < a → 0 ≤ m)
    {t : ℝ} (ht : t ∈ Ioo (tStar a m) (2 * tStar a m)) :
    deriv (upsilon a m) t = -Real.sqrt (psi a m (upsilon a m t)) :=
  (hasDerivAt_upsilon_of_gt_tStar ha ha1 hm ht).deriv

private lemma hasDerivAt_of_punctured_Ioo {f g : ℝ → ℝ} {u v x : ℝ} (hx : x ∈ Ioo u v)
    (hdiff : ∀ y ∈ Ioo u v, y ≠ x → HasDerivAt f (g y) y)
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) : HasDerivAt f (g x) x := by
  have hright : HasDerivWithinAt f (g x) (Ici x) x := by
    refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioo x v)
      (fun y hy ↦
        (hdiff y ⟨hx.1.trans hy.1, hy.2⟩ hy.1.ne').differentiableAt.differentiableWithinAt)
      hf.continuousWithinAt (Ioo_mem_nhdsGT hx.2) ((hg.mono_left inf_le_left).congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT hx.2] with y hy
    exact (hdiff y ⟨hx.1.trans hy.1, hy.2⟩ hy.1.ne').deriv.symm
  have hleft : HasDerivWithinAt f (g x) (Iic x) x := by
    refine hasDerivWithinAt_Iic_of_tendsto_deriv (s := Ioo u x)
      (fun y hy ↦
        (hdiff y ⟨hy.1, hy.2.trans hx.2⟩ hy.2.ne).differentiableAt.differentiableWithinAt)
      hf.continuousWithinAt (Ioo_mem_nhdsLT hx.1) ((hg.mono_left inf_le_left).congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT hx.1] with y hy
    exact (hdiff y ⟨hy.1, hy.2.trans hx.2⟩ hy.2.ne).deriv.symm
  simpa using hleft.union hright

private lemma continuousAt_of_abs_eq_zero {f h : ℝ → ℝ} {x : ℝ}
    (hfx : f x = 0) (hhx : h x = 0) (hcont : ContinuousAt h x)
    (habs : ∀ᶠ s in 𝓝 x, |f s| = |h s|) : ContinuousAt f x := by
  rw [Metric.continuousAt_iff] at hcont ⊢; intro ε hε
  rcases Metric.eventually_nhds_iff.mp habs with ⟨δ₁, hδ₁, h₁⟩
  rcases hcont ε hε with ⟨δ₂, hδ₂, h₂⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs ↦ ?_⟩
  have heq := h₁ (lt_of_lt_of_le hs (min_le_left _ _))
  simpa [Real.dist_eq, hfx, hhx, heq] using h₂ (lt_of_lt_of_le hs (min_le_right _ _))

private lemma continuousAt_sqrt_psi_upsilon_tStar {a m : ℝ} (ha : 0 < a) (ha1 : a ≠ 1)
    (hm : 1 < a → 0 ≤ m) :
    ContinuousAt (fun s ↦ Real.sqrt (psi a m (upsilon a m s))) (tStar a m) := by
  have hts := tStar_pos ha ha1 hm
  have hcu : ContinuousAt (upsilon a m) (tStar a m) :=
    (continuousOn_upsilon ha ha1 hm).continuousAt (Icc_mem_nhds hts (by linarith))
  have hpos_ts : 0 < upsilon a m (tStar a m) := by
    rw [upsilon_tStar ha ha1 hm]; exact yStar_pos ha ha1 hm
  exact Real.continuous_sqrt.continuousAt.comp ((hasDerivAt_psi hpos_ts).continuousAt.comp hcu)

private lemma hasDerivAt_upsilon_tStar {a m : ℝ} (ha : 0 < a) (ha1 : a ≠ 1)
    (hm : 1 < a → 0 ≤ m) : HasDerivAt (upsilon a m) 0 (tStar a m) := by
  have hts := tStar_pos ha ha1 hm
  let g : ℝ → ℝ := fun t ↦
    if t ≤ tStar a m then Real.sqrt (psi a m (upsilon a m t))
    else -Real.sqrt (psi a m (upsilon a m t))
  have hg_ts : g (tStar a m) = 0 := by
    simp [g, upsilon_tStar ha ha1 hm, psi_yStar_eq_zero ha ha1 hm]
  rw [← hg_ts]
  have hcont_ups : ContinuousAt (upsilon a m) (tStar a m) :=
    (continuousOn_upsilon ha ha1 hm).continuousAt (Icc_mem_nhds hts (by linarith))
  have hcont_g : ContinuousAt g (tStar a m) :=
    continuousAt_of_abs_eq_zero hg_ts
      (by simp [upsilon_tStar ha ha1 hm, psi_yStar_eq_zero ha ha1 hm])
      (continuousAt_sqrt_psi_upsilon_tStar ha ha1 hm)
      (Filter.Eventually.of_forall fun s ↦ by dsimp [g]; split_ifs <;> simp)
  refine hasDerivAt_of_punctured_Ioo (u := 0) (v := 2 * tStar a m) ⟨hts, by linarith⟩
    (fun t ht hne ↦ ?_) hcont_ups hcont_g
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simpa [g, hlt.le] using hasDerivAt_upsilon_of_lt_tStar ha ha1 hm ⟨ht.1, hlt⟩
  · simpa [g, not_le.mpr hgt] using hasDerivAt_upsilon_of_gt_tStar ha ha1 hm ⟨hgt, ht.2⟩

/-- Vanishing first derivative `Υ'(t_*) = 0` at the peak `t_*`. -/
theorem deriv_upsilon_tStar {a m : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hm : 1 < a → 0 ≤ m) :
    deriv (upsilon a m) (tStar a m) = 0 := (hasDerivAt_upsilon_tStar ha ha1 hm).deriv

private lemma differentiableOn_upsilon {a m : ℝ} (ha : 0 < a) (ha1 : a ≠ 1)
    (hm : 1 < a → 0 ≤ m) : DifferentiableOn ℝ (upsilon a m) (Ioo 0 (2 * tStar a m)) := by
  intro t ht
  rcases lt_trichotomy t (tStar a m) with hlt | rfl | hgt
  · exact (hasDerivAt_upsilon_of_lt_tStar ha ha1 hm ⟨ht.1, hlt⟩).differentiableAt
      |>.differentiableWithinAt
  · exact (hasDerivAt_upsilon_tStar ha ha1 hm).differentiableAt.differentiableWithinAt
  · exact (hasDerivAt_upsilon_of_gt_tStar ha ha1 hm ⟨hgt, ht.2⟩).differentiableAt
      |>.differentiableWithinAt

/-- First-integral identity `(Υ'(t))^2 = ψ(Υ(t))` on `(0, 2 t_*)`. -/
theorem sq_deriv_upsilon {a m : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hm : 1 < a → 0 ≤ m)
    {t : ℝ} (ht : t ∈ Ioo 0 (2 * tStar a m)) :
    deriv (upsilon a m) t ^ 2 = psi a m (upsilon a m t) := by
  rcases lt_trichotomy t (tStar a m) with hlt | rfl | hgt
  · rw [deriv_upsilon_of_lt_tStar ha ha1 hm ⟨ht.1, hlt⟩]
    exact Real.sq_sqrt (psi_pos_of_mem_Ioo ha ha1 hm
      ⟨upsilon_pos ha ha1 hm ht, upsilon_lt_yStar ha ha1 hm ⟨ht, hlt.ne⟩⟩).le
  · rw [deriv_upsilon_tStar ha ha1 hm, upsilon_tStar ha ha1 hm, psi_yStar_eq_zero ha ha1 hm]
    norm_num
  · rw [deriv_upsilon_of_gt_tStar ha ha1 hm ⟨hgt, ht.2⟩, neg_sq]
    exact Real.sq_sqrt (psi_pos_of_mem_Ioo ha ha1 hm
      ⟨upsilon_pos ha ha1 hm ht, upsilon_lt_yStar ha ha1 hm ⟨ht, hgt.ne'⟩⟩).le

private lemma hasDerivAt_deriv_upsilon {a m : ℝ} (ha : 0 < a) (ha1 : a ≠ 1)
    (hm : 1 < a → 0 ≤ m) {t : ℝ} (ht : t ∈ Ioo 0 (2 * tStar a m)) :
    HasDerivAt (deriv (upsilon a m))
      (m * (1 - a) * upsilon a m t ^ (1 - 2 * a) - upsilon a m t) t := by
  let h : ℝ → ℝ := fun s ↦ m * (1 - a) * upsilon a m s ^ (1 - 2 * a) - upsilon a m s
  have hdiff_ne : ∀ s ∈ Ioo 0 (2 * tStar a m), s ≠ tStar a m →
      HasDerivAt (deriv (upsilon a m)) (h s) s := by
    intro s hs hne
    have hu_pos : 0 < upsilon a m s := upsilon_pos ha ha1 hm hs
    have hpsi_pos : 0 < psi a m (upsilon a m s) :=
      psi_pos_of_mem_Ioo ha ha1 hm ⟨hu_pos, upsilon_lt_yStar ha ha1 hm ⟨hs, hne⟩⟩
    have hsqrt_ne : Real.sqrt (psi a m (upsilon a m s)) ≠ 0 := (Real.sqrt_pos.mpr hpsi_pos).ne'
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hd := (((hasDerivAt_psi hu_pos).comp s
        (hasDerivAt_upsilon_of_lt_tStar ha ha1 hm ⟨hs.1, hlt⟩)).sqrt hpsi_pos.ne')
      have heq : deriv (upsilon a m) =ᶠ[𝓝 s] fun r ↦ Real.sqrt (psi a m (upsilon a m r)) := by
        filter_upwards [Ioo_mem_nhds hs.1 hlt] with r hr
        exact deriv_upsilon_of_lt_tStar ha ha1 hm hr
      exact (hd.congr_of_eventuallyEq heq).congr_deriv (by dsimp [h]; field_simp [hsqrt_ne])
    · have hd := ((((hasDerivAt_psi hu_pos).comp s
        (hasDerivAt_upsilon_of_gt_tStar ha ha1 hm ⟨hgt, hs.2⟩)).sqrt hpsi_pos.ne')).neg
      have heq : deriv (upsilon a m) =ᶠ[𝓝 s] fun r ↦ -Real.sqrt (psi a m (upsilon a m r)) := by
        filter_upwards [Ioo_mem_nhds hgt hs.2] with r hr
        exact deriv_upsilon_of_gt_tStar ha ha1 hm hr
      exact (hd.congr_of_eventuallyEq heq).congr_deriv (by dsimp [h]; field_simp [hsqrt_ne])
  rcases eq_or_ne t (tStar a m) with rfl | hne
  · have hts := tStar_pos ha ha1 hm
    have hts_mem : tStar a m ∈ Ioo 0 (2 * tStar a m) := ⟨hts, by linarith⟩
    have hcu : ContinuousAt (upsilon a m) (tStar a m) :=
      (continuousOn_upsilon ha ha1 hm).continuousAt (Icc_mem_nhds hts (by linarith))
    have hcont_h : ContinuousAt h (tStar a m) :=
      ((hcu.rpow_const (Or.inl (upsilon_pos ha ha1 hm hts_mem).ne')).const_mul _).sub hcu
    have hcont_du : ContinuousAt (deriv (upsilon a m)) (tStar a m) := by
      refine continuousAt_of_abs_eq_zero (deriv_upsilon_tStar ha ha1 hm)
        (by simp [upsilon_tStar ha ha1 hm, psi_yStar_eq_zero ha ha1 hm])
        (continuousAt_sqrt_psi_upsilon_tStar ha ha1 hm) ?_
      filter_upwards [Ioo_mem_nhds hts_mem.1 hts_mem.2] with s hs
      rcases lt_trichotomy s (tStar a m) with hlt | rfl | hgt
      · rw [deriv_upsilon_of_lt_tStar ha ha1 hm ⟨hs.1, hlt⟩]
      · simp [deriv_upsilon_tStar ha ha1 hm, upsilon_tStar ha ha1 hm, psi_yStar_eq_zero ha ha1 hm]
      · rw [deriv_upsilon_of_gt_tStar ha ha1 hm ⟨hgt, hs.2⟩, abs_neg]
    exact hasDerivAt_of_punctured_Ioo hts_mem hdiff_ne hcont_du hcont_h
  · exact hdiff_ne t ht hne

/-- Second derivative `Υ''(t) = m(1 - a) Υ(t)^{1 - 2a} - Υ(t)` on `(0, 2 t_*)`. -/
theorem deriv_deriv_upsilon {a m : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hm : 1 < a → 0 ≤ m)
    {t : ℝ} (ht : t ∈ Ioo 0 (2 * tStar a m)) :
    deriv (deriv (upsilon a m)) t =
      m * (1 - a) * upsilon a m t ^ (1 - 2 * a) - upsilon a m t :=
  (hasDerivAt_deriv_upsilon ha ha1 hm ht).deriv

/-- Interior `C^2` regularity of `upsilon a m` on `(0, 2 t_*)`. -/
theorem contDiffOn_upsilon {a m : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hm : 1 < a → 0 ≤ m) :
    ContDiffOn ℝ 2 (upsilon a m) (Ioo 0 (2 * tStar a m)) := by
  rw [show (2 : WithTop ℕ∞) = (0 + 1) + 1 from rfl,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨differentiableOn_upsilon ha ha1 hm, by simp, ?_⟩
  rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun t ht ↦
    (hasDerivAt_deriv_upsilon ha ha1 hm ht).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  rw [contDiffOn_zero]
  have hcont_ups : ContinuousOn (upsilon a m) (Ioo 0 (2 * tStar a m)) :=
    (continuousOn_upsilon ha ha1 hm).mono Ioo_subset_Icc_self
  exact (((hcont_ups.rpow_const fun t ht ↦
    Or.inl (upsilon_pos ha ha1 hm ht).ne').const_mul _).sub hcont_ups).congr
    fun t ht ↦ deriv_deriv_upsilon ha ha1 hm ht

/-- Autonomous second-order ODE `Υ^2 + Υ Υ'' + (a - 1)(Υ^2 + (Υ')^2 - 1) = 0` on `(0, 2 t_*)`. -/
theorem upsilon_ode {a m : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hm : 1 < a → 0 ≤ m) :
    ∀ t ∈ Ioo 0 (2 * tStar a m),
      upsilon a m t ^ 2 + upsilon a m t * deriv (deriv (upsilon a m)) t +
        (a - 1) * (upsilon a m t ^ 2 + deriv (upsilon a m) t ^ 2 - 1) = 0 := by
  intro t ht
  rw [deriv_deriv_upsilon ha ha1 hm ht, sq_deriv_upsilon ha ha1 hm ht, psi_def]
  have hu_pos : 0 < upsilon a m t := upsilon_pos ha ha1 hm ht
  have hmul : upsilon a m t * upsilon a m t ^ (1 - 2 * a) = upsilon a m t ^ (2 * (1 - a)) := by
    calc upsilon a m t * upsilon a m t ^ (1 - 2 * a)
        = upsilon a m t ^ (1 : ℝ) * upsilon a m t ^ (1 - 2 * a) := by rw [Real.rpow_one]
      _ = upsilon a m t ^ (2 * (1 - a)) := by
          rw [← Real.rpow_add hu_pos, show 1 + (1 - 2 * a) = 2 * (1 - a) by ring]
  linear_combination m * (1 - a) * hmul

/-! ### Section 5: Base Parameter `m = 0` and Admissible Family -/

/-- Evaluation `y_*(0) = 1` for every `a > 0` with `a ≠ 1`. -/
theorem yStar_zero {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) : yStar a 0 = 1 := by
  symm; rw [← psi_eq_zero_iff_eq_yStar ha ha1 (fun _ ↦ le_rfl) zero_lt_one]; norm_num [psi]

private lemma bigPsi_zero_eq_arcsin {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1)
    {y : ℝ} (hy : y ∈ Icc 0 1) : bigPsi a 0 y = Real.arcsin y := by
  have hderiv : ∀ Y ∈ Ioo 0 y, HasDerivAt Real.arcsin (1 / Real.sqrt (psi a 0 Y)) Y :=
    fun Y hY ↦ by
      simpa [psi_zero_param] using
        Real.hasDerivAt_arcsin (by linarith [hY.1]) (by linarith [hY.2, hy.2])
  have hint : IntervalIntegrable (fun Y ↦ 1 / Real.sqrt (psi a 0 Y)) volume 0 y :=
    intervalIntegrable_inv_sqrt_psi ha ha1 (fun _ ↦ le_rfl) hy.1
      (by simpa [yStar_zero ha ha1] using hy.2)
  rw [bigPsi_def, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.1
    Real.continuous_arcsin.continuousOn hderiv hint, Real.arcsin_zero, sub_zero]

/-- Evaluation `t_*(0) = π / 2` for every `a > 0` with `a ≠ 1`. -/
theorem tStar_zero {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) : tStar a 0 = Real.pi / 2 := by
  rw [tStar_def, yStar_zero ha ha1, bigPsi_zero_eq_arcsin ha ha1 ⟨zero_le_one, le_rfl⟩,
    Real.arcsin_one]

/-- Nonemptiness of the admissible parameter set `{m | (1 < a → 0 ≤ m) ∧ t_* ∈ (0, π]}` together
with the regularity, boundary, ODE, symmetry, and piecewise integral-inversion properties of
`upsilon a m` on `[0, 2 t_*]`. -/
theorem exists_admissible_m_upsilon {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) :
    {m : ℝ | (1 < a → 0 ≤ m) ∧ tStar a m ∈ Ioc 0 Real.pi}.Nonempty ∧
      ∀ m ∈ {m : ℝ | (1 < a → 0 ≤ m) ∧ tStar a m ∈ Ioc 0 Real.pi},
        ContinuousOn (upsilon a m) (Icc 0 (2 * tStar a m)) ∧
        ContDiffOn ℝ 2 (upsilon a m) (Ioo 0 (2 * tStar a m)) ∧
        upsilon a m 0 = 0 ∧ upsilon a m (2 * tStar a m) = 0 ∧
        (∀ t ∈ Ioo 0 (2 * tStar a m), 0 < upsilon a m t ∧
          upsilon a m t ^ 2 + upsilon a m t * deriv (deriv (upsilon a m)) t +
            (a - 1) * (upsilon a m t ^ 2 + deriv (upsilon a m) t ^ 2 - 1) = 0) ∧
        (∀ t ∈ Icc 0 (2 * tStar a m), upsilon a m (2 * tStar a m - t) = upsilon a m t) ∧
        (∀ t ∈ Icc 0 (tStar a m), t = bigPsi a m (upsilon a m t)) ∧
        (∀ t ∈ Icc (tStar a m) (2 * tStar a m),
          2 * tStar a m - t = bigPsi a m (upsilon a m t)) := by
  refine ⟨⟨0, fun _ ↦ le_rfl, ?_⟩, fun m ⟨hm, _⟩ ↦ ?_⟩
  · rw [tStar_zero ha ha1]; exact ⟨by positivity, by linarith [Real.pi_pos]⟩
  · exact ⟨continuousOn_upsilon ha ha1 hm, contDiffOn_upsilon ha ha1 hm,
      upsilon_zero ha ha1 hm, upsilon_two_tStar ha ha1 hm,
      fun t ht ↦ ⟨upsilon_pos ha ha1 hm ht, upsilon_ode ha ha1 hm t ht⟩,
      fun t _ ↦ upsilon_symm a m t,
      fun t ht ↦ (bigPsi_upsilon ha ha1 hm ht).symm,
      fun t ht ↦ (bigPsi_upsilon_of_ge_tStar ha ha1 hm ht).symm⟩

/-- Disproof of the unreflected integral formula `t = ∫_0^{Υ(t)} (ψ(Y))^{-1/2} dY` across the
full interval `[0, 2 t_*]`: at `t = 2 t_* > 0`, `Υ(2 t_*) = 0` so the integral vanishes. -/
theorem not_forall_Icc_two_tStar_eq_bigPsi {a m : ℝ} (ha : 0 < a) (ha1 : a ≠ 1)
    (hm : 1 < a → 0 ≤ m) :
    ¬ ∀ t ∈ Icc 0 (2 * tStar a m),
      t = ∫ Y in (0 : ℝ)..upsilon a m t, 1 / Real.sqrt (psi a m Y) := by
  intro hall
  have hts : 0 < tStar a m := tStar_pos ha ha1 hm
  have h2 := hall (2 * tStar a m) ⟨by positivity, le_rfl⟩
  rw [upsilon_two_tStar ha ha1 hm, intervalIntegral.integral_same] at h2; linarith

/-! ### Section 6: Closed-Form Profiles for `m = 0` and `a = 1 / 2` -/

/-- Closed-form profile `Υ(t) = sin t` on `[0, π]` when `m = 0`. -/
theorem upsilon_zero_eq_sin {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1)
    {t : ℝ} (ht : t ∈ Icc 0 Real.pi) : upsilon a 0 t = Real.sin t := by
  have hpi := Real.pi_pos
  have hhalf : ∀ s ∈ Icc 0 (Real.pi / 2), upsilon a 0 s = Real.sin s := by
    intro s hs
    have hsin0 : 0 ≤ Real.sin s := Real.sin_nonneg_of_mem_Icc ⟨hs.1, by linarith [hs.2]⟩
    have hsin_mem : Real.sin s ∈ Icc 0 (yStar a 0) := by
      rw [yStar_zero ha ha1]; exact ⟨hsin0, Real.sin_le_one s⟩
    have hpsi_sin : bigPsi a 0 (Real.sin s) = s := by
      rw [bigPsi_zero_eq_arcsin ha ha1 ⟨hsin0, Real.sin_le_one s⟩]
      exact Real.arcsin_sin (by linarith [hs.1]) hs.2
    rw [← upsilon_bigPsi ha ha1 (fun _ ↦ le_rfl) hsin_mem, hpsi_sin]
  rcases le_total t (Real.pi / 2) with hle | hge
  · exact hhalf t ⟨ht.1, hle⟩
  · have hsym := upsilon_symm a 0 t
    rw [tStar_zero ha ha1, show 2 * (Real.pi / 2) - t = Real.pi - t by ring] at hsym
    rw [← hsym, hhalf (Real.pi - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩, Real.sin_pi_sub]

private lemma half_pos : (0 : ℝ) < 1 / 2 := by norm_num
private lemma half_ne_one : (1 / 2 : ℝ) ≠ 1 := by norm_num
private lemma half_admissible (m : ℝ) : (1 : ℝ) < 1 / 2 → 0 ≤ m := fun h ↦ absurd h (by norm_num)

/-- Closed-form positive root `y_* = (m + √(m^2 + 4)) / 2` when `a = 1 / 2`. -/
theorem yStar_one_half (m : ℝ) : yStar (1 / 2) m = (m + Real.sqrt (m ^ 2 + 4)) / 2 := by
  let r := (m + Real.sqrt (m ^ 2 + 4)) / 2
  have hsqrt_gt : |m| < Real.sqrt (m ^ 2 + 4) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg m) (by linarith)
  have hr_pos : 0 < r := by dsimp [r]; linarith [neg_le_abs m]
  symm
  rw [← psi_eq_zero_iff_eq_yStar half_pos half_ne_one (half_admissible m) hr_pos, psi_def,
    show (2 : ℝ) * (1 - 1 / 2) = 1 by norm_num, Real.rpow_one]
  have hsq : Real.sqrt (m ^ 2 + 4) ^ 2 = m ^ 2 + 4 := Real.sq_sqrt (by positivity)
  dsimp [r]; linear_combination -(1 / 4) * hsq

private lemma profile_one_half_at_T (m : ℝ) :
    Real.sin (Real.pi / 2 + Real.arctan (m / 2)) +
      (m / 2) * (1 - Real.cos (Real.pi / 2 + Real.arctan (m / 2))) = yStar (1 / 2) m := by
  let θ := Real.arctan (m / 2)
  have hsq1 : 0 < 1 + (m / 2) ^ 2 := by positivity
  have hsqrt_rel : Real.sqrt (1 + (m / 2) ^ 2) = Real.sqrt (m ^ 2 + 4) / 2 := by
    rw [show 1 + (m / 2) ^ 2 = (m ^ 2 + 4) / 2 ^ 2 by ring, Real.sqrt_div (by positivity),
      Real.sqrt_sq (by norm_num)]
  have hcomb : Real.cos θ + (m / 2) * Real.sin θ = Real.sqrt (1 + (m / 2) ^ 2) := by
    rw [Real.cos_arctan, Real.sin_arctan, mul_div_assoc', ← sq, ← add_div,
      div_eq_iff (Real.sqrt_pos.mpr hsq1).ne', Real.mul_self_sqrt hsq1.le]
  have hsinT : Real.sin (Real.pi / 2 + θ) = Real.cos θ := by simp [Real.sin_add]
  have hcosT : Real.cos (Real.pi / 2 + θ) = -Real.sin θ := by simp [Real.cos_add]
  change Real.sin (Real.pi / 2 + θ) + (m / 2) * (1 - Real.cos (Real.pi / 2 + θ)) = _
  rw [hsinT, hcosT, yStar_one_half]; linear_combination hcomb + hsqrt_rel

private lemma bigPsi_comp_profile_one_half (m : ℝ) {t : ℝ}
    (ht : t ∈ Icc 0 (Real.pi / 2 + Real.arctan (m / 2))) :
    Real.sin t + (m / 2) * (1 - Real.cos t) ∈ Icc 0 (yStar (1 / 2) m) ∧
      bigPsi (1 / 2) m (Real.sin t + (m / 2) * (1 - Real.cos t)) = t := by
  let f : ℝ → ℝ := fun s ↦ Real.sin s + (m / 2) * (1 - Real.cos s)
  let f' : ℝ → ℝ := fun s ↦ Real.cos s + (m / 2) * Real.sin s
  have hT_pos : 0 < Real.pi / 2 + Real.arctan (m / 2) := by
    linarith [Real.neg_pi_div_two_lt_arctan (m / 2)]
  have hf_zero : f 0 = 0 := by simp [f]
  have hf_T : f (Real.pi / 2 + Real.arctan (m / 2)) = yStar (1 / 2) m := profile_one_half_at_T m
  have hf_deriv : ∀ s, HasDerivAt f (f' s) s := fun s ↦ by
    convert (Real.hasDerivAt_sin s).fun_add
      (((hasDerivAt_const s (1 : ℝ)).fun_sub (Real.hasDerivAt_cos s)).const_mul (m / 2)) using 1
    dsimp [f']; ring
  have hf'_pos : ∀ s ∈ Ioo 0 (Real.pi / 2 + Real.arctan (m / 2)), 0 < f' s := by
    intro s hs
    let θ := Real.arctan (m / 2)
    have hcosθ_pos : 0 < Real.cos θ := by rw [Real.cos_arctan]; positivity
    have htan : (m / 2) * Real.cos θ = Real.sin θ := by
      rw [Real.cos_arctan, Real.sin_arctan]; ring
    have hprod : f' s * Real.cos θ = Real.cos (s - θ) := by
      rw [Real.cos_sub]; dsimp [f']; linear_combination Real.sin s * htan
    have hcos_pos : 0 < Real.cos (s - θ) := Real.cos_pos_of_mem_Ioo
      ⟨by dsimp [θ]; linarith [hs.1, Real.arctan_lt_pi_div_two (m / 2)],
       by dsimp [θ]; linarith [hs.2]⟩
    nlinarith
  have hf_mono : StrictMonoOn f (Icc 0 (Real.pi / 2 + Real.arctan (m / 2))) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun s _ ↦ (hf_deriv s).continuousAt.continuousWithinAt) ?_
    rw [interior_Icc]; intro s hs; rw [(hf_deriv s).deriv]; exact hf'_pos s hs
  have hf_maps : ∀ s ∈ Icc 0 (Real.pi / 2 + Real.arctan (m / 2)),
      f s ∈ Icc 0 (yStar (1 / 2) m) := fun s hs ↦
    ⟨hf_zero ▸ hf_mono.monotoneOn ⟨le_rfl, hT_pos.le⟩ hs hs.1,
     hf_T ▸ hf_mono.monotoneOn hs ⟨hT_pos.le, le_rfl⟩ hs.2⟩
  have hf_ioo : ∀ s ∈ Ioo 0 (Real.pi / 2 + Real.arctan (m / 2)),
      f s ∈ Ioo 0 (yStar (1 / 2) m) := fun s hs ↦
    ⟨hf_zero ▸ hf_mono ⟨le_rfl, hT_pos.le⟩ ⟨hs.1.le, hs.2.le⟩ hs.1,
     hf_T ▸ hf_mono ⟨hs.1.le, hs.2.le⟩ ⟨hT_pos.le, le_rfl⟩ hs.2⟩
  refine ⟨hf_maps t ht, ?_⟩
  have hF_cont : ContinuousOn (fun s ↦ bigPsi (1 / 2) m (f s)) (Icc 0 t) :=
    (continuousOn_bigPsi half_pos half_ne_one (half_admissible m)).comp
      (fun s _ ↦ (hf_deriv s).continuousAt.continuousWithinAt)
      fun s hs ↦ hf_maps s ⟨hs.1, hs.2.trans ht.2⟩
  have hF_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt (fun r ↦ bigPsi (1 / 2) m (f r)) 1 s := by
    intro s hs
    have hsT : s ∈ Ioo 0 (Real.pi / 2 + Real.arctan (m / 2)) := ⟨hs.1, hs.2.trans_le ht.2⟩
    have hpsi_eq : psi (1 / 2) m (f s) = f' s ^ 2 := by
      rw [psi_def, show (2 : ℝ) * (1 - 1 / 2) = 1 by norm_num, Real.rpow_one]
      have hsc : Real.sin s ^ 2 + Real.cos s ^ 2 = 1 := Real.sin_sq_add_cos_sq s
      dsimp [f, f']; linear_combination -(1 + m ^ 2 / 4) * hsc
    have hsqrt_eq : Real.sqrt (psi (1 / 2) m (f s)) = f' s := by
      rw [hpsi_eq, Real.sqrt_sq (hf'_pos s hsT).le]
    have hd_comp := (hasDerivAt_bigPsi half_pos half_ne_one (half_admissible m)
      (hf_ioo s hsT)).comp s (hf_deriv s)
    rwa [hsqrt_eq, one_div_mul_cancel (hf'_pos s hsT).ne'] at hd_comp
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hF_cont hF_deriv
    intervalIntegrable_const
  simpa [hf_zero] using hint.symm

/-- Closed-form half-period `t_* = π / 2 + arctan(m / 2)` when `a = 1 / 2`. -/
theorem tStar_one_half (m : ℝ) : tStar (1 / 2) m = Real.pi / 2 + Real.arctan (m / 2) := by
  have hT_pos : 0 < Real.pi / 2 + Real.arctan (m / 2) := by
    linarith [Real.neg_pi_div_two_lt_arctan (m / 2)]
  rw [tStar_def, ← profile_one_half_at_T m, (bigPsi_comp_profile_one_half m ⟨hT_pos.le, le_rfl⟩).2]

/-- Closed-form profile `Υ(t) = sin t + (m / 2)(1 - cos t)` on `[0, 2 t_*]` when `a = 1 / 2`. -/
theorem upsilon_one_half (m : ℝ) {t : ℝ} (ht : t ∈ Icc 0 (2 * tStar (1 / 2) m)) :
    upsilon (1 / 2) m t = Real.sin t + (m / 2) * (1 - Real.cos t) := by
  let θ := Real.arctan (m / 2)
  let T := Real.pi / 2 + θ
  have hts_eq : tStar (1 / 2) m = T := tStar_one_half m
  have hhalf : ∀ s ∈ Icc 0 T,
      upsilon (1 / 2) m s = Real.sin s + (m / 2) * (1 - Real.cos s) := by
    intro s hs
    rcases bigPsi_comp_profile_one_half m hs with ⟨hmem, hpsi_eq⟩
    rw [← upsilon_bigPsi half_pos half_ne_one (half_admissible m) hmem, hpsi_eq]
  rcases le_total t T with hle | hge
  · exact hhalf t ⟨ht.1, hle⟩
  · have hsub_mem : 2 * T - t ∈ Icc 0 T := ⟨by linarith [ht.2, hts_eq], by linarith [hge]⟩
    have hsym : upsilon (1 / 2) m t = upsilon (1 / 2) m (2 * T - t) := by
      rw [← hts_eq, upsilon_symm]
    rw [hsym, hhalf (2 * T - t) hsub_mem, show 2 * T - t = (2 * θ - t) + Real.pi by dsimp [T]; ring,
      Real.sin_add_pi, Real.cos_add_pi, Real.sin_sub, Real.cos_sub, Real.sin_two_mul,
      Real.cos_two_mul']
    have hcosθ : Real.cos θ ^ 2 = 1 / (1 + (m / 2) ^ 2) := by
      rw [Real.cos_arctan, one_div_pow, Real.sq_sqrt (by positivity)]
    have hsinθ : Real.sin θ ^ 2 = (m / 2) ^ 2 / (1 + (m / 2) ^ 2) := by
      rw [Real.sin_arctan, div_pow, Real.sq_sqrt (by positivity)]
    have hscθ : Real.sin θ * Real.cos θ = (m / 2) / (1 + (m / 2) ^ 2) := by
      rw [Real.sin_arctan, Real.cos_arctan, div_mul_div_comm, mul_one,
        Real.mul_self_sqrt (by positivity)]
    have hden : (1 + (m / 2) ^ 2) ≠ 0 := by positivity
    have hsc2 : 2 * Real.sin θ * Real.cos θ = m / (1 + (m / 2) ^ 2) := by
      linear_combination 2 * hscθ
    rw [hsc2, hcosθ, hsinθ]; field_simp [hden]; ring

end Papers.arxiv_2203_11663
