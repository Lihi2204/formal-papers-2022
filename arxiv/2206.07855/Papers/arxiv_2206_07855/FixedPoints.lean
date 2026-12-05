/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amanda E Hampton, James D Meiss,
   "Visualizing Attractors of the Three-Dimensional Generalized H\'{e}non Map", arXiv:2206.07855
   (v1), https://arxiv.org/abs/2206.07855, DOI: https://doi.org/10.1063/5.0103436. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2206_07855.Defs
public import PaperLib.Dynamics.DiscreteStability.CubicSchurStability

import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Fixed Points and Codimension-One Bifurcations of the 3D Generalized Hénon Map

This module formalizes Section 3 of Hampton–Meiss, classifying the fixed points `ξ_±` of the
normalized 3D generalized Hénon map `q3dMap δ α 0 σ a b c` (`a + b + c = 1`), their Jacobian
invariants `(t_±, s_±, δ)`, the fixed-point line in the `(t, s)`-plane, the impossibility of
`ξ_+` being discrete-time attracting, the uniqueness and Schur stability triangle of `ξ_-`,
the codimension-one period-doubling (`x_PD`, `α_PD`) and Neimark–Sacker (`x_NS`, `α_NS`) loci,
and a concrete attracting fixed-point witness in the `(SC)` parameter regime.

## Main declarations

* `Papers.arxiv_2206_07855.isFixedPt_q3dMap_fixedPtVec_iff`, `isFixedPt_q3dMap_normalized_iff`,
  `exists_isFixedPt_iff_le_alphaSN`, `isFixedPt_q3dMap_xPlus`, `isFixedPt_q3dMap_xMinus`,
  `isFixedPt_q3dMap_iff_eq_xPlus_or_xMinus`, `alphaBif_iff`,
  `fixedPt_quad_eq_zero_iff_alphaBif`.
* `Papers.arxiv_2206_07855.fixedPt_trace_secondTrace_general`, `fixedPt_trace_secondTrace`,
  `fixedPt_ts_line_general`, `fixedPt_ts_line`, `tSN`, `tSN_def`, `fixedPt_sn_offset`,
  `not_isDiscreteAttractingPt_xPlus`, `isDiscreteAttractingPt_fixedPt_eq_xMinus`,
  `isDiscreteAttractingPt_xMinus_iff`, `isDiscreteAttractingPt_xMinus_iff_of_abs_lt_one`.
* `Papers.arxiv_2206_07855.born_above_PD_iff`, `xPD`, `alphaPD`, `fixedPt_pd_line_iff`,
  `alphaPD_le_alphaSN`, `xMinus_at_alphaPD`, `xPlus_at_alphaPD`.
* `Papers.arxiv_2206_07855.xNS`, `alphaNS`, `fixedPt_ns_line_general_iff`,
  `fixedPt_ns_line_iff`, `alphaNS_le_alphaSN`, `fixedPt_ns_multipliers`,
  `sc_witness_isDiscreteAttractingPt`.

## Source correspondence

* Section 3 (`3DBif.tex:494-620`): `\Eq{FixedPoints}`, `\Eq{alphaBif}`, `DL`,
  `\Eq{tsFixedPts}`, `\Eq{FixedPttstrace}`, `t_{SN}`, `s_\pm - t_\pm - \delta + 1`,
  `\Eq{x_pd}`, `\Eq{x_NS}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_07855

open Matrix Polynomial Filter
open scoped Matrix

/-! ### Section 1: Fixed points of normalized `q3dMap` -/

/-- A diagonal vector `fixedPtVec x = (x, x, x)` is a fixed point of the normalized map
`q3dMap δ α 0 σ a b c` (`a + b + c = 1`) iff `x ^ 2 - (σ - δ + 1) * x + α = 0`. -/
theorem isFixedPt_q3dMap_fixedPtVec_iff {a b c : ℝ} (habc : a + b + c = 1)
    (δ α σ x : ℝ) :
    Function.IsFixedPt (q3dMap δ α 0 σ a b c) (fixedPtVec x) ↔
      x ^ 2 - (σ - δ + 1) * x + α = 0 := by
  have hid : δ * x + (α - σ * x + a * x ^ 2 + b * x * x + c * x ^ 2) - x =
      (a + b + c) * x ^ 2 - (σ - δ + 1) * x + α := by ring
  constructor
  · intro h
    have h0 := congrFun h 0
    simp only [q3dMap_zero, fixedPtVec_apply, q3dQuad_apply, zero_mul, add_zero] at h0
    rw [← sub_eq_zero, hid, habc, one_mul] at h0; exact h0
  · intro hx
    ext i; fin_cases i
    · change q3dMap δ α 0 σ a b c (fixedPtVec x) 0 = fixedPtVec x 0
      simp only [q3dMap_zero, fixedPtVec_apply, q3dQuad_apply, zero_mul, add_zero]
      rw [← sub_eq_zero, hid, habc, one_mul]; exact hx
    · change q3dMap δ α 0 σ a b c (fixedPtVec x) 1 = fixedPtVec x 1; simp
    · change q3dMap δ α 0 σ a b c (fixedPtVec x) 2 = fixedPtVec x 2; simp

/-- Fixed-point characterization for `q3dMap δ α 0 σ a b c` under `a + b + c = 1`: every fixed
point has diagonal form `fixedPtVec x` with `x ^ 2 - (σ - δ + 1) * x + α = 0`. -/
theorem isFixedPt_q3dMap_normalized_iff {a b c : ℝ} (habc : a + b + c = 1)
    (δ α σ : ℝ) (ξ : Fin 3 → ℝ) :
    Function.IsFixedPt (q3dMap δ α 0 σ a b c) ξ ↔
      ∃ x : ℝ, ξ = fixedPtVec x ∧ x ^ 2 - (σ - δ + 1) * x + α = 0 := by
  constructor
  · intro hξ
    have h01 : ξ 0 = ξ 1 := by simpa [Function.IsFixedPt] using congrFun hξ 1
    have h12 : ξ 1 = ξ 2 := by simpa [Function.IsFixedPt] using congrFun hξ 2
    have hvec : ξ = fixedPtVec (ξ 0) := by ext i; fin_cases i <;> simp [h01, h12]
    refine ⟨ξ 0, hvec, ?_⟩
    rw [hvec] at hξ
    exact (isFixedPt_q3dMap_fixedPtVec_iff habc δ α σ (ξ 0)).mp hξ
  · rintro ⟨x, rfl, hx⟩
    exact (isFixedPt_q3dMap_fixedPtVec_iff habc δ α σ x).mpr hx

/-- Identity `α_SN - x * (2 * x_SN - x) = (x - x_SN) ^ 2`. -/
theorem alphaSN_sub_alphaBif (δ σ x : ℝ) :
    alphaSN δ σ - x * (2 * xSN δ σ - x) = (x - xSN δ σ) ^ 2 := by
  rw [alphaSN_def, xSN_def]; ring

/-- Universal saddle–node upper bound `x * (2 * x_SN - x) ≤ α_SN`. -/
theorem alphaBif_le_alphaSN (δ σ x : ℝ) :
    x * (2 * xSN δ σ - x) ≤ alphaSN δ σ := by
  have h := sq_nonneg (x - xSN δ σ)
  rw [← alphaSN_sub_alphaBif] at h; linarith

/-- Bifurcation parameterization `(x - x_SN) ^ 2 = α_SN - α ↔ α = x * (2 * x_SN - x)`. -/
theorem alphaBif_iff (δ α σ x : ℝ) :
    (x - xSN δ σ) ^ 2 = alphaSN δ σ - α ↔ α = x * (2 * xSN δ σ - x) := by
  rw [← alphaSN_sub_alphaBif]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Fixed-point quadratic equation expressed via `α_Bif`:
`x ^ 2 - (σ - δ + 1) * x + α = 0 ↔ α = x * (2 * x_SN - x)`. -/
theorem fixedPt_quad_eq_zero_iff_alphaBif (δ α σ x : ℝ) :
    x ^ 2 - (σ - δ + 1) * x + α = 0 ↔ α = x * (2 * xSN δ σ - x) := by
  rw [xSN_def]
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

/-- Saddle–node relation `x_SN ^ 2 = α_SN`. -/
theorem xSN_sq_eq_alphaSN (δ σ : ℝ) : xSN δ σ ^ 2 = alphaSN δ σ := by
  rw [xSN_def, alphaSN_def]; ring

/-- At `α = α_SN`, `x_+` coincides with `x_SN`. -/
theorem xPlus_at_alphaSN (δ σ : ℝ) : xPlus δ (alphaSN δ σ) σ = xSN δ σ := by
  rw [xPlus_def, sub_self, Real.sqrt_zero, add_zero]

/-- At `α = α_SN`, `x_-` coincides with `x_SN`. -/
theorem xMinus_at_alphaSN (δ σ : ℝ) : xMinus δ (alphaSN δ σ) σ = xSN δ σ := by
  rw [xMinus_def, sub_self, Real.sqrt_zero, sub_zero]

/-- Strict ordering `x_- < x_SN < x_+` whenever `α < α_SN`. -/
theorem xMinus_lt_xSN_lt_xPlus {δ α σ : ℝ} (hα : α < alphaSN δ σ) :
    xMinus δ α σ < xSN δ σ ∧ xSN δ σ < xPlus δ α σ := by
  have hpos : 0 < Real.sqrt (alphaSN δ σ - α) := Real.sqrt_pos.mpr (sub_pos.mpr hα)
  rw [xMinus_def, xPlus_def]; exact ⟨by linarith, by linarith⟩

/-- Non-strict ordering `x_- ≤ x_SN ≤ x_+`. -/
theorem xMinus_le_xSN_le_xPlus (δ α σ : ℝ) :
    xMinus δ α σ ≤ xSN δ σ ∧ xSN δ σ ≤ xPlus δ α σ := by
  have hnn : 0 ≤ Real.sqrt (alphaSN δ σ - α) := Real.sqrt_nonneg _
  rw [xMinus_def, xPlus_def]; exact ⟨by linarith, by linarith⟩

/-- For `α ≤ α_SN` and `a + b + c = 1`, `fixedPtVec (xPlus δ α σ)` is a fixed point of
`q3dMap δ α 0 σ a b c`. -/
theorem isFixedPt_q3dMap_xPlus {a b c : ℝ} (habc : a + b + c = 1) {δ α σ : ℝ}
    (hα : α ≤ alphaSN δ σ) :
    Function.IsFixedPt (q3dMap δ α 0 σ a b c) (fixedPtVec (xPlus δ α σ)) := by
  rw [isFixedPt_q3dMap_fixedPtVec_iff habc, fixedPt_quad_eq_zero_iff_alphaBif, ← alphaBif_iff,
    xPlus_def, add_sub_cancel_left, Real.sq_sqrt (sub_nonneg.mpr hα)]

/-- For `α ≤ α_SN` and `a + b + c = 1`, `fixedPtVec (xMinus δ α σ)` is a fixed point of
`q3dMap δ α 0 σ a b c`. -/
theorem isFixedPt_q3dMap_xMinus {a b c : ℝ} (habc : a + b + c = 1) {δ α σ : ℝ}
    (hα : α ≤ alphaSN δ σ) :
    Function.IsFixedPt (q3dMap δ α 0 σ a b c) (fixedPtVec (xMinus δ α σ)) := by
  rw [isFixedPt_q3dMap_fixedPtVec_iff habc, fixedPt_quad_eq_zero_iff_alphaBif, ← alphaBif_iff,
    xMinus_def, sub_sub_cancel_left, neg_sq, Real.sq_sqrt (sub_nonneg.mpr hα)]

/-- Exact fixed-point set of `q3dMap δ α 0 σ a b c` under `a + b + c = 1`: `ξ` is fixed iff
`α ≤ α_SN` and `ξ` is `fixedPtVec (x_+)` or `fixedPtVec (x_-)`. -/
theorem isFixedPt_q3dMap_iff_eq_xPlus_or_xMinus {a b c : ℝ} (habc : a + b + c = 1)
    (δ α σ : ℝ) (ξ : Fin 3 → ℝ) :
    Function.IsFixedPt (q3dMap δ α 0 σ a b c) ξ ↔
      α ≤ alphaSN δ σ ∧
        (ξ = fixedPtVec (xPlus δ α σ) ∨ ξ = fixedPtVec (xMinus δ α σ)) := by
  constructor
  · intro hξ
    obtain ⟨x, rfl, hx⟩ := (isFixedPt_q3dMap_normalized_iff habc δ α σ ξ).mp hξ
    rw [fixedPt_quad_eq_zero_iff_alphaBif, ← alphaBif_iff] at hx
    have hα : α ≤ alphaSN δ σ := by linarith [sq_nonneg (x - xSN δ σ)]
    have hsq : (x - xSN δ σ) ^ 2 = Real.sqrt (alphaSN δ σ - α) ^ 2 := by
      rw [hx, Real.sq_sqrt (sub_nonneg.mpr hα)]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · exact ⟨hα, Or.inl (by rw [show x = xPlus δ α σ by rw [xPlus_def]; linarith])⟩
    · exact ⟨hα, Or.inr (by rw [show x = xMinus δ α σ by rw [xMinus_def]; linarith])⟩
  · rintro ⟨hα, rfl | rfl⟩
    · exact isFixedPt_q3dMap_xPlus habc hα
    · exact isFixedPt_q3dMap_xMinus habc hα

/-- Existence of a fixed point of `q3dMap δ α 0 σ a b c` (`a + b + c = 1`) holds iff
`α ≤ α_SN`. -/
theorem exists_isFixedPt_iff_le_alphaSN {a b c : ℝ} (habc : a + b + c = 1) (δ α σ : ℝ) :
    (∃ ξ : Fin 3 → ℝ, Function.IsFixedPt (q3dMap δ α 0 σ a b c) ξ) ↔ α ≤ alphaSN δ σ :=
  ⟨fun ⟨_, hξ⟩ ↦ ((isFixedPt_q3dMap_iff_eq_xPlus_or_xMinus habc δ α σ _).mp hξ).1,
   fun hα ↦ ⟨fixedPtVec (xMinus δ α σ), isFixedPt_q3dMap_xMinus habc hα⟩⟩

/-! ### Section 2: Trace, second trace, and fixed-point line in the `(t, s)`-plane -/

/-- General-`τ` trace, second trace, and determinant of `q3dJacobian` at `fixedPtVec x`. -/
theorem fixedPt_trace_secondTrace_general (δ τ σ a b c x : ℝ) :
    (q3dJacobian δ τ σ a b c (fixedPtVec x)).trace = τ + (2 * a + b) * x ∧
    (q3dJacobian δ τ σ a b c (fixedPtVec x)).principalMinorSum 2 = σ - (b + 2 * c) * x ∧
    (q3dJacobian δ τ σ a b c (fixedPtVec x)).det = δ := by
  refine ⟨?_, ?_, det_q3dJacobian δ τ σ a b c (fixedPtVec x)⟩
  · rw [trace_q3dJacobian, fixedPtVec_apply, fixedPtVec_apply]; ring
  · rw [principalMinorSum_two_q3dJacobian, fixedPtVec_apply, fixedPtVec_apply]; ring

/-- Normalized (`τ = 0`) trace, second trace, and determinant of `q3dJacobian` at
`fixedPtVec x`. -/
theorem fixedPt_trace_secondTrace (δ σ a b c x : ℝ) :
    (q3dJacobian δ 0 σ a b c (fixedPtVec x)).trace = (2 * a + b) * x ∧
    (q3dJacobian δ 0 σ a b c (fixedPtVec x)).principalMinorSum 2 = σ - (b + 2 * c) * x ∧
    (q3dJacobian δ 0 σ a b c (fixedPtVec x)).det = δ := by
  simpa using fixedPt_trace_secondTrace_general δ 0 σ a b c x

/-- General-`τ` fixed-point line in the `(t, s)`-plane under `a + b + c = 1`:
`(1 + a - c) * (s - σ) = -(1 - a + c) * (t - τ)`. -/
theorem fixedPt_ts_line_general {a b c : ℝ} (habc : a + b + c = 1) (δ τ σ x : ℝ) :
    (1 + a - c) * ((q3dJacobian δ τ σ a b c (fixedPtVec x)).principalMinorSum 2 - σ) =
      -(1 - a + c) * ((q3dJacobian δ τ σ a b c (fixedPtVec x)).trace - τ) := by
  obtain ⟨ht, hs, _⟩ := fixedPt_trace_secondTrace_general δ τ σ a b c x
  rw [ht, hs]
  have h1 : 2 * a + b = 1 + a - c := by linear_combination habc
  have h2 : b + 2 * c = 1 - a + c := by linear_combination habc
  rw [h1, h2]; ring

/-- Normalized (`τ = 0`) fixed-point line in the `(t, s)`-plane under `a + b + c = 1`:
`(1 + a - c) * (s - σ) = -(1 - a + c) * t`. -/
theorem fixedPt_ts_line {a b c : ℝ} (habc : a + b + c = 1) (δ σ x : ℝ) :
    (1 + a - c) * ((q3dJacobian δ 0 σ a b c (fixedPtVec x)).principalMinorSum 2 - σ) =
      -(1 - a + c) * (q3dJacobian δ 0 σ a b c (fixedPtVec x)).trace := by
  simpa using fixedPt_ts_line_general habc δ 0 σ x

/-- Saddle–node birth trace `t_SN = (σ - δ + 1) * (1 + a - c) / 2`. -/
noncomputable def tSN (a c δ σ : ℝ) : ℝ :=
  (σ - δ + 1) * (1 + a - c) / 2

/-- Definitional equation for `tSN`. -/
theorem tSN_def (a c δ σ : ℝ) :
    tSN a c δ σ = (σ - δ + 1) * (1 + a - c) / 2 := by
  rw [tSN]

/-- At `x_SN`, the Jacobian trace equals `tSN a c δ σ` under `a + b + c = 1`. -/
theorem tSN_eq_trace_xSN {a b c : ℝ} (habc : a + b + c = 1) (δ σ : ℝ) :
    (q3dJacobian δ 0 σ a b c (fixedPtVec (xSN δ σ))).trace = tSN a c δ σ := by
  rw [(fixedPt_trace_secondTrace δ σ a b c (xSN δ σ)).1, xSN_def, tSN_def]
  rw [show 2 * a + b = 1 + a - c by linear_combination habc]; ring

/-- At `x_SN`, the second trace equals `tSN a c δ σ + δ - 1` under `a + b + c = 1`. -/
theorem sSN_eq_principalMinorSum_xSN {a b c : ℝ} (habc : a + b + c = 1) (δ σ : ℝ) :
    (q3dJacobian δ 0 σ a b c (fixedPtVec (xSN δ σ))).principalMinorSum 2 =
      tSN a c δ σ + δ - 1 := by
  rw [(fixedPt_trace_secondTrace δ σ a b c (xSN δ σ)).2.1, xSN_def, tSN_def]
  rw [show b + 2 * c = 1 - a + c by linear_combination habc]; ring

/-- The saddle–node birth point `(t_SN, t_SN + δ - 1)` lies on the `(t, s)` fixed-point line. -/
theorem tSN_on_fixedPt_ts_line (a c δ σ : ℝ) :
    (1 + a - c) * ((tSN a c δ σ + δ - 1) - σ) = -(1 - a + c) * tSN a c δ σ := by
  rw [tSN_def]; ring

/-- The saddle–node birth point `(t_SN, t_SN + δ - 1)` lies on the SN locus `1 ∈ roots`. -/
theorem cubicBifPoly_tSN_isRoot_one (a c δ σ : ℝ) :
    (Polynomial.cubicBifPoly (tSN a c δ σ) (tSN a c δ σ + δ - 1) δ).IsRoot 1 :=
  (Polynomial.cubicBifPoly_isRoot_one_iff _ _ _).mpr rfl

/-! ### Section 3: SN offset, instability of `ξ_+`, and stability triangle for `ξ_-` -/

/-- General SN offset identity at `fixedPtVec x`: `s - t - δ + 1 = σ - δ + 1 - 2 * x`. -/
theorem fixedPt_sn_offset_at {a b c : ℝ} (habc : a + b + c = 1) (δ σ x : ℝ) :
    (q3dJacobian δ 0 σ a b c (fixedPtVec x)).principalMinorSum 2 -
      (q3dJacobian δ 0 σ a b c (fixedPtVec x)).trace - δ + 1 = σ - δ + 1 - 2 * x := by
  obtain ⟨ht, hs, _⟩ := fixedPt_trace_secondTrace δ σ a b c x
  rw [ht, hs]
  linear_combination -2 * x * habc

/-- **SN offset for `ξ_+` and `ξ_-`**: under `a + b + c = 1` and `α ≤ α_SN`, `ξ_+` lies below the
SN line (`s_+ - t_+ - δ + 1 = -2 * √(α_SN - α)`) and `ξ_-` lies above it
(`s_- - t_- - δ + 1 = 2 * √(α_SN - α)`). -/
theorem fixedPt_sn_offset {a b c : ℝ} (habc : a + b + c = 1) {δ α σ : ℝ}
    (hα : α ≤ alphaSN δ σ) :
    ((q3dJacobian δ 0 σ a b c (fixedPtVec (xPlus δ α σ))).principalMinorSum 2 -
        (q3dJacobian δ 0 σ a b c (fixedPtVec (xPlus δ α σ))).trace - δ + 1 =
      σ - δ + 1 - 2 * xPlus δ α σ) ∧
    (σ - δ + 1 - 2 * xPlus δ α σ = -2 * Real.sqrt (alphaSN δ σ - α)) ∧
    ((q3dJacobian δ 0 σ a b c (fixedPtVec (xMinus δ α σ))).principalMinorSum 2 -
        (q3dJacobian δ 0 σ a b c (fixedPtVec (xMinus δ α σ))).trace - δ + 1 =
      σ - δ + 1 - 2 * xMinus δ α σ) ∧
    (σ - δ + 1 - 2 * xMinus δ α σ = 2 * Real.sqrt (alphaSN δ σ - α)) ∧
    ((σ - δ + 1 - 2 * xPlus δ α σ) ^ 2 = 4 * (alphaSN δ σ - α)) := by
  have hp : σ - δ + 1 - 2 * xPlus δ α σ = -2 * Real.sqrt (alphaSN δ σ - α) := by
    rw [xPlus_def, xSN_def]; ring
  have hm : σ - δ + 1 - 2 * xMinus δ α σ = 2 * Real.sqrt (alphaSN δ σ - α) := by
    rw [xMinus_def, xSN_def]; ring
  refine ⟨fixedPt_sn_offset_at habc δ σ _, hp, fixedPt_sn_offset_at habc δ σ _, hm, ?_⟩
  rw [hp]; nlinarith [Real.sq_sqrt (sub_nonneg.mpr hα)]

private lemma complexifiedSpectrum_fderiv_q3dMap_eq {δ α τ σ a b c : ℝ} (ξ : Fin 3 → ℝ) :
    Dynamics.complexifiedSpectrum (fderiv ℝ (q3dMap δ α τ σ a b c) ξ).toLinearMap =
      Dynamics.complexifiedSpectrum (Matrix.toLin' (q3dJacobian δ τ σ a b c ξ)) := by
  rw [Dynamics.complexifiedSpectrum_fderiv_eq_toLin'_jacobianMatrix, jacobianMatrix_q3dMap]

private lemma aeval_ofReal_eq_zero_of_eval_eq_zero {p : ℝ[X]} {r : ℝ} (hr : p.eval r = 0) :
    Polynomial.aeval (r : ℂ) p = 0 := by
  have h : Polynomial.aeval (r : ℂ) p = ((p.eval r : ℝ) : ℂ) := by
    rw [← Complex.coe_algebraMap, Polynomial.aeval_algebraMap_apply, Complex.coe_algebraMap,
      Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id]
  rw [h, hr, Complex.ofReal_zero]

/-- At `α = α_SN`, `1` is a multiplier of `q3dMap` at `fixedPtVec (x_SN)`. -/
theorem isDiscreteNonhyperbolicPt_xSN {a b c : ℝ} (habc : a + b + c = 1) (δ σ : ℝ) :
    (1 : ℂ) ∈ Dynamics.complexifiedSpectrum
        (fderiv ℝ (q3dMap δ (alphaSN δ σ) 0 σ a b c) (fixedPtVec (xSN δ σ))).toLinearMap ∧
      Dynamics.IsDiscreteNonhyperbolicPt (q3dMap δ (alphaSN δ σ) 0 σ a b c)
        (fixedPtVec (xSN δ σ)) := by
  have hmem : (1 : ℂ) ∈ Dynamics.complexifiedSpectrum
      (fderiv ℝ (q3dMap δ (alphaSN δ σ) 0 σ a b c) (fixedPtVec (xSN δ σ))).toLinearMap := by
    rw [complexifiedSpectrum_fderiv_q3dMap_eq,
      Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly,
      Matrix.charpoly_fin_three_eq_cubicBifPoly]
    have hsn : (q3dJacobian δ 0 σ a b c (fixedPtVec (xSN δ σ))).principalMinorSum 2 =
        (q3dJacobian δ 0 σ a b c (fixedPtVec (xSN δ σ))).trace +
          (q3dJacobian δ 0 σ a b c (fixedPtVec (xSN δ σ))).det - 1 := by
      rw [tSN_eq_trace_xSN habc, sSN_eq_principalMinorSum_xSN habc, det_q3dJacobian]
    exact aeval_ofReal_eq_zero_of_eval_eq_zero
      ((Polynomial.cubicBifPoly_isRoot_one_iff _ _ _).mpr hsn)
  have hfp : Function.IsFixedPt (q3dMap δ (alphaSN δ σ) 0 σ a b c) (fixedPtVec (xSN δ σ)) := by
    rw [← xPlus_at_alphaSN δ σ]; exact isFixedPt_q3dMap_xPlus habc le_rfl
  exact ⟨hmem, hfp, differentiableAt_q3dMap _ _ _ _ _ _ _ _, (1 : ℂ), hmem, norm_one⟩

/-- Whenever `α < α_SN`, `fixedPtVec (x_+)` has a real multiplier `r > 1`. -/
theorem exists_real_multiplier_gt_one_xPlus {a b c : ℝ} (habc : a + b + c = 1)
    {δ α σ : ℝ} (hα : α < alphaSN δ σ) :
    ∃ r : ℝ, 1 < r ∧
      (r : ℂ) ∈ Dynamics.complexifiedSpectrum
        (fderiv ℝ (q3dMap δ α 0 σ a b c) (fixedPtVec (xPlus δ α σ))).toLinearMap := by
  let J := q3dJacobian δ 0 σ a b c (fixedPtVec (xPlus δ α σ))
  let p := Polynomial.cubicBifPoly J.trace (J.principalMinorSum 2) J.det
  have hlt : J.principalMinorSum 2 < J.trace + J.det - 1 := by
    have hdet : J.det = δ := det_q3dJacobian _ _ _ _ _ _ _
    have hoff := (fixedPt_sn_offset habc hα.le).1
    have hp := (fixedPt_sn_offset habc hα.le).2.1
    have hpos : 0 < Real.sqrt (alphaSN δ σ - α) := Real.sqrt_pos.mpr (sub_pos.mpr hα)
    linarith
  have hp1 : p.eval 1 < 0 := by rw [Polynomial.eval_cubicBifPoly]; linarith
  have htend : Tendsto (fun x : ℝ ↦ p.eval x) atTop atTop :=
    p.tendsto_atTop_of_leadingCoeff_nonneg
      (by rw [Polynomial.degree_eq_natDegree (Polynomial.cubicBifPoly_monic _ _ _).ne_zero,
        Polynomial.natDegree_cubicBifPoly]; norm_num)
      (by rw [(Polynomial.cubicBifPoly_monic _ _ _).leadingCoeff]; exact zero_le_one)
  obtain ⟨b, hbp, hb1⟩ := ((tendsto_atTop.mp htend 0).and (eventually_ge_atTop (1 : ℝ))).exists
  obtain ⟨r, hr_mem, hr0⟩ :=
    intermediate_value_Icc hb1 p.continuous.continuousOn ⟨hp1.le, hbp⟩
  refine ⟨r, lt_of_le_of_ne hr_mem.1 fun h1r ↦ by rw [← h1r] at hr0; linarith, ?_⟩
  rw [complexifiedSpectrum_fderiv_q3dMap_eq,
    Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly,
    Matrix.charpoly_fin_three_eq_cubicBifPoly]
  exact aeval_ofReal_eq_zero_of_eval_eq_zero hr0

/-- For normalized parameters (`a + b + c = 1`), `fixedPtVec (x_+)` is never a discrete-time
attracting fixed point. -/
theorem not_isDiscreteAttractingPt_xPlus {a b c : ℝ} (habc : a + b + c = 1) (δ α σ : ℝ) :
    ¬ Dynamics.IsDiscreteAttractingPt (q3dMap δ α 0 σ a b c) (fixedPtVec (xPlus δ α σ)) := by
  intro hat
  have hα : α ≤ alphaSN δ σ :=
    ((isFixedPt_q3dMap_iff_eq_xPlus_or_xMinus habc δ α σ _).mp hat.isFixedPt).1
  have hat_lin : Dynamics.IsDiscreteAttracting
      (Matrix.toLin' (q3dJacobian δ 0 σ a b c (fixedPtVec (xPlus δ α σ)))) := by
    have hsp := hat.isDiscreteAttracting
    rwa [Dynamics.isDiscreteAttracting_iff, complexifiedSpectrum_fderiv_q3dMap_eq] at hsp
  have htri := (Dynamics.isDiscreteAttracting_fin_three_iff_triangle _).mp hat_lin
  have hoff := (fixedPt_sn_offset habc hα).1
  have hp := (fixedPt_sn_offset habc hα).2.1
  have hdet : (q3dJacobian δ 0 σ a b c (fixedPtVec (xPlus δ α σ))).det = δ :=
    det_q3dJacobian _ _ _ _ _ _ _
  linarith [htri.1, Real.sqrt_nonneg (alphaSN δ σ - α)]

/-- **Uniqueness of the attracting fixed point**: when `a + b + c = 1`, any discrete-time
attracting fixed point of `q3dMap δ α 0 σ a b c` satisfies `α < α_SN` and equals
`fixedPtVec (x_-)`. -/
theorem isDiscreteAttractingPt_fixedPt_eq_xMinus {a b c : ℝ} (habc : a + b + c = 1)
    {δ α σ : ℝ} {ξ : Fin 3 → ℝ}
    (hat : Dynamics.IsDiscreteAttractingPt (q3dMap δ α 0 σ a b c) ξ) :
    α < alphaSN δ σ ∧ ξ = fixedPtVec (xMinus δ α σ) := by
  obtain ⟨hα, hplus | hminus⟩ :=
    (isFixedPt_q3dMap_iff_eq_xPlus_or_xMinus habc δ α σ ξ).mp hat.isFixedPt
  · exfalso; rw [hplus] at hat; exact not_isDiscreteAttractingPt_xPlus habc δ α σ hat
  · refine ⟨lt_of_le_of_ne hα ?_, hminus⟩
    rintro rfl
    rw [hminus, xMinus_at_alphaSN] at hat
    exact hat.not_isDiscreteNonhyperbolicPt (isDiscreteNonhyperbolicPt_xSN habc δ σ).2

/-- **Schur stability triangle for `ξ_-`**: under `a + b + c = 1`, `fixedPtVec (x_-)` is a
discrete-time attracting fixed point iff `α < α_SN`, `|δ| < 1`, and `(t_-, s_-)` satisfies the
remaining two open sides (`PD` and `NS`) of the cubic Schur triangle. -/
theorem isDiscreteAttractingPt_xMinus_iff {a b c : ℝ} (habc : a + b + c = 1) (δ α σ : ℝ) :
    Dynamics.IsDiscreteAttractingPt (q3dMap δ α 0 σ a b c) (fixedPtVec (xMinus δ α σ)) ↔
      α < alphaSN δ σ ∧ |δ| < 1 ∧
        -((2 * a + b) * xMinus δ α σ) - δ - 1 < σ - (b + 2 * c) * xMinus δ α σ ∧
        σ - (b + 2 * c) * xMinus δ α σ < δ * ((2 * a + b) * xMinus δ α σ - δ) + 1 := by
  let x := xMinus δ α σ
  let J := q3dJacobian δ 0 σ a b c (fixedPtVec x)
  have htr : J.trace = (2 * a + b) * x := (fixedPt_trace_secondTrace δ σ a b c x).1
  have hs : J.principalMinorSum 2 = σ - (b + 2 * c) * x :=
    (fixedPt_trace_secondTrace δ σ a b c x).2.1
  have hd : J.det = δ := det_q3dJacobian _ _ _ _ _ _ _
  have hoff : J.principalMinorSum 2 - J.trace - δ + 1 = 2 * Real.sqrt (alphaSN δ σ - α) := by
    rw [fixedPt_sn_offset_at habc]; dsimp [x]; rw [xMinus_def, xSN_def]; ring
  have hsn_iff : J.trace + J.det - 1 < J.principalMinorSum 2 ↔ α < alphaSN δ σ := by
    rw [hd]
    exact ⟨fun h ↦ by linarith [Real.sqrt_pos.mp (by linarith : 0 < Real.sqrt (alphaSN δ σ - α))],
      fun hα ↦ by linarith [Real.sqrt_pos.mpr (sub_pos.mpr hα)]⟩
  have hspec_iff :
      Dynamics.IsDiscreteAttracting (fderiv ℝ (q3dMap δ α 0 σ a b c) (fixedPtVec x)).toLinearMap ↔
        Dynamics.IsDiscreteAttracting (Matrix.toLin' J) := by
    simp only [Dynamics.isDiscreteAttracting_iff, complexifiedSpectrum_fderiv_q3dMap_eq]; rfl
  rw [Dynamics.isDiscreteAttractingPt_iff, hspec_iff,
    Dynamics.isDiscreteAttracting_fin_three_iff_triangle, hsn_iff]
  constructor
  · rintro ⟨_, _, hα, hpd, hns, hdet⟩
    rw [hd] at hdet; rw [htr, hs, hd] at hpd hns
    exact ⟨hα, hdet, hpd, hns⟩
  · rintro ⟨hα, hdet, hpd, hns⟩
    refine ⟨isFixedPt_q3dMap_xMinus habc hα.le, differentiableAt_q3dMap _ _ _ _ _ _ _ _,
      hα, ?_, ?_, ?_⟩
    · rwa [htr, hs, hd]
    · rwa [htr, hs, hd]
    · rwa [hd]

/-- Schur stability triangle equivalence for `ξ_-` under `|δ| < 1`. -/
theorem isDiscreteAttractingPt_xMinus_iff_of_abs_lt_one {a b c : ℝ} (habc : a + b + c = 1)
    {δ : ℝ} (hδ : |δ| < 1) (α σ : ℝ) :
    Dynamics.IsDiscreteAttractingPt (q3dMap δ α 0 σ a b c) (fixedPtVec (xMinus δ α σ)) ↔
      α < alphaSN δ σ ∧
        -((2 * a + b) * xMinus δ α σ) - δ - 1 < σ - (b + 2 * c) * xMinus δ α σ ∧
        σ - (b + 2 * c) * xMinus δ α σ < δ * ((2 * a + b) * xMinus δ α σ - δ) + 1 := by
  rw [isDiscreteAttractingPt_xMinus_iff habc]
  exact ⟨fun ⟨hα, _, h1, h2⟩ ↦ ⟨hα, h1, h2⟩, fun ⟨hα, h1, h2⟩ ↦ ⟨hα, hδ, h1, h2⟩⟩

/-! ### Section 4: Birth relative to `PD`, `x_PD`, and `x_NS` -/

/-- The saddle–node birth point `(t_SN, s_SN)` lies strictly above the period-doubling line
`s = -t - δ - 1` iff `t_SN > -δ`. -/
theorem sSN_gt_PD_iff_born_above_PD (a c δ σ : ℝ) :
    -tSN a c δ σ - δ - 1 < tSN a c δ σ + δ - 1 ↔ tSN a c δ σ > -δ :=
  ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- The fixed points are born above the PD line (`t_SN > -δ`) iff
`(δ - σ - 1) * (1 + a - c) < 2 * δ`. -/
theorem born_above_PD_iff (a c δ σ : ℝ) :
    tSN a c δ σ > -δ ↔ (δ - σ - 1) * (1 + a - c) < 2 * δ := by
  rw [tSN_def]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Period-doubling fixed-point coordinate `x_PD = (σ + δ + 1) / (2 * (c - a))`. -/
noncomputable def xPD (a c δ σ : ℝ) : ℝ :=
  (σ + δ + 1) / (2 * (c - a))

/-- Definitional equation for `xPD`. -/
theorem xPD_def (a c δ σ : ℝ) :
    xPD a c δ σ = (σ + δ + 1) / (2 * (c - a)) := by
  rw [xPD]

/-- Period-doubling parameter value `α_PD = x_PD * (2 * x_SN - x_PD)`. -/
noncomputable def alphaPD (a c δ σ : ℝ) : ℝ :=
  xPD a c δ σ * (2 * xSN δ σ - xPD a c δ σ)

/-- Definitional equation for `alphaPD`. -/
theorem alphaPD_def (a c δ σ : ℝ) :
    alphaPD a c δ σ = xPD a c δ σ * (2 * xSN δ σ - xPD a c δ σ) := by
  rw [alphaPD]

/-- Period-doubling line characterization at `fixedPtVec x`: under `a ≠ c`,
`s = -t - δ - 1` iff `x = xPD a c δ σ`. -/
theorem fixedPt_pd_line_iff {a c : ℝ} (hac : a ≠ c) (δ σ b x : ℝ) :
    (q3dJacobian δ 0 σ a b c (fixedPtVec x)).principalMinorSum 2 =
        -(q3dJacobian δ 0 σ a b c (fixedPtVec x)).trace - δ - 1 ↔
      x = xPD a c δ σ := by
  obtain ⟨ht, hs, _⟩ := fixedPt_trace_secondTrace δ σ a b c x
  rw [ht, hs, xPD_def, eq_div_iff (mul_ne_zero two_ne_zero (sub_ne_zero.mpr hac.symm))]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Characteristic-polynomial PD condition: under `a ≠ c`, `-1` is a multiplier of
`q3dJacobian δ 0 σ a b c (fixedPtVec x)` iff `x = xPD a c δ σ`. -/
theorem isRoot_neg_one_charpoly_q3dJacobian_iff {a c : ℝ} (hac : a ≠ c) (δ σ b x : ℝ) :
    (q3dJacobian δ 0 σ a b c (fixedPtVec x)).charpoly.IsRoot (-1) ↔ x = xPD a c δ σ := by
  rw [Matrix.charpoly_fin_three_eq_cubicBifPoly, Polynomial.cubicBifPoly_isRoot_neg_one_iff,
    det_q3dJacobian]
  exact fixedPt_pd_line_iff hac δ σ b x

/-- Combined fixed-point and PD characterization under `a + b + c = 1` and `a ≠ c`. -/
theorem isFixedPt_q3dMap_and_pd_iff {a b c : ℝ} (habc : a + b + c = 1) (hac : a ≠ c)
    (δ α σ x : ℝ) :
    (Function.IsFixedPt (q3dMap δ α 0 σ a b c) (fixedPtVec x) ∧
        (q3dJacobian δ 0 σ a b c (fixedPtVec x)).charpoly.IsRoot (-1)) ↔
      x = xPD a c δ σ ∧ α = alphaPD a c δ σ := by
  rw [isFixedPt_q3dMap_fixedPtVec_iff habc, fixedPt_quad_eq_zero_iff_alphaBif,
    isRoot_neg_one_charpoly_q3dJacobian_iff hac, alphaPD_def]
  exact ⟨fun ⟨hx, hp⟩ ↦ ⟨hp, by rw [← hp]; exact hx⟩,
    fun ⟨hp, ha⟩ ↦ ⟨by rw [hp, ha], hp⟩⟩

/-- Period-doubling parameter bound `α_PD ≤ α_SN`. -/
theorem alphaPD_le_alphaSN (a c δ σ : ℝ) : alphaPD a c δ σ ≤ alphaSN δ σ := by
  rw [alphaPD_def]; exact alphaBif_le_alphaSN δ σ (xPD a c δ σ)

/-- When `x_PD ≤ x_SN`, the `x_-` branch equals `x_PD` at `α = α_PD`. -/
theorem xMinus_at_alphaPD {a c δ σ : ℝ} (h : xPD a c δ σ ≤ xSN δ σ) :
    xMinus δ (alphaPD a c δ σ) σ = xPD a c δ σ := by
  rw [xMinus_def, alphaPD_def, alphaSN_sub_alphaBif, Real.sqrt_sq_eq_abs,
    abs_of_nonpos (by linarith)]; ring

/-- When `x_SN ≤ x_PD`, the `x_+` branch equals `x_PD` at `α = α_PD`. -/
theorem xPlus_at_alphaPD {a c δ σ : ℝ} (h : xSN δ σ ≤ xPD a c δ σ) :
    xPlus δ (alphaPD a c δ σ) σ = xPD a c δ σ := by
  rw [xPlus_def, alphaPD_def, alphaSN_sub_alphaBif, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (by linarith)]; ring

/-- At `α = α_PD` with `x_PD ≤ x_SN` (`a + b + c = 1`, `a ≠ c`), `ξ_-` is a nonhyperbolic
fixed point with multiplier `-1`. -/
theorem isDiscreteNonhyperbolicPt_xMinus_alphaPD {a b c : ℝ} (habc : a + b + c = 1)
    (hac : a ≠ c) {δ σ : ℝ} (h : xPD a c δ σ ≤ xSN δ σ) :
    (-1 : ℂ) ∈ Dynamics.complexifiedSpectrum
        (fderiv ℝ (q3dMap δ (alphaPD a c δ σ) 0 σ a b c)
          (fixedPtVec (xMinus δ (alphaPD a c δ σ) σ))).toLinearMap ∧
      Dynamics.IsDiscreteNonhyperbolicPt (q3dMap δ (alphaPD a c δ σ) 0 σ a b c)
        (fixedPtVec (xMinus δ (alphaPD a c δ σ) σ)) := by
  rw [xMinus_at_alphaPD h]
  have hmem : (-1 : ℂ) ∈ Dynamics.complexifiedSpectrum
      (fderiv ℝ (q3dMap δ (alphaPD a c δ σ) 0 σ a b c)
        (fixedPtVec (xPD a c δ σ))).toLinearMap := by
    rw [complexifiedSpectrum_fderiv_q3dMap_eq,
      Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly]
    simpa using aeval_ofReal_eq_zero_of_eval_eq_zero
      ((isRoot_neg_one_charpoly_q3dJacobian_iff hac δ σ b (xPD a c δ σ)).mpr rfl)
  have hfp : Function.IsFixedPt (q3dMap δ (alphaPD a c δ σ) 0 σ a b c)
      (fixedPtVec (xPD a c δ σ)) :=
    ((isFixedPt_q3dMap_and_pd_iff habc hac δ (alphaPD a c δ σ) σ (xPD a c δ σ)).mpr
      ⟨rfl, rfl⟩).1
  exact ⟨hmem, hfp, differentiableAt_q3dMap _ _ _ _ _ _ _ _, (-1 : ℂ), hmem, by simp⟩

/-- Neimark–Sacker fixed-point coordinate
`x_NS = (σ - δ * τ + δ ^ 2 - 1) / (δ * (1 + a - c) + (1 - a + c))`. -/
noncomputable def xNS (τ a c δ σ : ℝ) : ℝ :=
  (σ - δ * τ + δ ^ 2 - 1) / (δ * (1 + a - c) + (1 - a + c))

/-- Definitional equation for `xNS`. -/
theorem xNS_def (τ a c δ σ : ℝ) :
    xNS τ a c δ σ = (σ - δ * τ + δ ^ 2 - 1) / (δ * (1 + a - c) + (1 - a + c)) := by
  rw [xNS]

/-- Normalized Neimark–Sacker parameter value `α_NS = x_NS * (2 * x_SN - x_NS)` (at `τ = 0`). -/
noncomputable def alphaNS (a c δ σ : ℝ) : ℝ :=
  xNS 0 a c δ σ * (2 * xSN δ σ - xNS 0 a c δ σ)

/-- Definitional equation for `alphaNS`. -/
theorem alphaNS_def (a c δ σ : ℝ) :
    alphaNS a c δ σ = xNS 0 a c δ σ * (2 * xSN δ σ - xNS 0 a c δ σ) := by
  rw [alphaNS]

/-- General-`τ` Neimark–Sacker line characterization at `fixedPtVec x`: under `a + b + c = 1` and
`δ * (1 + a - c) + (1 - a + c) ≠ 0`, `s = δ * (t - δ) + 1` iff `x = xNS τ a c δ σ`. -/
theorem fixedPt_ns_line_general_iff {a b c : ℝ} (habc : a + b + c = 1)
    {δ : ℝ} (hden : δ * (1 + a - c) + (1 - a + c) ≠ 0) (τ σ x : ℝ) :
    (q3dJacobian δ τ σ a b c (fixedPtVec x)).principalMinorSum 2 =
        δ * ((q3dJacobian δ τ σ a b c (fixedPtVec x)).trace - δ) + 1 ↔
      x = xNS τ a c δ σ := by
  obtain ⟨ht, hs, _⟩ := fixedPt_trace_secondTrace_general δ τ σ a b c x
  rw [ht, hs, xNS_def, eq_div_iff hden]
  rw [show 2 * a + b = 1 + a - c by linear_combination habc,
    show b + 2 * c = 1 - a + c by linear_combination habc]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Normalized (`τ = 0`) Neimark–Sacker line characterization at `fixedPtVec x`. -/
theorem fixedPt_ns_line_iff {a b c : ℝ} (habc : a + b + c = 1)
    {δ : ℝ} (hden : δ * (1 + a - c) + (1 - a + c) ≠ 0) (σ x : ℝ) :
    (q3dJacobian δ 0 σ a b c (fixedPtVec x)).principalMinorSum 2 =
        δ * ((q3dJacobian δ 0 σ a b c (fixedPtVec x)).trace - δ) + 1 ↔
      x = xNS 0 a c δ σ :=
  fixedPt_ns_line_general_iff habc hden 0 σ x

/-- Neimark–Sacker parameter bound `α_NS ≤ α_SN`. -/
theorem alphaNS_le_alphaSN (a c δ σ : ℝ) : alphaNS a c δ σ ≤ alphaSN δ σ := by
  rw [alphaNS_def]; exact alphaBif_le_alphaSN δ σ (xNS 0 a c δ σ)

/-- When `x_NS ≤ x_SN`, the `x_-` branch equals `x_NS` at `α = α_NS`. -/
theorem xMinus_at_alphaNS {a c δ σ : ℝ} (h : xNS 0 a c δ σ ≤ xSN δ σ) :
    xMinus δ (alphaNS a c δ σ) σ = xNS 0 a c δ σ := by
  rw [xMinus_def, alphaNS_def, alphaSN_sub_alphaBif, Real.sqrt_sq_eq_abs,
    abs_of_nonpos (by linarith)]; ring

/-- When `x_SN ≤ x_NS`, the `x_+` branch equals `x_NS` at `α = α_NS`. -/
theorem xPlus_at_alphaNS {a c δ σ : ℝ} (h : xSN δ σ ≤ xNS 0 a c δ σ) :
    xPlus δ (alphaNS a c δ σ) σ = xNS 0 a c δ σ := by
  rw [xPlus_def, alphaNS_def, alphaSN_sub_alphaBif, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (by linarith)]; ring

/-- **Neimark–Sacker conjugate unit-circle multipliers**: under `a + b + c = 1` and nonzero
denominator, whenever `δ - 2 < (2 * a + b) * x_NS < δ + 2` (at `τ = 0`), `fixedPtVec (x_NS)`
is a fixed point of `q3dMap δ α_NS 0 σ a b c` with a conjugate pair of distinct nonreal
unit-circle multipliers `exp (± 2π i ω)` (`ω ∈ (0, 1/2)`), and is nonhyperbolic. -/
theorem fixedPt_ns_multipliers {a b c : ℝ} (habc : a + b + c = 1)
    {δ σ : ℝ} (hden : δ * (1 + a - c) + (1 - a + c) ≠ 0)
    (ht_lo : δ - 2 < (2 * a + b) * xNS 0 a c δ σ)
    (ht_hi : (2 * a + b) * xNS 0 a c δ σ < δ + 2) :
    Function.IsFixedPt (q3dMap δ (alphaNS a c δ σ) 0 σ a b c)
        (fixedPtVec (xNS 0 a c δ σ)) ∧
      ∃ ω ∈ Set.Ioo (0 : ℝ) (1 / 2),
        let μ : ℂ := Complex.exp (2 * Real.pi * ω * Complex.I)
        let J := q3dJacobian δ 0 σ a b c (fixedPtVec (xNS 0 a c δ σ))
        let L := (fderiv ℝ (q3dMap δ (alphaNS a c δ σ) 0 σ a b c)
          (fixedPtVec (xNS 0 a c δ σ))).toLinearMap
        J.charpoly.map (algebraMap ℝ ℂ) =
          (Polynomial.X - Polynomial.C (δ : ℂ)) * (Polynomial.X - Polynomial.C μ) *
            (Polynomial.X - Polynomial.C (star μ)) ∧
        μ ∈ Dynamics.complexifiedSpectrum L ∧ star μ ∈ Dynamics.complexifiedSpectrum L ∧
        ‖μ‖ = 1 ∧ ‖star μ‖ = 1 ∧ μ ≠ star μ ∧
        Dynamics.IsDiscreteNonhyperbolicPt (q3dMap δ (alphaNS a c δ σ) 0 σ a b c)
          (fixedPtVec (xNS 0 a c δ σ)) := by
  have hfp : Function.IsFixedPt (q3dMap δ (alphaNS a c δ σ) 0 σ a b c)
      (fixedPtVec (xNS 0 a c δ σ)) := by
    rw [isFixedPt_q3dMap_fixedPtVec_iff habc, fixedPt_quad_eq_zero_iff_alphaBif, alphaNS_def]
  let J := q3dJacobian δ 0 σ a b c (fixedPtVec (xNS 0 a c δ σ))
  have htr : J.trace = (2 * a + b) * xNS 0 a c δ σ :=
    (fixedPt_trace_secondTrace δ σ a b c (xNS 0 a c δ σ)).1
  have hs : J.principalMinorSum 2 = δ * (J.trace - δ) + 1 :=
    (fixedPt_ns_line_iff habc hden σ (xNS 0 a c δ σ)).mpr rfl
  have hdet : J.det = δ := det_q3dJacobian _ _ _ _ _ _ _
  have hbd : |J.trace - δ| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨ω, _, ht_eq, hs_eq, hω_ioo⟩ :=
    Polynomial.cubicBifPoly_neimarkSacker_exists_angle hs hbd
  have hω : ω ∈ Set.Ioo (0 : ℝ) (1 / 2) := hω_ioo ⟨by linarith, by linarith⟩
  have hfac := (Polynomial.cubicBifPoly_neimarkSacker_of_angle δ ω).2
  rw [← ht_eq, ← hs_eq] at hfac
  have hchar : J.charpoly = Polynomial.cubicBifPoly J.trace (J.principalMinorSum 2) δ := by
    rw [Matrix.charpoly_fin_three_eq_cubicBifPoly, hdet]
  have hconj : star (Complex.exp (2 * Real.pi * ω * Complex.I)) =
      Complex.exp (-2 * Real.pi * ω * Complex.I) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1; simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring
  rw [← hconj, ← hchar] at hfac
  refine ⟨hfp, ω, hω, ?_⟩
  let μ : ℂ := Complex.exp (2 * Real.pi * ω * Complex.I)
  have hmem_μ : μ ∈ Dynamics.complexifiedSpectrum (fderiv ℝ
      (q3dMap δ (alphaNS a c δ σ) 0 σ a b c) (fixedPtVec (xNS 0 a c δ σ))).toLinearMap := by
    rw [complexifiedSpectrum_fderiv_q3dMap_eq,
      Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly]
    have hae : Polynomial.aeval μ (J.charpoly.map (algebraMap ℝ ℂ)) =
        Polynomial.aeval μ J.charpoly := by simp [Polynomial.aeval_map_algebraMap]
    rw [← hae, hfac]; simp [μ]
  have hmem_star : star μ ∈ Dynamics.complexifiedSpectrum (fderiv ℝ
      (q3dMap δ (alphaNS a c δ σ) 0 σ a b c) (fixedPtVec (xNS 0 a c δ σ))).toLinearMap := by
    rw [complexifiedSpectrum_fderiv_q3dMap_eq] at hmem_μ ⊢
    exact (Dynamics.complexifiedSpectrum_conj_mem_iff J μ).mp hmem_μ
  have hnorm_μ : ‖μ‖ = 1 := by
    simpa [μ, mul_assoc] using Complex.norm_exp_ofReal_mul_I (2 * Real.pi * ω)
  have hnorm_star : ‖star μ‖ = 1 := by rwa [norm_star]
  have hne : μ ≠ star μ := by
    intro heq
    have him := congrArg Complex.im heq
    have him_μ : μ.im = Real.sin (2 * Real.pi * ω) := by
      simpa [μ, mul_assoc] using Complex.exp_ofReal_mul_I_im (2 * Real.pi * ω)
    have hsin : 0 < Real.sin (2 * Real.pi * ω) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.two_pi_pos hω.1)
        (by nlinarith [Real.pi_pos, hω.2])
    simp only [Complex.star_def, Complex.conj_im] at him; linarith
  exact ⟨hfac, hmem_μ, hmem_star, hnorm_μ, hnorm_star, hne,
    hfp, differentiableAt_q3dMap _ _ _ _ _ _ _ _, μ, hmem_μ, hnorm_μ⟩

/-! ### Section 5: Concrete `(SC)` attracting fixed-point witness -/

/-- **Concrete `(SC)` attracting fixed-point witness**: for the strongly contracting 3D Hénon map
at `(δ, α, σ) = (0.05, -0.24830, -0.29130)`, `fixedPtVec (x_-)` is discrete-time attracting
and locally asymptotically stable. -/
theorem sc_witness_isDiscreteAttractingPt :
    Dynamics.IsDiscreteAttractingPt (henon3dMap 0.05 (-0.24830) (-0.29130))
        (fixedPtVec (xMinus 0.05 (-0.24830) (-0.29130))) ∧
      Dynamics.IsDiscreteLocallyAsymptoticallyStable
        (henon3dMap 0.05 (-0.24830) (-0.29130))
        (fixedPtVec (xMinus 0.05 (-0.24830) (-0.29130))) := by
  have hat : Dynamics.IsDiscreteAttractingPt (henon3dMap 0.05 (-0.24830) (-0.29130))
      (fixedPtVec (xMinus 0.05 (-0.24830) (-0.29130))) := by
    rw [henon3dMap_def,
      isDiscreteAttractingPt_xMinus_iff (a := 1) (b := 0) (c := 0) (by norm_num)]
    have hr_nn : 0 ≤ Real.sqrt (alphaSN 0.05 (-0.29130) - (-0.24830)) := Real.sqrt_nonneg _
    have hr_lt : Real.sqrt (alphaSN 0.05 (-0.29130) - (-0.24830)) < 0.6 :=
      Real.sqrt_lt' (by norm_num) |>.mpr (by rw [alphaSN_def]; norm_num)
    rw [alphaSN_def] at hr_nn hr_lt
    rw [xMinus_def, xSN_def, alphaSN_def]
    refine ⟨by norm_num, by norm_num, by linarith, by linarith⟩
  exact ⟨hat, hat.isDiscreteLocallyAsymptoticallyStable⟩

end Papers.arxiv_2206_07855

end
