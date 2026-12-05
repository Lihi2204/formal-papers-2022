module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Mustafa, "Klein-Gordon particles in
   G\"odel-type Som-Raychaudhuri cosmic string spacetime and the phenomenon of spacetime
   associated degeneracies", arXiv:2208.00171 (v1), https://arxiv.org/abs/2208.00171, DOI:
   https://doi.org/10.1088/1402-4896/aca72b. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import PaperLib.Geometry.Lorentzian.Basic
public import TauCeti.Geometry.Manifold.Instances.AddCircle
public import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Spacetime Metrics and Causality Violation in Gödel-Type Backgrounds

This module formalizes Section 1 of Omar Mustafa, *"Klein-Gordon particles in Gödel-type
Som-Raychaudhuri cosmic string spacetime and the phenomenon of spacetime associated degeneracies"*
(`arXiv:2208.00171v1`, `Phys. Scr. 98 (2023) 015302`):

1. The general spacetime-homogeneous Gödel-type metric in cylindrical coordinates `(t, r, φ, z)`
   (Eq. `(1)`), its determinant, its critical radius `r_c = (1 / μ̃) artanh(μ̃ / |Ω|)` separating
   chronologically safe and noncausal regions, a counterexample to the prose inequality
   `μ̃ < |Ω|` for negative `μ̃`, and the `μ̃ → 0` limit to the Som-Raychaudhuri metric.
2. The Som-Raychaudhuri (SR) cosmic string metric (Eq. `(2)`) and its covariant and contravariant
   metric tensors and determinant `-α² r²` (Eq. `(3)`), together with its smooth Lorentzian
   manifold structure of signature `(3, 1)` on `ℝ × ℝ_{>0} × S¹ × ℝ` and causality violation
   via closed future-pointing timelike curves whenever `Ω ≠ 0`.
3. The topologically trivial Gödel-type spacetime metric (Eq. `(4)`) and its covariant and
   contravariant metric tensors and determinant `-1` (Eq. `(5)`), together with its smooth
   Lorentzian manifold structure of signature `(3, 1)` on `ℝ⁴` and causality violation whenever
   `α ≠ 0`.
-/

public section

noncomputable section

open Bundle FiberBundle Filter Set Topology
open scoped ContDiff Manifold Matrix

namespace Papers.arxiv_2208_00171

/-! ### 1. General Gödel-Type Metric and Critical Radius -/

/-- Covariant metric tensor `g_{μν}` of the spacetime-homogeneous Gödel-type metric in cylindrical
coordinates `(0:t, 1:r, 2:φ, 3:z)` (Eq. `(1)` of `arXiv:2208.00171v1`). -/
def godelTypeCovMatrix (α Ω μtilde r : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![-1, 0, -(α * Ω * (Real.sinh (μtilde * r) ^ 2 / μtilde ^ 2)), 0],
    ![0, 1, 0, 0],
    ![-(α * Ω * (Real.sinh (μtilde * r) ^ 2 / μtilde ^ 2)), 0,
      α ^ 2 * (Real.sinh (2 * μtilde * r) ^ 2 / (4 * μtilde ^ 2)) -
        α ^ 2 * Ω ^ 2 * (Real.sinh (μtilde * r) ^ 4 / μtilde ^ 4), 0],
    ![0, 0, 0, 1]]

theorem godelTypeCovMatrix_isSymm (α Ω μtilde r : ℝ) :
    (godelTypeCovMatrix α Ω μtilde r).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> simp [godelTypeCovMatrix]

theorem godelTypeCovMatrix_quadForm (α Ω μtilde r : ℝ) (v : Fin 4 → ℝ) :
    Matrix.toBilin' (godelTypeCovMatrix α Ω μtilde r) v v =
      -(v 0 + α * Ω * (Real.sinh (μtilde * r) ^ 2 / μtilde ^ 2) * v 2) ^ 2 +
        α ^ 2 * (Real.sinh (2 * μtilde * r) ^ 2 / (4 * μtilde ^ 2)) * v 2 ^ 2 +
        v 1 ^ 2 + v 3 ^ 2 := by
  rw [Matrix.toBilin'_apply]
  simp [Fin.sum_univ_four, godelTypeCovMatrix]
  ring

theorem godelTypeCovMatrix_det (α Ω μtilde r : ℝ) :
    (godelTypeCovMatrix α Ω μtilde r).det =
      -(α ^ 2 * (Real.sinh (2 * μtilde * r) ^ 2 / (4 * μtilde ^ 2))) := by
  rw [Matrix.det_fin_four]
  simp [godelTypeCovMatrix]
  ring

/-- Critical radius `r_c = (1 / μ̃) artanh(μ̃ / |Ω|)` for the Gödel-type metric (Section 1,
p. 2 of `arXiv:2208.00171v1`). -/
def godelCriticalRadius (Ω μtilde : ℝ) : ℝ :=
  (1 / μtilde) * Real.artanh (μtilde / |Ω|)

theorem godelCriticalRadius_def (Ω μtilde : ℝ) :
    godelCriticalRadius Ω μtilde = (1 / μtilde) * Real.artanh (μtilde / |Ω|) :=
  godelCriticalRadius.eq_1 Ω μtilde

/-- Factorization of the azimuthal component `g_{φφ}(r)` of the general Gödel-type metric. -/
theorem godelType_g22_eq (α Ω μtilde r : ℝ) (hμ : μtilde ≠ 0) :
    godelTypeCovMatrix α Ω μtilde r 2 2 =
      α ^ 2 * Real.sinh (μtilde * r) ^ 2 * Real.cosh (μtilde * r) ^ 2 / μtilde ^ 4 *
        (μtilde ^ 2 - Ω ^ 2 * Real.tanh (μtilde * r) ^ 2) := by
  have hsinh2 :
      Real.sinh (2 * μtilde * r) = 2 * Real.sinh (μtilde * r) * Real.cosh (μtilde * r) := by
    rw [show 2 * μtilde * r = 2 * (μtilde * r) by ring, Real.sinh_two_mul]
  have hcosh_ne : Real.cosh (μtilde * r) ≠ 0 := (Real.cosh_pos _).ne'
  simp [godelTypeCovMatrix, hsinh2, Real.tanh_eq_sinh_div_cosh]
  field_simp [hμ, hcosh_ne]
  ring

/-- For `α ≠ 0`, `μ̃ ≠ 0`, and `r > 0`, the critical radius condition `g_{φφ}(r) = 0` holds if and
only if `|μ̃| < |Ω|` and `r = r_c` (Section 1, p. 2). -/
theorem godelType_g22_eq_zero_iff {α Ω μtilde r : ℝ} (hα : α ≠ 0) (hμ : μtilde ≠ 0) (hr : 0 < r) :
    godelTypeCovMatrix α Ω μtilde r 2 2 = 0 ↔
      |μtilde| < |Ω| ∧ r = godelCriticalRadius Ω μtilde := by
  rw [godelType_g22_eq α Ω μtilde r hμ]
  have hsinh_ne : Real.sinh (μtilde * r) ≠ 0 := Real.sinh_ne_zero.mpr (mul_ne_zero hμ hr.ne')
  have hcosh_ne : Real.cosh (μtilde * r) ≠ 0 := (Real.cosh_pos _).ne'
  have hpref :
      α ^ 2 * Real.sinh (μtilde * r) ^ 2 *
        Real.cosh (μtilde * r) ^ 2 / μtilde ^ 4 ≠ 0 := by
    positivity
  rw [mul_eq_zero, or_iff_right hpref]
  have ht_abs : |Real.tanh (μtilde * r)| < 1 :=
    abs_lt.mpr ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
  constructor
  · intro hzero
    have hsq : μtilde ^ 2 = Ω ^ 2 * Real.tanh (μtilde * r) ^ 2 := sub_eq_zero.mp hzero
    have hΩ : Ω ≠ 0 := by
      rintro rfl
      simp [hμ] at hsq
    have habs_eq : |μtilde| = |Ω| * |Real.tanh (μtilde * r)| := by
      have h1 : |μtilde| ^ 2 = (|Ω| * |Real.tanh (μtilde * r)|) ^ 2 := by
        rw [mul_pow, sq_abs, sq_abs, sq_abs, hsq]
      exact (sq_eq_sq₀ (abs_nonneg _) (by positivity)).mp h1
    have hlt : |μtilde| < |Ω| := by
      calc |μtilde| = |Ω| * |Real.tanh (μtilde * r)| := habs_eq
        _ < |Ω| * 1 := mul_lt_mul_of_pos_left ht_abs (abs_pos.mpr hΩ)
        _ = |Ω| := mul_one _
    refine ⟨hlt, ?_⟩
    have h_tanh_eq : Real.tanh (μtilde * r) = μtilde / |Ω| := by
      have habs_tanh : |Real.tanh (μtilde * r)| = |μtilde| / |Ω| := by
        rw [habs_eq, mul_div_cancel_left₀ _ (abs_ne_zero.mpr hΩ)]
      have habs_tgt : |Real.tanh (μtilde * r)| = |(μtilde / |Ω|)| := by
        rw [habs_tanh, abs_div, abs_abs]
      rcases lt_trichotomy μtilde 0 with hneg | rfl | hpos
      · have htneg : Real.tanh (μtilde * r) < 0 := by
          rw [Real.tanh_eq_sinh_div_cosh]
          exact div_neg_of_neg_of_pos (Real.sinh_neg_iff.mpr (mul_neg_of_neg_of_pos hneg hr))
            (Real.cosh_pos _)
        have hrneg : μtilde / |Ω| < 0 := div_neg_of_neg_of_pos hneg (abs_pos.mpr hΩ)
        rw [abs_of_neg htneg, abs_of_neg hrneg] at habs_tgt
        linarith
      · exact absurd rfl hμ
      · have htpos : 0 < Real.tanh (μtilde * r) := by
          rw [Real.tanh_eq_sinh_div_cosh]
          exact div_pos (Real.sinh_pos_iff.mpr (mul_pos hpos hr)) (Real.cosh_pos _)
        have hrpos : 0 < μtilde / |Ω| := div_pos hpos (abs_pos.mpr hΩ)
        rw [abs_of_pos htpos, abs_of_pos hrpos] at habs_tgt
        exact habs_tgt
    rw [godelCriticalRadius_def, ← h_tanh_eq, Real.artanh_tanh, one_div, inv_mul_cancel_left₀ hμ]
  · rintro ⟨hlt, rfl⟩
    have hΩ : 0 < |Ω| := lt_of_le_of_lt (abs_nonneg μtilde) hlt
    have hΩ0 : Ω ≠ 0 := abs_pos.mp hΩ
    have hmem : μtilde / |Ω| ∈ Ioo (-1 : ℝ) 1 := by
      rw [mem_Ioo, ← abs_lt, abs_div, abs_abs]
      exact (div_lt_one hΩ).mpr hlt
    have harg : μtilde * godelCriticalRadius Ω μtilde = Real.artanh (μtilde / |Ω|) := by
      rw [godelCriticalRadius_def, one_div, mul_inv_cancel_left₀ hμ]
    rw [harg, Real.tanh_artanh hmem, div_pow, sq_abs]
    field_simp [hΩ0]
    ring

/-- For `|μ̃| ≥ |Ω|` (including the Gödel spacetime `μ̃² = Ω²`), `g_{φφ}(r) > 0` for all `r > 0`. -/
theorem godelType_g22_pos_of_abs_ge {α Ω μtilde r : ℝ} (hα : α ≠ 0) (hμ : μtilde ≠ 0) (hr : 0 < r)
    (hge : |Ω| ≤ |μtilde|) :
    0 < godelTypeCovMatrix α Ω μtilde r 2 2 := by
  rw [godelType_g22_eq α Ω μtilde r hμ]
  have hsinh_pos : 0 < Real.sinh (μtilde * r) ^ 2 :=
    sq_pos_of_ne_zero (Real.sinh_ne_zero.mpr (mul_ne_zero hμ hr.ne'))
  have hcosh_pos : 0 < Real.cosh (μtilde * r) ^ 2 := sq_pos_of_pos (Real.cosh_pos _)
  have hpref :
      0 < α ^ 2 * Real.sinh (μtilde * r) ^ 2 * Real.cosh (μtilde * r) ^ 2 / μtilde ^ 4 := by
    positivity
  have ht_lt : Real.tanh (μtilde * r) ^ 2 < 1 := by
    have ht1 : |Real.tanh (μtilde * r)| < 1 :=
      abs_lt.mpr ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
    have ht2 : |Real.tanh (μtilde * r)| ^ 2 < 1 ^ 2 :=
      pow_lt_pow_left₀ ht1 (abs_nonneg _) (by norm_num)
    simpa [sq_abs] using ht2
  have hΩ_le : Ω ^ 2 ≤ μtilde ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg Ω) hge 2
    simpa [sq_abs] using h1
  have hprod : Ω ^ 2 * Real.tanh (μtilde * r) ^ 2 ≤ Ω ^ 2 * 1 :=
    mul_le_mul_of_nonneg_left ht_lt.le (sq_nonneg Ω)
  have hdiff : 0 < μtilde ^ 2 - Ω ^ 2 * Real.tanh (μtilde * r) ^ 2 := by
    rcases eq_or_lt_of_le (sq_nonneg Ω) with hΩ0 | hΩpos
    · rw [← hΩ0, zero_mul, sub_zero]
      exact sq_pos_of_ne_zero hμ
    · have hstrict : Ω ^ 2 * Real.tanh (μtilde * r) ^ 2 < Ω ^ 2 * 1 :=
        mul_lt_mul_of_pos_left ht_lt hΩpos
      linarith
  exact mul_pos hpref hdiff

/-- Counterexample to the literal prose condition `μ̃ < |Ω|` in Section 1 (p. 2, line 123 of
`main.tex`): for `μ̃ = -2`, `Ω = 1`, `α = 1`, we have `μ̃ < |Ω|` yet `g_{φφ}(r) > 0` for all
`r > 0` (the intended condition is `|μ̃| < |Ω|`). -/
theorem godelType_prose_lt_abs_counterexample :
    ∃ (α Ω μtilde : ℝ), α ≠ 0 ∧ μtilde < |Ω| ∧
      ∀ r : ℝ, 0 < r → 0 < godelTypeCovMatrix α Ω μtilde r 2 2 := by
  refine ⟨1, 1, -2, one_ne_zero, by norm_num, fun r hr ↦ ?_⟩
  exact godelType_g22_pos_of_abs_ge one_ne_zero (by norm_num) hr (by norm_num)

/-! ### 2. Som–Raychaudhuri Metric Tensors and `μ̃ → 0` Limit -/

/-- Covariant metric tensor `g_{μν}` of the Som–Raychaudhuri spacetime in cylindrical coordinates
`(0:t, 1:r, 2:φ, 3:z)` (Eq. `(3)` of `arXiv:2208.00171v1`). -/
def somRaychaudhuriCovMatrix (α Ω r : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![-1, 0, -(α * Ω * r ^ 2), 0],
    ![0, 1, 0, 0],
    ![-(α * Ω * r ^ 2), 0, α ^ 2 * r ^ 2 * (1 - Ω ^ 2 * r ^ 2), 0],
    ![0, 0, 0, 1]]

/-- Contravariant metric tensor `g^{μν}` of the Som–Raychaudhuri spacetime (Eq. `(3)` of
`arXiv:2208.00171v1`). -/
def somRaychaudhuriContraMatrix (α Ω r : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![Ω ^ 2 * r ^ 2 - 1, 0, -(Ω / α), 0],
    ![0, 1, 0, 0],
    ![-(Ω / α), 0, 1 / (α ^ 2 * r ^ 2), 0],
    ![0, 0, 0, 1]]

theorem somRaychaudhuriCovMatrix_isSymm (α Ω r : ℝ) :
    (somRaychaudhuriCovMatrix α Ω r).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> simp [somRaychaudhuriCovMatrix]

theorem somRaychaudhuriContraMatrix_isSymm (α Ω r : ℝ) :
    (somRaychaudhuriContraMatrix α Ω r).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> simp [somRaychaudhuriContraMatrix]

theorem somRaychaudhuriCovMatrix_quadForm (α Ω r : ℝ) (v : Fin 4 → ℝ) :
    Matrix.toBilin' (somRaychaudhuriCovMatrix α Ω r) v v =
      -(v 0 + α * Ω * r ^ 2 * v 2) ^ 2 + α ^ 2 * r ^ 2 * v 2 ^ 2 + v 1 ^ 2 + v 3 ^ 2 := by
  rw [Matrix.toBilin'_apply]
  simp [Fin.sum_univ_four, somRaychaudhuriCovMatrix]
  ring

theorem somRaychaudhuriCovMatrix_mul_contra {α Ω r : ℝ} (hα : α ≠ 0) (hr : r ≠ 0) :
    somRaychaudhuriCovMatrix α Ω r * somRaychaudhuriContraMatrix α Ω r = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    rw [Matrix.mul_apply, Fin.sum_univ_four] <;>
    simp [somRaychaudhuriCovMatrix, somRaychaudhuriContraMatrix] <;>
    field_simp [hα, hr] <;> ring

theorem somRaychaudhuriContraMatrix_mul_cov {α Ω r : ℝ} (hα : α ≠ 0) (hr : r ≠ 0) :
    somRaychaudhuriContraMatrix α Ω r * somRaychaudhuriCovMatrix α Ω r = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    rw [Matrix.mul_apply, Fin.sum_univ_four] <;>
    simp [somRaychaudhuriCovMatrix, somRaychaudhuriContraMatrix] <;>
    field_simp [hα, hr] <;> ring

theorem somRaychaudhuriCovMatrix_det (α Ω r : ℝ) :
    (somRaychaudhuriCovMatrix α Ω r).det = -(α ^ 2 * r ^ 2) := by
  rw [Matrix.det_fin_four]
  simp [somRaychaudhuriCovMatrix]
  ring

/-- Limit `μ̃ → 0` of the general Gödel-type metric tensor `godelTypeCovMatrix` recovering the
Som–Raychaudhuri metric tensor `somRaychaudhuriCovMatrix` (Eq. `(1)` → Eq. `(2)`). -/
theorem tendsto_godelTypeCovMatrix_zero (α Ω r : ℝ) (i j : Fin 4) :
    Tendsto (fun μtilde : ℝ ↦ godelTypeCovMatrix α Ω μtilde r i j)
      (nhdsWithin 0 {0}ᶜ) (𝓝 (somRaychaudhuriCovMatrix α Ω r i j)) := by
  have h1 :
      Tendsto (fun μtilde : ℝ ↦ Real.sinh (μtilde * r) / μtilde) (nhdsWithin 0 {0}ᶜ) (𝓝 r) := by
    have hd : HasDerivAt (fun μtilde : ℝ ↦ Real.sinh (μtilde * r))
        (Real.cosh (0 * r) * (1 * r)) 0 := by
      have hid : HasDerivAt (fun μtilde : ℝ ↦ μtilde) 1 0 := hasDerivAt_id (0 : ℝ)
      exact (Real.hasDerivAt_sinh (0 * r)).comp 0 (hid.mul_const r)
    have hsl := hd.tendsto_slope_zero
    simp only [zero_mul, Real.cosh_zero, one_mul, zero_add, Real.sinh_zero, sub_zero,
      smul_eq_mul] at hsl
    simpa [div_eq_inv_mul] using hsl
  have h2 : Tendsto (fun μtilde : ℝ ↦ Real.sinh (2 * μtilde * r) / (2 * μtilde))
      (nhdsWithin 0 {0}ᶜ) (𝓝 r) := by
    have hd : HasDerivAt (fun μtilde : ℝ ↦ Real.sinh (2 * μtilde * r))
        (Real.cosh (2 * 0 * r) * (2 * 1 * r)) 0 := by
      have hid : HasDerivAt (fun μtilde : ℝ ↦ μtilde) 1 0 := hasDerivAt_id (0 : ℝ)
      exact (Real.hasDerivAt_sinh (2 * 0 * r)).comp 0 ((hid.const_mul 2).mul_const r)
    have hsl := hd.tendsto_slope_zero
    simp only [mul_zero, zero_mul, Real.cosh_zero, one_mul, zero_add, Real.sinh_zero, sub_zero,
      smul_eq_mul] at hsl
    have hdiv := hsl.div_const (2 : ℝ)
    have hlim : 2 * 1 * r / 2 = r := by ring
    rw [hlim] at hdiv
    refine hdiv.congr fun μtilde ↦ ?_
    ring
  have hsq1 : Tendsto (fun μtilde : ℝ ↦ Real.sinh (μtilde * r) ^ 2 / μtilde ^ 2)
      (nhdsWithin 0 {0}ᶜ) (𝓝 (r ^ 2)) := by
    simpa [div_pow] using h1.pow 2
  have hpow4 : Tendsto (fun μtilde : ℝ ↦ Real.sinh (μtilde * r) ^ 4 / μtilde ^ 4)
      (nhdsWithin 0 {0}ᶜ) (𝓝 (r ^ 4)) := by
    simpa [div_pow] using h1.pow 4
  have hsq2 : Tendsto (fun μtilde : ℝ ↦ Real.sinh (2 * μtilde * r) ^ 2 / (4 * μtilde ^ 2))
      (nhdsWithin 0 {0}ᶜ) (𝓝 (r ^ 2)) := by
    have hp := h2.pow 2
    refine hp.congr fun μtilde ↦ ?_
    ring
  fin_cases i <;> fin_cases j <;>
    simp only [godelTypeCovMatrix, somRaychaudhuriCovMatrix,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.empty_val',
      Fin.zero_eta, Fin.isValue, Fin.reduceFinMk, Matrix.cons_val]
  all_goals
    try exact tendsto_const_nhds
  · exact (tendsto_const_nhds.mul hsq1).neg
  · exact (tendsto_const_nhds.mul hsq1).neg
  · have hA := (tendsto_const_nhds (x := α ^ 2)).mul hsq2
    have hB := (tendsto_const_nhds (x := α ^ 2 * Ω ^ 2)).mul hpow4
    simpa [show α ^ 2 * r ^ 2 - α ^ 2 * Ω ^ 2 * r ^ 4 =
      α ^ 2 * r ^ 2 * (1 - Ω ^ 2 * r ^ 2) by ring] using hA.sub hB

/-! ### 3. Topologically Trivial Gödel-Type Metric Tensors -/

/-- Covariant metric tensor `g_{μν}` of the topologically trivial Gödel-type spacetime in
Cartesian coordinates `(0:t, 1:x, 2:y, 3:z)` (Eq. `(5)` of `arXiv:2208.00171v1`). -/
def trivialGodelCovMatrix (α x : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![-1, 0, -(α * x), 0],
    ![0, 1, 0, 0],
    ![-(α * x), 0, 1 - α ^ 2 * x ^ 2, 0],
    ![0, 0, 0, 1]]

/-- Contravariant metric tensor `g^{μν}` of the topologically trivial Gödel-type spacetime
(Eq. `(5)` of `arXiv:2208.00171v1`). -/
def trivialGodelContraMatrix (α x : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![α ^ 2 * x ^ 2 - 1, 0, -(α * x), 0],
    ![0, 1, 0, 0],
    ![-(α * x), 0, 1, 0],
    ![0, 0, 0, 1]]

theorem trivialGodelCovMatrix_isSymm (α x : ℝ) :
    (trivialGodelCovMatrix α x).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> simp [trivialGodelCovMatrix]

theorem trivialGodelContraMatrix_isSymm (α x : ℝ) :
    (trivialGodelContraMatrix α x).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> simp [trivialGodelContraMatrix]

theorem trivialGodelCovMatrix_quadForm (α x : ℝ) (v : Fin 4 → ℝ) :
    Matrix.toBilin' (trivialGodelCovMatrix α x) v v =
      -(v 0 + α * x * v 2) ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
  rw [Matrix.toBilin'_apply]
  simp [Fin.sum_univ_four, trivialGodelCovMatrix]
  ring

theorem trivialGodelCovMatrix_mul_contra (α x : ℝ) :
    trivialGodelCovMatrix α x * trivialGodelContraMatrix α x = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    rw [Matrix.mul_apply, Fin.sum_univ_four] <;>
    simp [trivialGodelCovMatrix, trivialGodelContraMatrix] <;> ring

theorem trivialGodelContraMatrix_mul_cov (α x : ℝ) :
    trivialGodelContraMatrix α x * trivialGodelCovMatrix α x = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    rw [Matrix.mul_apply, Fin.sum_univ_four] <;>
    simp [trivialGodelCovMatrix, trivialGodelContraMatrix] <;> ring

theorem trivialGodelCovMatrix_det (α x : ℝ) :
    (trivialGodelCovMatrix α x).det = -1 := by
  rw [Matrix.det_fin_four]
  simp [trivialGodelCovMatrix]
  ring

/-! ### 4. Smooth Lorentzian Metrics and Causality Violation -/

/-- Coordinate projection `c_i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ`. -/
private def coordProj4 (i : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  EuclideanSpace.proj i

@[simp]
private theorem coordProj4_apply (i : Fin 4) (v : EuclideanSpace ℝ (Fin 4)) :
    coordProj4 i v = v i :=
  rfl

/-- Smooth family of symmetric bilinear forms on `ℝ⁴` corresponding to `trivialGodelCovMatrix`. -/
private def trivialGodelBilin (α : ℝ) (p : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  let c0 := coordProj4 0;
  let c1 := coordProj4 1;
  let c2 := coordProj4 2;
  let c3 := coordProj4 3;
  let tform := c0 + (α * p 1) • c2;
  -(tform.smulRight tform) + c1.smulRight c1 + c2.smulRight c2 + c3.smulRight c3

private theorem trivialGodelBilin_apply (α : ℝ) (p v w : EuclideanSpace ℝ (Fin 4)) :
    trivialGodelBilin α p v w =
      -(v 0 + α * p 1 * v 2) * (w 0 + α * p 1 * w 2) +
        v 1 * w 1 + v 2 * w 2 + v 3 * w 3 := by
  simp only [trivialGodelBilin, add_apply, neg_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, coordProj4_apply, smul_eq_mul]
  ring

private theorem contDiff_trivialGodelBilin (α : ℝ) :
    ContDiff ℝ ∞ (trivialGodelBilin α) := by
  have hp1 : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 4) ↦ α * p 1) :=
    contDiff_const.mul (coordProj4 1).contDiff
  have hlin : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 4) ↦
      coordProj4 0 + (α * p 1) • coordProj4 2) :=
    contDiff_const.add (hp1.smul contDiff_const)
  have h1 : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 4) ↦
      (coordProj4 0 + (α * p 1) • coordProj4 2).smulRight
        (coordProj4 0 + (α * p 1) • coordProj4 2)) :=
    hlin.smulRight hlin
  have heq : trivialGodelBilin α = fun p ↦
      -((coordProj4 0 + (α * p 1) • coordProj4 2).smulRight
          (coordProj4 0 + (α * p 1) • coordProj4 2)) +
        (coordProj4 1).smulRight (coordProj4 1) +
        (coordProj4 2).smulRight (coordProj4 2) +
        (coordProj4 3).smulRight (coordProj4 3) :=
    rfl
  rw [heq]
  exact ((h1.neg.add contDiff_const).add contDiff_const).add contDiff_const

private theorem trivialGodelBilin_left_nondeg (α : ℝ) (p v : EuclideanSpace ℝ (Fin 4))
    (hv : ∀ y : EuclideanSpace ℝ (Fin 4), trivialGodelBilin α p v y = 0) : v = 0 := by
  have h0 := hv !₂[1, 0, 0, 0]
  have h1 := hv !₂[0, 1, 0, 0]
  have h2 := hv !₂[0, 0, 1, 0]
  have h3 := hv !₂[0, 0, 0, 1]
  rw [trivialGodelBilin_apply] at h0 h1 h2 h3
  have hc0 : v 0 + α * p 1 * v 2 = 0 := by
    change -(v 0 + α * p 1 * v 2) * (1 + α * p 1 * 0) + v 1 * 0 + v 2 * 0 + v 3 * 0 = 0 at h0
    linarith
  have hv1 : v 1 = 0 := by
    change -(v 0 + α * p 1 * v 2) * (0 + α * p 1 * 0) + v 1 * 1 + v 2 * 0 + v 3 * 0 = 0 at h1
    linarith
  have hv2 : v 2 = 0 := by
    change -(v 0 + α * p 1 * v 2) * (0 + α * p 1 * 1) + v 1 * 0 + v 2 * 1 + v 3 * 0 = 0 at h2
    rw [hc0] at h2
    linarith
  have hv3 : v 3 = 0 := by
    change -(v 0 + α * p 1 * v 2) * (0 + α * p 1 * 0) + v 1 * 0 + v 2 * 0 + v 3 * 1 = 0 at h3
    linarith
  have hv0 : v 0 = 0 := by
    rw [hv2, mul_zero, add_zero] at hc0
    exact hc0
  ext i
  fin_cases i
  · exact hv0
  · exact hv1
  · exact hv2
  · exact hv3

/-- The topologically trivial Gödel-type metric (Eq. `(4)`) as a smooth nondegenerate metric on
`EuclideanSpace ℝ (Fin 4)`. -/
def trivialGodelMetric (α : ℝ) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := EuclideanSpace ℝ (Fin 4)) where
  toContMDiffSection :=
    { toFun := fun p ↦ (trivialGodelBilin α p :
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) p →L[ℝ]
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) p →L[ℝ] ℝ)
      contMDiff_toFun := fun p₀ ↦ (contMDiffAt_section_iff p₀).2 <|
        (contDiff_trivialGodelBilin α).contMDiff.contMDiffAt.congr_of_eventuallyEq <|
          Filter.Eventually.of_forall fun p ↦ by
            refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
            let b : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) p →L[ℝ]
                TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) p →L[ℝ] ℝ := trivialGodelBilin α p
            change ((trivializationAt (EuclideanSpace ℝ (Fin 4) →L[ℝ]
                EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)
              (fun y ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y →L[ℝ]
                TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y →L[ℝ] ℝ) p₀)
              ⟨p, b⟩).2 v w = trivialGodelBilin α p v w
            simp only [hom_trivializationAt_apply]
            rw [inCoordinates_apply_eq₂ (by simp) (by simp) (by simp)]
            simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
              LinearMap.id_apply]
            have hsymm (u : EuclideanSpace ℝ (Fin 4)) :
                (trivializationAt (EuclideanSpace ℝ (Fin 4))
                  (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) p₀).symm p u = u := by
              have h := (trivializationAt (EuclideanSpace ℝ (Fin 4))
                (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) p₀).symm_apply_apply_mk
                (by simp : p ∈ (trivializationAt (EuclideanSpace ℝ (Fin 4))
                  (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) p₀).baseSet)
                (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) p)
              rwa [trivializationAt_model_space_apply] at h
            rw [hsymm v, hsymm w]; rfl }
  symm p := ⟨fun v w ↦ by
    let v' : EuclideanSpace ℝ (Fin 4) := v
    let w' : EuclideanSpace ℝ (Fin 4) := w
    change trivialGodelBilin α p v' w' = trivialGodelBilin α p w' v'
    simp only [trivialGodelBilin_apply]
    ring⟩
  nondegenerate p := by
    refine ⟨fun v hv ↦ trivialGodelBilin_left_nondeg α p v fun y ↦ hv y,
      fun v hv ↦ trivialGodelBilin_left_nondeg α p v fun y ↦ ?_⟩
    let v' : EuclideanSpace ℝ (Fin 4) := v
    have hy := hv y
    change trivialGodelBilin α p y v' = 0 at hy
    change trivialGodelBilin α p v' y = 0
    rw [← hy, trivialGodelBilin_apply, trivialGodelBilin_apply]
    ring

@[simp]
theorem trivialGodelMetric_apply (α : ℝ) (p : EuclideanSpace ℝ (Fin 4))
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) p) :
    trivialGodelMetric α p v w =
      -((v : EuclideanSpace ℝ (Fin 4)).ofLp 0 +
          α * p 1 * (v : EuclideanSpace ℝ (Fin 4)).ofLp 2) *
          ((w : EuclideanSpace ℝ (Fin 4)).ofLp 0 +
            α * p 1 * (w : EuclideanSpace ℝ (Fin 4)).ofLp 2) +
        (v : EuclideanSpace ℝ (Fin 4)).ofLp 1 * (w : EuclideanSpace ℝ (Fin 4)).ofLp 1 +
        (v : EuclideanSpace ℝ (Fin 4)).ofLp 2 * (w : EuclideanSpace ℝ (Fin 4)).ofLp 2 +
        (v : EuclideanSpace ℝ (Fin 4)).ofLp 3 * (w : EuclideanSpace ℝ (Fin 4)).ofLp 3 :=
  trivialGodelBilin_apply α p v w

/-- Future time orientation `∂_t` on the topologically trivial Gödel-type spacetime. -/
def trivialGodelTimeOrientation (α : ℝ) :
    TauCeti.Manifold.TimeOrientation (trivialGodelMetric α) where
  timeField :=
    { toFun := fun p ↦ ((!₂[(1 : ℝ), 0, 0, 0] : EuclideanSpace ℝ (Fin 4)) :
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) p)
      contMDiff_toFun := fun p₀ ↦ (contMDiffAt_section_iff p₀).2 <|
        (contMDiffAt_const (c := (!₂[(1 : ℝ), 0, 0, 0] :
          EuclideanSpace ℝ (Fin 4)))).congr_of_eventuallyEq <|
          Filter.Eventually.of_forall fun p ↦ by
            change ((trivializationAt (EuclideanSpace ℝ (Fin 4))
              (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) p₀)
              ⟨p, ((!₂[(1 : ℝ), 0, 0, 0] : EuclideanSpace ℝ (Fin 4)) :
                TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) p)⟩).2 =
              (!₂[(1 : ℝ), 0, 0, 0] : EuclideanSpace ℝ (Fin 4))
            rw [trivializationAt_model_space_apply] }
  timelike p := by
    change trivialGodelBilin α p !₂[(1 : ℝ), 0, 0, 0] !₂[(1 : ℝ), 0, 0, 0] < 0
    rw [trivialGodelBilin_apply]
    norm_num

@[simp]
theorem trivialGodelTimeOrientation_apply (α : ℝ) (p : EuclideanSpace ℝ (Fin 4)) :
    (trivialGodelTimeOrientation α p : EuclideanSpace ℝ (Fin 4)) = !₂[1, 0, 0, 0] := by
  rw [trivialGodelTimeOrientation.eq_1]
  rfl

/-- The topologically trivial Gödel-type metric has Lorentzian signature `(3, 1)` everywhere. -/
theorem isLorentzianMetric_trivialGodelMetric (α : ℝ) :
    TauCeti.Manifold.IsLorentzianMetric 3 (trivialGodelMetric α) := by
  rw [TauCeti.Manifold.isLorentzianMetric_iff]
  intro p
  let Q₁ : QuadraticForm ℝ ℝ := QuadraticMap.sq
  let Q₃ : QuadraticForm ℝ (ℝ × ℝ × ℝ) := Q₁.prod (Q₁.prod Q₁)
  let Q₀ : QuadraticForm ℝ ((ℝ × ℝ × ℝ) × ℝ) := Q₃.prod (-Q₁)
  let e₀ : EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] (ℝ × ℝ × ℝ) × ℝ :=
    { toFun := fun v ↦ ((v 1, v 2, v 3), v 0 + α * p 1 * v 2)
      invFun := fun w ↦ !₂[w.2 - α * p 1 * w.1.2.1, w.1.1, w.1.2.1, w.1.2.2]
      map_add' := fun u v ↦ by
        (ext <;> simp); ring
      map_smul' := fun c v ↦ by
        (ext <;> simp); ring
      left_inv := fun v ↦ by
        ext i; fin_cases i <;> simp
      right_inv := fun w ↦ by
        ext <;> simp }
  let e : (trivialGodelMetric α p).toBilinForm.toQuadraticMap.IsometryEquiv Q₀ :=
    { toLinearEquiv := e₀
      map_app' := fun v ↦ by
        let v' : EuclideanSpace ℝ (Fin 4) := v
        change Q₀ (e₀ v') = (trivialGodelMetric α p) v v
        rw [trivialGodelMetric_apply]
        simp only [Q₀, Q₃, Q₁, e₀, QuadraticMap.prod_apply, neg_apply,
          QuadraticMap.sq_apply, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
        ring }
  have hpd1 : Q₁.PosDef := fun r hr ↦ by
    change (0 : ℝ) < r * r; exact mul_self_pos.mpr hr
  have hneg1 : sigNeg Q₁ = 0 :=
    ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Q₁).mp hpd1).1
  have hpos1 : sigPos Q₁ = 1 := by
    have hnd := QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr
      ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Q₁).mp hpd1).2
    have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Q₁ hnd
    rw [hneg1, Module.finrank_self] at hsum; omega
  have hpos3 : sigPos Q₃ = 3 := by
    dsimp only [Q₃]
    rw [QuadraticForm.sigPos_prod, QuadraticForm.sigPos_prod, hpos1]
  have hneg3 : sigNeg Q₃ = 0 := by
    dsimp only [Q₃]
    rw [QuadraticForm.sigNeg_prod, QuadraticForm.sigNeg_prod, hneg1]
  refine Prod.ext ?_ ?_
  · rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_fst,
      QuadraticMap.Equivalent.sigPos_eq ⟨e⟩, QuadraticForm.sigPos_prod,
      sigPos_neg, hpos3, hneg1]
  · rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_snd,
      QuadraticMap.Equivalent.sigNeg_eq ⟨e⟩, QuadraticForm.sigNeg_prod,
      sigNeg_neg, hneg3, hpos1]

/-- For any `α ≠ 0`, the topologically trivial Gödel-type spacetime admits closed future-pointing
timelike curves and is therefore not causal. -/
theorem not_isCausalSpacetime_trivialGodelMetric {α : ℝ} (hα : α ≠ 0) :
    ¬ TauCeti.Manifold.IsCausalSpacetime (trivialGodelTimeOrientation α) := by
  rw [TauCeti.Manifold.isCausalSpacetime_iff_no_closed_futureCausalCurve]
  push Not
  let σ : ℝ := if 0 < α then 1 else -1
  have hσ_sq : σ ^ 2 = 1 := by
    dsimp only [σ]; split_ifs <;> norm_num
  have hσα : σ * α = |α| := by
    dsimp only [σ]
    split_ifs with h
    · rw [one_mul, abs_of_pos h]
    · push Not at h
      rw [neg_one_mul, abs_of_nonpos h]
  let R : ℝ := 3 / |α|
  have hα_pos : 0 < |α| := abs_pos.mpr hα
  have hR_pos : 0 < R := by positivity
  let e4 := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 ↦ ℝ)
  let γFun : ℝ → (Fin 4 → ℝ) := fun s ↦
    ![-(1 / 4) * |α| * R ^ 2 * Real.sin (2 * s), R * Real.cos s, σ * R * Real.sin s, 0]
  let γ : ℝ → EuclideanSpace ℝ (Fin 4) := fun s ↦ e4.symm (γFun s)
  have hγFun_smooth : ContDiff ℝ ∞ γFun := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
    · exact contDiff_const.mul Real.contDiff_cos
    · exact contDiff_const.mul Real.contDiff_sin
    · exact contDiff_const
  have hγ_smooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ γ :=
    (e4.symm.contDiff.comp hγFun_smooth).contMDiff
  refine ⟨γ, 0, 2 * Real.pi, ?_, ?_⟩
  · refine TauCeti.Manifold.IsFutureTimelikeCurve.isFutureCausalCurveOn
      ((TauCeti.Manifold.isFutureTimelikeCurve_iff _ _).mpr ⟨hγ_smooth, fun s ↦ ?_⟩)
      (by positivity)
    let vFun : Fin 4 → ℝ :=
      ![-(1 / 2) * |α| * R ^ 2 * Real.cos (2 * s), -(R * Real.sin s), σ * R * Real.cos s, 0]
    let v : EuclideanSpace ℝ (Fin 4) := e4.symm vFun
    let vT : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (γ s) := v
    have hderiv : HasDerivAt γ v s := by
      have h0 : HasDerivAt (fun x ↦ -(1 / 4) * |α| * R ^ 2 * Real.sin (2 * x)) (vFun 0) s := by
        have h := ((Real.hasDerivAt_sin (2 * s)).comp s ((hasDerivAt_id s).const_mul 2)).const_mul
          (-(1 / 4) * |α| * R ^ 2)
        refine h.congr_deriv ?_
        simp [vFun]; ring
      have h1 : HasDerivAt (fun x ↦ R * Real.cos x) (vFun 1) s := by
        have h := (Real.hasDerivAt_cos s).const_mul R
        refine h.congr_deriv ?_
        simp [vFun]
      have h2 : HasDerivAt (fun x ↦ σ * R * Real.sin x) (vFun 2) s := by
        have h := (Real.hasDerivAt_sin s).const_mul (σ * R)
        refine h.congr_deriv ?_
        simp [vFun]
      have h3 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (vFun 3) s := by
        simpa [vFun] using hasDerivAt_const s (0 : ℝ)
      have hpi : HasDerivAt γFun vFun s := by
        rw [hasDerivAt_pi]
        intro i
        fin_cases i
        · exact h0
        · exact h1
        · exact h2
        · exact h3
      exact e4.symm.hasFDerivAt.comp_hasDerivAt s hpi
    have hvel : TauCeti.Manifold.curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) γ s = vT := by
      rw [TauCeti.Manifold.curveVelocity_eq_deriv, hderiv.deriv]
    rw [TauCeti.Manifold.isFutureTimelikeVector_iff, hvel, trivialGodelMetric_apply,
      trivialGodelMetric_apply, trivialGodelTimeOrientation_apply]
    dsimp only [vT]
    have hcombo : v.ofLp 0 + α * (γ s) 1 * v.ofLp 2 = (1 / 2) * |α| * R ^ 2 := by
      change vFun 0 + α * γFun s 1 * vFun 2 = (1 / 2) * |α| * R ^ 2
      simp only [vFun, γFun, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      have hcos2 : Real.cos (2 * s) = 2 * Real.cos s ^ 2 - 1 := Real.cos_two_mul s
      calc -(1 / 2) * |α| * R ^ 2 * Real.cos (2 * s) +
            α * (R * Real.cos s) * (σ * R * Real.cos s)
          = -(1 / 2) * |α| * R ^ 2 * (2 * Real.cos s ^ 2 - 1) +
            (σ * α) * R ^ 2 * Real.cos s ^ 2 := by rw [hcos2]; ring
        _ = (1 / 2) * |α| * R ^ 2 := by rw [hσα]; ring
    have hcombo_pos : 0 < (1 / 2) * |α| * R ^ 2 := by positivity
    refine ⟨?_, ?_⟩
    · rw [hcombo]
      have hsp : v.ofLp 1 * v.ofLp 1 + (v.ofLp 2 * v.ofLp 2 + v.ofLp 3 * v.ofLp 3) = R ^ 2 := by
        change vFun 1 * vFun 1 + (vFun 2 * vFun 2 + vFun 3 * vFun 3) = R ^ 2
        simp only [vFun, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
        calc (-(R * Real.sin s)) * (-(R * Real.sin s)) +
              ((σ * R * Real.cos s) * (σ * R * Real.cos s) + 0 * 0)
            = R ^ 2 * (Real.sin s ^ 2 + σ ^ 2 * Real.cos s ^ 2) := by ring
          _ = R ^ 2 * (Real.sin s ^ 2 + Real.cos s ^ 2) := by rw [hσ_sq, one_mul]
          _ = R ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
      rw [add_assoc, add_assoc, hsp]
      have hval : -((1 / 2) * |α| * R ^ 2) * ((1 / 2) * |α| * R ^ 2) + R ^ 2 =
          -(45 / (4 * α ^ 2)) := by
        dsimp only [R]
        field_simp [hα_pos.ne']
        rw [sq_abs]
        ring
      rw [hval]
      have : 0 < 45 / (4 * α ^ 2) := by positivity
      linarith
    · change -(1 + α * (γ s).ofLp 1 * 0) * (v.ofLp 0 + α * (γ s).ofLp 1 * v.ofLp 2) +
          0 * v.ofLp 1 + 0 * v.ofLp 2 + 0 * v.ofLp 3 < 0
      rw [hcombo]
      linarith
  · apply congrArg e4.symm
    ext i
    have hsin4 : Real.sin (2 * (2 * Real.pi)) = 0 := by
      rw [show 2 * (2 * Real.pi) = (4 : ℕ) * Real.pi by push_cast; ring, Real.sin_nat_mul_pi]
    fin_cases i <;> simp [γFun, hsin4]

end Papers.arxiv_2208_00171

end
