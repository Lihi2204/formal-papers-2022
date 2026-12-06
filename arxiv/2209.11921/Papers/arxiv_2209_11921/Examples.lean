module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiming Huang, Weijun Lu, Fuhong Su, "The
   extended quasi-Einstein manifolds with generalised Ricci solitons", arXiv:2209.11921,
   https://arxiv.org/abs/2209.11921. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_11921.Defs
public import TauCeti.Geometry.Manifold.Riemannian.Nil.Curvature
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Jet
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Prod

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.Riemannian.Nil.Basic

/-!
# Section 4 Coordinate Metric Analysis and Genuine 4-Dimensional Witness

This module formalizes Section 4 of Zhiming Huang, Weijun Lu, and Fuhong Su, *"The extended
quasi-Einstein manifolds with generalised Ricci solitons"* (`arXiv:2209.11921`), together with a
genuine $4$-dimensional non-flat extended quasi-Einstein manifold establishing joint non-vacuity of
`ExtendedQuasiEinstein`:

1. **Coordinate jet analysis of the Section 4 metric** (equations (4.1)–(4.4)):
   - For the $4$-dimensional diagonal metric
     $ds^2 = x^2 (dx^1)^2 + x^1 (dx^2)^2 + (dx^3)^2 + (dx^4)^2$ on $x^1, x^2 > 0$, we compute the
     Christoffel symbols `christoffelOfJet`, curvature coefficients `riemannOfJet`, Ricci
     components, and scalar curvature `scalarCurvatureOfJet`.
   - We verify the exact Christoffel symbols ($\Gamma^1_{12} = \frac{1}{2 x^2}$,
     $\Gamma^1_{22} = -\frac{1}{2 x^2}$, $\Gamma^2_{11} = -\frac{1}{2 x^1}$,
     $\Gamma^2_{12} = \frac{1}{2 x^1}$), prove the exact curvature and Ricci components
     ($R_{1212} = \frac{1}{4 x^1} + \frac{1}{4 x^2}$,
     $\mathrm{Ric}_{11} = \frac{1}{4(x^1)^2} + \frac{1}{4 x^1 x^2}$,
     $\mathrm{Ric}_{22} = \frac{1}{4(x^2)^2} + \frac{1}{4 x^1 x^2}$,
     $\mathrm{Ric}_{33} = \mathrm{Ric}_{44} = 0$,
     $r = \frac{1}{2 x^1 (x^2)^2} + \frac{1}{2 x^2 (x^1)^2}$), verify the $g^{-1}$-orthonormality
     of the authors' $1$-forms $A, B, D$, evaluate their $(1,1)$, $(2,2)$, and $(3,3)$
     decomposition components, and prove the spectral obstruction showing why no $E^4_{\mathrm{EQ}}$
     decomposition with $c \ne 0$ can realize a spectrum of the form $(\lambda_1, \lambda_1, 0, 0)$
     ($\lambda_1 \ne 0$).
2. **Genuine $4$-dimensional non-flat extended quasi-Einstein manifold** (`TauCeti.Nil × ℝ`):
   - Using the global orthonormal Milnor frame $(E_1, E_2, E_3)$ on Thurston's nilgeometry
     `TauCeti.Nil` (`Ric = (-e¹ ⊗ e¹ - e² ⊗ e² + e³ ⊗ e³)/2`), we construct an explicit smooth
     `ExtendedQuasiEinstein` structure `nilProdRealExtendedQuasiEinstein` on the $4$-dimensional
     Riemannian product `TauCeti.Nil × ℝ` with $a = 0$, $b = -1/2$, $c = 1/2 \ne 0$, proving
     `IsExtendedQuasiEinstein` and `¬ IsEinsteinManifold`.

## Main declarations

- `section4MetricMatrix`, `section4_christoffelOfJet`, `section4_R0101`,
  `section4_ricci_00`, `section4_ricci_11`, `section4_ricci_22`, `section4_ricci_33`,
  `section4_scalarCurvatureOfJet`: coordinate jet curvature of the Section 4 metric.
- `section4A`, `section4B`, `section4D`, `section4_ricci_decomp_00`,
  `section4_ricci_decomp_11`, `section4_ricci_decomp_22_ne`,
  `not_extendedQuasiEinstein_spectrum_double_nonzero_double_zero`: verification of equations
  (4.2)–(4.4) and spectral obstruction on the Section 4 metric.
- `nilProdRealExtendedQuasiEinstein`, `nilProdReal_isExtendedQuasiEinstein`,
  `nilProdReal_not_isEinsteinManifold`, `nilProdReal_contractedRiemannSoliton_witness`: genuine
  $4$-dimensional non-flat, non-Einstein extended quasi-Einstein manifold witness on
  `TauCeti.Nil × ℝ` and pointwise witness for
  `ExtendedQuasiEinsteinForm.mu_eq_neg_inv_finrank_sub_two_of_contractedRiemannSoliton`.

## Source correspondence

- `main.tex`:
  - Section 4, equations (4.1)–(4.4): `section4MetricMatrix`, `section4_christoffelOfJet`,
    `section4_R0101`, `section4_ricci_00`, `section4_ricci_11`, `section4_scalarCurvatureOfJet`,
    `section4A`, `section4B`, `section4D`, `section4_ricci_decomp_00`,
    `section4_ricci_decomp_11`, `section4_ricci_decomp_22_ne`,
    `not_extendedQuasiEinstein_spectrum_double_nonzero_double_zero`,
    `nilProdRealExtendedQuasiEinstein`.
- `README.md#formalization-notes`: documents the Section 4 sign and component discrepancies.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold Matrix Module TauCeti TauCeti.Manifold
open VectorField
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

noncomputable section

namespace Papers.arxiv_2209_11921

section Section4Metric

/-- Diagonal metric matrix $g(x) = \mathrm{diag}(x_1, x_0, 1, 1)$ corresponding to
$ds^2 = x^2 (dx^1)^2 + x^1 (dx^2)^2 + (dx^3)^2 + (dx^4)^2$ (equation (4.1), 0-indexed). -/
@[nolint defsWithUnderscore]
def section4MetricMatrix (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![x 1, x 0, 1, 1]

/-- Inverse metric matrix $g^{-1}(x) = \mathrm{diag}(x_1^{-1}, x_0^{-1}, 1, 1)$. -/
@[nolint defsWithUnderscore]
def section4InvMetricMatrix (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![(x 1)⁻¹, (x 0)⁻¹, 1, 1]

/-- First partial derivatives $\partial_k g_{ij}(x)$ of the Section 4 metric: only
$\partial_1 g_{00} = 1$ and $\partial_0 g_{11} = 1$ are nonzero. -/
@[nolint defsWithUnderscore]
def section4DMetric (k i j : Fin 4) : ℝ :=
  if (k = 1 ∧ i = 0 ∧ j = 0) ∨ (k = 0 ∧ i = 1 ∧ j = 1) then 1 else 0

/-- Second partial derivatives $\partial_m \partial_k g_{ij}(x) = 0$ of the linear Section 4
metric. -/
@[nolint defsWithUnderscore]
def section4DDMetric (_m _k _i _j : Fin 4) : ℝ := 0

theorem section4MetricMatrix_mul_inv {x : Fin 4 → ℝ} (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0) :
    section4MetricMatrix x * section4InvMetricMatrix x = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [section4MetricMatrix, section4InvMetricMatrix, mul_inv_cancel₀ hx0, mul_inv_cancel₀ hx1]

theorem section4MetricMatrix_inv {x : Fin 4 → ℝ} (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0) :
    (section4MetricMatrix x)⁻¹ = section4InvMetricMatrix x :=
  Matrix.inv_eq_right_inv (section4MetricMatrix_mul_inv hx0 hx1)

/-- **Section 4 Christoffel symbols**: $\Gamma^0_{01} = \Gamma^0_{10} = \frac{1}{2 x_1}$,
$\Gamma^0_{11} = -\frac{1}{2 x_1}$, $\Gamma^1_{00} = -\frac{1}{2 x_0}$,
$\Gamma^1_{01} = \Gamma^1_{10} = \frac{1}{2 x_0}$, and all other components vanish. -/
theorem section4_christoffelOfJet {x : Fin 4 → ℝ} (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0)
    (i j k : Fin 4) :
    christoffelOfJet (section4MetricMatrix x) section4DMetric i j k =
      if (k = 0 ∧ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0))) then (2 * x 1)⁻¹
      else if (k = 0 ∧ i = 1 ∧ j = 1) then -(2 * x 1)⁻¹
      else if (k = 1 ∧ i = 0 ∧ j = 0) then -(2 * x 0)⁻¹
      else if (k = 1 ∧ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0))) then (2 * x 0)⁻¹
      else 0 := by
  rw [christoffelOfJet_def, section4MetricMatrix_inv hx0 hx1]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [section4InvMetricMatrix, section4DMetric, Fin.sum_univ_four] <;> ring

/-- Coordinate curvature component $R_{0101} = g_{00} R^0_{101} = \frac{1}{4 x_0} + \frac{1}{4 x_1}$
for the Section 4 metric (exhibiting the $+$ sign in the $\frac{1}{4 x_1}$ term). -/
theorem section4_R0101 {x : Fin 4 → ℝ} (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0) :
    section4MetricMatrix x 0 0 *
      riemannOfJet (section4MetricMatrix x) section4DMetric section4DDMetric 0 1 1 0 =
      (4 * x 0)⁻¹ + (4 * x 1)⁻¹ := by
  rw [riemannOfJet_def, christoffelDerivOfJet_def, christoffelDerivOfJet_def,
    section4MetricMatrix_inv hx0 hx1]
  simp_rw [section4_christoffelOfJet hx0 hx1]
  simp only [section4MetricMatrix, section4InvMetricMatrix, section4DMetric, section4DDMetric,
    Fin.sum_univ_four, Matrix.diagonal_apply_eq,
    Fin.reduceEq, Matrix.cons_val_zero, and_self, and_true, true_and,
    or_true, or_false, ↓reduceIte, mul_zero, zero_mul, add_zero, sub_zero, zero_sub]
  field_simp [hx0, hx1]
  ring

private lemma section4_ricci_diag {x : Fin 4 → ℝ} (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0) (k : Fin 4) :
    ∑ i : Fin 4, riemannOfJet (section4MetricMatrix x) section4DMetric section4DDMetric i k k i =
      if k = 0 then (4 * x 0 ^ 2)⁻¹ + (4 * x 0 * x 1)⁻¹
      else if k = 1 then (4 * x 1 ^ 2)⁻¹ + (4 * x 0 * x 1)⁻¹
      else 0 := by
  simp only [riemannOfJet_def, christoffelDerivOfJet_def, section4MetricMatrix_inv hx0 hx1]
  simp_rw [section4_christoffelOfJet hx0 hx1]
  simp only [section4InvMetricMatrix, section4DMetric, section4DDMetric, Fin.sum_univ_four,
    Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, not_false_eq_true, Fin.reduceEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    and_self, and_true, true_and, or_true, or_false, ↓reduceIte]
  fin_cases k <;> simp <;> field_simp [hx0, hx1] <;> ring

/-- Ricci component $\mathrm{Ric}_{00} = \sum_i R^i_{i00} =
$\frac{1}{4 x_0^2} + \frac{1}{4 x_0 x_1}$. -/
theorem section4_ricci_00 {x : Fin 4 → ℝ} (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0) :
    ∑ i : Fin 4, riemannOfJet (section4MetricMatrix x) section4DMetric section4DDMetric i 0 0 i =
      (4 * x 0 ^ 2)⁻¹ + (4 * x 0 * x 1)⁻¹ := by
  simpa using section4_ricci_diag hx0 hx1 0

/-- Ricci component $\mathrm{Ric}_{11} = \sum_i R^i_{i11} =
$\frac{1}{4 x_1^2} + \frac{1}{4 x_0 x_1}$. -/
theorem section4_ricci_11 {x : Fin 4 → ℝ} (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0) :
    ∑ i : Fin 4, riemannOfJet (section4MetricMatrix x) section4DMetric section4DDMetric i 1 1 i =
      (4 * x 1 ^ 2)⁻¹ + (4 * x 0 * x 1)⁻¹ := by
  simpa using section4_ricci_diag hx0 hx1 1

/-- Ricci component $\mathrm{Ric}_{22} = 0$ for the Section 4 metric. -/
theorem section4_ricci_22 {x : Fin 4 → ℝ} (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0) :
    ∑ i : Fin 4, riemannOfJet (section4MetricMatrix x) section4DMetric section4DDMetric i 2 2 i =
      0 := by
  simpa using section4_ricci_diag hx0 hx1 2

/-- Ricci component $\mathrm{Ric}_{33} = 0$ for the Section 4 metric. -/
theorem section4_ricci_33 {x : Fin 4 → ℝ} (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0) :
    ∑ i : Fin 4, riemannOfJet (section4MetricMatrix x) section4DMetric section4DDMetric i 3 3 i =
      0 := by
  simpa using section4_ricci_diag hx0 hx1 3

/-- Scalar curvature $r = \frac{1}{2 x_0 x_1^2} + \frac{1}{2 x_1 x_0^2}$ of the Section 4 metric.
-/
theorem section4_scalarCurvatureOfJet {x : Fin 4 → ℝ} (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0) :
    scalarCurvatureOfJet (section4MetricMatrix x) section4DMetric section4DDMetric =
      (2 * x 0 * x 1 ^ 2)⁻¹ + (2 * x 1 * x 0 ^ 2)⁻¹ := by
  have h0 := section4_ricci_00 hx0 hx1
  have h1 := section4_ricci_11 hx0 hx1
  have h2 := section4_ricci_22 hx0 hx1
  have h3 := section4_ricci_33 hx0 hx1
  rw [scalarCurvatureOfJet_def, section4MetricMatrix_inv hx0 hx1]
  simp only [Fin.sum_univ_four, section4InvMetricMatrix, Matrix.diagonal_apply_eq,
    Matrix.diagonal_apply_ne, ne_eq, not_false_eq_true, Fin.reduceEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    vecHead, vecTail, zero_mul, add_zero, zero_add] at h0 h1 h2 h3 ⊢
  rw [h0, h1, h2, h3]
  field_simp [hx0, hx1]
  ring

/-- Proposed associated scalar $a = \frac{1}{x_0 x_1}$ in Section 4. -/
@[nolint defsWithUnderscore]
def section4a (x : Fin 4 → ℝ) : ℝ := (x 0 * x 1)⁻¹

/-- Proposed associated scalar $b = -\frac{2}{x_0 x_1}$ in Section 4. -/
@[nolint defsWithUnderscore]
def section4b (x : Fin 4 → ℝ) : ℝ := -2 * (x 0 * x 1)⁻¹

/-- Proposed associated scalar $c = -\frac{\sqrt{10}}{5 x_0 x_1 (x_1^{-1} - x_0^{-1})}$ in
Section 4. -/
@[nolint defsWithUnderscore]
def section4c (x : Fin 4 → ℝ) : ℝ :=
  -√10 / (5 * x 0 * x 1 * ((x 1)⁻¹ - (x 0)⁻¹))

/-- Proposed $1$-form $A$ in Section 4. -/
@[nolint defsWithUnderscore]
def section4A (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![√(2 * x 1) / 2, √(2 * x 0) / 2, 0, 0]

/-- Proposed $1$-form $B$ in Section 4. -/
@[nolint defsWithUnderscore]
def section4B (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![√(2 * x 1) / 4, -√(2 * x 0) / 4, 0, √3 / 2]

/-- Proposed $1$-form $D$ in Section 4. -/
@[nolint defsWithUnderscore]
def section4D (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![-√(5 * x 1) / 4, √(5 * x 0) / 4, √6 / 6, √30 / 12]

/-- Verification of $g^{ij} A_i A_j = 1$ (equation (4.4)). -/
theorem section4_A_normSq {x : Fin 4 → ℝ} (hx0 : 0 < x 0) (hx1 : 0 < x 1) :
    ∑ i : Fin 4, section4InvMetricMatrix x i i * section4A x i * section4A x i = 1 := by
  simp only [Fin.sum_univ_four, section4InvMetricMatrix, section4A, Matrix.diagonal_apply_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_succ, vecHead, vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
    mul_zero, add_zero]
  have h0 : √(2 * x 0) ^ 2 = 2 * x 0 := Real.sq_sqrt (by positivity)
  have h1 : √(2 * x 1) ^ 2 = 2 * x 1 := Real.sq_sqrt (by positivity)
  have hx0' : x 0 ≠ 0 := hx0.ne'
  have hx1' : x 1 ≠ 0 := hx1.ne'
  calc
    (x 1)⁻¹ * (√(2 * x 1) / 2) * (√(2 * x 1) / 2) +
        (x 0)⁻¹ * (√(2 * x 0) / 2) * (√(2 * x 0) / 2)
        = (x 1)⁻¹ * (√(2 * x 1) ^ 2 / 4) + (x 0)⁻¹ * (√(2 * x 0) ^ 2 / 4) := by ring
    _ = (x 1)⁻¹ * (2 * x 1 / 4) + (x 0)⁻¹ * (2 * x 0 / 4) := by rw [h0, h1]
    _ = 1 := by field_simp [hx0', hx1']; ring

/-- Verification of $g^{ij} B_i B_j = 1$ (equation (4.4)). -/
theorem section4_B_normSq {x : Fin 4 → ℝ} (hx0 : 0 < x 0) (hx1 : 0 < x 1) :
    ∑ i : Fin 4, section4InvMetricMatrix x i i * section4B x i * section4B x i = 1 := by
  simp only [Fin.sum_univ_four, section4InvMetricMatrix, section4B, Matrix.diagonal_apply_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_succ, vecHead, vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
    mul_zero, add_zero]
  have h0 : √(2 * x 0) ^ 2 = 2 * x 0 := Real.sq_sqrt (by positivity)
  have h1 : √(2 * x 1) ^ 2 = 2 * x 1 := Real.sq_sqrt (by positivity)
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hx0' : x 0 ≠ 0 := hx0.ne'
  have hx1' : x 1 ≠ 0 := hx1.ne'
  calc
    (x 1)⁻¹ * (√(2 * x 1) / 4) * (√(2 * x 1) / 4) +
        (x 0)⁻¹ * (-√(2 * x 0) / 4) * (-√(2 * x 0) / 4) + 1 * (√3 / 2) * (√3 / 2)
        = (x 1)⁻¹ * (√(2 * x 1) ^ 2 / 16) + (x 0)⁻¹ * (√(2 * x 0) ^ 2 / 16) +
            √3 ^ 2 / 4 := by ring
    _ = (x 1)⁻¹ * (2 * x 1 / 16) + (x 0)⁻¹ * (2 * x 0 / 16) + 3 / 4 := by rw [h0, h1, h3]
    _ = 1 := by field_simp [hx0', hx1']; ring

/-- Verification of $g^{ij} D_i D_j = 1$ (equation (4.4)). -/
theorem section4_D_normSq {x : Fin 4 → ℝ} (hx0 : 0 < x 0) (hx1 : 0 < x 1) :
    ∑ i : Fin 4, section4InvMetricMatrix x i i * section4D x i * section4D x i = 1 := by
  simp only [Fin.sum_univ_four, section4InvMetricMatrix, section4D, Matrix.diagonal_apply_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_succ, vecHead, vecTail, Function.comp_apply, Fin.succ_zero_eq_one, one_mul]
  have h0 : √(5 * x 0) ^ 2 = 5 * x 0 := Real.sq_sqrt (by positivity)
  have h1 : √(5 * x 1) ^ 2 = 5 * x 1 := Real.sq_sqrt (by positivity)
  have h6 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h30 : √30 ^ 2 = 30 := Real.sq_sqrt (by norm_num)
  have hx0' : x 0 ≠ 0 := hx0.ne'
  have hx1' : x 1 ≠ 0 := hx1.ne'
  calc
    (x 1)⁻¹ * (-√(5 * x 1) / 4) * (-√(5 * x 1) / 4) +
        (x 0)⁻¹ * (√(5 * x 0) / 4) * (√(5 * x 0) / 4) +
        √6 / 6 * (√6 / 6) + √30 / 12 * (√30 / 12)
        = (x 1)⁻¹ * (√(5 * x 1) ^ 2 / 16) + (x 0)⁻¹ * (√(5 * x 0) ^ 2 / 16) +
            √6 ^ 2 / 36 + √30 ^ 2 / 144 := by ring
    _ = (x 1)⁻¹ * (5 * x 1 / 16) + (x 0)⁻¹ * (5 * x 0 / 16) + 6 / 36 + 30 / 144 := by
          rw [h0, h1, h6, h30]
    _ = 1 := by field_simp [hx0', hx1']; ring

/-- Verification of $g^{ij} A_i B_j = 0$ (equation (4.4)). -/
theorem section4_A_B_inner {x : Fin 4 → ℝ} (hx0 : 0 < x 0) (hx1 : 0 < x 1) :
    ∑ i : Fin 4, section4InvMetricMatrix x i i * section4A x i * section4B x i = 0 := by
  simp only [Fin.sum_univ_four, section4InvMetricMatrix, section4A, section4B,
    Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_succ, vecHead, vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one, mul_zero, zero_mul, add_zero]
  have h0 : √(2 * x 0) ^ 2 = 2 * x 0 := Real.sq_sqrt (by positivity)
  have h1 : √(2 * x 1) ^ 2 = 2 * x 1 := Real.sq_sqrt (by positivity)
  have hx0' : x 0 ≠ 0 := hx0.ne'
  have hx1' : x 1 ≠ 0 := hx1.ne'
  calc
    (x 1)⁻¹ * (√(2 * x 1) / 2) * (√(2 * x 1) / 4) +
        (x 0)⁻¹ * (√(2 * x 0) / 2) * (-√(2 * x 0) / 4)
        = (x 1)⁻¹ * (√(2 * x 1) ^ 2 / 8) - (x 0)⁻¹ * (√(2 * x 0) ^ 2 / 8) := by ring
    _ = (x 1)⁻¹ * (2 * x 1 / 8) - (x 0)⁻¹ * (2 * x 0 / 8) := by rw [h0, h1]
    _ = 0 := by field_simp [hx0', hx1']; ring

/-- Verification of $g^{ij} A_i D_j = 0$ (equation (4.4)). -/
theorem section4_A_D_inner {x : Fin 4 → ℝ} (hx0 : 0 < x 0) (hx1 : 0 < x 1) :
    ∑ i : Fin 4, section4InvMetricMatrix x i i * section4A x i * section4D x i = 0 := by
  simp only [Fin.sum_univ_four, section4InvMetricMatrix, section4A, section4D,
    Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_succ, vecHead, vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one, mul_zero, zero_mul, add_zero]
  have h0 : √(2 * x 0) * √(5 * x 0) = √10 * x 0 := by
    rw [← Real.sqrt_mul (by positivity)]
    have heq : 2 * x 0 * (5 * x 0) = 10 * x 0 ^ 2 := by ring
    rw [heq, Real.sqrt_mul (by norm_num), Real.sqrt_sq hx0.le]
  have h1 : √(2 * x 1) * √(5 * x 1) = √10 * x 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    have heq : 2 * x 1 * (5 * x 1) = 10 * x 1 ^ 2 := by ring
    rw [heq, Real.sqrt_mul (by norm_num), Real.sqrt_sq hx1.le]
  have hx0' : x 0 ≠ 0 := hx0.ne'
  have hx1' : x 1 ≠ 0 := hx1.ne'
  calc
    (x 1)⁻¹ * (√(2 * x 1) / 2) * (-√(5 * x 1) / 4) +
        (x 0)⁻¹ * (√(2 * x 0) / 2) * (√(5 * x 0) / 4)
        = -(x 1)⁻¹ * (√(2 * x 1) * √(5 * x 1) / 8) +
            (x 0)⁻¹ * (√(2 * x 0) * √(5 * x 0) / 8) := by ring
    _ = -(x 1)⁻¹ * (√10 * x 1 / 8) + (x 0)⁻¹ * (√10 * x 0 / 8) := by rw [h0, h1]
    _ = 0 := by field_simp [hx0', hx1']; ring

/-- Verification of $g^{ij} B_i D_j = 0$ (equation (4.4)). -/
theorem section4_B_D_inner {x : Fin 4 → ℝ} (hx0 : 0 < x 0) (hx1 : 0 < x 1) :
    ∑ i : Fin 4, section4InvMetricMatrix x i i * section4B x i * section4D x i = 0 := by
  simp only [Fin.sum_univ_four, section4InvMetricMatrix, section4B, section4D,
    Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_succ, vecHead, vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one, mul_zero, zero_mul, add_zero]
  have h0 : √(2 * x 0) * √(5 * x 0) = √10 * x 0 := by
    rw [← Real.sqrt_mul (by positivity)]
    have heq : 2 * x 0 * (5 * x 0) = 10 * x 0 ^ 2 := by ring
    rw [heq, Real.sqrt_mul (by norm_num), Real.sqrt_sq hx0.le]
  have h1 : √(2 * x 1) * √(5 * x 1) = √10 * x 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    have heq : 2 * x 1 * (5 * x 1) = 10 * x 1 ^ 2 := by ring
    rw [heq, Real.sqrt_mul (by norm_num), Real.sqrt_sq hx1.le]
  have h30 : √3 * √30 = 3 * √10 := by
    rw [← Real.sqrt_mul (by norm_num)]
    have heq : (3 : ℝ) * 30 = 3 ^ 2 * 10 := by norm_num
    rw [heq, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hx0' : x 0 ≠ 0 := hx0.ne'
  have hx1' : x 1 ≠ 0 := hx1.ne'
  calc
    (x 1)⁻¹ * (√(2 * x 1) / 4) * (-√(5 * x 1) / 4) +
        (x 0)⁻¹ * (-√(2 * x 0) / 4) * (√(5 * x 0) / 4) + 1 * (√3 / 2) * (√30 / 12)
        = -(x 1)⁻¹ * (√(2 * x 1) * √(5 * x 1) / 16) -
            (x 0)⁻¹ * (√(2 * x 0) * √(5 * x 0) / 16) + √3 * √30 / 24 := by ring
    _ = -(x 1)⁻¹ * (√10 * x 1 / 16) - (x 0)⁻¹ * (√10 * x 0 / 16) + 3 * √10 / 24 := by
          rw [h0, h1, h30]
    _ = 0 := by field_simp [hx0', hx1']; ring

/-- Exact evaluation of the $(1,1)$ component of the authors' decomposition in Section 4:
$a g_{00} + b A_0^2 + 2 c B_0 D_0 = \frac{x_1}{4 (x_0 - x_1)}$. -/
theorem section4_ricci_decomp_00 {x : Fin 4 → ℝ} (hx0 : 0 < x 0) (hx1 : 0 < x 1) (hne : x 0 ≠ x 1) :
    section4a x * section4MetricMatrix x 0 0 +
      section4b x * (section4A x 0 * section4A x 0) +
      section4c x * (section4B x 0 * section4D x 0 + section4D x 0 * section4B x 0) =
      x 1 / (4 * (x 0 - x 1)) := by
  simp only [section4a, section4b, section4c, section4MetricMatrix, section4A, section4B,
    section4D, Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
  have h1sq : √(2 * x 1) * √(2 * x 1) = 2 * x 1 := Real.mul_self_sqrt (by positivity)
  have h1prod : √(2 * x 1) * √(5 * x 1) = √10 * x 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    have heq : 2 * x 1 * (5 * x 1) = 10 * x 1 ^ 2 := by ring
    rw [heq, Real.sqrt_mul (by norm_num), Real.sqrt_sq hx1.le]
  have h10 : √10 * √10 = 10 := Real.mul_self_sqrt (by norm_num)
  have hx0' : x 0 ≠ 0 := hx0.ne'
  have hx1' : x 1 ≠ 0 := hx1.ne'
  have hsub : x 0 - x 1 ≠ 0 := sub_ne_zero.mpr hne
  have hdiff : (x 1)⁻¹ - (x 0)⁻¹ ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hne.symm (inv_injective h)
  have hterm1 : √(2 * x 1) / 2 * (√(2 * x 1) / 2) = 2 * x 1 / 4 := by
    calc
      √(2 * x 1) / 2 * (√(2 * x 1) / 2) = (√(2 * x 1) * √(2 * x 1)) / 4 := by ring
      _ = 2 * x 1 / 4 := by rw [h1sq]
  have hterm2 :
      -√10 / (5 * x 0 * x 1 * ((x 1)⁻¹ - (x 0)⁻¹)) *
        (√(2 * x 1) / 4 * (-√(5 * x 1) / 4) + -√(5 * x 1) / 4 * (√(2 * x 1) / 4)) =
      10 * x 1 / (40 * x 0 * x 1 * ((x 1)⁻¹ - (x 0)⁻¹)) := by
    have hdenom : 40 * x 0 * x 1 * ((x 1)⁻¹ - (x 0)⁻¹) =
        8 * (5 * x 0 * x 1 * ((x 1)⁻¹ - (x 0)⁻¹)) := by ring
    calc
      -√10 / (5 * x 0 * x 1 * ((x 1)⁻¹ - (x 0)⁻¹)) *
          (√(2 * x 1) / 4 * (-√(5 * x 1) / 4) + -√(5 * x 1) / 4 * (√(2 * x 1) / 4))
          = (√10 * (√(2 * x 1) * √(5 * x 1)) / 8) /
              (5 * x 0 * x 1 * ((x 1)⁻¹ - (x 0)⁻¹)) := by ring
      _ = (((√10 * √10) * x 1) / 8) /
              (5 * x 0 * x 1 * ((x 1)⁻¹ - (x 0)⁻¹)) := by rw [h1prod]; ring
      _ = (10 * x 1 / 8) / (5 * x 0 * x 1 * ((x 1)⁻¹ - (x 0)⁻¹)) := by rw [h10]
      _ = 10 * x 1 / (8 * (5 * x 0 * x 1 * ((x 1)⁻¹ - (x 0)⁻¹))) := by rw [div_div, mul_comm 8]
      _ = 10 * x 1 / (40 * x 0 * x 1 * ((x 1)⁻¹ - (x 0)⁻¹)) := by rw [← hdenom]
  rw [hterm1, hterm2]
  field_simp [hx0', hx1', hdiff, hsub]
  ring

/-- Exact evaluation of the $(2,2)$ component of the authors' decomposition in Section 4:
$a g_{11} + b A_1^2 + 2 c B_1 D_1 = \frac{x_0}{4 (x_0 - x_1)}$. -/
theorem section4_ricci_decomp_11 {x : Fin 4 → ℝ} (hx0 : 0 < x 0) (hx1 : 0 < x 1) (hne : x 0 ≠ x 1) :
    section4a x * section4MetricMatrix x 1 1 +
      section4b x * (section4A x 1 * section4A x 1) +
      section4c x * (section4B x 1 * section4D x 1 + section4D x 1 * section4B x 1) =
      x 0 / (4 * (x 0 - x 1)) := by
  simp only [section4a, section4b, section4c, section4MetricMatrix, section4A, section4B,
    section4D, Matrix.diagonal_apply_eq, Matrix.cons_val_one, Matrix.cons_val_zero]
  have h0sq : √(2 * x 0) * √(2 * x 0) = 2 * x 0 := Real.mul_self_sqrt (by positivity)
  have h0prod : √(2 * x 0) * √(5 * x 0) = √10 * x 0 := by
    rw [← Real.sqrt_mul (by positivity)]
    have heq : 2 * x 0 * (5 * x 0) = 10 * x 0 ^ 2 := by ring
    rw [heq, Real.sqrt_mul (by norm_num), Real.sqrt_sq hx0.le]
  have h10 : √10 * √10 = 10 := Real.mul_self_sqrt (by norm_num)
  have hx0' : x 0 ≠ 0 := hx0.ne'
  have hx1' : x 1 ≠ 0 := hx1.ne'
  have hsub : x 0 - x 1 ≠ 0 := sub_ne_zero.mpr hne
  have hdiff : (x 1)⁻¹ - (x 0)⁻¹ ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hne.symm (inv_injective h)
  have hterm1 : √(2 * x 0) / 2 * (√(2 * x 0) / 2) = 2 * x 0 / 4 := by
    calc
      √(2 * x 0) / 2 * (√(2 * x 0) / 2) = (√(2 * x 0) * √(2 * x 0)) / 4 := by ring
      _ = 2 * x 0 / 4 := by rw [h0sq]
  have hterm2 :
      -√10 / (5 * x 0 * x 1 * ((x 1)⁻¹ - (x 0)⁻¹)) *
        (-√(2 * x 0) / 4 * (√(5 * x 0) / 4) + √(5 * x 0) / 4 * (-√(2 * x 0) / 4)) =
      10 * x 0 / (40 * x 0 * x 1 * ((x 1)⁻¹ - (x 0)⁻¹)) := by
    have hdenom : 40 * x 0 * x 1 * ((x 1)⁻¹ - (x 0)⁻¹) =
        8 * (5 * x 0 * x 1 * ((x 1)⁻¹ - (x 0)⁻¹)) := by ring
    calc
      -√10 / (5 * x 0 * x 1 * ((x 1)⁻¹ - (x 0)⁻¹)) *
          (-√(2 * x 0) / 4 * (√(5 * x 0) / 4) + √(5 * x 0) / 4 * (-√(2 * x 0) / 4))
          = (√10 * (√(2 * x 0) * √(5 * x 0)) / 8) /
              (5 * x 0 * x 1 * ((x 1)⁻¹ - (x 0)⁻¹)) := by ring
      _ = (((√10 * √10) * x 0) / 8) /
              (5 * x 0 * x 1 * ((x 1)⁻¹ - (x 0)⁻¹)) := by rw [h0prod]; ring
      _ = (10 * x 0 / 8) / (5 * x 0 * x 1 * ((x 1)⁻¹ - (x 0)⁻¹)) := by rw [h10]
      _ = 10 * x 0 / (8 * (5 * x 0 * x 1 * ((x 1)⁻¹ - (x 0)⁻¹))) := by rw [div_div, mul_comm 8]
      _ = 10 * x 0 / (40 * x 0 * x 1 * ((x 1)⁻¹ - (x 0)⁻¹)) := by rw [← hdenom]
  rw [hterm1, hterm2]
  field_simp [hx0', hx1', hdiff, hsub]
  ring

/-- Discrepancy in the $(3,3)$ component of Section 4: the authors' decomposition evaluates to
$a = \frac{1}{x_0 x_1} \ne 0$, whereas $\mathrm{Ric}_{33} = 0$. -/
theorem section4_ricci_decomp_22_ne {x : Fin 4 → ℝ} (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0) :
    section4a x * section4MetricMatrix x 2 2 +
      section4b x * (section4A x 2 * section4A x 2) +
      section4c x * (section4B x 2 * section4D x 2 + section4D x 2 * section4B x 2) ≠
      ∑ i : Fin 4,
        riemannOfJet (section4MetricMatrix x) section4DMetric section4DDMetric i 2 2 i := by
  rw [section4_ricci_22 hx0 hx1]
  simp [section4a, section4MetricMatrix, section4A, section4B, hx0, hx1]

/-- **Spectral obstruction on $4$-dimensional extended quasi-Einstein decompositions**: no
symmetric bilinear form on an orthonormal frame $(e_0, e_1, e_2, e_3)$ with eigenvalues
$(\lambda, \lambda, 0, 0)$ ($\lambda \ne 0$) can be represented as
$a g + b A \otimes A + c (B \otimes D + D \otimes B)$ with orthonormal $U, V, T$ and $c \ne 0$,
because the eigenvalues $\{a + b, a + c, a - c, a\}$ cannot match $\{\lambda, \lambda, 0, 0\}$
when $c \ne 0$. -/
theorem not_extendedQuasiEinstein_spectrum_double_nonzero_double_zero
    {a b c lam : ℝ} (hc : c ≠ 0) (hlam : lam ≠ 0)
    {u v t : Fin 4 → ℝ}
    (huu : ∑ i, u i * u i = 1) (hvv : ∑ i, v i * v i = 1) (htt : ∑ i, t i * t i = 1)
    (huv : ∑ i, u i * v i = 0) (hut : ∑ i, u i * t i = 0) (hvt : ∑ i, v i * t i = 0)
    (heq : ∀ (x y : Fin 4 → ℝ),
      lam * (x 0 * y 0 + x 1 * y 1) =
        a * (∑ i, x i * y i) +
        b * ((∑ i, x i * u i) * (∑ i, y i * u i)) +
        c * ((∑ i, x i * v i) * (∑ i, y i * t i) + (∑ i, x i * t i) * (∑ i, y i * v i))) :
    False := by
  have hevU : lam * (u 0 ^ 2 + u 1 ^ 2) = a + b := by
    have h := heq u u
    rw [huu, huv, hut] at h
    linarith [sq (u 0), sq (u 1)]
  have hevPlus : lam * ((v 0 + t 0) ^ 2 + (v 1 + t 1) ^ 2) = 2 * (a + c) := by
    have h := heq (fun i ↦ v i + t i) (fun i ↦ v i + t i)
    have h1 : ∑ i, (v i + t i) * (v i + t i) = 2 := by
      have : ∀ i, (v i + t i) * (v i + t i) = v i * v i + t i * t i + 2 * (v i * t i) := fun _ ↦ by
        ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, hvv, htt, hvt]
      ring
    have h2 : ∑ i, (v i + t i) * u i = 0 := by
      have : ∀ i, (v i + t i) * u i = u i * v i + u i * t i := fun _ ↦ by ring
      simp_rw [this, Finset.sum_add_distrib, huv, hut, add_zero]
    have h3 : ∑ i, (v i + t i) * v i = 1 := by
      have : ∀ i, (v i + t i) * v i = v i * v i + v i * t i := fun _ ↦ by ring
      simp_rw [this, Finset.sum_add_distrib, hvv, hvt, add_zero]
    have h4 : ∑ i, (v i + t i) * t i = 1 := by
      have : ∀ i, (v i + t i) * t i = v i * t i + t i * t i := fun _ ↦ by ring
      simp_rw [this, Finset.sum_add_distrib, hvt, htt, zero_add]
    rw [h1, h2, h3, h4] at h
    linarith [sq (v 0 + t 0), sq (v 1 + t 1)]
  have hevMinus : lam * ((v 0 - t 0) ^ 2 + (v 1 - t 1) ^ 2) = 2 * (a - c) := by
    have h := heq (fun i ↦ v i - t i) (fun i ↦ v i - t i)
    have h1 : ∑ i, (v i - t i) * (v i - t i) = 2 := by
      have : ∀ i, (v i - t i) * (v i - t i) = v i * v i + t i * t i - 2 * (v i * t i) := fun _ ↦ by
        ring
      simp_rw [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        hvv, htt, hvt]
      ring
    have h2 : ∑ i, (v i - t i) * u i = 0 := by
      have : ∀ i, (v i - t i) * u i = u i * v i - u i * t i := fun _ ↦ by ring
      simp_rw [this, Finset.sum_sub_distrib, huv, hut, sub_zero]
    have h3 : ∑ i, (v i - t i) * v i = 1 := by
      have : ∀ i, (v i - t i) * v i = v i * v i - v i * t i := fun _ ↦ by ring
      simp_rw [this, Finset.sum_sub_distrib, hvv, hvt, sub_zero]
    have h4 : ∑ i, (v i - t i) * t i = -1 := by
      have : ∀ i, (v i - t i) * t i = v i * t i - t i * t i := fun _ ↦ by ring
      simp_rw [this, Finset.sum_sub_distrib, hvt, htt]
      ring
    rw [h1, h2, h3, h4] at h
    linarith [sq (v 0 - t 0), sq (v 1 - t 1)]
  have htr : 2 * lam = 4 * a + b := by
    have h0 := heq (Pi.single 0 1) (Pi.single 0 1)
    have h1 := heq (Pi.single 1 1) (Pi.single 1 1)
    have h2 := heq (Pi.single 2 1) (Pi.single 2 1)
    have h3 := heq (Pi.single 3 1) (Pi.single 3 1)
    simp only [Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Fin.reduceEq, zero_ne_one, one_ne_zero] at h0 h1 h2 h3
    simp only [Fin.sum_univ_four] at huu hvv htt huv hut hvt
    have hsum_add :=
      congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) h0 h1) h2) h3
    linear_combination hsum_add + b * huu + (2 * c) * hvt
  have ha0 : a = 0 ∨ a = lam := by
    let f : (Fin 4 → ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ :=
      { toFun := fun w ↦ (∑ i, w i * u i, ∑ i, w i * v i, ∑ i, w i * t i)
        map_add' := fun x y ↦ by
          ext <;> simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun r x ↦ by
          ext <;> simp [smul_eq_mul, mul_assoc, Finset.mul_sum] }
    have hker_ne : LinearMap.ker f ≠ ⊥ := by
      intro hbot
      have hinj : Module.finrank ℝ (Fin 4 → ℝ) ≤ Module.finrank ℝ (ℝ × ℝ × ℝ) :=
        LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)
      simp at hinj
    obtain ⟨⟨w, hw_mem⟩, hw0_sub⟩ := Submodule.nonzero_mem_of_bot_lt (bot_lt_iff_ne_bot.mpr hker_ne)
    have hw0 : w ≠ 0 := by simpa using hw0_sub
    have hfw := LinearMap.mem_ker.mp hw_mem
    have hwu : ∑ i, w i * u i = 0 := congrArg Prod.fst hfw
    have hwv : ∑ i, w i * v i = 0 := congrArg (fun p ↦ p.2.1) hfw
    have hwt : ∑ i, w i * t i = 0 := congrArg (fun p ↦ p.2.2) hfw
    by_cases hw01 : w 0 = 0 ∧ w 1 = 0
    · left
      have hww := heq w w
      rw [hw01.1, hw01.2, hwu, hwv, hwt] at hww
      have hsum_pos : 0 < ∑ i, w i * w i := by
        have hnonneg : 0 ≤ ∑ i, w i * w i :=
          Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (w i)
        refine lt_of_le_of_ne hnonneg fun hzero ↦ hw0 ?_
        funext i
        have hi := (Finset.sum_eq_zero_iff_of_nonneg
          fun j _ ↦ mul_self_nonneg (w j)).mp hzero.symm i (Finset.mem_univ i)
        exact mul_self_eq_zero.mp hi
      have ha_mul : a * ∑ i, w i * w i = 0 := by linarith
      exact (mul_eq_zero.mp ha_mul).resolve_right hsum_pos.ne'
    · right
      rw [not_and_or] at hw01
      rcases hw01 with h0 | h1
      · have he0 := heq w (Pi.single 0 1)
        simp only [Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          mul_ite, mul_one, mul_zero, one_ne_zero, hwu, hwv, hwt] at he0
        exact mul_right_cancel₀ h0 (by linarith)
      · have he1 := heq w (Pi.single 1 1)
        simp only [Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          mul_ite, mul_one, mul_zero, zero_ne_one, hwu, hwv, hwt] at he1
        exact mul_right_cancel₀ h1 (by linarith)
  rcases ha0 with ha0 | rfl
  · subst ha0
    have hpos_nonneg : 0 ≤ (v 0 + t 0) ^ 2 + (v 1 + t 1) ^ 2 := by positivity
    have hneg_nonneg : 0 ≤ (v 0 - t 0) ^ 2 + (v 1 - t 1) ^ 2 := by positivity
    rcases lt_trichotomy lam 0 with hlt | rfl | hgt
    · have h1 : 2 * c ≤ 0 := by nlinarith
      have h2 : -2 * c ≤ 0 := by nlinarith
      exact hc (by linarith)
    · exact hlam rfl
    · have h1 : 0 ≤ 2 * c := by nlinarith
      have h2 : 0 ≤ -2 * c := by nlinarith
      exact hc (by linarith)
  · have hb : b = -2 * a := by linarith
    have hu01 : u 0 ^ 2 + u 1 ^ 2 = -1 := by
      have : a * (u 0 ^ 2 + u 1 ^ 2) = a * (-1) := by linarith
      exact mul_left_cancel₀ hlam this
    nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]

end Section4Metric

section NilProdRealWitness

/-- Model space $\mathbb{R}^3$ for `TauCeti.Nil`. -/
@[nolint defsWithUnderscore] abbrev NilModel := ℝ × ℝ × ℝ

/-- Model with corners for `TauCeti.Nil`. -/
@[nolint defsWithUnderscore] abbrev NilChart := 𝓘(ℝ, NilModel)

/-- Model with corners for $\mathbb{R}$. -/
@[nolint defsWithUnderscore] abbrev RealChart := 𝓘(ℝ, ℝ)

/-- Four-dimensional product manifold `TauCeti.Nil × ℝ`. -/
@[nolint defsWithUnderscore] abbrev NilProdReal := TauCeti.Nil × ℝ

/-- Product model with corners on `TauCeti.Nil × ℝ`. -/
@[nolint defsWithUnderscore] abbrev NilProdRealChart := NilChart.prod RealChart

/-- First global Milnor frame field $E_1 = \partial_x$ on `TauCeti.Nil`. -/
@[nolint defsWithUnderscore]
def nilFrame₁ (p : TauCeti.Nil) : TangentSpace NilChart p :=
  (tangentSpaceCastModel NilChart p).symm (1, 0, 0)

/-- Second global Milnor frame field $E_2 = \partial_y + x \partial_z$ on `TauCeti.Nil`. -/
@[nolint defsWithUnderscore]
def nilFrame₂ (p : TauCeti.Nil) : TangentSpace NilChart p :=
  (tangentSpaceCastModel NilChart p).symm (0, 1, p.x)

/-- Third global Milnor frame field $E_3 = \partial_z$ on `TauCeti.Nil`. -/
@[nolint defsWithUnderscore]
def nilFrame₃ (p : TauCeti.Nil) : TangentSpace NilChart p :=
  (tangentSpaceCastModel NilChart p).symm (0, 0, 1)

private theorem contMDiff_nil_tangentBundle_mk {v : NilModel → NilModel} (hv : ContDiff ℝ ∞ v) :
    ContMDiff NilChart NilChart.tangent ∞
      (fun p : TauCeti.Nil ↦
        (⟨p, (tangentSpaceCastModel NilChart p).symm (v (TauCeti.Nil.toProd p))⟩ :
          TangentBundle NilChart TauCeti.Nil)) := by
  have hs : ContMDiff NilChart NilChart.tangent ∞
      (fun r : NilModel ↦
        (⟨r, (v r : TangentSpace NilChart r)⟩ : TangentBundle NilChart NilModel)) :=
    (contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (n := ∞) (V := v)).2 hv
  have hcomp : ContMDiff NilChart NilChart.tangent ∞
      (tangentMap NilChart NilChart TauCeti.Nil.toProd.symm ∘
        (fun r : NilModel ↦
          (⟨r, (v r : TangentSpace NilChart r)⟩ : TangentBundle NilChart NilModel)) ∘
        TauCeti.Nil.toProd) :=
    ((TauCeti.Nil.contMDiff_toProd_symm (n := ∞)).contMDiff_tangentMap le_rfl).comp
      (hs.comp TauCeti.Nil.contMDiff_toProd)
  refine hcomp.congr fun p ↦ ?_
  have hpt (r : NilModel) :
      tangentMap NilChart NilChart TauCeti.Nil.toProd.symm
          (⟨r, (v r : TangentSpace NilChart r)⟩ : TangentBundle NilChart NilModel) =
        (⟨TauCeti.Nil.toProd.symm r,
          (tangentSpaceCastModel NilChart (TauCeti.Nil.toProd.symm r)).symm (v r)⟩ :
          TangentBundle NilChart TauCeti.Nil) := by
    refine TotalSpace.ext rfl (heq_of_eq ?_)
    dsimp only [tangentMap]
    rw [ContinuousLinearEquiv.eq_symm_apply]
    exact TauCeti.Nil.tangentSpaceCastModel_mfderiv_toProd_symm r (v r)
  dsimp only [Function.comp_apply]
  rw [hpt (TauCeti.Nil.toProd p), Equiv.symm_apply_apply]

private theorem contMDiff_nilFrame₁ :
    ContMDiff NilChart NilChart.tangent ∞
      (fun p : TauCeti.Nil ↦ (⟨p, nilFrame₁ p⟩ : TangentBundle NilChart TauCeti.Nil)) :=
  contMDiff_nil_tangentBundle_mk (v := fun _ : NilModel ↦ ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
    contDiff_const

private theorem contMDiff_nilFrame₂ :
    ContMDiff NilChart NilChart.tangent ∞
      (fun p : TauCeti.Nil ↦ (⟨p, nilFrame₂ p⟩ : TangentBundle NilChart TauCeti.Nil)) := by
  have h := contMDiff_nil_tangentBundle_mk (v := fun p : NilModel ↦ ((0 : ℝ), (1 : ℝ), p.1))
    (contDiff_const.prodMk (contDiff_const.prodMk (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).contDiff))
  simpa only [nilFrame₂, TauCeti.Nil.fst_toProd] using h

private theorem contMDiff_nilFrame₃ :
    ContMDiff NilChart NilChart.tangent ∞
      (fun p : TauCeti.Nil ↦ (⟨p, nilFrame₃ p⟩ : TangentBundle NilChart TauCeti.Nil)) :=
  contMDiff_nil_tangentBundle_mk (v := fun _ : NilModel ↦ ((0 : ℝ), (0 : ℝ), (1 : ℝ)))
    contDiff_const

private theorem inner_nilFrame₁_nilFrame₁ (p : TauCeti.Nil) :
    inner ℝ (nilFrame₁ p) (nilFrame₁ p) = 1 := by
  rw [nilFrame₁, TauCeti.Nil.inner_def]
  simp

private theorem inner_nilFrame₂_nilFrame₂ (p : TauCeti.Nil) :
    inner ℝ (nilFrame₂ p) (nilFrame₂ p) = 1 := by
  rw [nilFrame₂, TauCeti.Nil.inner_def]
  simp

private theorem inner_nilFrame₃_nilFrame₃ (p : TauCeti.Nil) :
    inner ℝ (nilFrame₃ p) (nilFrame₃ p) = 1 := by
  rw [nilFrame₃, TauCeti.Nil.inner_def]
  simp

private theorem inner_nilFrame₁_nilFrame₂ (p : TauCeti.Nil) :
    inner ℝ (nilFrame₁ p) (nilFrame₂ p) = 0 := by
  rw [nilFrame₁, nilFrame₂, TauCeti.Nil.inner_def]
  simp

private theorem inner_nilFrame₁_nilFrame₃ (p : TauCeti.Nil) :
    inner ℝ (nilFrame₁ p) (nilFrame₃ p) = 0 := by
  rw [nilFrame₁, nilFrame₃, TauCeti.Nil.inner_def]
  simp

private theorem inner_nilFrame₂_nilFrame₃ (p : TauCeti.Nil) :
    inner ℝ (nilFrame₂ p) (nilFrame₃ p) = 0 := by
  rw [nilFrame₂, nilFrame₃, TauCeti.Nil.inner_def]
  simp

/-- First unit generator $U = (E_1, 0)$ on `TauCeti.Nil × ℝ`. -/
@[nolint defsWithUnderscore]
def nilProdRealU (q : NilProdReal) : TangentSpace NilProdRealChart q :=
  prodVectorField nilFrame₁ (0 : Π t : ℝ, TangentSpace RealChart t) q

/-- Second unit generator $V = \frac{1}{\sqrt{2}} (E_3 + E_2, 0)$ on `TauCeti.Nil × ℝ`. -/
@[nolint defsWithUnderscore]
def nilProdRealV (q : NilProdReal) : TangentSpace NilProdRealChart q :=
  (√2)⁻¹ • prodVectorField (fun p ↦ nilFrame₃ p + nilFrame₂ p)
    (0 : Π t : ℝ, TangentSpace RealChart t) q

/-- Third unit generator $T = \frac{1}{\sqrt{2}} (E_3 - E_2, 0)$ on `TauCeti.Nil × ℝ`. -/
@[nolint defsWithUnderscore]
def nilProdRealT (q : NilProdReal) : TangentSpace NilProdRealChart q :=
  (√2)⁻¹ • prodVectorField (fun p ↦ nilFrame₃ p - nilFrame₂ p)
    (0 : Π t : ℝ, TangentSpace RealChart t) q

private theorem contMDiff_nilProdRealU :
    ContMDiff NilProdRealChart NilProdRealChart.tangent ∞
      (fun q : NilProdReal ↦ (⟨q, nilProdRealU q⟩ : TangentBundle NilProdRealChart NilProdReal)) :=
  contMDiff_prodVectorField (I := NilChart) (J := RealChart) contMDiff_nilFrame₁
    (contMDiff_zeroSection ℝ (fun t : ℝ ↦ TangentSpace RealChart t))

private theorem contMDiff_nilProdRealV :
    ContMDiff NilProdRealChart NilProdRealChart.tangent ∞
      (fun q : NilProdReal ↦ (⟨q, nilProdRealV q⟩ : TangentBundle NilProdRealChart NilProdReal)) :=
  contMDiff_const.smul_section
    (contMDiff_prodVectorField (I := NilChart) (J := RealChart)
      (contMDiff_nilFrame₃.add_section contMDiff_nilFrame₂)
      (contMDiff_zeroSection ℝ (fun t : ℝ ↦ TangentSpace RealChart t)))

private theorem contMDiff_nilProdRealT :
    ContMDiff NilProdRealChart NilProdRealChart.tangent ∞
      (fun q : NilProdReal ↦ (⟨q, nilProdRealT q⟩ : TangentBundle NilProdRealChart NilProdReal)) :=
  contMDiff_const.smul_section
    (contMDiff_prodVectorField (I := NilChart) (J := RealChart)
      (contMDiff_nilFrame₃.sub_section contMDiff_nilFrame₂)
      (contMDiff_zeroSection ℝ (fun t : ℝ ↦ TangentSpace RealChart t)))

private theorem inner_nilProdRealU_U (q : NilProdReal) :
    inner ℝ (nilProdRealU q) (nilProdRealU q) = 1 := by
  rw [nilProdRealU, inner_tangentSpace_prod, tangentSpaceProdEquiv_prodVectorField,
    inner_nilFrame₁_nilFrame₁]
  simp only [Pi.zero_apply, inner_zero_left, add_zero]

private theorem inner_nilFrame₃_nilFrame₂ (x : TauCeti.Nil) :
    inner ℝ (nilFrame₃ x) (nilFrame₂ x) = 0 := by
  rw [real_inner_comm]
  exact inner_nilFrame₂_nilFrame₃ x

private theorem inner_nilProdRealV_V (q : NilProdReal) :
    inner ℝ (nilProdRealV q) (nilProdRealV q) = 1 := by
  rw [nilProdRealV, real_inner_smul_left, real_inner_smul_right, inner_tangentSpace_prod,
    tangentSpaceProdEquiv_prodVectorField]
  simp only [Pi.zero_apply, inner_zero_left, add_zero, inner_add_left, inner_add_right,
    inner_nilFrame₃_nilFrame₃, inner_nilFrame₂_nilFrame₂, inner_nilFrame₃_nilFrame₂,
    inner_nilFrame₂_nilFrame₃]
  have hsqrt : (√2)⁻¹ * ((√2)⁻¹ * (1 + (0 + 1))) = 1 := by
    have : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp
    linarith
  exact hsqrt

private theorem inner_nilProdRealT_T (q : NilProdReal) :
    inner ℝ (nilProdRealT q) (nilProdRealT q) = 1 := by
  rw [nilProdRealT, real_inner_smul_left, real_inner_smul_right, inner_tangentSpace_prod,
    tangentSpaceProdEquiv_prodVectorField]
  simp only [Pi.zero_apply, inner_zero_left, add_zero, inner_sub_left, inner_sub_right,
    inner_nilFrame₃_nilFrame₃, inner_nilFrame₂_nilFrame₂, inner_nilFrame₃_nilFrame₂,
    inner_nilFrame₂_nilFrame₃]
  have hsqrt : (√2)⁻¹ * ((√2)⁻¹ * (1 - 0 - (0 - 1))) = 1 := by
    have : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp
    linarith
  exact hsqrt

private theorem inner_nilProdRealU_V (q : NilProdReal) :
    inner ℝ (nilProdRealU q) (nilProdRealV q) = 0 := by
  rw [nilProdRealU, nilProdRealV, real_inner_smul_right, inner_tangentSpace_prod,
    tangentSpaceProdEquiv_prodVectorField, tangentSpaceProdEquiv_prodVectorField]
  simp only [Pi.zero_apply, inner_zero_left, add_zero, inner_add_right,
    inner_nilFrame₁_nilFrame₃, inner_nilFrame₁_nilFrame₂, mul_zero]

private theorem inner_nilProdRealU_T (q : NilProdReal) :
    inner ℝ (nilProdRealU q) (nilProdRealT q) = 0 := by
  rw [nilProdRealU, nilProdRealT, real_inner_smul_right, inner_tangentSpace_prod,
    tangentSpaceProdEquiv_prodVectorField, tangentSpaceProdEquiv_prodVectorField]
  simp only [Pi.zero_apply, inner_zero_left, add_zero, inner_sub_right,
    inner_nilFrame₁_nilFrame₃, inner_nilFrame₁_nilFrame₂, sub_zero, mul_zero]

private theorem inner_nilProdRealV_T (q : NilProdReal) :
    inner ℝ (nilProdRealV q) (nilProdRealT q) = 0 := by
  rw [nilProdRealV, nilProdRealT, real_inner_smul_left, real_inner_smul_right,
    inner_tangentSpace_prod, tangentSpaceProdEquiv_prodVectorField,
    tangentSpaceProdEquiv_prodVectorField]
  simp only [Pi.zero_apply, inner_zero_left, add_zero, inner_add_left, inner_sub_right,
    inner_nilFrame₃_nilFrame₃, inner_nilFrame₂_nilFrame₂, inner_nilFrame₃_nilFrame₂,
    inner_nilFrame₂_nilFrame₃]
  ring

/-- **Genuine $4$-dimensional non-flat extended quasi-Einstein manifold** on `TauCeti.Nil × ℝ`
with associated scalars $a = 0$, $b = -1/2$, and $c = 1/2 \ne 0$. -/
@[nolint defsWithUnderscore]
def nilProdRealExtendedQuasiEinstein :
    ExtendedQuasiEinstein NilProdRealChart NilProdReal where
  a := fun _ ↦ 0
  b := fun _ ↦ -(1 / 2 : ℝ)
  c := fun _ ↦ (1 / 2 : ℝ)
  U := nilProdRealU
  V := nilProdRealV
  T := nilProdRealT
  smooth_U := contMDiff_nilProdRealU
  smooth_V := contMDiff_nilProdRealV
  smooth_T := contMDiff_nilProdRealT
  inner_U_U := inner_nilProdRealU_U
  inner_V_V := inner_nilProdRealV_V
  inner_T_T := inner_nilProdRealT_T
  inner_U_V := inner_nilProdRealU_V
  inner_U_T := inner_nilProdRealU_T
  inner_V_T := inner_nilProdRealV_T
  ricci_eq q u v := by
    rw [ricciTensor_leviCivitaConnection_prod, TauCeti.Nil.ricciTensor_eq,
      ricciTensor_leviCivitaConnection_model_space]
    simp only [LinearMap.zero_apply, add_zero, zero_mul, zero_add,
      nilProdRealU, nilProdRealV, nilProdRealT,
      real_inner_smul_right, inner_tangentSpace_prod, tangentSpaceProdEquiv_prodVectorField,
      Pi.zero_apply, inner_zero_right, add_zero, inner_add_right, inner_sub_right]
    simp only [nilFrame₁, nilFrame₂, nilFrame₃, TauCeti.Nil.inner_def,
      ContinuousLinearEquiv.apply_symm_apply]
    have hsqrt : (√2)⁻¹ * (√2)⁻¹ = (1 / 2 : ℝ) := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
      norm_num
    set u₁ := (tangentSpaceCastModel NilChart q.1 (tangentSpaceProdEquiv q u).1).1
    set u₂ := (tangentSpaceCastModel NilChart q.1 (tangentSpaceProdEquiv q u).1).2.1
    set u₃ := (tangentSpaceCastModel NilChart q.1 (tangentSpaceProdEquiv q u).1).2.2
    set v₁ := (tangentSpaceCastModel NilChart q.1 (tangentSpaceProdEquiv q v).1).1
    set v₂ := (tangentSpaceCastModel NilChart q.1 (tangentSpaceProdEquiv q v).1).2.1
    set v₃ := (tangentSpaceCastModel NilChart q.1 (tangentSpaceProdEquiv q v).1).2.2
    set x₀ := q.1.x
    have hlin :
        -(1 / 2 : ℝ) * ((u₁ * 1 + u₂ * 0 + (u₃ - x₀ * u₂) * (0 - x₀ * 0)) *
          (v₁ * 1 + v₂ * 0 + (v₃ - x₀ * v₂) * (0 - x₀ * 0))) +
        (1 / 2 : ℝ) *
          (((√2)⁻¹ * ((u₁ * 0 + u₂ * 0 + (u₃ - x₀ * u₂) * (1 - x₀ * 0)) +
              (u₁ * 0 + u₂ * 1 + (u₃ - x₀ * u₂) * (x₀ - x₀ * 1)))) *
           ((√2)⁻¹ * ((v₁ * 0 + v₂ * 0 + (v₃ - x₀ * v₂) * (1 - x₀ * 0)) -
              (v₁ * 0 + v₂ * 1 + (v₃ - x₀ * v₂) * (x₀ - x₀ * 1)))) +
           ((√2)⁻¹ * ((u₁ * 0 + u₂ * 0 + (u₃ - x₀ * u₂) * (1 - x₀ * 0)) -
              (u₁ * 0 + u₂ * 1 + (u₃ - x₀ * u₂) * (x₀ - x₀ * 1)))) *
           ((√2)⁻¹ * ((v₁ * 0 + v₂ * 0 + (v₃ - x₀ * v₂) * (1 - x₀ * 0)) +
              (v₁ * 0 + v₂ * 1 + (v₃ - x₀ * v₂) * (x₀ - x₀ * 1))))) =
        (-u₁ * v₁ - u₂ * v₂ + (u₃ - x₀ * u₂) * (v₃ - x₀ * v₂)) / 2 := by
      have hfactor :
          ((√2)⁻¹ * ((u₁ * 0 + u₂ * 0 + (u₃ - x₀ * u₂) * (1 - x₀ * 0)) +
              (u₁ * 0 + u₂ * 1 + (u₃ - x₀ * u₂) * (x₀ - x₀ * 1)))) *
           ((√2)⁻¹ * ((v₁ * 0 + v₂ * 0 + (v₃ - x₀ * v₂) * (1 - x₀ * 0)) -
              (v₁ * 0 + v₂ * 1 + (v₃ - x₀ * v₂) * (x₀ - x₀ * 1)))) +
           ((√2)⁻¹ * ((u₁ * 0 + u₂ * 0 + (u₃ - x₀ * u₂) * (1 - x₀ * 0)) -
              (u₁ * 0 + u₂ * 1 + (u₃ - x₀ * u₂) * (x₀ - x₀ * 1)))) *
           ((√2)⁻¹ * ((v₁ * 0 + v₂ * 0 + (v₃ - x₀ * v₂) * (1 - x₀ * 0)) +
              (v₁ * 0 + v₂ * 1 + (v₃ - x₀ * v₂) * (x₀ - x₀ * 1)))) =
          ((√2)⁻¹ * (√2)⁻¹) *
            (2 * ((u₃ - x₀ * u₂) * (v₃ - x₀ * v₂) - u₂ * v₂)) := by ring
      rw [hfactor, hsqrt]
      ring
    exact hlin.symm
  c_ne_zero := fun _ ↦ by norm_num

/-- `TauCeti.Nil × ℝ` is a genuine $4$-dimensional non-flat extended quasi-Einstein manifold
(`IsExtendedQuasiEinstein`). -/
theorem nilProdReal_isExtendedQuasiEinstein :
    IsExtendedQuasiEinstein NilProdRealChart NilProdReal :=
  ⟨nilProdRealExtendedQuasiEinstein⟩

/-- `TauCeti.Nil × ℝ` is not an Einstein manifold (confirming `nilProdRealExtendedQuasiEinstein`
is a proper generalization of Einstein manifolds). -/
theorem nilProdReal_not_isEinsteinManifold :
    ¬ IsEinsteinManifold NilProdRealChart NilProdReal := by
  intro hE
  let h := nilProdRealExtendedQuasiEinstein
  let q : NilProdReal := (TauCeti.Nil.mk 0 0 0, 0)
  have h1 := hE q (h.V q) (h.T q)
  rw [h.toExtendedQuasiEinsteinForm.ricci_V_T q, h.inner_V_T q, mul_zero] at h1
  exact h.c_ne_zero q h1

/-- Pointwise witness on `TauCeti.Nil × ℝ` for the hypotheses of
`ExtendedQuasiEinsteinForm.mu_eq_neg_inv_finrank_sub_two_of_contractedRiemannSoliton`: at
$q_0 = ((0, 0, 0), 0)$, `nilProdRealExtendedQuasiEinstein` has $c(q_0) = 1/2 \ne 0$, and the
smooth field $V(p, t) = \frac{p_y}{2} (E_2(p), 0)$ satisfies both the contracted Riemann soliton
relation on $(V_{q_0}, T_{q_0})$ (with $\alpha = 0$) and
$(\mathcal{L}_V g)_{q_0}(V_{q_0}, T_{q_0}) = 2 \mu\,\mathrm{Ric}_{q_0}(V_{q_0}, T_{q_0})$ with
$\mu = -1/2 = -(n - 2)^{-1}$. -/
theorem nilProdReal_contractedRiemannSoliton_witness :
    let h := nilProdRealExtendedQuasiEinstein.toExtendedQuasiEinsteinForm
    let q₀ : NilProdReal := (TauCeti.Nil.mk 0 0 0, 0)
    let f : NilProdReal → ℝ := fun q ↦ (1 / 2 : ℝ) * q.1.y
    let W : Π q : NilProdReal, TangentSpace NilProdRealChart q :=
      fun q ↦ prodVectorField nilFrame₂ (0 : Π t : ℝ, TangentSpace RealChart t) q
    let V : Π q : NilProdReal, TangentSpace NilProdRealChart q := fun q ↦ f q • W q
    h.c q₀ ≠ 0 ∧
    ContMDiff NilProdRealChart NilProdRealChart.tangent ∞
      (fun q : NilProdReal ↦ (⟨q, V q⟩ : TangentBundle NilProdRealChart NilProdReal)) ∧
    (lieDerivMetric NilProdRealChart V q₀ (h.V q₀) (h.T q₀) +
      (2 / ((Module.finrank ℝ (NilModel × ℝ) : ℝ) - 2)) *
        (leviCivitaConnection NilProdRealChart NilProdReal).ricciTensor q₀
          (h.V q₀) (h.T q₀) =
      (0 : ℝ) * inner ℝ (h.V q₀) (h.T q₀)) ∧
    (lieDerivMetric NilProdRealChart V q₀ (h.V q₀) (h.T q₀) =
      2 * (-((Module.finrank ℝ (NilModel × ℝ) : ℝ) - 2)⁻¹) *
        (leviCivitaConnection NilProdRealChart NilProdReal).ricciTensor q₀
          (h.V q₀) (h.T q₀)) := by
  intro h q₀ f W V
  let L₁ : NilModel →L[ℝ] ℝ :=
    (1 / 2 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hg₁ : ContMDiff NilChart 𝓘(ℝ) ∞ (fun p : TauCeti.Nil ↦ (1 / 2 : ℝ) * p.y) := by
    have hcomp : ContMDiff NilChart 𝓘(ℝ) ∞ (fun p : TauCeti.Nil ↦ L₁ (TauCeti.Nil.toProd p)) :=
      L₁.contDiff.contMDiff.comp TauCeti.Nil.contMDiff_toProd
    simpa [L₁, TauCeti.Nil.fst_snd_toProd] using hcomp
  have hf : ContMDiff NilProdRealChart 𝓘(ℝ) ∞ f := hg₁.comp contMDiff_fst
  have hW : ContMDiff NilProdRealChart NilProdRealChart.tangent ∞
      (fun q : NilProdReal ↦ (⟨q, W q⟩ : TangentBundle NilProdRealChart NilProdReal)) :=
    contMDiff_prodVectorField (I := NilChart) (J := RealChart) contMDiff_nilFrame₂
      (contMDiff_zeroSection ℝ (fun t : ℝ ↦ TangentSpace RealChart t))
  have hV : ContMDiff NilProdRealChart NilProdRealChart.tangent ∞
      (fun q : NilProdReal ↦ (⟨q, V q⟩ : TangentBundle NilProdRealChart NilProdReal)) :=
    hf.smul_section hW
  have hfq₀ : f q₀ = 0 := by simp [f, q₀]
  have hdf : ∀ u : TangentSpace NilProdRealChart q₀,
      mfderiv NilProdRealChart 𝓘(ℝ) f q₀ u =
        (1 / 2 : ℝ) * (tangentSpaceCastModel NilChart q₀.1 (tangentSpaceProdEquiv q₀ u).1).2.1 := by
    intro u
    rw [← mvfderiv_apply_eq_mfderiv_apply,
      ((hf q₀).mdifferentiableAt (by simp)).mvfderiv_prod_eq_add_apply]
    have hconst : mvfderiv RealChart (fun t : ℝ ↦ f (q₀.1, t)) q₀.2 u.2 = 0 := by
      have h0 : (fun t : ℝ ↦ f (q₀.1, t)) = fun _ ↦ (0 : ℝ) := by
        funext t
        simp [f, q₀]
      rw [h0, mvfderiv_const]
      rfl
    have hg (w : TangentSpace NilChart q₀.1) :
        mvfderiv NilChart (fun y : TauCeti.Nil ↦ f (y, q₀.2)) q₀.1 w =
          (1 / 2 : ℝ) * (tangentSpaceCastModel NilChart q₀.1 w).2.1 := by
      have htoProd : MDifferentiableAt NilChart 𝓘(ℝ, NilModel)
          (TauCeti.Nil.toProd : TauCeti.Nil → NilModel) q₀.1 :=
        (TauCeti.Nil.contMDiff_toProd (n := ∞) q₀.1).mdifferentiableAt (by simp)
      have heq : (fun y : TauCeti.Nil ↦ f (y, q₀.2)) =
          fun y : TauCeti.Nil ↦ L₁ (TauCeti.Nil.toProd y) := by
        funext y
        simp [f, L₁, TauCeti.Nil.fst_snd_toProd]
      rw [heq]
      have hcomp := L₁.mvfderiv_comp_apply htoProd w
      rw [mvfderiv_apply_eq_mfderiv_apply (f := (TauCeti.Nil.toProd : TauCeti.Nil → NilModel)),
        TauCeti.Nil.mfderiv_toProd_apply] at hcomp
      exact hcomp.trans (by simp [L₁])
    rw [hconst, add_zero, hg u.1]
    simp only [tangentSpaceProdEquiv_apply]
    rfl
  have hcovV : ∀ u : TangentSpace NilProdRealChart q₀,
      (leviCivitaConnection NilProdRealChart NilProdReal) V q₀ u =
        ((1 / 2 : ℝ) * (tangentSpaceCastModel NilChart q₀.1
          (tangentSpaceProdEquiv q₀ u).1).2.1) • W q₀ := by
    intro u
    change (leviCivitaConnection NilProdRealChart NilProdReal) (f • W) q₀ u = _
    rw [CovariantDerivative.covariantDerivative_smul_section_apply _
      ((hf q₀).mdifferentiableAt (by simp)) ((hW q₀).mdifferentiableAt (by simp)),
      hfq₀, zero_smul, zero_add]
    exact congrArg (· • W q₀) (hdf u)
  have hL : lieDerivMetric NilProdRealChart V q₀ (h.V q₀) (h.T q₀) = -(1 / 2 : ℝ) := by
    rw [lieDerivMetric_apply, hcovV (h.V q₀), hcovV (h.T q₀), real_inner_smul_left,
      real_inner_smul_right]
    have hV2 : (tangentSpaceCastModel NilChart q₀.1
        (tangentSpaceProdEquiv q₀ (h.V q₀)).1).2.1 = (√2)⁻¹ := by
      change (tangentSpaceCastModel NilChart q₀.1
        (tangentSpaceProdEquiv q₀ (nilProdRealV q₀)).1).2.1 = (√2)⁻¹
      rw [nilProdRealV, map_smul, tangentSpaceProdEquiv_prodVectorField, Prod.smul_fst,
        map_smul, map_add, nilFrame₃, nilFrame₂, ContinuousLinearEquiv.apply_symm_apply,
        ContinuousLinearEquiv.apply_symm_apply]
      simp
    have hT2 : (tangentSpaceCastModel NilChart q₀.1
        (tangentSpaceProdEquiv q₀ (h.T q₀)).1).2.1 = -(√2)⁻¹ := by
      change (tangentSpaceCastModel NilChart q₀.1
        (tangentSpaceProdEquiv q₀ (nilProdRealT q₀)).1).2.1 = -(√2)⁻¹
      rw [nilProdRealT, map_smul, tangentSpaceProdEquiv_prodVectorField, Prod.smul_fst,
        map_smul, map_sub, nilFrame₃, nilFrame₂, ContinuousLinearEquiv.apply_symm_apply,
        ContinuousLinearEquiv.apply_symm_apply]
      simp
    have hWT : inner ℝ (W q₀) (h.T q₀) = -(√2)⁻¹ := by
      change inner ℝ (W q₀) (nilProdRealT q₀) = -(√2)⁻¹
      rw [nilProdRealT, real_inner_smul_right, inner_tangentSpace_prod,
        tangentSpaceProdEquiv_prodVectorField, tangentSpaceProdEquiv_prodVectorField]
      simp only [Pi.zero_apply, inner_zero_left, add_zero, inner_sub_right,
        inner_nilFrame₂_nilFrame₃, inner_nilFrame₂_nilFrame₂, zero_sub, mul_neg, mul_one]
    have hVW : inner ℝ (h.V q₀) (W q₀) = (√2)⁻¹ := by
      change inner ℝ (nilProdRealV q₀) (W q₀) = (√2)⁻¹
      rw [nilProdRealV, real_inner_smul_left, inner_tangentSpace_prod,
        tangentSpaceProdEquiv_prodVectorField, tangentSpaceProdEquiv_prodVectorField]
      simp only [Pi.zero_apply, inner_zero_left, add_zero, inner_add_left,
        inner_nilFrame₃_nilFrame₂, inner_nilFrame₂_nilFrame₂, zero_add, mul_one]
    rw [hV2, hT2, hWT, hVW]
    have hsq : (√2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by
      rw [inv_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [show 1 / 2 * (√2)⁻¹ * -(√2)⁻¹ + 1 / 2 * -(√2)⁻¹ * (√2)⁻¹ = -((√2)⁻¹ ^ 2) by ring, hsq]
  have hfin : Module.finrank ℝ (NilModel × ℝ) = 4 := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, Module.finrank_self]
  refine ⟨nilProdRealExtendedQuasiEinstein.c_ne_zero q₀, hV, ?_, ?_⟩
  · rw [hL, h.ricci_V_T q₀, h.inner_V_T q₀, hfin]
    change -(1 / 2 : ℝ) + 2 / ((4 : ℝ) - 2) * (1 / 2 : ℝ) = 0 * 0
    norm_num
  · rw [hL, h.ricci_V_T q₀, hfin]
    change -(1 / 2 : ℝ) = 2 * -((4 : ℝ) - 2)⁻¹ * (1 / 2 : ℝ)
    norm_num

end NilProdRealWitness

end Papers.arxiv_2209_11921
