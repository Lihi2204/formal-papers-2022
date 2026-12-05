module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Mustafa, "PDM Klein-Gordon particles
   in Som-Raychaudhuri cosmic string spacetime with space-like dislocation and a non-uniform
   magnetic field: spacetime associated degeneracies, vorticity-energy, and charge-energy
   correlations", arXiv:2211.00932 (v2), https://arxiv.org/abs/2211.00932, DOI:
   https://doi.org/10.1142/S0219887823502213. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.PseudoRiemannian.Soliton
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Som-Raychaudhuri Cosmic String Spacetime and Position-Dependent Mass Ordering

Formalization of Section 1 of Omar Mustafa (`arXiv:2211.00932v2`):
1. The Gödel-type spacetime-homogeneous metric tensor in cylindrical coordinates `(t, r, φ, z)`,
   its `μ̃ → 0` Som-Raychaudhuri limit, and the special cases (Gödel, anti-de Sitter, Minkowski).
2. The Som-Raychaudhuri cosmic string metric with space-like screw dislocation `δ`: explicit
   covariant `g_{μν}` and contravariant `g^{μν}` matrices, exact inverse and determinant
   `det(g) = -α² r²`, realization as a smooth Lorentzian metric `ContMDiffNondegenerateMetric`
   of signature `(3, 1)` (`IsLorentzianMetric 3`) on the open half-space `{x | 0 < x 1}`,
   coordinate determinant density `|α| r`, and chart volume density.
3. The position-dependent mass (PDM) point canonical transformation, 1D/3D PDM momentum operators,
   and Mustafa-Mazharimousavi symmetric kinetic operator factorization.

## Main declarations

* `Papers.arxiv_2211_00932.godelCovMatrix`, `srDislocationCovMatrix`,
  `srDislocationContraMatrix`, `srDislocationCovMatrix_mul_contra`, `det_srDislocationCovMatrix`.
* `Papers.arxiv_2211_00932.tendsto_godelCovMatrix_zero`.
* `Papers.arxiv_2211_00932.srChartDomain`, `srDislocationCoframe`,
  `srDislocationMetric`, `isLorentzianMetric_srDislocationMetric`,
  `toMatrix_srDislocationMetric_srCoordBasis`, `sqrt_abs_det_toMatrix_srDislocationMetric`.
* `Papers.arxiv_2211_00932.pdmCanonicalCoord`, `pdmMomentumOp`, `pdmMomentumOp3D`,
  `pdmMomentumOp3D_axis_eq_pdmMomentumOp`, `pdmKineticOp`,
  `pdmMomentumOp_sq_eq_pdmKineticOp`.

## Source correspondence

* `GodelPDM1.tex` Section 1 (`arXiv:2211.00932v2`):
  - `e1` (`L34-39`): `godelCovMatrix`.
  - `e2` (`L44-47`): `srDislocationCovMatrix` at `δ = 0`, `tendsto_godelCovMatrix_zero`,
    and special parameterizations (`godelCovMatrix_original_two_two`,
    `godelCovMatrix_ads_two_two`, `srDislocationCovMatrix_minkowski`).
  - `e3`, `e4` (`L52-80`): `srDislocationCovMatrix`, `srDislocationContraMatrix`,
    `srDislocationCovMatrix_mul_contra`, `srDislocationContraMatrix_mul_cov`,
    `det_srDislocationCovMatrix`, `srDislocationMetric`,
    `isLorentzianMetric_srDislocationMetric`, `toMatrix_srDislocationMetric_srCoordBasis`,
    `sqrt_abs_det_toMatrix_srDislocationMetric`.
  - `e1.1` (`L85-90`): `pdmCanonicalCoord_hasDerivAt`.
  - `e1.2` (`L95-99`): `pdmMomentumOp3D`, `pdmMomentumOp`,
    `pdmMomentumOp3D_axis_eq_pdmMomentumOp`.
  - `e1.3` (`L101-105`): `pdmKineticOp`, `pdmMomentumOp_sq_eq_pdmKineticOp`.

## Source notes

None in Section 1.
-/

public section

noncomputable section

open Bundle Filter Manifold Metric Matrix Set TauCeti.Manifold Topology TopologicalSpace
open scoped ContDiff Manifold Matrix Topology

namespace Papers.arxiv_2211_00932

/-! ### 1. Gödel-Type and Som-Raychaudhuri Metric Tensors -/

/-- Covariant metric matrix `g_{μν}` of the spacetime-homogeneous Gödel-type metric in
cylindrical coordinates `(t, r, φ, z)` (`e1`). -/
def godelCovMatrix (μtilde α Ω r : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![
    ![-1, 0, -α * Ω * (Real.sinh (μtilde * r) ^ 2 / μtilde ^ 2), 0],
    ![0, 1, 0, 0],
    ![-α * Ω * (Real.sinh (μtilde * r) ^ 2 / μtilde ^ 2), 0,
      α ^ 2 * (Real.sinh (2 * μtilde * r) ^ 2 / (4 * μtilde ^ 2)) -
        α ^ 2 * Ω ^ 2 * (Real.sinh (μtilde * r) ^ 2 / μtilde ^ 2) ^ 2, 0],
    ![0, 0, 0, 1]
  ]

theorem godelCovMatrix_def (μtilde α Ω r : ℝ) :
    godelCovMatrix μtilde α Ω r = Matrix.of ![
      ![-1, 0, -α * Ω * (Real.sinh (μtilde * r) ^ 2 / μtilde ^ 2), 0],
      ![0, 1, 0, 0],
      ![-α * Ω * (Real.sinh (μtilde * r) ^ 2 / μtilde ^ 2), 0,
        α ^ 2 * (Real.sinh (2 * μtilde * r) ^ 2 / (4 * μtilde ^ 2)) -
          α ^ 2 * Ω ^ 2 * (Real.sinh (μtilde * r) ^ 2 / μtilde ^ 2) ^ 2, 0],
      ![0, 0, 0, 1]
    ] := by rfl

@[simp, grind =]
theorem godelCovMatrix_apply (μtilde α Ω r : ℝ) (i j : Fin 4) :
    godelCovMatrix μtilde α Ω r i j = (![
      ![-1, 0, -α * Ω * (Real.sinh (μtilde * r) ^ 2 / μtilde ^ 2), 0],
      ![0, 1, 0, 0],
      ![-α * Ω * (Real.sinh (μtilde * r) ^ 2 / μtilde ^ 2), 0,
        α ^ 2 * (Real.sinh (2 * μtilde * r) ^ 2 / (4 * μtilde ^ 2)) -
          α ^ 2 * Ω ^ 2 * (Real.sinh (μtilde * r) ^ 2 / μtilde ^ 2) ^ 2, 0],
      ![0, 0, 0, 1]
    ] : Fin 4 → Fin 4 → ℝ) i j := by rfl

/-- Covariant metric matrix `g_{μν}` of the Som-Raychaudhuri cosmic string spacetime with
space-like screw dislocation `δ` (`e3`, `e4`). -/
def srDislocationCovMatrix (α Ω δ r : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![
    ![-1, 0, -α * Ω * r ^ 2, 0],
    ![0, 1, 0, 0],
    ![-α * Ω * r ^ 2, 0, α ^ 2 * r ^ 2 * (1 - Ω ^ 2 * r ^ 2) + δ ^ 2, δ],
    ![0, 0, δ, 1]
  ]

theorem srDislocationCovMatrix_def (α Ω δ r : ℝ) :
    srDislocationCovMatrix α Ω δ r = Matrix.of ![
      ![-1, 0, -α * Ω * r ^ 2, 0],
      ![0, 1, 0, 0],
      ![-α * Ω * r ^ 2, 0, α ^ 2 * r ^ 2 * (1 - Ω ^ 2 * r ^ 2) + δ ^ 2, δ],
      ![0, 0, δ, 1]
    ] := by rfl

@[simp, grind =]
theorem srDislocationCovMatrix_apply (α Ω δ r : ℝ) (i j : Fin 4) :
    srDislocationCovMatrix α Ω δ r i j = (![
      ![-1, 0, -α * Ω * r ^ 2, 0],
      ![0, 1, 0, 0],
      ![-α * Ω * r ^ 2, 0, α ^ 2 * r ^ 2 * (1 - Ω ^ 2 * r ^ 2) + δ ^ 2, δ],
      ![0, 0, δ, 1]
    ] : Fin 4 → Fin 4 → ℝ) i j := by rfl

/-- Contravariant inverse metric matrix `g^{μν}` of the Som-Raychaudhuri cosmic string spacetime
with space-like screw dislocation `δ` (`e4`). -/
def srDislocationContraMatrix (α Ω δ r : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![
    ![Ω ^ 2 * r ^ 2 - 1, 0, -Ω / α, Ω * δ / α],
    ![0, 1, 0, 0],
    ![-Ω / α, 0, 1 / (α ^ 2 * r ^ 2), -δ / (α ^ 2 * r ^ 2)],
    ![Ω * δ / α, 0, -δ / (α ^ 2 * r ^ 2), 1 + δ ^ 2 / (α ^ 2 * r ^ 2)]
  ]

theorem srDislocationContraMatrix_def (α Ω δ r : ℝ) :
    srDislocationContraMatrix α Ω δ r = Matrix.of ![
      ![Ω ^ 2 * r ^ 2 - 1, 0, -Ω / α, Ω * δ / α],
      ![0, 1, 0, 0],
      ![-Ω / α, 0, 1 / (α ^ 2 * r ^ 2), -δ / (α ^ 2 * r ^ 2)],
      ![Ω * δ / α, 0, -δ / (α ^ 2 * r ^ 2), 1 + δ ^ 2 / (α ^ 2 * r ^ 2)]
    ] := by rfl

@[simp, grind =]
theorem srDislocationContraMatrix_apply (α Ω δ r : ℝ) (i j : Fin 4) :
    srDislocationContraMatrix α Ω δ r i j = (![
      ![Ω ^ 2 * r ^ 2 - 1, 0, -Ω / α, Ω * δ / α],
      ![0, 1, 0, 0],
      ![-Ω / α, 0, 1 / (α ^ 2 * r ^ 2), -δ / (α ^ 2 * r ^ 2)],
      ![Ω * δ / α, 0, -δ / (α ^ 2 * r ^ 2), 1 + δ ^ 2 / (α ^ 2 * r ^ 2)]
    ] : Fin 4 → Fin 4 → ℝ) i j := by rfl

theorem isSymm_srDislocationCovMatrix (α Ω δ r : ℝ) :
    (srDislocationCovMatrix α Ω δ r).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem isSymm_srDislocationContraMatrix (α Ω δ r : ℝ) :
    (srDislocationContraMatrix α Ω δ r).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Matrix product `g_{μλ} g^{λν} = δ_μ^ν` for `α ≠ 0` and `r ≠ 0` (`e4`). -/
theorem srDislocationCovMatrix_mul_contra {α Ω δ r : ℝ} (hα : α ≠ 0) (hr : r ≠ 0) :
    srDislocationCovMatrix α Ω δ r * srDislocationContraMatrix α Ω δ r = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four] <;> field_simp [hα, hr] <;> ring

/-- Matrix product `g^{μλ} g_{λν} = δ^μ_ν` for `α ≠ 0` and `r ≠ 0` (`e4`). -/
theorem srDislocationContraMatrix_mul_cov {α Ω δ r : ℝ} (hα : α ≠ 0) (hr : r ≠ 0) :
    srDislocationContraMatrix α Ω δ r * srDislocationCovMatrix α Ω δ r = 1 := by
  have h := congrArg Matrix.transpose (srDislocationCovMatrix_mul_contra (Ω := Ω) (δ := δ) hα hr)
  rwa [Matrix.transpose_mul, Matrix.transpose_one,
    (isSymm_srDislocationContraMatrix α Ω δ r).eq,
    (isSymm_srDislocationCovMatrix α Ω δ r).eq] at h

/-- Determinant of the covariant metric tensor: `det(g) = -α² r²` (`e4`). -/
theorem det_srDislocationCovMatrix (α Ω δ r : ℝ) :
    (srDislocationCovMatrix α Ω δ r).det = -(α ^ 2 * r ^ 2) := by
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two,
    Matrix.submatrix_apply, Matrix.det_fin_zero, srDislocationCovMatrix_def, Matrix.of_apply,
    Fin.succAbove, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  norm_num [Fin.val_zero, Fin.val_one, Fin.val_two]
  ring

private lemma tendsto_sinh_div (r : ℝ) :
    Tendsto (fun μ : ℝ ↦ Real.sinh (μ * r) / μ) (𝓝[≠] 0) (𝓝 r) := by
  have hderiv : HasDerivAt (fun μ : ℝ ↦ Real.sinh (μ * r)) r 0 := by
    have h0 : HasDerivAt (fun μ : ℝ ↦ μ * r) r 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const r
    have h1 := (Real.hasDerivAt_sinh (0 * r)).comp (h₂ := Real.sinh) 0 h0
    rw [zero_mul, Real.cosh_zero, one_mul] at h1
    exact h1
  refine hderiv.tendsto_slope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with μ (_ : μ ≠ 0)
  simp [slope_def_field, Real.sinh_zero]

/-- In the limit `μ̃ → 0`, the Gödel-type metric matrix (`e1`) converges entrywise to the
Som-Raychaudhuri metric matrix (`e2`, `δ = 0`). -/
theorem tendsto_godelCovMatrix_zero (α Ω r : ℝ) (i j : Fin 4) :
    Tendsto (fun μtilde : ℝ ↦ godelCovMatrix μtilde α Ω r i j) (𝓝[≠] 0)
      (𝓝 (srDislocationCovMatrix α Ω 0 r i j)) := by
  have h1 : Tendsto (fun μ : ℝ ↦ Real.sinh (μ * r) ^ 2 / μ ^ 2) (𝓝[≠] 0) (𝓝 (r ^ 2)) := by
    have hsq := (tendsto_sinh_div r).pow 2
    refine hsq.congr fun μ ↦ ?_
    ring
  have h2 : Tendsto (fun μ : ℝ ↦ Real.sinh (2 * μ * r) ^ 2 / (4 * μ ^ 2)) (𝓝[≠] 0)
      (𝓝 (r ^ 2)) := by
    have hsq := (tendsto_sinh_div (2 * r)).pow 2
    have hlim : (2 * r) ^ 2 / 4 = r ^ 2 := by ring
    rw [← hlim]
    refine (hsq.div_const 4).congr fun μ ↦ ?_
    rw [show μ * (2 * r) = 2 * μ * r by ring]
    ring
  have he02 : (fun μ ↦ godelCovMatrix μ α Ω r 0 2) =
      fun μ ↦ -α * Ω * (Real.sinh (μ * r) ^ 2 / μ ^ 2) := funext fun μ ↦ by rfl
  have he20 : (fun μ ↦ godelCovMatrix μ α Ω r 2 0) =
      fun μ ↦ -α * Ω * (Real.sinh (μ * r) ^ 2 / μ ^ 2) := funext fun μ ↦ by rfl
  have he22 : (fun μ ↦ godelCovMatrix μ α Ω r 2 2) =
      fun μ ↦ α ^ 2 * (Real.sinh (2 * μ * r) ^ 2 / (4 * μ ^ 2)) -
        α ^ 2 * Ω ^ 2 * (Real.sinh (μ * r) ^ 2 / μ ^ 2) ^ 2 := funext fun μ ↦ by rfl
  have hs02 : srDislocationCovMatrix α Ω 0 r 0 2 = -α * Ω * r ^ 2 := by rfl
  have hs20 : srDislocationCovMatrix α Ω 0 r 2 0 = -α * Ω * r ^ 2 := by rfl
  have hs22 : srDislocationCovMatrix α Ω 0 r 2 2 =
      α ^ 2 * r ^ 2 - α ^ 2 * Ω ^ 2 * (r ^ 2) ^ 2 := by
    change α ^ 2 * r ^ 2 * (1 - Ω ^ 2 * r ^ 2) + 0 ^ 2 = _
    ring
  fin_cases i <;> fin_cases j
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · change Tendsto (fun μtilde ↦ godelCovMatrix μtilde α Ω r 0 2) (𝓝[≠] 0)
      (𝓝 (srDislocationCovMatrix α Ω 0 r 0 2))
    rw [he02, hs02]; exact h1.const_mul (-α * Ω)
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · change Tendsto (fun μtilde ↦ godelCovMatrix μtilde α Ω r 2 0) (𝓝[≠] 0)
      (𝓝 (srDislocationCovMatrix α Ω 0 r 2 0))
    rw [he20, hs20]; exact h1.const_mul (-α * Ω)
  · exact tendsto_const_nhds
  · change Tendsto (fun μtilde ↦ godelCovMatrix μtilde α Ω r 2 2) (𝓝[≠] 0)
      (𝓝 (srDislocationCovMatrix α Ω 0 r 2 2))
    rw [he22, hs22]
    exact (h2.const_mul (α ^ 2)).sub ((h1.pow 2).const_mul (α ^ 2 * Ω ^ 2))
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds

/-- At `Ω = 0, α = 1, δ = 0`, `srDislocationCovMatrix` reduces to the flat Minkowski metric in
cylindrical coordinates `ds² = -dt² + dr² + r² dφ² + dz²`. -/
theorem srDislocationCovMatrix_minkowski (r : ℝ) :
    srDislocationCovMatrix 1 0 0 r =
      Matrix.diagonal ![-1, 1, r ^ 2, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma godelCovMatrix_two_two (μtilde α Ω r : ℝ) :
    godelCovMatrix μtilde α Ω r 2 2 =
      α ^ 2 * (Real.sinh (2 * μtilde * r) ^ 2 / (4 * μtilde ^ 2)) -
        α ^ 2 * Ω ^ 2 * (Real.sinh (μtilde * r) ^ 2 / μtilde ^ 2) ^ 2 := by
  rfl

/-- For `α = 1` and `μtilde² = Ω² / 2` (with `μtilde ≠ 0`), the Gödel-type metric (`e1`) recovers
the original Gödel metric `(2,2)` component
`sinh(μtilde r)² / μtilde² * (1 - sinh(μtilde r)²)`. -/
theorem godelCovMatrix_original_two_two {μtilde Ω r : ℝ} (hμ : μtilde ≠ 0)
    (hrel : μtilde ^ 2 = Ω ^ 2 / 2) :
    godelCovMatrix μtilde 1 Ω r 2 2 =
      (Real.sinh (μtilde * r) ^ 2 / μtilde ^ 2) * (1 - Real.sinh (μtilde * r) ^ 2) := by
  have hdbl : Real.sinh (2 * μtilde * r) = 2 * Real.sinh (μtilde * r) * Real.cosh (μtilde * r) := by
    rw [show 2 * μtilde * r = 2 * (μtilde * r) by ring, Real.sinh_two_mul]
  have hch : Real.cosh (μtilde * r) ^ 2 = 1 + Real.sinh (μtilde * r) ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq (μtilde * r)]
  have hΩ2 : Ω ^ 2 = 2 * μtilde ^ 2 := by linarith
  rw [godelCovMatrix_two_two, one_pow, one_mul, one_mul, hdbl, hΩ2]
  have heq : (2 * Real.sinh (μtilde * r) * Real.cosh (μtilde * r)) ^ 2 / (4 * μtilde ^ 2) =
      Real.sinh (μtilde * r) ^ 2 * Real.cosh (μtilde * r) ^ 2 / μtilde ^ 2 := by ring
  rw [heq, hch]
  field_simp [hμ]
  ring

/-- For `α = 1` and `μtilde² = Ω²` (with `μtilde ≠ 0`), the Gödel-type metric (`e1`) recovers the
anti-de Sitter `(2,2)` component `sinh(μtilde r)² / μtilde²`. -/
theorem godelCovMatrix_ads_two_two {μtilde Ω r : ℝ} (hμ : μtilde ≠ 0) (hrel : μtilde ^ 2 = Ω ^ 2) :
    godelCovMatrix μtilde 1 Ω r 2 2 = Real.sinh (μtilde * r) ^ 2 / μtilde ^ 2 := by
  have hdbl : Real.sinh (2 * μtilde * r) = 2 * Real.sinh (μtilde * r) * Real.cosh (μtilde * r) := by
    rw [show 2 * μtilde * r = 2 * (μtilde * r) by ring, Real.sinh_two_mul]
  have hch : Real.cosh (μtilde * r) ^ 2 - Real.sinh (μtilde * r) ^ 2 = 1 :=
    Real.cosh_sq_sub_sinh_sq (μtilde * r)
  rw [godelCovMatrix_two_two, one_pow, one_mul, one_mul, hdbl, ← hrel]
  have heq : (2 * Real.sinh (μtilde * r) * Real.cosh (μtilde * r)) ^ 2 / (4 * μtilde ^ 2) =
      Real.sinh (μtilde * r) ^ 2 * Real.cosh (μtilde * r) ^ 2 / μtilde ^ 2 := by ring
  rw [heq]
  field_simp [hμ]
  linear_combination Real.sinh (μtilde * r) ^ 2 * hch

/-! ### 2. Lorentzian Manifold Realization of Som-Raychaudhuri Cosmic String Spacetime -/

/-- The radial coordinate chart domain `{(t, r, φ, z) | 0 < r}` in `EuclideanSpace ℝ (Fin 4)`. -/
def srChartDomain : Opens (EuclideanSpace ℝ (Fin 4)) :=
  ⟨{x : EuclideanSpace ℝ (Fin 4) | 0 < x 1},
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous⟩

@[simp, grind =]
theorem mem_srChartDomain_iff (x : EuclideanSpace ℝ (Fin 4)) :
    x ∈ srChartDomain ↔ 0 < x 1 := by rfl

private def coframeBaseCLM :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).smulRight (EuclideanSpace.basisFun (Fin 4) ℝ 0) +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).smulRight (EuclideanSpace.basisFun (Fin 4) ℝ 1) +
    (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).smulRight (EuclideanSpace.basisFun (Fin 4) ℝ 3)

private def coframeE2ToE0 :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).smulRight (EuclideanSpace.basisFun (Fin 4) ℝ 0)

private def coframeE2ToE2 :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).smulRight (EuclideanSpace.basisFun (Fin 4) ℝ 2)

private def coframeE2ToE3 :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).smulRight (EuclideanSpace.basisFun (Fin 4) ℝ 3)

/-- Smooth coframe linear map on `EuclideanSpace ℝ (Fin 4)` sending `(dt, dr, dφ, dz)` to
`(dt + α Ω r² dφ, dr, α r dφ, dz + δ dφ)` so that `g = η ∘ (L, L)`. -/
def srDislocationCoframe (α Ω δ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  coframeBaseCLM +
    (α * Ω * (x 1) ^ 2) • coframeE2ToE0 +
    (α * x 1) • coframeE2ToE2 +
    δ • coframeE2ToE3

@[simp, grind =]
theorem srDislocationCoframe_apply (α Ω δ : ℝ) (x v : EuclideanSpace ℝ (Fin 4)) :
    srDislocationCoframe α Ω δ x v =
      (EuclideanSpace.equiv (Fin 4) ℝ).symm
        ![v 0 + α * Ω * (x 1) ^ 2 * v 2, v 1, α * x 1 * v 2, v 3 + δ * v 2] := by
  ext i
  fin_cases i <;>
    simp [srDislocationCoframe, coframeBaseCLM, coframeE2ToE0, coframeE2ToE2, coframeE2ToE3,
      EuclideanSpace.proj, EuclideanSpace.basisFun_apply]

private theorem contDiff_srDislocationCoframe (α Ω δ : ℝ) :
    ContDiff ℝ ∞ (srDislocationCoframe α Ω δ) := by
  have hr : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 1).contDiff
  have h1 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 4) ↦
      (α * Ω * (x 1) ^ 2) • coframeE2ToE0) :=
    (contDiff_const.mul (hr.pow 2)).smul contDiff_const
  have h2 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 4) ↦
      (α * x 1) • coframeE2ToE2) :=
    (contDiff_const.mul hr).smul contDiff_const
  have heq : srDislocationCoframe α Ω δ = fun x ↦
      coframeBaseCLM + (α * Ω * (x 1) ^ 2) • coframeE2ToE0 +
        (α * x 1) • coframeE2ToE2 + δ • coframeE2ToE3 := by rfl
  rw [heq]
  exact ((contDiff_const.add h1).add h2).add contDiff_const

private def srDislocationCoframeInv (α Ω δ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  coframeBaseCLM -
    (Ω * x 1) • coframeE2ToE0 +
    (1 / (α * x 1)) • coframeE2ToE2 -
    (δ / (α * x 1)) • coframeE2ToE3

private lemma srDislocationCoframeInv_apply (α Ω δ : ℝ) (x v : EuclideanSpace ℝ (Fin 4)) :
    srDislocationCoframeInv α Ω δ x v =
      (EuclideanSpace.equiv (Fin 4) ℝ).symm
        ![v 0 - Ω * x 1 * v 2, v 1, v 2 / (α * x 1), v 3 - δ / (α * x 1) * v 2] := by
  ext i
  fin_cases i <;>
    simp [srDislocationCoframeInv, coframeBaseCLM, coframeE2ToE0, coframeE2ToE2, coframeE2ToE3,
      EuclideanSpace.proj, EuclideanSpace.basisFun_apply, div_eq_mul_inv, _root_.mul_inv_rev];
    ring

private lemma srDislocationCoframe_left_inv {α : ℝ} (hα : α ≠ 0) (Ω δ : ℝ)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < x 1) (v : EuclideanSpace ℝ (Fin 4)) :
    srDislocationCoframeInv α Ω δ x (srDislocationCoframe α Ω δ x v) = v := by
  have har : α * x 1 ≠ 0 := mul_ne_zero hα hx.ne'
  ext i
  fin_cases i <;>
    simp [srDislocationCoframeInv_apply, srDislocationCoframe_apply] <;>
    field_simp [har] <;> ring

private lemma srDislocationCoframe_right_inv {α : ℝ} (hα : α ≠ 0) (Ω δ : ℝ)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < x 1) (w : EuclideanSpace ℝ (Fin 4)) :
    srDislocationCoframe α Ω δ x (srDislocationCoframeInv α Ω δ x w) = w := by
  have har : α * x 1 ≠ 0 := mul_ne_zero hα hx.ne'
  ext i
  fin_cases i <;>
    simp [srDislocationCoframeInv_apply, srDislocationCoframe_apply]
  · field_simp [har]; ring
  · field_simp [har]
  · field_simp [har]; ring

/-- Continuous bilinear form at point `x` induced by pulling back `minkowskiBilin4CLM` along
`srDislocationCoframe α Ω δ x`. -/
def srDislocationPointBilinCLM (α Ω δ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  (ContinuousLinearMap.precomp ℝ (srDislocationCoframe α Ω δ x)).comp
    (minkowskiBilin4CLM.comp (srDislocationCoframe α Ω δ x))

@[simp, grind =]
theorem srDislocationPointBilinCLM_apply (α Ω δ : ℝ) (x u v : EuclideanSpace ℝ (Fin 4)) :
    srDislocationPointBilinCLM α Ω δ x u v =
      minkowskiBilin4CLM (srDislocationCoframe α Ω δ x u) (srDislocationCoframe α Ω δ x v) := by
  rfl

private lemma euclidean_symm_apply (v : Fin 4 → ℝ) (i : Fin 4) :
    (EuclideanSpace.equiv (Fin 4) ℝ).symm v i = v i := by rfl

private lemma srDislocationCovMatrix_quad (α Ω δ r : ℝ) (u v : Fin 4 → ℝ) :
    u ⬝ᵥ (srDislocationCovMatrix α Ω δ r *ᵥ v) =
      -(u 0 * v 0) - α * Ω * r ^ 2 * (u 0 * v 2 + u 2 * v 0) + u 1 * v 1 +
        (α ^ 2 * r ^ 2 * (1 - Ω ^ 2 * r ^ 2) + δ ^ 2) * (u 2 * v 2) +
        δ * (u 2 * v 3 + u 3 * v 2) + u 3 * v 3 := by
  have h00 : srDislocationCovMatrix α Ω δ r 0 0 = -1 := by rfl
  have h01 : srDislocationCovMatrix α Ω δ r 0 1 = 0 := by rfl
  have h02 : srDislocationCovMatrix α Ω δ r 0 2 = -α * Ω * r ^ 2 := by rfl
  have h03 : srDislocationCovMatrix α Ω δ r 0 3 = 0 := by rfl
  have h10 : srDislocationCovMatrix α Ω δ r 1 0 = 0 := by rfl
  have h11 : srDislocationCovMatrix α Ω δ r 1 1 = 1 := by rfl
  have h12 : srDislocationCovMatrix α Ω δ r 1 2 = 0 := by rfl
  have h13 : srDislocationCovMatrix α Ω δ r 1 3 = 0 := by rfl
  have h20 : srDislocationCovMatrix α Ω δ r 2 0 = -α * Ω * r ^ 2 := by rfl
  have h21 : srDislocationCovMatrix α Ω δ r 2 1 = 0 := by rfl
  have h22 : srDislocationCovMatrix α Ω δ r 2 2 =
      α ^ 2 * r ^ 2 * (1 - Ω ^ 2 * r ^ 2) + δ ^ 2 := by rfl
  have h23 : srDislocationCovMatrix α Ω δ r 2 3 = δ := by rfl
  have h30 : srDislocationCovMatrix α Ω δ r 3 0 = 0 := by rfl
  have h31 : srDislocationCovMatrix α Ω δ r 3 1 = 0 := by rfl
  have h32 : srDislocationCovMatrix α Ω δ r 3 2 = δ := by rfl
  have h33 : srDislocationCovMatrix α Ω δ r 3 3 = 1 := by rfl
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four]
  rw [h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33]
  ring

theorem srDislocationPointBilinCLM_eq_covMatrix (α Ω δ : ℝ) (x u v : EuclideanSpace ℝ (Fin 4)) :
    srDislocationPointBilinCLM α Ω δ x u v =
      (u : Fin 4 → ℝ) ⬝ᵥ (srDislocationCovMatrix α Ω δ (x 1) *ᵥ (v : Fin 4 → ℝ)) := by
  rw [srDislocationPointBilinCLM_apply, minkowskiBilin4CLM_apply,
    srDislocationCoframe_apply, srDislocationCoframe_apply, srDislocationCovMatrix_quad]
  simp
  ring

private lemma contDiff_srDislocationPointBilinCLM (α Ω δ : ℝ) :
    ContDiff ℝ ∞ (srDislocationPointBilinCLM α Ω δ) := by
  have hcomp :
      ContDiff ℝ ∞
        (fun p : (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) ×
            (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) ↦
          (ContinuousLinearMap.precomp ℝ p.2).comp (p.1.comp p.2)) :=
    ContinuousLinearMap.contDiff_precomp_comp
  change ContDiff ℝ ∞ (fun x ↦
    (ContinuousLinearMap.precomp ℝ (srDislocationCoframe α Ω δ x)).comp
      (minkowskiBilin4CLM.comp (srDislocationCoframe α Ω δ x)))
  exact hcomp.comp (contDiff_const.prodMk (contDiff_srDislocationCoframe α Ω δ))

private def srDislocationAmbientBilin (α Ω δ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x →L[ℝ]
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x →L[ℝ] ℝ :=
  srDislocationPointBilinCLM α Ω δ x

private lemma contMDiff_srDislocationAmbientBilin (α Ω δ : ℝ) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 4)).prod
        𝓘(ℝ, EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk'
        (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)
        x (srDislocationAmbientBilin α Ω δ x)) := by
  intro x₀
  rw [contMDiffAt_section_iff]
  refine (contDiff_srDislocationPointBilinCLM α Ω δ).contMDiff.contMDiffAt.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ ?_)
  have hx : x ∈ (trivializationAt (EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)
      (fun y : EuclideanSpace ℝ (Fin 4) ↦
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y →L[ℝ] ℝ) x₀).baseSet := by
    simp
  ext u v
  simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    ContinuousLinearMap.comp_apply, TangentBundle.symmL_model_space]
  let L : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x →L[ℝ] ℝ :=
    srDislocationAmbientBilin α Ω δ x u
  change ((trivializationAt (EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)
      (fun y : EuclideanSpace ℝ (Fin 4) ↦
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y →L[ℝ] ℝ) x₀).continuousLinearMapAt
      ℝ x L) v = _
  rw [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _ hx]
  dsimp only
  rw [hom_trivializationAt_apply]
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    TangentBundle.symmL_model_space, Trivial.fiberBundle_trivializationAt',
    Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_apply]
  rfl

/-- Smooth Lorentzian nondegenerate metric `ContMDiffNondegenerateMetric` on `srChartDomain`
for the Som-Raychaudhuri cosmic string spacetime with space-like screw dislocation (`e3`, `e4`). -/
def srDislocationMetric {α : ℝ} (hα : α ≠ 0) (Ω δ : ℝ) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := srChartDomain) where
  toContMDiffSection :=
    ⟨restrictOpenTangentSpaceBilinear (srDislocationAmbientBilin α Ω δ) srChartDomain,
      fun x ↦ contMDiffAt_restrictOpenTangentSpaceBilinear
        (contMDiff_srDislocationAmbientBilin α Ω δ x.1)⟩
  symm x := ⟨fun u v ↦ by
    simp only [ContinuousLinearMap.toBilinForm_apply]
    change restrictOpenTangentSpaceBilinear (srDislocationAmbientBilin α Ω δ)
        srChartDomain x u v =
      restrictOpenTangentSpaceBilinear (srDislocationAmbientBilin α Ω δ)
        srChartDomain x v u
    rw [restrictOpenTangentSpaceBilinear_apply, restrictOpenTangentSpaceBilinear_apply]
    change srDislocationPointBilinCLM α Ω δ x.1
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x u))
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x v)) =
      srDislocationPointBilinCLM α Ω δ x.1
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x v))
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x u))
    rw [srDislocationPointBilinCLM_apply, srDislocationPointBilinCLM_apply]
    exact minkowskiBilin4CLM_isSymm.eq _ _⟩
  nondegenerate x := by
    have hleft : ∀ u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x,
        (∀ v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x,
          restrictOpenTangentSpaceBilinear (srDislocationAmbientBilin α Ω δ)
            srChartDomain x u v = 0) → u = 0 := by
      intro u hu
      let L := srDislocationCoframe α Ω δ x.1
      let u' : EuclideanSpace ℝ (Fin 4) :=
        tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x u
      have hL : L u' = 0 := by
        refine minkowskiBilin4CLM_nondegenerate.1 _ fun w ↦ ?_
        let wInv : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x.1 :=
          (NormedSpace.fromTangentSpace x.1).symm (srDislocationCoframeInv α Ω δ x.1 w)
        have h1 := hu ((tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x).symm wInv)
        rw [restrictOpenTangentSpaceBilinear_apply, ContinuousLinearEquiv.apply_symm_apply] at h1
        change minkowskiBilin4CLM (L u')
            (L (srDislocationCoframeInv α Ω δ x.1 w)) = 0 at h1
        rwa [srDislocationCoframe_right_inv hα Ω δ x.2] at h1
      have hu0 : u' = 0 := by
        have hlinv := congrArg (srDislocationCoframeInv α Ω δ x.1) hL
        dsimp only [L] at hlinv
        rwa [srDislocationCoframe_left_inv hα Ω δ x.2, map_zero] at hlinv
      exact (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x).injective
        (hu0.trans (map_zero _).symm)
    refine ⟨fun u hu ↦ hleft u fun v ↦ hu v, fun v hv ↦ hleft v fun u ↦ ?_⟩
    simp only [ContinuousLinearMap.toBilinForm_apply] at hv
    have hvu : restrictOpenTangentSpaceBilinear (srDislocationAmbientBilin α Ω δ)
        srChartDomain x u v = 0 := hv u
    rw [restrictOpenTangentSpaceBilinear_apply] at hvu
    rw [restrictOpenTangentSpaceBilinear_apply]
    have hcomm :
        minkowskiBilin4CLM
            (srDislocationCoframe α Ω δ x.1 (tangentSpaceOpenEquiv x u))
            (srDislocationCoframe α Ω δ x.1 (tangentSpaceOpenEquiv x v)) =
          minkowskiBilin4CLM
            (srDislocationCoframe α Ω δ x.1 (tangentSpaceOpenEquiv x v))
            (srDislocationCoframe α Ω δ x.1 (tangentSpaceOpenEquiv x u)) :=
      minkowskiBilin4CLM_isSymm.eq _ _
    change minkowskiBilin4CLM
        (srDislocationCoframe α Ω δ x.1 (tangentSpaceOpenEquiv x v))
        (srDislocationCoframe α Ω δ x.1 (tangentSpaceOpenEquiv x u)) = 0
    rw [← hcomm]
    exact hvu

@[simp, grind =]
theorem srDislocationMetric_apply {α : ℝ} (hα : α ≠ 0) (Ω δ : ℝ) (x : srChartDomain)
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    srDislocationMetric hα Ω δ x u v =
      srDislocationPointBilinCLM α Ω δ x.1
        (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x u)
        (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x v) := by
  change restrictOpenTangentSpaceBilinear (srDislocationAmbientBilin α Ω δ)
    srChartDomain x u v = _
  rw [restrictOpenTangentSpaceBilinear_apply]
  rfl

/-- `srDislocationMetric` has Lorentzian signature `(3, 1)` (`IsLorentzianMetric 3`) everywhere
on `srChartDomain` (`e3`, `e4`). -/
theorem isLorentzianMetric_srDislocationMetric {α : ℝ} (hα : α ≠ 0) (Ω δ : ℝ) :
    IsLorentzianMetric 3 (srDislocationMetric hα Ω δ) := by
  rw [isLorentzianMetric_iff]
  intro x
  let L := srDislocationCoframe α Ω δ x.1
  let Linv := srDislocationCoframeInv α Ω δ x.1
  let φ : EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    { toFun := L
      invFun := Linv
      left_inv := srDislocationCoframe_left_inv hα Ω δ x.2
      right_inv := srDislocationCoframe_right_inv hα Ω δ x.2
      map_add' := fun u v ↦ L.map_add u v
      map_smul' := fun c u ↦ L.map_smul c u }
  let eIso : (srDislocationMetric hα Ω δ x).toBilinForm.toQuadraticMap.IsometryEquiv
      (minkowskiMetric4 x.1).toBilinForm.toQuadraticMap :=
    { toLinearEquiv :=
        ((tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x).toLinearEquiv.trans
          φ).trans (NormedSpace.fromTangentSpace x.1).symm.toLinearEquiv
      map_app' := fun v ↦ by
        simp only [LinearMap.BilinMap.toQuadraticMap_apply, ContinuousLinearMap.toBilinForm_apply,
          minkowskiMetric4_apply, srDislocationMetric_apply]
        rfl }
  have hL : (minkowskiMetric4).signature x.1 = (3, 1) :=
    (isLorentzianMetric_iff 3 minkowskiMetric4).mp isLorentzianMetric_minkowskiMetric4 x.1
  refine Prod.ext ?_ ?_
  · rw [ContMDiffNondegenerateMetric.signature_fst,
      QuadraticMap.Equivalent.sigPos_eq ⟨eIso⟩,
      ← ContMDiffNondegenerateMetric.signature_fst]
    exact congrArg Prod.fst hL
  · rw [ContMDiffNondegenerateMetric.signature_snd,
      QuadraticMap.Equivalent.sigNeg_eq ⟨eIso⟩,
      ← ContMDiffNondegenerateMetric.signature_snd]
    exact congrArg Prod.snd hL

/-- Cylindrical coordinate frame `(∂_t, ∂_r, ∂_φ, ∂_z)` on `T_x srChartDomain`. -/
def srCoordBasis (x : srChartDomain) :
    Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map
    (((NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1).symm.trans
      (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x).symm).toLinearEquiv)

@[simp, grind =]
theorem srCoordBasis_apply (x : srChartDomain) (i : Fin 4) :
    srCoordBasis x i =
      (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x).symm
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1).symm
          (EuclideanSpace.basisFun (Fin 4) ℝ i)) := by
  rw [srCoordBasis, Module.Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
    ContinuousLinearEquiv.trans_apply]
  rfl

theorem tangentSpaceOpenEquiv_srCoordBasis (x : srChartDomain) (i : Fin 4) :
    tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x (srCoordBasis x i) =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1).symm
        (EuclideanSpace.basisFun (Fin 4) ℝ i) := by
  rw [srCoordBasis_apply, ContinuousLinearEquiv.apply_symm_apply]

/-- In the cylindrical coordinate basis `(∂_t, ∂_r, ∂_φ, ∂_z)`, the Gram matrix of
`srDislocationMetric` is literally `srDislocationCovMatrix α Ω δ (x.1 1)` (`e4`). -/
theorem toMatrix_srDislocationMetric_srCoordBasis {α : ℝ} (hα : α ≠ 0) (Ω δ : ℝ)
    (x : srChartDomain) :
    LinearMap.BilinForm.toMatrix (srCoordBasis x)
        (srDislocationMetric hα Ω δ x).toBilinForm =
      srDislocationCovMatrix α Ω δ (x.1 1) := by
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply, ContinuousLinearMap.toBilinForm_apply,
    srDislocationMetric_apply]
  have hb (k : Fin 4) :
      tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x (srCoordBasis x k) =
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1).symm
          (EuclideanSpace.basisFun (Fin 4) ℝ k) :=
    tangentSpaceOpenEquiv_srCoordBasis x k
  have hbilin (u v : EuclideanSpace ℝ (Fin 4)) :
      srDislocationPointBilinCLM α Ω δ x.1
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1).symm u)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1).symm v) =
        u ⬝ᵥ (srDislocationCovMatrix α Ω δ (x.1 1) *ᵥ v) := by
    change srDislocationPointBilinCLM α Ω δ x.1 u v = _
    exact srDislocationPointBilinCLM_eq_covMatrix α Ω δ x.1 u v
  rw [hb i, hb j, hbilin, srDislocationCovMatrix_quad]
  fin_cases i <;> fin_cases j <;>
    simp [EuclideanSpace.basisFun_apply]

/-- Volume density `√|det(g_{μν})| = |α| r` in the cylindrical coordinate basis (`e4`). -/
theorem sqrt_abs_det_toMatrix_srDislocationMetric {α : ℝ} (hα : α ≠ 0) (Ω δ : ℝ)
    (x : srChartDomain) :
    Real.sqrt |(LinearMap.BilinForm.toMatrix (srCoordBasis x)
        (srDislocationMetric hα Ω δ x).toBilinForm).det| = |α| * x.1 1 := by
  rw [toMatrix_srDislocationMetric_srCoordBasis, det_srDislocationCovMatrix, abs_neg,
    abs_mul, abs_pow, abs_pow, sq_abs, sq_abs, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq_eq_abs, Real.sqrt_sq (le_of_lt x.2)]

/-! ### 3. Position-Dependent Mass Canonical Transformation and Kinetic Operator -/

/-- Point canonical coordinate `u(x) = √Q(x) · x` (`e1.1`). -/
def pdmCanonicalCoord (Q : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.sqrt (Q x) * x

theorem pdmCanonicalCoord_def (Q : ℝ → ℝ) :
    pdmCanonicalCoord Q = fun x ↦ Real.sqrt (Q x) * x := by rfl

@[simp, grind =]
theorem pdmCanonicalCoord_apply (Q : ℝ → ℝ) (x : ℝ) :
    pdmCanonicalCoord Q x = Real.sqrt (Q x) * x := by rfl

/-- Exact point canonical transformation derivative identity (`e1.1`):
`d/dx (√Q(x) · x) = √Q(x) · (1 + Q'(x) / (2 Q(x)) · x)` whenever `Q(x) > 0` and
`HasDerivAt Q Q' x`. -/
theorem pdmCanonicalCoord_hasDerivAt {Q : ℝ → ℝ} {Q' x : ℝ} (hQpos : 0 < Q x)
    (hQ : HasDerivAt Q Q' x) :
    HasDerivAt (pdmCanonicalCoord Q)
      (Real.sqrt (Q x) * (1 + Q' / (2 * Q x) * x)) x := by
  have hsqrt : HasDerivAt (fun t ↦ Real.sqrt (Q t)) (Q' / (2 * Real.sqrt (Q x))) x := by
    have hs := (Real.hasDerivAt_sqrt hQpos.ne').comp x hQ
    refine hs.congr_deriv ?_
    ring
  have hprod : HasDerivAt (fun t ↦ Real.sqrt (Q t) * t)
      (Q' / (2 * Real.sqrt (Q x)) * x + Real.sqrt (Q x) * 1) x :=
    hsqrt.mul (hasDerivAt_id x)
  rw [← pdmCanonicalCoord_def] at hprod
  refine hprod.congr_deriv ?_
  have hsne : Real.sqrt (Q x) ≠ 0 := (Real.sqrt_pos.mpr hQpos).ne'
  field_simp [hsne, hQpos.ne']
  rw [Real.sq_sqrt hQpos.le]
  ring

/-- 1D PDM momentum operator `p̂_x ψ(x) = -i (ψ'(x) - g'(x)/(4 g(x)) ψ(x))` (`e1.2`). -/
def pdmMomentumOp (g : ℝ → ℝ) (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  -Complex.I * (deriv ψ x - (deriv g x / (4 * g x) : ℝ) * ψ x)

theorem pdmMomentumOp_def (g : ℝ → ℝ) (ψ : ℝ → ℂ) :
    pdmMomentumOp g ψ =
      fun x ↦ -Complex.I * (deriv ψ x - (deriv g x / (4 * g x) : ℝ) * ψ x) := by rfl

@[simp, grind =]
theorem pdmMomentumOp_apply (g : ℝ → ℝ) (ψ : ℝ → ℂ) (x : ℝ) :
    pdmMomentumOp g ψ x = -Complex.I * (deriv ψ x - (deriv g x / (4 * g x) : ℝ) * ψ x) := by rfl

/-- 3D PDM momentum operator
`p̂_j ψ(r) = -i (∂_j ψ(r) - (∂_j g(r) / (4 g(r))) ψ(r))` for `j = 1, 2, 3` (`e1.2`). -/
def pdmMomentumOp3D (j : Fin 3) (g : EuclideanSpace ℝ (Fin 3) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin 3) → ℂ) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  -Complex.I *
    (deriv (fun t : ℝ ↦ ψ (x + t • EuclideanSpace.basisFun (Fin 3) ℝ j)) 0 -
      (deriv (fun t : ℝ ↦ g (x + t • EuclideanSpace.basisFun (Fin 3) ℝ j)) 0 /
        (4 * g x) : ℝ) * ψ x)

theorem pdmMomentumOp3D_def (j : Fin 3) (g : EuclideanSpace ℝ (Fin 3) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin 3) → ℂ) :
    pdmMomentumOp3D j g ψ = fun x ↦ -Complex.I *
      (deriv (fun t : ℝ ↦ ψ (x + t • EuclideanSpace.basisFun (Fin 3) ℝ j)) 0 -
        (deriv (fun t : ℝ ↦ g (x + t • EuclideanSpace.basisFun (Fin 3) ℝ j)) 0 /
          (4 * g x) : ℝ) * ψ x) := by rfl

@[simp, grind =]
theorem pdmMomentumOp3D_apply (j : Fin 3) (g : EuclideanSpace ℝ (Fin 3) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin 3) → ℂ) (x : EuclideanSpace ℝ (Fin 3)) :
    pdmMomentumOp3D j g ψ x = -Complex.I *
      (deriv (fun t : ℝ ↦ ψ (x + t • EuclideanSpace.basisFun (Fin 3) ℝ j)) 0 -
        (deriv (fun t : ℝ ↦ g (x + t • EuclideanSpace.basisFun (Fin 3) ℝ j)) 0 /
          (4 * g x) : ℝ) * ψ x) := by rfl

/-- When `g` and `ψ` depend only on the `j`-th Euclidean coordinate, `pdmMomentumOp3D` reduces
to the 1D PDM momentum operator `pdmMomentumOp` at `x j` (`e1.2`). -/
theorem pdmMomentumOp3D_axis_eq_pdmMomentumOp (j : Fin 3) (g : ℝ → ℝ) (ψ : ℝ → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    pdmMomentumOp3D j (fun y ↦ g (y j)) (fun y ↦ ψ (y j)) x = pdmMomentumOp g ψ (x j) := by
  have hcoord : ∀ t : ℝ, (x + t • EuclideanSpace.basisFun (Fin 3) ℝ j) j = t + x j := fun t ↦ by
    simp [EuclideanSpace.basisFun_apply, add_comm]
  have hψ : (fun t : ℝ ↦ ψ ((x + t • EuclideanSpace.basisFun (Fin 3) ℝ j) j)) =
      fun t : ℝ ↦ ψ (t + x j) := funext fun t ↦ by rw [hcoord t]
  have hg : (fun t : ℝ ↦ g ((x + t • EuclideanSpace.basisFun (Fin 3) ℝ j) j)) =
      fun t : ℝ ↦ g (t + x j) := funext fun t ↦ by rw [hcoord t]
  rw [pdmMomentumOp3D_apply, pdmMomentumOp_apply, hψ, hg,
    deriv_comp_add_const, deriv_comp_add_const, zero_add]

/-- One-dimensional Mustafa-Mazharimousavi symmetric PDM kinetic operator (`e1.3`):
`T̂ ψ(x) = - g(x)^(-1/4) (d/dx) [ g(x)^(-1/2) (d/dx) (g(x)^(-1/4) ψ(x)) ]`. -/
def pdmKineticOp (g : ℝ → ℝ) (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  -((g x ^ (-1 / 4 : ℝ) : ℝ) : ℂ) *
    deriv (fun t ↦ ((g t ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
      deriv (fun s ↦ ((g s ^ (-1 / 4 : ℝ) : ℝ) : ℂ) * ψ s) t) x

theorem pdmKineticOp_def (g : ℝ → ℝ) (ψ : ℝ → ℂ) :
    pdmKineticOp g ψ = fun x ↦ -((g x ^ (-1 / 4 : ℝ) : ℝ) : ℂ) *
      deriv (fun t ↦ ((g t ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
        deriv (fun s ↦ ((g s ^ (-1 / 4 : ℝ) : ℝ) : ℂ) * ψ s) t) x := by rfl

@[simp, grind =]
theorem pdmKineticOp_apply (g : ℝ → ℝ) (ψ : ℝ → ℂ) (x : ℝ) :
    pdmKineticOp g ψ x = -((g x ^ (-1 / 4 : ℝ) : ℝ) : ℂ) *
      deriv (fun t ↦ ((g t ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
        deriv (fun s ↦ ((g s ^ (-1 / 4 : ℝ) : ℝ) : ℂ) * ψ s) t) x := by rfl

private lemma hasDerivAt_rpow_comp {g : ℝ → ℝ} {t : ℝ} (ht : 0 < g t)
    (hg1 : DifferentiableAt ℝ g t) (p : ℝ) :
    HasDerivAt (fun s ↦ g s ^ p) (p * g t ^ (p - 1) * deriv g t) t := by
  have h1 := (Real.hasDerivAt_rpow_const (p := p) (Or.inl ht.ne')).comp t hg1.hasDerivAt
  refine h1.congr_deriv ?_
  ring

/-- Exact factorization identity `(p̂_x / √g)² ψ = T̂ ψ` (`e1.3`) for a mass multiplier `g`
positive and `C²` at `x` and a wave function `ψ` that is `C²` at `x`. -/
theorem pdmMomentumOp_sq_eq_pdmKineticOp {g : ℝ → ℝ} {ψ : ℝ → ℂ} {x : ℝ}
    (hg_pos : 0 < g x) (hg : ContDiffAt ℝ 2 g x) (hψ : ContDiffAt ℝ 2 ψ x) :
    (fun t ↦ pdmMomentumOp g
        (fun s ↦ pdmMomentumOp g ψ s / ((Real.sqrt (g s) : ℝ) : ℂ)) t /
        ((Real.sqrt (g t) : ℝ) : ℂ)) x =
      pdmKineticOp g ψ x := by
  have hg_pos_ev : ∀ᶠ t in 𝓝 x, 0 < g t := hg.continuousAt.eventually (Ioi_mem_nhds hg_pos)
  have hg1_ev : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ g t :=
    hg.eventually_differentiableAt (by norm_num)
  have hψ1_ev : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ ψ t :=
    hψ.eventually_differentiableAt (by norm_num)
  have hg1 : DifferentiableAt ℝ g x := hg.differentiableAt (by norm_num)
  have hg'1 : DifferentiableAt ℝ (deriv g) x := hg.differentiableAt_deriv_two
  have hψ1 : DifferentiableAt ℝ ψ x := hψ.differentiableAt (by norm_num)
  have hψ'1 : DifferentiableAt ℝ (deriv ψ) x := hψ.differentiableAt_deriv_two
  have h_inv_sqrt {t : ℝ} (ht : 0 < g t) :
      (((Real.sqrt (g t) : ℝ) : ℂ))⁻¹ = ((g t ^ (-1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, ← Complex.ofReal_inv, ← Real.rpow_neg ht.le (1 / 2 : ℝ)]
    norm_num
  let u : ℝ → ℂ := fun s ↦ ((g s ^ (-1 / 4 : ℝ) : ℝ) : ℂ) * ψ s
  have hu_deriv {t : ℝ} (ht : 0 < g t) (hgt : DifferentiableAt ℝ g t)
      (hψt : DifferentiableAt ℝ ψ t) :
      HasDerivAt u
        ((((-1 / 4 : ℝ) * g t ^ (-5 / 4 : ℝ) * deriv g t : ℝ) : ℂ) * ψ t +
          ((g t ^ (-1 / 4 : ℝ) : ℝ) : ℂ) * deriv ψ t) t := by
    have hgr := (hasDerivAt_rpow_comp ht hgt (-1 / 4 : ℝ)).ofReal_comp
    have hgr' : HasDerivAt (fun s ↦ ((g s ^ (-1 / 4 : ℝ) : ℝ) : ℂ))
        ((((-1 / 4 : ℝ) * g t ^ (-5 / 4 : ℝ) * deriv g t : ℝ) : ℂ)) t := by
      simpa [show (-1 / 4 : ℝ) - 1 = -5 / 4 by norm_num] using hgr
    exact hgr'.mul hψt.hasDerivAt
  have hRHS_inner :
      (fun t ↦ ((g t ^ (-1 / 2 : ℝ) : ℝ) : ℂ) * deriv u t) =ᶠ[𝓝 x]
        fun t ↦ ((g t ^ (-3 / 4 : ℝ) : ℝ) : ℂ) * deriv ψ t -
          ((1 / 4 : ℝ) : ℂ) * ((g t ^ (-7 / 4 : ℝ) : ℝ) : ℂ) *
            ((deriv g t : ℝ) : ℂ) * ψ t := by
    filter_upwards [hg_pos_ev, hg1_ev, hψ1_ev] with t hp hgt hψt
    rw [(hu_deriv hp hgt hψt).deriv]
    have hpow1 : g t ^ (-1 / 2 : ℝ) * g t ^ (-1 / 4 : ℝ) = g t ^ (-3 / 4 : ℝ) := by
      rw [← Real.rpow_add hp]; norm_num
    have hpow2 : g t ^ (-1 / 2 : ℝ) * g t ^ (-5 / 4 : ℝ) = g t ^ (-7 / 4 : ℝ) := by
      rw [← Real.rpow_add hp]; norm_num
    have hc_pow1 : ((g t ^ (-1 / 2 : ℝ) : ℝ) : ℂ) * ((g t ^ (-1 / 4 : ℝ) : ℝ) : ℂ) =
        ((g t ^ (-3 / 4 : ℝ) : ℝ) : ℂ) := by exact_mod_cast hpow1
    have hc_pow2 : ((g t ^ (-1 / 2 : ℝ) : ℝ) : ℂ) * ((g t ^ (-5 / 4 : ℝ) : ℝ) : ℂ) =
        ((g t ^ (-7 / 4 : ℝ) : ℝ) : ℂ) := by exact_mod_cast hpow2
    calc ((g t ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
          (((((-1 / 4 : ℝ) * g t ^ (-5 / 4 : ℝ) * deriv g t : ℝ) : ℂ) * ψ t) +
            ((g t ^ (-1 / 4 : ℝ) : ℝ) : ℂ) * deriv ψ t)
        = (((g t ^ (-1 / 2 : ℝ) : ℝ) : ℂ) * ((g t ^ (-1 / 4 : ℝ) : ℝ) : ℂ)) * deriv ψ t -
            ((1 / 4 : ℝ) : ℂ) *
              (((g t ^ (-1 / 2 : ℝ) : ℝ) : ℂ) * ((g t ^ (-5 / 4 : ℝ) : ℝ) : ℂ)) *
              ((deriv g t : ℝ) : ℂ) * ψ t := by push_cast; ring
      _ = _ := by rw [hc_pow1, hc_pow2]
  have hRHS_rhs_deriv :
      HasDerivAt
        (fun t ↦ ((g t ^ (-3 / 4 : ℝ) : ℝ) : ℂ) * deriv ψ t -
          ((1 / 4 : ℝ) : ℂ) * ((g t ^ (-7 / 4 : ℝ) : ℝ) : ℂ) *
            ((deriv g t : ℝ) : ℂ) * ψ t)
        ((((-3 / 4 : ℝ) * g x ^ (-7 / 4 : ℝ) * deriv g x : ℝ) : ℂ) * deriv ψ x +
          ((g x ^ (-3 / 4 : ℝ) : ℝ) : ℂ) * deriv (deriv ψ) x -
          ((((1 / 4 : ℝ) : ℂ) * (((-7 / 4 : ℝ) * g x ^ (-11 / 4 : ℝ) * deriv g x : ℝ) : ℂ) *
              ((deriv g x : ℝ) : ℂ) +
            ((1 / 4 : ℝ) : ℂ) * ((g x ^ (-7 / 4 : ℝ) : ℝ) : ℂ) *
              ((deriv (deriv g) x : ℝ) : ℂ)) * ψ x +
            ((1 / 4 : ℝ) : ℂ) * ((g x ^ (-7 / 4 : ℝ) : ℝ) : ℂ) *
              ((deriv g x : ℝ) : ℂ) * deriv ψ x)) x := by
    have ha : HasDerivAt (fun t ↦ ((g t ^ (-3 / 4 : ℝ) : ℝ) : ℂ))
        ((((-3 / 4 : ℝ) * g x ^ (-7 / 4 : ℝ) * deriv g x : ℝ) : ℂ)) x := by
      simpa [show (-3 / 4 : ℝ) - 1 = -7 / 4 by norm_num] using
        (hasDerivAt_rpow_comp hg_pos hg1 (-3 / 4 : ℝ)).ofReal_comp
    have hb : HasDerivAt (fun t ↦ ((g t ^ (-7 / 4 : ℝ) : ℝ) : ℂ))
        ((((-7 / 4 : ℝ) * g x ^ (-11 / 4 : ℝ) * deriv g x : ℝ) : ℂ)) x := by
      simpa [show (-7 / 4 : ℝ) - 1 = -11 / 4 by norm_num] using
        (hasDerivAt_rpow_comp hg_pos hg1 (-7 / 4 : ℝ)).ofReal_comp
    have hdg : HasDerivAt (fun t ↦ ((deriv g t : ℝ) : ℂ))
        ((deriv (deriv g) x : ℝ) : ℂ) x :=
      hg'1.hasDerivAt.ofReal_comp
    have hdψ : HasDerivAt (deriv ψ) (deriv (deriv ψ) x) x := hψ'1.hasDerivAt
    have hterm1 := ha.mul hdψ
    have hterm2 := ((hb.const_mul ((1 / 4 : ℝ) : ℂ)).mul hdg).mul hψ1.hasDerivAt
    convert hterm1.sub hterm2 using 1
  have hRHS_outer := hRHS_rhs_deriv.congr_of_eventuallyEq hRHS_inner
  let w : ℝ → ℂ := fun s ↦ pdmMomentumOp g ψ s / ((Real.sqrt (g s) : ℝ) : ℂ)
  have hw_eq : w =ᶠ[𝓝 x] fun s ↦ -Complex.I *
      (((g s ^ (-1 / 2 : ℝ) : ℝ) : ℂ) * deriv ψ s -
        ((1 / 4 : ℝ) : ℂ) * ((g s ^ (-3 / 2 : ℝ) : ℝ) : ℂ) *
          ((deriv g s : ℝ) : ℂ) * ψ s) := by
    filter_upwards [hg_pos_ev] with s hp
    have hpow : g s ^ (-1 / 2 : ℝ) * (g s)⁻¹ = g s ^ (-3 / 2 : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hp]
      norm_num
    dsimp only [w]
    rw [pdmMomentumOp_apply, div_eq_mul_inv, h_inv_sqrt hp]
    calc -Complex.I * (deriv ψ s - ((deriv g s / (4 * g s) : ℝ) : ℂ) * ψ s) *
          ((g s ^ (-1 / 2 : ℝ) : ℝ) : ℂ)
        = -Complex.I * (((g s ^ (-1 / 2 : ℝ) : ℝ) : ℂ) * deriv ψ s -
            ((1 / 4 : ℝ) : ℂ) * (((g s ^ (-1 / 2 : ℝ) * (g s)⁻¹ : ℝ) : ℂ)) *
              ((deriv g s : ℝ) : ℂ) * ψ s) := by
          push_cast [div_eq_mul_inv]; ring
      _ = _ := by rw [hpow]
  have hw_rhs_deriv :
      HasDerivAt
        (fun s ↦ -Complex.I *
          (((g s ^ (-1 / 2 : ℝ) : ℝ) : ℂ) * deriv ψ s -
            ((1 / 4 : ℝ) : ℂ) * ((g s ^ (-3 / 2 : ℝ) : ℝ) : ℂ) *
              ((deriv g s : ℝ) : ℂ) * ψ s))
        (-Complex.I *
          (((((-1 / 2 : ℝ) * g x ^ (-3 / 2 : ℝ) * deriv g x : ℝ) : ℂ) * deriv ψ x +
            ((g x ^ (-1 / 2 : ℝ) : ℝ) : ℂ) * deriv (deriv ψ) x) -
           ((((1 / 4 : ℝ) : ℂ) * (((-3 / 2 : ℝ) * g x ^ (-5 / 2 : ℝ) * deriv g x : ℝ) : ℂ) *
                ((deriv g x : ℝ) : ℂ) +
              ((1 / 4 : ℝ) : ℂ) * ((g x ^ (-3 / 2 : ℝ) : ℝ) : ℂ) *
                ((deriv (deriv g) x : ℝ) : ℂ)) * ψ x +
              ((1 / 4 : ℝ) : ℂ) * ((g x ^ (-3 / 2 : ℝ) : ℝ) : ℂ) *
                ((deriv g x : ℝ) : ℂ) * deriv ψ x))) x := by
    have ha : HasDerivAt (fun t ↦ ((g t ^ (-1 / 2 : ℝ) : ℝ) : ℂ))
        ((((-1 / 2 : ℝ) * g x ^ (-3 / 2 : ℝ) * deriv g x : ℝ) : ℂ)) x := by
      simpa [show (-1 / 2 : ℝ) - 1 = -3 / 2 by norm_num] using
        (hasDerivAt_rpow_comp hg_pos hg1 (-1 / 2 : ℝ)).ofReal_comp
    have hb : HasDerivAt (fun t ↦ ((g t ^ (-3 / 2 : ℝ) : ℝ) : ℂ))
        ((((-3 / 2 : ℝ) * g x ^ (-5 / 2 : ℝ) * deriv g x : ℝ) : ℂ)) x := by
      simpa [show (-3 / 2 : ℝ) - 1 = -5 / 2 by norm_num] using
        (hasDerivAt_rpow_comp hg_pos hg1 (-3 / 2 : ℝ)).ofReal_comp
    have hdg : HasDerivAt (fun t ↦ ((deriv g t : ℝ) : ℂ))
        ((deriv (deriv g) x : ℝ) : ℂ) x :=
      hg'1.hasDerivAt.ofReal_comp
    have hdψ : HasDerivAt (deriv ψ) (deriv (deriv ψ) x) x := hψ'1.hasDerivAt
    have hterm1 := ha.mul hdψ
    have hterm2 := ((hb.const_mul ((1 / 4 : ℝ) : ℂ)).mul hdg).mul hψ1.hasDerivAt
    convert (hterm1.sub hterm2).const_mul (-Complex.I) using 1
  have hw_deriv := hw_rhs_deriv.congr_of_eventuallyEq hw_eq
  have h1 : g x ^ (-1 / 4 : ℝ) * g x ^ (-3 / 4 : ℝ) = (g x)⁻¹ := by
    rw [← Real.rpow_add hg_pos, ← Real.rpow_neg_one]; norm_num
  have h2 : g x ^ (-1 / 4 : ℝ) * g x ^ (-7 / 4 : ℝ) = (g x)⁻¹ ^ 2 := by
    rw [← Real.rpow_add hg_pos, show (-1 / 4 : ℝ) + -7 / 4 = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hg_pos.le, Real.rpow_natCast, inv_pow]
  have h3 : g x ^ (-1 / 4 : ℝ) * g x ^ (-11 / 4 : ℝ) = (g x)⁻¹ ^ 3 := by
    rw [← Real.rpow_add hg_pos, show (-1 / 4 : ℝ) + -11 / 4 = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hg_pos.le, Real.rpow_natCast, inv_pow]
  have h4 : g x ^ (-1 / 2 : ℝ) * g x ^ (-1 / 2 : ℝ) = (g x)⁻¹ := by
    rw [← Real.rpow_add hg_pos, ← Real.rpow_neg_one]; norm_num
  have h5 : g x ^ (-1 / 2 : ℝ) * g x ^ (-3 / 2 : ℝ) = (g x)⁻¹ ^ 2 := by
    rw [← Real.rpow_add hg_pos, show (-1 / 2 : ℝ) + -3 / 2 = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hg_pos.le, Real.rpow_natCast, inv_pow]
  have h6 : g x ^ (-1 / 2 : ℝ) * g x ^ (-5 / 2 : ℝ) = (g x)⁻¹ ^ 3 := by
    rw [← Real.rpow_add hg_pos, show (-1 / 2 : ℝ) + -5 / 2 = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hg_pos.le, Real.rpow_natCast, inv_pow]
  have h7 : g x ^ (-3 / 2 : ℝ) * (g x)⁻¹ * g x ^ (-1 / 2 : ℝ) = (g x)⁻¹ ^ 3 := by
    calc g x ^ (-3 / 2 : ℝ) * (g x)⁻¹ * g x ^ (-1 / 2 : ℝ)
        = g x ^ (-3 / 2 : ℝ) * g x ^ (-1 : ℝ) * g x ^ (-1 / 2 : ℝ) := by
          rw [Real.rpow_neg_one]
      _ = g x ^ (-((3 : ℕ) : ℝ)) := by
          rw [← Real.rpow_add hg_pos, ← Real.rpow_add hg_pos]; norm_num
      _ = (g x)⁻¹ ^ 3 := by
          rw [Real.rpow_neg hg_pos.le, Real.rpow_natCast, inv_pow]
  change pdmMomentumOp g w x / ((Real.sqrt (g x) : ℝ) : ℂ) = pdmKineticOp g ψ x
  rw [pdmKineticOp_apply]
  have hRHS_val :
      -((g x ^ (-1 / 4 : ℝ) : ℝ) : ℂ) *
        deriv (fun t ↦ ((g t ^ (-1 / 2 : ℝ) : ℝ) : ℂ) * deriv u t) x =
      -((g x)⁻¹ : ℂ) * deriv (deriv ψ) x +
        (((g x)⁻¹ ^ 2 * deriv g x : ℝ) : ℂ) * deriv ψ x +
        ((((1 / 4 : ℝ) * ((g x)⁻¹ ^ 2 * deriv (deriv g) x) -
          (7 / 16 : ℝ) * ((g x)⁻¹ ^ 3 * deriv g x ^ 2) : ℝ) : ℂ)) * ψ x := by
    rw [hRHS_outer.deriv]
    have hc1 : ((g x ^ (-1 / 4 : ℝ) : ℝ) : ℂ) * ((g x ^ (-3 / 4 : ℝ) : ℝ) : ℂ) =
        ((g x)⁻¹ : ℂ) := by
      exact_mod_cast h1
    have hc2 : ((g x ^ (-1 / 4 : ℝ) : ℝ) : ℂ) * ((g x ^ (-7 / 4 : ℝ) : ℝ) : ℂ) =
        (((g x)⁻¹ ^ 2 : ℝ) : ℂ) := by
      exact_mod_cast h2
    have hc3 : ((g x ^ (-1 / 4 : ℝ) : ℝ) : ℂ) * ((g x ^ (-11 / 4 : ℝ) : ℝ) : ℂ) =
        (((g x)⁻¹ ^ 3 : ℝ) : ℂ) := by
      exact_mod_cast h3
    calc -((g x ^ (-1 / 4 : ℝ) : ℝ) : ℂ) * _
        = -(((g x ^ (-1 / 4 : ℝ) : ℝ) : ℂ) * ((g x ^ (-3 / 4 : ℝ) : ℝ) : ℂ)) * deriv (deriv ψ) x +
            (((g x ^ (-1 / 4 : ℝ) : ℝ) : ℂ) * ((g x ^ (-7 / 4 : ℝ) : ℝ) : ℂ)) *
              ((deriv g x : ℝ) : ℂ) * deriv ψ x +
            ((((1 / 4 : ℝ) : ℂ) *
              (((g x ^ (-1 / 4 : ℝ) : ℝ) : ℂ) * ((g x ^ (-7 / 4 : ℝ) : ℝ) : ℂ)) *
                ((deriv (deriv g) x : ℝ) : ℂ) -
              ((7 / 16 : ℝ) : ℂ) *
                (((g x ^ (-1 / 4 : ℝ) : ℝ) : ℂ) * ((g x ^ (-11 / 4 : ℝ) : ℝ) : ℂ)) *
                ((deriv g x : ℝ) : ℂ) ^ 2)) * ψ x := by push_cast; ring
      _ = _ := by rw [hc1, hc2, hc3]; push_cast; ring
  have hLHS_val :
      pdmMomentumOp g w x / ((Real.sqrt (g x) : ℝ) : ℂ) =
      -((g x)⁻¹ : ℂ) * deriv (deriv ψ) x +
        (((g x)⁻¹ ^ 2 * deriv g x : ℝ) : ℂ) * deriv ψ x +
        ((((1 / 4 : ℝ) * ((g x)⁻¹ ^ 2 * deriv (deriv g) x) -
          (7 / 16 : ℝ) * ((g x)⁻¹ ^ 3 * deriv g x ^ 2) : ℝ) : ℂ)) * ψ x := by
    rw [pdmMomentumOp_apply, div_eq_mul_inv, h_inv_sqrt hg_pos, hw_deriv.deriv, hw_eq.self_of_nhds]
    have hc4 : ((g x ^ (-1 / 2 : ℝ) : ℝ) : ℂ) * ((g x ^ (-1 / 2 : ℝ) : ℝ) : ℂ) =
        ((g x)⁻¹ : ℂ) := by
      exact_mod_cast h4
    have hc5 : ((g x ^ (-1 / 2 : ℝ) : ℝ) : ℂ) * ((g x ^ (-3 / 2 : ℝ) : ℝ) : ℂ) =
        (((g x)⁻¹ ^ 2 : ℝ) : ℂ) := by
      exact_mod_cast h5
    have hc6 : ((g x ^ (-1 / 2 : ℝ) : ℝ) : ℂ) * ((g x ^ (-5 / 2 : ℝ) : ℝ) : ℂ) =
        (((g x)⁻¹ ^ 3 : ℝ) : ℂ) := by
      exact_mod_cast h6
    have hc7 : ((g x ^ (-3 / 2 : ℝ) : ℝ) : ℂ) * ((g x)⁻¹ : ℂ) *
        ((g x ^ (-1 / 2 : ℝ) : ℝ) : ℂ) = (((g x)⁻¹ ^ 3 : ℝ) : ℂ) := by
      exact_mod_cast h7
    have hsq4 : ((g x ^ (-1 / 2 : ℝ) : ℝ) : ℂ) ^ 2 = ((g x)⁻¹ : ℂ) := by
      rw [sq, hc4]
    have hI2' : Complex.I ^ 2 = (-1 : ℂ) := Complex.I_sq
    calc -Complex.I * _ * ((g x ^ (-1 / 2 : ℝ) : ℝ) : ℂ)
        = (Complex.I ^ 2) *
            ((((g x ^ (-1 / 2 : ℝ) : ℝ) : ℂ) * ((g x ^ (-1 / 2 : ℝ) : ℝ) : ℂ)) *
              deriv (deriv ψ) x -
            ((3 / 4 : ℝ) : ℂ) *
              (((g x ^ (-1 / 2 : ℝ) : ℝ) : ℂ) * ((g x ^ (-3 / 2 : ℝ) : ℝ) : ℂ)) *
              ((deriv g x : ℝ) : ℂ) * deriv ψ x -
            ((1 / 4 : ℝ) : ℂ) *
              (((g x ^ (-1 / 2 : ℝ) : ℝ) : ℂ) ^ 2) * ((g x)⁻¹ : ℂ) *
              ((deriv g x : ℝ) : ℂ) * deriv ψ x -
            ((1 / 4 : ℝ) : ℂ) *
              (((g x ^ (-1 / 2 : ℝ) : ℝ) : ℂ) * ((g x ^ (-3 / 2 : ℝ) : ℝ) : ℂ)) *
              ((deriv (deriv g) x : ℝ) : ℂ) * ψ x +
            ((3 / 8 : ℝ) : ℂ) *
              (((g x ^ (-1 / 2 : ℝ) : ℝ) : ℂ) * ((g x ^ (-5 / 2 : ℝ) : ℝ) : ℂ)) *
              ((deriv g x : ℝ) : ℂ) ^ 2 * ψ x +
            ((1 / 16 : ℝ) : ℂ) *
              (((g x ^ (-3 / 2 : ℝ) : ℝ) : ℂ) * ((g x)⁻¹ : ℂ) *
                ((g x ^ (-1 / 2 : ℝ) : ℝ) : ℂ)) *
              ((deriv g x : ℝ) : ℂ) ^ 2 * ψ x) := by
          push_cast [div_eq_mul_inv]; ring
      _ = _ := by rw [hI2', hc4, hc5, hc6, hc7, hsq4]; push_cast; ring
  exact hLHS_val.trans hRHS_val.symm

end Papers.arxiv_2211_00932
