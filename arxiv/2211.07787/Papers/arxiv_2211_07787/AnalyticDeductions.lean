module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Friedberg, "Rodrigues, Olinde: "Des
   lois g\'{e}om\'{e}triques qui r\'{e}gissent les d\'{e}placements d'un syst\`{e}me solide...",
   translation and commentary", arXiv:2211.07787 (v1), https://arxiv.org/abs/2211.07787. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Dynamics.Hamiltonian.NoncanonicalPoisson.CrossProduct
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2211_07787.Defs

import PaperLib.Dynamics.RigidBody.FrameMotion
import PaperLib.Geometry.Euclidean.CayleyTransform
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.Frame

/-!
# Three Analytic Deductions and Recapitulation (Sections 27–32)

This module formalizes Olinde Rodrigues's three independent analytic deductions of the midpoint
displacement law `Δ = Γ + q × ω` together with the final recapitulation recovering the synthetic
laws of rigid-body displacement, corresponding to Sections 27–32 of Richard Friedberg's
translation and commentary (`arXiv:2211.07787v1`).

All results are proved under standard Lean axioms.

## Main declarations

* **First analytic deduction from `SO(3)` (Section 27)**: `so3_column_cross_relations`,
  `so3_row_cross_relations`, `rodrigues_multiplier_elimination`, `so3_one_add_trace_smul_sub_one`,
  `so3_det_one_add`, and `cayley_rodrigues_extraction` extracting the unique Rodrigues vector
  `q = (2 / (1 + R.trace)) • Dynamics.skewAxialVec (R - Rᵀ)` when `1 + R.trace ≠ 0`.
* **Infinitesimal version (Section 28)**: `skew_symmetric_of_dot_mulVec_eq_zero` and
  `isInfinitesimalRigidMotion_of_dot_mulVec_eq_zero`.
* **Second analytic deduction from 4-point rigidity (Sections 29–30)**:
  `four_point_rigidity_iff_midpoint_bilinear`, `midpoint_quadratic_combination`,
  `sec30_coplanar_implies_linear_dep_disp`, `sec30_repaired_midpoint_coplanarity`,
  `sec29_coord_elimination`, `sec29_match_primed_coefficients`, and
  `sec29_algebraic_deduction_of_midpoint_formula`.
* **Third analytic deduction via differential analysis (Section 31)**:
  `quadrilateral_equal_projection_theorem` and `killing_equation_c2_implies_affine_cross`.
* **Recapitulation (Section 32)**: `recapitulation_const_projection`,
  `recapitulation_isometry_and_midpoint_perp`, `recapitulation_chord_norm_sq`,
  `recapitulation_line_angle_formula`, and `recapitulation_central_axis`.

## Mathematical notes

* In Section 30, the midpoint-coplanarity step requires ruling out proper half-turns
  (`1 + tr R ≠ 0`), made explicit in `sec30_repaired_midpoint_coplanarity`.
* In Section 31, `ω₁ - ω₂` is orthogonal to `Δ₁ - Δ₂` rather than to `r₁ - r₂`; the
  equal-projection law `⟪ω₁ - ω₂, r₁' - r₂'⟫ = ⟪ω₁ - ω₂, r₁ - r₂⟫` is proved in
  `quadrilateral_equal_projection_theorem`.
-/

public section

open scoped InnerProductSpace Matrix
open PaperLib

namespace Papers.arxiv_2211_07787

/-! ### Private algebraic helpers -/

private theorem norm_eq_iff_norm_sq_eq (u v : E3) : ‖u‖ = ‖v‖ ↔ ‖u‖ ^ 2 = ‖v‖ ^ 2 :=
  ⟨fun h ↦ by rw [h], fun h ↦ by nlinarith [norm_nonneg u, norm_nonneg v]⟩

private theorem sub_eq_midpoint_sub_half (a a' b b' : E3) :
    a - b = (midpoint ℝ a a' - midpoint ℝ b b') - (1 / 2 : ℝ) • ((a' - a) - (b' - b)) := by
  rw [midpoint_eq_smul_add, midpoint_eq_smul_add, invOf_eq_inv]; module

private theorem sub_image_eq_midpoint_add_half (a a' b b' : E3) :
    a' - b' = (midpoint ℝ a a' - midpoint ℝ b b') + (1 / 2 : ℝ) • ((a' - a) - (b' - b)) := by
  rw [midpoint_eq_smul_add, midpoint_eq_smul_add, invOf_eq_inv]; module

private theorem eq_of_crossE_sub_eq_zero {q₁ q₂ : E3} (h : ∀ u : E3, crossE (q₁ - q₂) u = 0) :
    q₁ = q₂ := by
  have hmat : TauCeti.crossProductMatrix ℝ (ofE3 (q₁ - q₂)) = TauCeti.crossProductMatrix ℝ 0 := by
    ext a b
    have hv : (TauCeti.crossProductMatrix ℝ (ofE3 (q₁ - q₂)) *ᵥ Pi.single b 1) a = 0 := by
      rw [TauCeti.crossProductMatrix_mulVec, ← ofE3_toE3 (Pi.single b 1), ← ofE3_crossE, h]; simp
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hv
  exact sub_eq_zero.mp (ofE3.injective ((Dynamics.crossProductMatrix_injective hmat).trans
    (map_zero ofE3).symm))

/-! ### Section 27: First analytic deduction from `SO(3)` (Cayley–Rodrigues extraction) -/

/-- Columns of any matrix in `SO(3)` are orthonormal and satisfy the right-handed cyclic
cross-product relations. -/
theorem so3_column_cross_relations {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (∀ i j : Fin 3, R.col i ⬝ᵥ R.col j = if i = j then 1 else 0) ∧
      R.col 0 = R.col 1 ⨯₃ R.col 2 ∧
      R.col 1 = R.col 2 ⨯₃ R.col 0 ∧
      R.col 2 = R.col 0 ⨯₃ R.col 1 := by
  have horth : ∀ i j : Fin 3, R.col i ⬝ᵥ R.col j = if i = j then 1 else 0 := fun i j ↦ by
    have hij := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).1 hR.1) i) j
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.col_apply, dotProduct,
      Matrix.one_apply] using hij
  have hc2 : R.col 2 = R.col 0 ⨯₃ R.col 1 := by
    have hcol := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M.col 2)
      (TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_col_zero_col_one hR)
    rw [TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_col_two] at hcol
    exact hcol.symm
  have hc0 : R.col 0 = R.col 1 ⨯₃ R.col 2 := by
    rw [hc2, cross_cross_eq_smul_sub_smul', horth 1 1, horth 0 1]; simp
  have hc1 : R.col 1 = R.col 2 ⨯₃ R.col 0 := by
    rw [hc2, cross_cross_eq_smul_sub_smul, horth 0 0, horth 1 0]; simp
  exact ⟨horth, hc0, hc1, hc2⟩

/-- Rows of any matrix in `SO(3)` are orthonormal and satisfy the right-handed cyclic
cross-product relations. -/
theorem so3_row_cross_relations {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (∀ i j : Fin 3, R.row i ⬝ᵥ R.row j = if i = j then 1 else 0) ∧
      R.row 0 = R.row 1 ⨯₃ R.row 2 ∧
      R.row 1 = R.row 2 ⨯₃ R.row 0 ∧
      R.row 2 = R.row 0 ⨯₃ R.row 1 := by
  simpa [Matrix.col_transpose] using
    so3_column_cross_relations (Dynamics.transpose_mem_specialOrthogonalGroup hR)

private theorem so3_cofactor_entries {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (R 0 0 = R 1 1 * R 2 2 - R 2 1 * R 1 2 ∧
      R 1 0 = R 2 1 * R 0 2 - R 0 1 * R 2 2 ∧
      R 2 0 = R 0 1 * R 1 2 - R 1 1 * R 0 2) ∧
    (R 0 1 = R 1 2 * R 2 0 - R 2 2 * R 1 0 ∧
      R 1 1 = R 2 2 * R 0 0 - R 0 2 * R 2 0 ∧
      R 2 1 = R 0 2 * R 1 0 - R 1 2 * R 0 0) ∧
    (R 0 2 = R 1 0 * R 2 1 - R 2 0 * R 1 1 ∧
      R 1 2 = R 2 0 * R 0 1 - R 0 0 * R 2 1 ∧
      R 2 2 = R 0 0 * R 1 1 - R 1 0 * R 0 1) := by
  rcases so3_column_cross_relations hR with ⟨_, hc0, hc1, hc2⟩
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · simpa [Matrix.col_apply, Dynamics.crossProduct_apply_zero] using congrFun hc0 0
  · simpa [Matrix.col_apply, Dynamics.crossProduct_apply_one] using congrFun hc0 1
  · simpa [Matrix.col_apply, Dynamics.crossProduct_apply_two] using congrFun hc0 2
  · simpa [Matrix.col_apply, Dynamics.crossProduct_apply_zero] using congrFun hc1 0
  · simpa [Matrix.col_apply, Dynamics.crossProduct_apply_one] using congrFun hc1 1
  · simpa [Matrix.col_apply, Dynamics.crossProduct_apply_two] using congrFun hc1 2
  · simpa [Matrix.col_apply, Dynamics.crossProduct_apply_zero] using congrFun hc2 0
  · simpa [Matrix.col_apply, Dynamics.crossProduct_apply_one] using congrFun hc2 1
  · simpa [Matrix.col_apply, Dynamics.crossProduct_apply_two] using congrFun hc2 2

/-- Rodrigues's multiplier elimination identities for the first coordinate of an `SO(3)` matrix:
the minors `μ, ν, π` simplify to `1 + R.trace`, `R 1 0 - R 0 1`, `R 2 0 - R 0 2`, and the
transposed-column combinations satisfy `ā = μ`, `b̄ + ν = 0`, and `c̄ + π = 0`. -/
theorem rodrigues_multiplier_elimination {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    let μ := (1 + R 1 1) * (1 + R 2 2) - R 1 2 * R 2 1
    let ν := R 2 1 * R 0 2 - R 0 1 * (1 + R 2 2)
    let π := R 0 1 * R 1 2 - R 0 2 * (1 + R 1 1)
    (μ = 1 + R.trace ∧ ν = R 1 0 - R 0 1 ∧ π = R 2 0 - R 0 2) ∧
      R 0 0 * μ + R 1 0 * ν + R 2 0 * π = μ ∧
      (R 0 1 * μ + R 1 1 * ν + R 2 1 * π) + ν = 0 ∧
      (R 0 2 * μ + R 1 2 * ν + R 2 2 * π) + π = 0 := by
  have horth := (so3_column_cross_relations hR).1
  rcases so3_cofactor_entries hR with ⟨⟨h00, h10, h20⟩, ⟨_, h11, _⟩, ⟨_, _, h22⟩⟩
  have hnorm0 : R 0 0 * R 0 0 + R 1 0 * R 1 0 + R 2 0 * R 2 0 = 1 := by
    simpa [dotProduct, Matrix.col_apply, Fin.sum_univ_three] using horth 0 0
  have h01 : R 0 0 * R 0 1 + R 1 0 * R 1 1 + R 2 0 * R 2 1 = 0 := by
    simpa [dotProduct, Matrix.col_apply, Fin.sum_univ_three] using horth 0 1
  have h02 : R 0 0 * R 0 2 + R 1 0 * R 1 2 + R 2 0 * R 2 2 = 0 := by
    simpa [dotProduct, Matrix.col_apply, Fin.sum_univ_three] using horth 0 2
  have htr : R.trace = R 0 0 + R 1 1 + R 2 2 := by
    simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three]
  dsimp only
  have hμ : (1 + R 1 1) * (1 + R 2 2) - R 1 2 * R 2 1 = 1 + R.trace := by
    rw [htr]; linear_combination -h00
  have hν : R 2 1 * R 0 2 - R 0 1 * (1 + R 2 2) = R 1 0 - R 0 1 := by linear_combination -h10
  have hπ : R 0 1 * R 1 2 - R 0 2 * (1 + R 1 1) = R 2 0 - R 0 2 := by linear_combination -h20
  refine ⟨⟨hμ, hν, hπ⟩, ?_, ?_, ?_⟩
  · rw [hμ, hν, hπ, htr]; linear_combination hnorm0 - h11 - h22
  · rw [hμ, hν, hπ, htr]; linear_combination h01 + h10
  · rw [hμ, hν, hπ, htr]; linear_combination h02 + h20

/-- Matrix identity `(1 + R.trace) • (R - 1) = (R - Rᵀ) * (1 + R)` valid for every `R ∈ SO(3)`,
unifying all three component equations of Rodrigues's multiplier elimination. -/
theorem so3_one_add_trace_smul_sub_one {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (1 + R.trace) • (R - 1) = (R - Rᵀ) * (1 + R) := by
  have hc_orth := (so3_column_cross_relations hR).1
  rcases so3_cofactor_entries hR with ⟨⟨h00, h10, h20⟩, ⟨h01, h11, h21⟩, ⟨h02, h12, h22⟩⟩
  have htr : R.trace = R 0 0 + R 1 1 + R 2 2 := by
    simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three]
  have hcc : ∀ i j : Fin 3,
      R 0 i * R 0 j + R 1 i * R 1 j + R 2 i * R 2 j = if i = j then 1 else 0 := fun i j ↦ by
    simpa [dotProduct, Matrix.col_apply, Fin.sum_univ_three] using hc_orth i j
  have hc00 := hcc 0 0; have hc11 := hcc 1 1; have hc22 := hcc 2 2
  have hc01 := hcc 0 1; have hc02 := hcc 0 2; have hc12 := hcc 1 2
  simp only [↓reduceIte, Fin.reduceEq] at hc00 hc11 hc22 hc01 hc02 hc12
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply,
    Matrix.add_apply, Matrix.transpose_apply, Fin.sum_univ_three, smul_eq_mul, htr]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    ↓reduceIte, Fin.reduceEq]
  · linear_combination hc00 - h11 - h22
  · linear_combination hc01 + h10
  · linear_combination hc02 + h20
  · linear_combination hc01 + h01
  · linear_combination hc11 - h00 - h22
  · linear_combination hc12 + h21
  · linear_combination hc02 + h02
  · linear_combination hc12 + h12
  · linear_combination hc22 - h00 - h11

/-- For every `R ∈ SO(3)`, the determinant of `1 + R` equals `2 * (1 + R.trace)`. -/
theorem so3_det_one_add {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (1 + R).det = 2 * (1 + R.trace) := by
  rcases so3_cofactor_entries hR with ⟨⟨h00, _, _⟩, ⟨_, h11, _⟩, ⟨_, _, h22⟩⟩
  have hdet : R.det = 1 := hR.2
  rw [Matrix.det_fin_three] at hdet ⊢
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.trace, Matrix.diag_apply,
    Fin.sum_univ_three, ↓reduceIte, Fin.reduceEq] at hdet ⊢
  linear_combination hdet - h00 - h11 - h22

/-- Cayley–Rodrigues extraction from any `SO(3)` matrix with `1 + R.trace ≠ 0`: setting
`q = (2 / (1 + R.trace)) • Dynamics.skewAxialVec (R - Rᵀ)` yields the midpoint displacement
formula, reconstructs `R` as `rodriguesRationalMatrix q`, and is the unique vector doing so. -/
theorem cayley_rodrigues_extraction {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (htr : 1 + R.trace ≠ 0) :
    let q : Fin 3 → ℝ := (2 / (1 + R.trace)) • Dynamics.skewAxialVec (R - Rᵀ)
    (∀ r δ : Fin 3 → ℝ,
      let Δ := R *ᵥ r + δ - r
      let ω := r + (1 / 2 : ℝ) • Δ
      Δ - δ = q ⨯₃ (ω - (1 / 2 : ℝ) • δ)) ∧
      rodriguesRationalMatrix q = R ∧
      (∀ q' : Fin 3 → ℝ, rodriguesRationalMatrix q' = R → q' = q) := by
  intro q
  have hskew : (R - Rᵀ)ᵀ = -(R - Rᵀ) := by
    simp [Matrix.transpose_sub, Matrix.transpose_transpose]
  have hqmat : TauCeti.crossProductMatrix ℝ q = (2 / (1 + R.trace)) • (R - Rᵀ) := by
    rw [show q = (2 / (1 + R.trace)) • Dynamics.skewAxialVec (R - Rᵀ) from rfl, map_smul,
      ← Dynamics.crossProductMatrix_skewAxialVec_of_transpose_eq_neg hskew]
  have hmidmat : ((1 / 2 : ℝ) • TauCeti.crossProductMatrix ℝ q) * (1 + R) = R - 1 := by
    rw [hqmat, smul_smul, Matrix.smul_mul, ← so3_one_add_trace_smul_sub_one hR, smul_smul]
    have h1 : (1 / 2 : ℝ) * (2 / (1 + R.trace)) * (1 + R.trace) = 1 := by field_simp [htr]
    rw [h1, one_smul]
  have hpart1 : ∀ r δ : Fin 3 → ℝ,
      let Δ := R *ᵥ r + δ - r
      let ω := r + (1 / 2 : ℝ) • Δ
      Δ - δ = q ⨯₃ (ω - (1 / 2 : ℝ) • δ) := by
    intro r δ
    dsimp only
    have hω : r + (1 / 2 : ℝ) • (R *ᵥ r + δ - r) - (1 / 2 : ℝ) • δ =
        (1 / 2 : ℝ) • ((1 + R) *ᵥ r) := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec]
      ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hω, ← TauCeti.crossProductMatrix_mulVec, Matrix.mulVec_smul, ← Matrix.smul_mulVec,
      Matrix.mulVec_mulVec, hmidmat, Matrix.sub_mulVec, Matrix.one_mulVec]
    ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring
  have hskewA : ∀ v : Fin 3 → ℝ,
      (-(1 / 2 : ℝ) • TauCeti.crossProductMatrix ℝ v) ∈ skewAdjoint (Matrix (Fin 3) (Fin 3) ℝ) := by
    intro v
    rw [Matrix.mem_skewAdjoint_matrix_iff]
    simp [Matrix.transpose_smul, TauCeti.transpose_crossProductMatrix]
  have hpart2 : rodriguesRationalMatrix q = R := by
    set A : Matrix (Fin 3) (Fin 3) ℝ := -(1 / 2 : ℝ) • TauCeti.crossProductMatrix ℝ q
    have hU : IsUnit (1 + A) := Matrix.isUnit_one_add_of_mem_skewAdjoint (hskewA q)
    have hAR : (1 + A) * R = 1 - A := by
      have hsub : (1 + A) * R - (1 - A) =
          (R - 1) - ((1 / 2 : ℝ) • TauCeti.crossProductMatrix ℝ q) * (1 + R) := by
        simp only [A, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
          neg_smul, Matrix.neg_mul]
        abel
      rw [hmidmat, sub_self] at hsub
      exact sub_eq_zero.mp hsub
    rw [rodriguesRationalMatrix_eq_orthCayley, Matrix.orthCayley_eq_inv_mul]
    calc
      (1 + A)⁻¹ * (1 - A) = (1 + A)⁻¹ * ((1 + A) * R) := by rw [hAR]
      _ = ((1 + A)⁻¹ * (1 + A)) * R := (Matrix.mul_assoc _ _ _).symm
      _ = R := by
        rw [Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hU), Matrix.one_mul]
  have hpart3 : ∀ q' : Fin 3 → ℝ, rodriguesRationalMatrix q' = R → q' = q := by
    intro q' hq'
    set A := -(1 / 2 : ℝ) • TauCeti.crossProductMatrix ℝ q
    set A' := -(1 / 2 : ℝ) • TauCeti.crossProductMatrix ℝ q'
    have heq : Matrix.orthCayley A' = Matrix.orthCayley A := by
      rw [← rodriguesRationalMatrix_eq_orthCayley, ← rodriguesRationalMatrix_eq_orthCayley,
        hq', hpart2]
    have hAA : A' = A := by
      have hinv := congrArg Matrix.orthCayleyInv heq
      rwa [Matrix.orthCayleyInv_orthCayley (Matrix.isUnit_one_add_of_mem_skewAdjoint (hskewA q')),
        Matrix.orthCayleyInv_orthCayley (Matrix.isUnit_one_add_of_mem_skewAdjoint (hskewA q))]
        at hinv
    exact Dynamics.crossProductMatrix_injective (by
      simpa [A, A', smul_smul] using congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ (-2 : ℝ) • M) hAA)
  exact ⟨hpart1, hpart2, hpart3⟩

/-! ### Section 28: Infinitesimal version of Section 27 -/

/-- A `3 × 3` real matrix `A` satisfying `r ⬝ᵥ (A *ᵥ r) = 0` for all `r` is skew-symmetric and
acts as cross product with its axial vector `Dynamics.skewAxialVec A`. -/
theorem skew_symmetric_of_dot_mulVec_eq_zero {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : ∀ r : Fin 3 → ℝ, r ⬝ᵥ (A *ᵥ r) = 0) :
    Aᵀ = -A ∧
      (∀ r : Fin 3 → ℝ, A *ᵥ r = Dynamics.skewAxialVec A ⨯₃ r) ∧
      (∀ δ r : Fin 3 → ℝ, δ + A *ᵥ r = δ + Dynamics.skewAxialVec A ⨯₃ r) := by
  have hterm : ∀ a b : Fin 3, Pi.single a (1 : ℝ) ⬝ᵥ (A *ᵥ Pi.single b 1) = A a b := by
    intro a b; simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  have hdiag : ∀ i : Fin 3, A i i = 0 := fun i ↦ by
    simpa [hterm i i] using hA (Pi.single i 1)
  have hskew : Aᵀ = -A := by
    ext i j
    have hij := hA (Pi.single i 1 + Pi.single j 1)
    simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, hterm, hdiag] at hij
    simp only [Matrix.transpose_apply, Matrix.neg_apply]
    linarith
  have hmul : ∀ r : Fin 3 → ℝ, A *ᵥ r = Dynamics.skewAxialVec A ⨯₃ r := by
    intro r
    conv_lhs => rw [Dynamics.crossProductMatrix_skewAxialVec_of_transpose_eq_neg hskew]
    exact TauCeti.crossProductMatrix_mulVec (Dynamics.skewAxialVec A) r
  exact ⟨hskew, hmul, fun δ r ↦ by rw [hmul r]⟩

/-- An affine velocity field `r ↦ δ + A r` on `E3` whose linear matrix satisfies
`r ⬝ᵥ (A *ᵥ r) = 0` is an infinitesimal rigid motion in the sense of `EuclideanGeometry`. -/
theorem isInfinitesimalRigidMotion_of_dot_mulVec_eq_zero {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : ∀ r : Fin 3 → ℝ, r ⬝ᵥ (A *ᵥ r) = 0) (δ : E3) :
    EuclideanGeometry.IsInfinitesimalRigidMotion (fun x : E3 ↦ δ + toE3 (A *ᵥ ofE3 x)) := by
  rw [EuclideanGeometry.isInfinitesimalRigidMotion_iff]
  intro x y
  have hsub : (δ + toE3 (A *ᵥ ofE3 x)) - (δ + toE3 (A *ᵥ ofE3 y)) =
      toE3 (A *ᵥ ofE3 (x - y)) :=
    ofE3.injective (by simp [map_sub, Matrix.mulVec_sub])
  rw [hsub, real_inner_comm, inner_eq_dotProduct, ofE3_toE3]
  exact hA (ofE3 (x - y))

/-! ### Sections 29 & 30: Algebraic deduction from 4-point rigidity -/

private theorem inner_sub_inner_eq_midpoint_bilinear (a a' b b' c c' : E3) :
    ⟪a' - c', b' - c'⟫_ℝ - ⟪a - c, b - c⟫_ℝ =
      ⟪midpoint ℝ a a' - midpoint ℝ c c', (b' - b) - (c' - c)⟫_ℝ +
        ⟪(a' - a) - (c' - c), midpoint ℝ b b' - midpoint ℝ c c'⟫_ℝ := by
  rw [sub_image_eq_midpoint_add_half a a' c c', sub_eq_midpoint_sub_half a a' c c',
    sub_image_eq_midpoint_add_half b b' c c', sub_eq_midpoint_sub_half b b' c c']
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, conj_trivial]
  ring

private theorem affineIsometry_four_point_rigid (f : E3 ≃ᵃⁱ[ℝ] E3) (r₀ r₁ r₂ r : E3) :
    ‖f r₁ - f r₀‖ = ‖r₁ - r₀‖ ∧ ‖f r₂ - f r₀‖ = ‖r₂ - r₀‖ ∧ ‖f r₂ - f r₁‖ = ‖r₂ - r₁‖ ∧
      ‖f r - f r₀‖ = ‖r - r₀‖ ∧ ‖f r - f r₁‖ = ‖r - r₁‖ ∧ ‖f r - f r₂‖ = ‖r - r₂‖ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simpa [dist_eq_norm] using f.dist_map _ _

/-- Pairwise distance preservation among four points `{r₀, r₁, r₂, r}` and their displaced images
`{r₀', r₁', r₂', r'}` is equivalent to Rodrigues's six bilinear midpoint equations. -/
theorem four_point_rigidity_iff_midpoint_bilinear (r₀ r₁ r₂ r r₀' r₁' r₂' r' : E3) :
    let Δ₀ := r₀' - r₀
    let Δ₁ := r₁' - r₁
    let Δ₂ := r₂' - r₂
    let Δ := r' - r
    let ω₀ := midpoint ℝ r₀ r₀'
    let ω₁ := midpoint ℝ r₁ r₁'
    let ω₂ := midpoint ℝ r₂ r₂'
    let ω := midpoint ℝ r r'
    (‖r₁' - r₀'‖ = ‖r₁ - r₀‖ ∧ ‖r₂' - r₀'‖ = ‖r₂ - r₀‖ ∧ ‖r₂' - r₁'‖ = ‖r₂ - r₁‖ ∧
        ‖r' - r₀'‖ = ‖r - r₀‖ ∧ ‖r' - r₁'‖ = ‖r - r₁‖ ∧ ‖r' - r₂'‖ = ‖r - r₂‖) ↔
      (⟪ω - ω₀, Δ - Δ₀⟫_ℝ = 0 ∧ ⟪ω₁ - ω₀, Δ₁ - Δ₀⟫_ℝ = 0 ∧ ⟪ω₂ - ω₀, Δ₂ - Δ₀⟫_ℝ = 0 ∧
        ⟪ω - ω₀, Δ₁ - Δ₀⟫_ℝ + ⟪Δ - Δ₀, ω₁ - ω₀⟫_ℝ = 0 ∧
        ⟪ω - ω₀, Δ₂ - Δ₀⟫_ℝ + ⟪Δ - Δ₀, ω₂ - ω₀⟫_ℝ = 0 ∧
        ⟪ω₁ - ω₀, Δ₂ - Δ₀⟫_ℝ + ⟪Δ₁ - Δ₀, ω₂ - ω₀⟫_ℝ = 0) := by
  dsimp only
  have hbase : ∀ a a' : E3,
      ‖a' - r₀'‖ = ‖a - r₀‖ ↔
        ⟪midpoint ℝ a a' - midpoint ℝ r₀ r₀', (a' - a) - (r₀' - r₀)⟫_ℝ = 0 := fun a a' ↦ by
    rw [norm_eq_iff_norm_sq_eq, ← sub_eq_zero, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, inner_sub_inner_eq_midpoint_bilinear,
      real_inner_comm (midpoint ℝ a a' - midpoint ℝ r₀ r₀')]
    constructor <;> intro h <;> linarith
  have hpair : ∀ a a' b b' : E3,
      ‖a' - r₀'‖ = ‖a - r₀‖ → ‖b' - r₀'‖ = ‖b - r₀‖ →
      (‖a' - b'‖ = ‖a - b‖ ↔
        ⟪midpoint ℝ a a' - midpoint ℝ r₀ r₀', (b' - b) - (r₀' - r₀)⟫_ℝ +
          ⟪(a' - a) - (r₀' - r₀), midpoint ℝ b b' - midpoint ℝ r₀ r₀'⟫_ℝ = 0) :=
    fun a a' b b' ha hb ↦ by
      rw [norm_eq_iff_norm_sq_eq] at ha hb ⊢
      have h1 : a' - b' = (a' - r₀') - (b' - r₀') := by abel
      have h2 : a - b = (a - r₀) - (b - r₀) := by abel
      rw [h1, h2, norm_sub_sq_real (a' - r₀'), norm_sub_sq_real (a - r₀), ha, hb]
      have hbi := inner_sub_inner_eq_midpoint_bilinear a a' b b' r₀ r₀'
      constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨h10, h20, h21, h0, h1, h2⟩
    exact ⟨(hbase r r').mp h0, (hbase r₁ r₁').mp h10, (hbase r₂ r₂').mp h20,
      (hpair r r' r₁ r₁' h0 h10).mp h1, (hpair r r' r₂ r₂' h0 h20).mp h2,
      (hpair r₁ r₁' r₂ r₂' h10 h20).mp (by simpa only [norm_sub_rev] using h21)⟩
  · rintro ⟨e0, e1, e2, e01, e02, e12⟩
    have h0 := (hbase r r').mpr e0; have h10 := (hbase r₁ r₁').mpr e1
    have h20 := (hbase r₂ r₂').mpr e2
    exact ⟨h10, h20, by simpa only [norm_sub_rev] using (hpair r₁ r₁' r₂ r₂' h10 h20).mpr e12,
      h0, (hpair r r' r₁ r₁' h0 h10).mpr e01, (hpair r r' r₂ r₂' h0 h20).mpr e02⟩

/-- Combining Rodrigues's six bilinear midpoint equations with weights
`μ², ν², π², μν, μπ, νπ` yields a single orthogonal pairing for arbitrary scalars `μ, ν, π`. -/
theorem midpoint_quadratic_combination {ω₀ ω₁ ω₂ ω Δ₀ Δ₁ Δ₂ Δ : E3}
    (h : ⟪ω - ω₀, Δ - Δ₀⟫_ℝ = 0 ∧ ⟪ω₁ - ω₀, Δ₁ - Δ₀⟫_ℝ = 0 ∧ ⟪ω₂ - ω₀, Δ₂ - Δ₀⟫_ℝ = 0 ∧
      ⟪ω - ω₀, Δ₁ - Δ₀⟫_ℝ + ⟪Δ - Δ₀, ω₁ - ω₀⟫_ℝ = 0 ∧
      ⟪ω - ω₀, Δ₂ - Δ₀⟫_ℝ + ⟪Δ - Δ₀, ω₂ - ω₀⟫_ℝ = 0 ∧
      ⟪ω₁ - ω₀, Δ₂ - Δ₀⟫_ℝ + ⟪Δ₁ - Δ₀, ω₂ - ω₀⟫_ℝ = 0)
    (μ ν π : ℝ) :
    ⟪μ • (ω - ω₀) + ν • (ω₁ - ω₀) + π • (ω₂ - ω₀),
      μ • (Δ - Δ₀) + ν • (Δ₁ - Δ₀) + π • (Δ₂ - Δ₀)⟫_ℝ = 0 := by
  rcases h with ⟨h0, h1, h2, h01, h02, h12⟩
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial]
  rw [real_inner_comm (Δ - Δ₀) (ω₁ - ω₀), real_inner_comm (Δ - Δ₀) (ω₂ - ω₀),
    real_inner_comm (Δ₁ - Δ₀) (ω₂ - ω₀)]
  linear_combination (μ * μ) * h0 + (ν * ν) * h1 + (π * π) * h2 +
    (μ * ν) * h01 + (μ * π) * h02 + (ν * π) * h12

/-- If four points preserve all six pairwise distances and satisfy a linear coplanarity relation
`g (r - r₀) + h (r₁ - r₀) + l (r₂ - r₀) = 0`, then their displaced images, midpoints, and
displacements satisfy the exact same linear relation with the same coefficients `g, h, l`. -/
theorem sec30_coplanar_implies_linear_dep_disp {r₀ r₁ r₂ r r₀' r₁' r₂' r' : E3}
    (hrigid : ‖r₁' - r₀'‖ = ‖r₁ - r₀‖ ∧ ‖r₂' - r₀'‖ = ‖r₂ - r₀‖ ∧ ‖r₂' - r₁'‖ = ‖r₂ - r₁‖ ∧
      ‖r' - r₀'‖ = ‖r - r₀‖ ∧ ‖r' - r₁'‖ = ‖r - r₁‖ ∧ ‖r' - r₂'‖ = ‖r - r₂‖)
    {g h l : ℝ} (hdep : g • (r - r₀) + h • (r₁ - r₀) + l • (r₂ - r₀) = 0) :
    let Δ₀ := r₀' - r₀
    let Δ₁ := r₁' - r₁
    let Δ₂ := r₂' - r₂
    let Δ := r' - r
    let ω₀ := midpoint ℝ r₀ r₀'
    let ω₁ := midpoint ℝ r₁ r₁'
    let ω₂ := midpoint ℝ r₂ r₂'
    let ω := midpoint ℝ r r'
    g • (r' - r₀') + h • (r₁' - r₀') + l • (r₂' - r₀') = 0 ∧
      g • (ω - ω₀) + h • (ω₁ - ω₀) + l • (ω₂ - ω₀) = 0 ∧
      g • (Δ - Δ₀) + h • (Δ₁ - Δ₀) + l • (Δ₂ - Δ₀) = 0 := by
  rcases hrigid with ⟨h10, h20, h21, h0, h1, h2⟩
  have hinner : ∀ a a' b b' : E3,
      ‖a' - r₀'‖ = ‖a - r₀‖ → ‖b' - r₀'‖ = ‖b - r₀‖ → ‖a' - b'‖ = ‖a - b‖ →
      ⟪a' - r₀', b' - r₀'⟫_ℝ = ⟪a - r₀, b - r₀⟫_ℝ := fun a a' b b' ha hb hab ↦ by
    rw [norm_eq_iff_norm_sq_eq] at ha hb hab
    have e1 : a' - b' = (a' - r₀') - (b' - r₀') := by abel
    have e2 : a - b = (a - r₀) - (b - r₀) := by abel
    rw [e1, e2, norm_sub_sq_real (a' - r₀'), norm_sub_sq_real (a - r₀), ha, hb] at hab; linarith
  have hi00 : ⟪r' - r₀', r' - r₀'⟫_ℝ = ⟪r - r₀, r - r₀⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, h0]
  have hi11 : ⟪r₁' - r₀', r₁' - r₀'⟫_ℝ = ⟪r₁ - r₀, r₁ - r₀⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, h10]
  have hi22 : ⟪r₂' - r₀', r₂' - r₀'⟫_ℝ = ⟪r₂ - r₀, r₂ - r₀⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, h20]
  have hnorm_sq : ‖g • (r' - r₀') + h • (r₁' - r₀') + l • (r₂' - r₀')‖ ^ 2 =
      ‖g • (r - r₀) + h • (r₁ - r₀) + l • (r₂ - r₀)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial]
    rw [real_inner_comm (r' - r₀') (r₁' - r₀'), real_inner_comm (r' - r₀') (r₂' - r₀'),
      real_inner_comm (r₁' - r₀') (r₂' - r₀'), real_inner_comm (r - r₀) (r₁ - r₀),
      real_inner_comm (r - r₀) (r₂ - r₀), real_inner_comm (r₁ - r₀) (r₂ - r₀),
      hi00, hi11, hi22, hinner r r' r₁ r₁' h0 h10 h1, hinner r r' r₂ r₂' h0 h20 h2,
      hinner r₁ r₁' r₂ r₂' h10 h20 (by simpa only [norm_sub_rev] using h21)]
  rw [hdep, norm_zero, zero_pow two_ne_zero, sq_eq_zero_iff, norm_eq_zero] at hnorm_sq
  dsimp only
  refine ⟨hnorm_sq, ?_, ?_⟩
  · have hmid : ∀ x x' : E3, midpoint ℝ x x' - midpoint ℝ r₀ r₀' =
        (1 / 2 : ℝ) • ((x - r₀) + (x' - r₀')) := fun x x' ↦ by
      rw [midpoint_eq_smul_add, midpoint_eq_smul_add, invOf_eq_inv]; module
    rw [hmid r r', hmid r₁ r₁', hmid r₂ r₂',
      show g • ((1 / 2 : ℝ) • ((r - r₀) + (r' - r₀'))) +
          h • ((1 / 2 : ℝ) • ((r₁ - r₀) + (r₁' - r₀'))) +
          l • ((1 / 2 : ℝ) • ((r₂ - r₀) + (r₂' - r₀'))) =
          (1 / 2 : ℝ) • ((g • (r - r₀) + h • (r₁ - r₀) + l • (r₂ - r₀)) +
            (g • (r' - r₀') + h • (r₁' - r₀') + l • (r₂' - r₀'))) by module,
      hdep, hnorm_sq, add_zero, smul_zero]
  · rw [show g • ((r' - r) - (r₀' - r₀)) + h • ((r₁' - r₁) - (r₀' - r₀)) +
        l • ((r₂' - r₂) - (r₀' - r₀)) =
        (g • (r' - r₀') + h • (r₁' - r₀') + l • (r₂' - r₀')) -
          (g • (r - r₀) + h • (r₁ - r₀) + l • (r₂ - r₀)) by module,
      hnorm_sq, hdep, sub_self]

private theorem ofE3_dispMidpoint_sub (f : E3 ≃ᵃⁱ[ℝ] E3) (x y : E3) :
    ofE3 (dispMidpoint f x - dispMidpoint f y) =
      (1 / 2 : ℝ) • ((1 + linearToMatrix f.linearIsometryEquiv) *ᵥ ofE3 (x - y)) := by
  have hfx : f x - f y = f.linearIsometryEquiv (x - y) := by
    simpa [vsub_eq_sub] using (f.map_vsub x y).symm
  have hmid : dispMidpoint f x - dispMidpoint f y =
      (1 / 2 : ℝ) • ((x - y) + f.linearIsometryEquiv (x - y)) := by
    rw [dispMidpoint_def, dispMidpoint_def, midpoint_eq_smul_add, midpoint_eq_smul_add,
      invOf_eq_inv, ← hfx]; module
  rw [hmid, map_smul, map_add, ofE3_linear_apply, Matrix.add_mulVec, Matrix.one_mulVec]

/-- Repaired midpoint-coplanarity theorem: for a proper rigid motion `f` that is not a half-turn
(`1 + tr R ≠ 0`), any vanishing linear combination of midpoint differences forces the same linear
combination of initial vectors, and hence also of displacement differences, to vanish. -/
theorem sec30_repaired_midpoint_coplanarity {f : E3 ≃ᵃⁱ[ℝ] E3}
    (hf : IsProperRigidMotion f)
    (htr : 1 + (linearToMatrix f.linearIsometryEquiv).trace ≠ 0)
    (r₀ r₁ r₂ r : E3) (μ ν π : ℝ) :
    let ω₀ := dispMidpoint f r₀
    let ω₁ := dispMidpoint f r₁
    let ω₂ := dispMidpoint f r₂
    let ω := dispMidpoint f r
    let Δ₀ := displacement f r₀
    let Δ₁ := displacement f r₁
    let Δ₂ := displacement f r₂
    let Δ := displacement f r
    (μ • (ω - ω₀) + ν • (ω₁ - ω₀) + π • (ω₂ - ω₀) = 0 →
      μ • (r - r₀) + ν • (r₁ - r₀) + π • (r₂ - r₀) = 0) ∧
    (μ • (ω - ω₀) + ν • (ω₁ - ω₀) + π • (ω₂ - ω₀) = 0 →
      μ • (Δ - Δ₀) + ν • (Δ₁ - Δ₀) + π • (Δ₂ - Δ₀) = 0) := by
  dsimp only
  set R := linearToMatrix f.linearIsometryEquiv
  have hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    (linearToMatrix_mem_specialOrthogonalGroup_iff f.linearIsometryEquiv).mpr
      (by simpa [isProperRigidMotion_iff, AffineIsometryEquiv.linear_eq_linear_isometry] using hf)
  have hdet : IsUnit (1 + R).det := by
    rw [so3_det_one_add hR, isUnit_iff_ne_zero]; exact mul_ne_zero two_ne_zero htr
  have hstep1 : μ • (dispMidpoint f r - dispMidpoint f r₀) +
      ν • (dispMidpoint f r₁ - dispMidpoint f r₀) +
      π • (dispMidpoint f r₂ - dispMidpoint f r₀) = 0 →
      μ • (r - r₀) + ν • (r₁ - r₀) + π • (r₂ - r₀) = 0 := by
    intro hω
    set u := μ • (r - r₀) + ν • (r₁ - r₀) + π • (r₂ - r₀)
    have hmul : (1 + R) *ᵥ ofE3 u = 0 := by
      have h0 := congrArg ofE3 hω
      simp only [map_add, map_smul, map_zero, ofE3_dispMidpoint_sub] at h0
      have h1 : (1 / 2 : ℝ) • ((1 + R) *ᵥ ofE3 u) = 0 := by
        calc
          (1 / 2 : ℝ) • ((1 + R) *ᵥ ofE3 u) =
              μ • ((1 / 2 : ℝ) • ((1 + R) *ᵥ ofE3 (r - r₀))) +
              ν • ((1 / 2 : ℝ) • ((1 + R) *ᵥ ofE3 (r₁ - r₀))) +
              π • ((1 / 2 : ℝ) • ((1 + R) *ᵥ ofE3 (r₂ - r₀))) := by
            simp only [u, map_add, map_smul, Matrix.mulVec_add, Matrix.mulVec_smul]; module
          _ = 0 := h0
      simpa [smul_smul] using congrArg (fun v : Fin 3 → ℝ ↦ (2 : ℝ) • v) h1
    have hu0 : ofE3 u = 0 := by
      have hinv := congrArg (fun v ↦ (1 + R)⁻¹ *ᵥ v) hmul
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
        Matrix.mulVec_zero] at hinv
    exact ofE3.injective (hu0.trans (map_zero ofE3).symm)
  exact ⟨hstep1, fun hω ↦ by
    simpa only [displacement_apply] using (sec30_coplanar_implies_linear_dep_disp
      (affineIsometry_four_point_rigid f r₀ r₁ r₂ r) (hstep1 hω)).2.2⟩

/-- Coordinate-wise algebraic elimination for a non-half-turn proper rigid motion: given three base
points `(r₀, r₁, r₂)` whose `(j, k)` midpoint determinant `D` is nonzero, the `i`-th displacement
difference of every point `r` is an explicit linear combination of the `j`-th and `k`-th midpoint
differences. -/
theorem sec29_coord_elimination {f : E3 ≃ᵃⁱ[ℝ] E3}
    (hf : IsProperRigidMotion f)
    (htr : 1 + (linearToMatrix f.linearIsometryEquiv).trace ≠ 0)
    (r₀ r₁ r₂ : E3) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hD : (dispMidpoint f r₁ j - dispMidpoint f r₀ j) *
            (dispMidpoint f r₂ k - dispMidpoint f r₀ k) -
          (dispMidpoint f r₁ k - dispMidpoint f r₀ k) *
            (dispMidpoint f r₂ j - dispMidpoint f r₀ j) ≠ 0) :
    ∃ a b : ℝ, ∀ r : E3,
      displacement f r i - displacement f r₀ i =
        a * (dispMidpoint f r j - dispMidpoint f r₀ j) -
          b * (dispMidpoint f r k - dispMidpoint f r₀ k) := by
  set ω₀ := dispMidpoint f r₀; set ω₁ := dispMidpoint f r₁; set ω₂ := dispMidpoint f r₂
  set Δ₀ := displacement f r₀; set Δ₁ := displacement f r₁; set Δ₂ := displacement f r₂
  set D := (ω₁ j - ω₀ j) * (ω₂ k - ω₀ k) - (ω₁ k - ω₀ k) * (ω₂ j - ω₀ j)
  refine ⟨((Δ₁ i - Δ₀ i) * (ω₂ k - ω₀ k) - (Δ₂ i - Δ₀ i) * (ω₁ k - ω₀ k)) / D,
    ((Δ₁ i - Δ₀ i) * (ω₂ j - ω₀ j) - (Δ₂ i - Δ₀ i) * (ω₁ j - ω₀ j)) / D, ?_⟩
  intro r
  set ω := dispMidpoint f r; set Δ := displacement f r; set μ := D
  set ν := (ω₂ j - ω₀ j) * (ω k - ω₀ k) - (ω₂ k - ω₀ k) * (ω j - ω₀ j)
  set π := (ω j - ω₀ j) * (ω₁ k - ω₀ k) - (ω k - ω₀ k) * (ω₁ j - ω₀ j)
  have hj0 : μ * (ω j - ω₀ j) + ν * (ω₁ j - ω₀ j) + π * (ω₂ j - ω₀ j) = 0 := by
    simp only [μ, D, ν, π]; ring
  have hk0 : μ * (ω k - ω₀ k) + ν * (ω₁ k - ω₀ k) + π * (ω₂ k - ω₀ k) = 0 := by
    simp only [μ, D, ν, π]; ring
  have hquad := midpoint_quadratic_combination
    ((four_point_rigidity_iff_midpoint_bilinear r₀ r₁ r₂ r (f r₀) (f r₁) (f r₂) (f r)).mp
      (affineIsometry_four_point_rigid f r₀ r₁ r₂ r)) μ ν π
  set vω := μ • (ω - ω₀) + ν • (ω₁ - ω₀) + π • (ω₂ - ω₀)
  set vΔ := μ • (Δ - Δ₀) + ν • (Δ₁ - Δ₀) + π • (Δ₂ - Δ₀)
  have hvω_j : vω j = 0 := by
    simpa [vω, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using hj0
  have hvω_k : vω k = 0 := by
    simpa [vω, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using hk0
  have hfin3 : ∀ t : Fin 3, t = i ∨ t = j ∨ t = k := fun t ↦ by
    have h1 := Fin.val_ne_of_ne hij
    have h2 := Fin.val_ne_of_ne hik
    have h3 := Fin.val_ne_of_ne hjk
    have ht := t.isLt; have hi := i.isLt; have hj := j.isLt; have hk := k.isLt
    rcases (show t.val = i.val ∨ t.val = j.val ∨ t.val = k.val by omega) with h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  have hprod : vω i * vΔ i = 0 := by
    rw [inner_eq_dotProduct, dotProduct] at hquad
    have hsum : ∑ t : Fin 3, vω t * vΔ t = 0 := by
      simpa only [ofE3_apply, vω, vΔ, ω, ω₀, ω₁, ω₂, Δ, Δ₀, Δ₁, Δ₂, dispMidpoint_def,
        displacement_apply] using hquad
    rw [Finset.sum_eq_single i] at hsum
    · exact hsum
    · intro t _ hti
      rcases hfin3 t with rfl | rfl | rfl
      · exact (hti rfl).elim
      · rw [hvω_j, zero_mul]
      · rw [hvω_k, zero_mul]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hvΔ_i : vΔ i = 0 := by
    rcases mul_eq_zero.mp hprod with hvi | hvi
    · have hvω_zero : vω = 0 := by
        ext t; rcases hfin3 t with rfl | rfl | rfl
        · exact hvi
        · exact hvω_j
        · exact hvω_k
      have hrep := (sec30_repaired_midpoint_coplanarity hf htr r₀ r₁ r₂ r μ ν π).2 hvω_zero
      simpa only [PiLp.zero_apply] using congrArg (fun x : E3 ↦ x i) hrep
    · exact hvi
  have heq : μ * (Δ i - Δ₀ i) + ν * (Δ₁ i - Δ₀ i) + π * (Δ₂ i - Δ₀ i) = 0 := by
    simpa [vΔ, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using hvΔ_i
  have hD' : D ≠ 0 := hD
  field_simp [hD']
  have hlin : (Δ i - Δ₀ i) * μ = -(ν * (Δ₁ i - Δ₀ i) + π * (Δ₂ i - Δ₀ i)) := by linarith
  rw [hlin]; simp only [ν, π]; ring

/-- Coefficient-matching step of the algebraic deduction: orthogonality `⟪u, L u⟫ = 0` for all
`u : E3` forces the six independently extracted coefficients `(p, n, m', p', n'', m'')` to satisfy
`m' = m''`, `n = n''`, and `p = p'`. -/
theorem sec29_match_primed_coefficients {p n m' p' n'' m'' : ℝ}
    (h : ∀ u : E3,
      u 0 * (p * u 1 - n * u 2) + u 1 * (m' * u 2 - p' * u 0) +
        u 2 * (n'' * u 0 - m'' * u 1) = 0) :
    m' = m'' ∧ n = n'' ∧ p = p' := by
  have h01 := h (toE3 ![1, 1, 0]); have h02 := h (toE3 ![1, 0, 1]); have h12 := h (toE3 ![0, 1, 1])
  simp only [toE3_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h01 h02 h12
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Second analytic deduction of the midpoint displacement formula: for any non-half-turn proper
rigid motion `f`, Rodrigues's 4-point algebraic elimination yields unique `Γ, q : E3` such that
`displacement f r = Γ + crossE q (dispMidpoint f r)` for all `r : E3`. -/
theorem sec29_algebraic_deduction_of_midpoint_formula {f : E3 ≃ᵃⁱ[ℝ] E3}
    (hf : IsProperRigidMotion f)
    (htr : 1 + (linearToMatrix f.linearIsometryEquiv).trace ≠ 0) :
    ∃! p : E3 × E3, ∀ r : E3, displacement f r = p.1 + crossE p.2 (dispMidpoint f r) := by
  set R := linearToMatrix f.linearIsometryEquiv
  have hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    (linearToMatrix_mem_specialOrthogonalGroup_iff f.linearIsometryEquiv).mpr
      (by simpa [isProperRigidMotion_iff, AffineIsometryEquiv.linear_eq_linear_isometry] using hf)
  have hdet : IsUnit (1 + R).det := by
    rw [so3_det_one_add hR, isUnit_iff_ne_zero]; exact mul_ne_zero two_ne_zero htr
  have hsurj : ∀ u : E3, ∃ r : E3, dispMidpoint f r - dispMidpoint f 0 = u := fun u ↦ by
    refine ⟨toE3 ((2 : ℝ) • ((1 + R)⁻¹ *ᵥ ofE3 u)), ofE3.injective ?_⟩
    rw [ofE3_dispMidpoint_sub, sub_zero, ofE3_toE3, Matrix.mulVec_smul, smul_smul]; norm_num
    change ((1 + R) * (1 + R)⁻¹) *ᵥ ofE3 u = ofE3 u
    rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  obtain ⟨e₀, he₀⟩ := hsurj (toE3 (Pi.single 0 1))
  obtain ⟨e₁, he₁⟩ := hsurj (toE3 (Pi.single 1 1))
  obtain ⟨e₂, he₂⟩ := hsurj (toE3 (Pi.single 2 1))
  have hD : ∀ (a b : E3) (j k : Fin 3), j ≠ k →
      dispMidpoint f a - dispMidpoint f 0 = toE3 (Pi.single j 1) →
      dispMidpoint f b - dispMidpoint f 0 = toE3 (Pi.single k 1) →
      (dispMidpoint f a j - dispMidpoint f 0 j) * (dispMidpoint f b k - dispMidpoint f 0 k) -
        (dispMidpoint f a k - dispMidpoint f 0 k) *
          (dispMidpoint f b j - dispMidpoint f 0 j) ≠ 0 :=
    fun a b j k hjk ha hb ↦ by
      have ha' := fun t ↦ congrArg (fun x : E3 ↦ x t) ha
      have hb' := fun t ↦ congrArg (fun x : E3 ↦ x t) hb
      simp only [PiLp.sub_apply, toE3_apply, Pi.single_apply] at ha' hb'
      rw [ha' j, hb' k, ha' k, hb' j]; simp [hjk, hjk.symm]
  obtain ⟨p, n, hx⟩ := sec29_coord_elimination (i := 0) hf htr 0 e₁ e₂
    (by decide) (by decide) (by decide) (hD e₁ e₂ 1 2 (by decide) he₁ he₂)
  obtain ⟨m', p', hy⟩ := sec29_coord_elimination (i := 1) hf htr 0 e₂ e₀
    (by decide) (by decide) (by decide) (hD e₂ e₀ 2 0 (by decide) he₂ he₀)
  obtain ⟨n'', m'', hz⟩ := sec29_coord_elimination (i := 2) hf htr 0 e₀ e₁
    (by decide) (by decide) (by decide) (hD e₀ e₁ 0 1 (by decide) he₀ he₁)
  have horth : ∀ u : E3,
      u 0 * (p * u 1 - n * u 2) + u 1 * (m' * u 2 - p' * u 0) +
        u 2 * (n'' * u 0 - m'' * u 1) = 0 := fun u ↦ by
    obtain ⟨r, hr⟩ := hsurj u
    have hdist : ‖f r - f 0‖ = ‖r - 0‖ := by simpa [dist_eq_norm] using f.dist_map r 0
    have htop : ⟪dispMidpoint f r - dispMidpoint f 0,
        displacement f r - displacement f 0⟫_ℝ = 0 := by
      have hbi := inner_sub_inner_eq_midpoint_bilinear r (f r) r (f r) 0 (f 0)
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hdist, sub_self,
        real_inner_comm (midpoint ℝ r (f r) - midpoint ℝ 0 (f 0))] at hbi
      simpa only [dispMidpoint_def, displacement_apply] using
        (show ⟪midpoint ℝ r (f r) - midpoint ℝ 0 (f 0), (f r - r) - (f 0 - 0)⟫_ℝ = 0 by linarith)
    rw [hr, inner_eq_dotProduct, dotProduct, Fin.sum_univ_three] at htop
    have h0 := hx r; have h1 := hy r; have h2 := hz r
    have hru : ∀ t : Fin 3, dispMidpoint f r t - dispMidpoint f 0 t = u t :=
      fun t ↦ congrArg (fun x : E3 ↦ x t) hr
    rw [hru 1, hru 2] at h0; rw [hru 2, hru 0] at h1; rw [hru 0, hru 1] at h2
    simp only [ofE3_apply, PiLp.sub_apply] at htop; rwa [h0, h1, h2] at htop
  rcases sec29_match_primed_coefficients horth with ⟨hm, hn, hp⟩
  set q : E3 := toE3 ![-m', -n, -p]
  set Γ : E3 := displacement f 0 - crossE q (dispMidpoint f 0)
  have hdiff : ∀ r : E3, displacement f r - displacement f 0 =
      crossE q (dispMidpoint f r - dispMidpoint f 0) := fun r ↦ ofE3.injective (by
    rw [ofE3_crossE]; ext t; fin_cases t
    · simp only [Fin.zero_eta, map_sub, ofE3_apply, Pi.sub_apply, PiLp.sub_apply,
        Dynamics.crossProduct_apply_zero, q, toE3_apply, Matrix.cons_val_one, Matrix.cons_val]
      linarith [hx r]
    · simp only [Fin.mk_one, map_sub, ofE3_apply, Pi.sub_apply, PiLp.sub_apply,
        Dynamics.crossProduct_apply_one, q, toE3_apply, Matrix.cons_val_zero, Matrix.cons_val]
      rw [hp]; linarith [hy r]
    · simp only [Fin.reduceFinMk, map_sub, ofE3_apply, Pi.sub_apply, PiLp.sub_apply,
        Dynamics.crossProduct_apply_two, q, toE3_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      rw [hm, hn]; linarith [hz r])
  refine ⟨(Γ, q), fun r ↦ ?_, ?_⟩
  · have hd := hdiff r; rw [crossE_sub_right] at hd
    calc
      displacement f r = displacement f 0 + (displacement f r - displacement f 0) := by abel
      _ = Γ + crossE q (dispMidpoint f r) := by rw [hd]; simp only [Γ]; abel
  · rintro ⟨Γ', q'⟩ h'
    have hqeq : q' = q := eq_of_crossE_sub_eq_zero fun u ↦ by
      obtain ⟨r, hr⟩ := hsurj u
      have hsub' : displacement f r - displacement f 0 =
          crossE q' (dispMidpoint f r - dispMidpoint f 0) := by
        rw [h' r, h' 0, crossE_sub_right]; abel
      rw [crossE_sub_left, ← hr, ← hsub', ← hdiff r, sub_self]
    exact Prod.ext (by have h0 := h' 0; rw [hqeq] at h0; simp only [Γ]; rw [h0]; abel) hqeq

/-! ### Section 31: Third analytic deduction via differential analysis -/

/-- Equal-projection theorem for a spatial quadrilateral with two equal opposite sides:
if `‖r₁' - r₂'‖ = ‖r₁ - r₂‖`, then the midpoint connector `ω₁ - ω₂` is orthogonal to `Δ₁ - Δ₂`,
so the two displacements `(Δ₁, Δ₂)` project equally onto `ω₁ - ω₂`, and likewise the two equal
sides `(r₁ - r₂, r₁' - r₂')` project equally onto `ω₁ - ω₂`. -/
theorem quadrilateral_equal_projection_theorem {r₁ r₁' r₂ r₂' : E3}
    (h : ‖r₁' - r₂'‖ = ‖r₁ - r₂‖) :
    let Δ₁ := r₁' - r₁
    let Δ₂ := r₂' - r₂
    let ω₁ := midpoint ℝ r₁ r₁'
    let ω₂ := midpoint ℝ r₂ r₂'
    ⟪ω₁ - ω₂, Δ₁ - Δ₂⟫_ℝ = 0 ∧
      ⟪ω₁ - ω₂, Δ₁⟫_ℝ = ⟪ω₁ - ω₂, Δ₂⟫_ℝ ∧
      ⟪ω₁ - ω₂, r₁' - r₂'⟫_ℝ = ⟪ω₁ - ω₂, r₁ - r₂⟫_ℝ := by
  dsimp only
  set Δ₁ := r₁' - r₁; set Δ₂ := r₂' - r₂
  set ω₁ := midpoint ℝ r₁ r₁'; set ω₂ := midpoint ℝ r₂ r₂'
  have h1 := sub_image_eq_midpoint_add_half r₁ r₁' r₂ r₂'
  have h2 := sub_eq_midpoint_sub_half r₁ r₁' r₂ r₂'
  have horth : ⟪ω₁ - ω₂, Δ₁ - Δ₂⟫_ℝ = 0 := by
    have hsq : ‖r₁' - r₂'‖ ^ 2 = ‖r₁ - r₂‖ ^ 2 := by rw [h]
    rw [h1, h2, norm_add_sq_real (ω₁ - ω₂), norm_sub_sq_real (ω₁ - ω₂), inner_smul_right] at hsq
    linarith
  refine ⟨horth, by rw [inner_sub_right] at horth; linarith, ?_⟩
  rw [h1, h2, inner_add_right, inner_sub_right (ω₁ - ω₂) (ω₁ - ω₂), inner_smul_right,
    horth, mul_zero, add_zero, sub_zero]

/-- Differential rigidity (Killing equation) on `E3`: every `C²` displacement field `Δ : E3 → E3`
satisfying `⟪v, DΔ(ω) v⟫ = 0` for all `ω, v` has skew-symmetric first derivative, vanishing second
derivative everywhere, and therefore takes the unique affine cross-product form
`Δ ω = Γ + crossE q ω`. -/
theorem killing_equation_c2_implies_affine_cross {Δ : E3 → E3}
    (hC2 : ContDiff ℝ 2 Δ)
    (hkill : ∀ ω v : E3, ⟪v, fderiv ℝ Δ ω v⟫_ℝ = 0) :
    (∀ ω u v : E3, ⟪u, fderiv ℝ Δ ω v⟫_ℝ + ⟪v, fderiv ℝ Δ ω u⟫_ℝ = 0) ∧
      (∀ ω : E3, fderiv ℝ (fderiv ℝ Δ) ω = 0) ∧
      ∃! p : E3 × E3, ∀ ω : E3, Δ ω = p.1 + crossE p.2 ω := by
  have hskew : ∀ ω u v : E3, ⟪u, fderiv ℝ Δ ω v⟫_ℝ + ⟪v, fderiv ℝ Δ ω u⟫_ℝ = 0 := by
    intro ω u v
    have huv := hkill ω (u + v)
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, hkill ω u, hkill ω v] at huv
    linarith
  have hdiffΔ : Differentiable ℝ Δ := hC2.differentiable (by decide)
  have hdiff' : Differentiable ℝ (fderiv ℝ Δ) :=
    (hC2.fderiv_right (by norm_num)).differentiable_one
  have hsnd_skew : ∀ ω w u v : E3,
      ⟪u, fderiv ℝ (fderiv ℝ Δ) ω w v⟫_ℝ + ⟪v, fderiv ℝ (fderiv ℝ Δ) ω w u⟫_ℝ = 0 := by
    intro ω w u v
    have hcomp : ∀ a b : E3,
        HasFDerivAt (fun x : E3 ↦ ⟪a, fderiv ℝ Δ x b⟫_ℝ)
          ((innerSL ℝ a).comp ((ContinuousLinearMap.apply ℝ E3 b).comp
            (fderiv ℝ (fderiv ℝ Δ) ω))) ω := fun a b ↦
      (innerSL ℝ a).hasFDerivAt.comp ω
        ((ContinuousLinearMap.apply ℝ E3 b).hasFDerivAt.comp ω (hdiff' ω).hasFDerivAt)
    have hsum := (hcomp u v).add (hcomp v u)
    have hfun0 :
        ((fun x : E3 ↦ ⟪u, fderiv ℝ Δ x v⟫_ℝ) + fun x : E3 ↦ ⟪v, fderiv ℝ Δ x u⟫_ℝ) =
          fun _ ↦ 0 := funext fun x ↦ hskew x u v
    rw [hfun0] at hsum
    have hzero := hsum.unique (hasFDerivAt_const (0 : ℝ) ω)
    simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      innerSL_apply_apply] using congrArg (fun L ↦ L w) hzero
  have hsnd_zero : ∀ ω : E3, fderiv ℝ (fderiv ℝ Δ) ω = 0 := by
    intro ω
    have hsymm : ∀ a b : E3, fderiv ℝ (fderiv ℝ Δ) ω a b = fderiv ℝ (fderiv ℝ Δ) ω b a :=
      hC2.contDiffAt.isSymmSndFDerivAt (by simp)
    have hall : ∀ u v w : E3, ⟪w, fderiv ℝ (fderiv ℝ Δ) ω u v⟫_ℝ = 0 := by
      intro u v w
      have e1 := hsnd_skew ω u w v; have e2 := hsnd_skew ω w v u; have e3 := hsnd_skew ω v u w
      rw [hsymm w u, hsymm w v] at e2; rw [hsymm v u] at e3; linarith
    refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
    have hnorm : ‖fderiv ℝ (fderiv ℝ Δ) ω u v‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]; exact hall u v _
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  have hconst_deriv : ∀ ω : E3, fderiv ℝ Δ ω = fderiv ℝ Δ 0 :=
    fun ω ↦ is_const_of_fderiv_eq_zero hdiff' hsnd_zero ω 0
  set L : E3 →L[ℝ] E3 := fderiv ℝ Δ 0
  have hΔ_eq : ∀ ω : E3, Δ ω = Δ 0 + L ω := by
    set g : E3 → E3 := fun ω ↦ Δ ω - Δ 0 - L ω
    have hg_deriv : ∀ ω : E3, HasFDerivAt g 0 ω := fun ω ↦ by
      have h := ((hdiffΔ ω).hasFDerivAt.sub_const (Δ 0)).sub L.hasFDerivAt
      rwa [hconst_deriv ω, sub_self] at h
    intro ω
    have h0 := is_const_of_fderiv_eq_zero (fun x ↦ (hg_deriv x).differentiableAt)
      (fun x ↦ (hg_deriv x).fderiv) ω 0
    simp only [g, map_zero, sub_self] at h0
    calc
      Δ ω = Δ 0 + (Δ ω - Δ 0) := by abel
      _ = Δ 0 + L ω := by rw [sub_eq_zero.mp h0]
  set A : Matrix (Fin 3) (Fin 3) ℝ :=
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis L.toLinearMap
  have hLA : ∀ x : E3, ofE3 (L x) = A *ᵥ ofE3 x := fun x ↦ by
    have h := LinearMap.toMatrix_mulVec_repr (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis L.toLinearMap x
    have hrepr : ∀ y : E3, ⇑((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.repr y) = ofE3 y :=
      fun y ↦ by ext i; simp [EuclideanSpace.basisFun_repr]
    rw [← hrepr (L x), ← hrepr x]; exact h.symm
  have hAdot : ∀ r : Fin 3 → ℝ, r ⬝ᵥ (A *ᵥ r) = 0 := fun r ↦ by
    have h0 := hkill 0 (toE3 r); rwa [inner_eq_dotProduct, hLA, ofE3_toE3] at h0
  set q : E3 := toE3 (Dynamics.skewAxialVec A)
  have hLq : ∀ ω : E3, L ω = crossE q ω := fun ω ↦ ofE3.injective (by
    rw [hLA ω, (skew_symmetric_of_dot_mulVec_eq_zero hAdot).2.1 (ofE3 ω), ofE3_crossE, ofE3_toE3])
  refine ⟨hskew, hsnd_zero, (Δ 0, q), fun ω ↦ by rw [hΔ_eq ω, hLq ω], ?_⟩
  rintro ⟨Γ', q'⟩ h'
  have hΓeq : Γ' = Δ 0 := by simpa [crossE_zero_right] using (h' 0).symm
  have hqeq : q' = q := eq_of_crossE_sub_eq_zero fun u ↦ by
    have h1 := (h' u).symm.trans (by rw [hΔ_eq u, hLq u])
    rw [hΓeq] at h1; rw [crossE_sub_left, sub_eq_zero.mpr (add_left_cancel h1)]
  exact Prod.ext hΓeq hqeq

/-! ### Section 32: Recapitulation -/

private theorem disp_sub_eq_cross_midpoint_sub {f : E3 → E3} {Γ q : E3}
    (hf : ∀ r : E3, f r - r = Γ + crossE q (midpoint ℝ r (f r))) (r₁ r₂ : E3) :
    (f r₁ - r₁) - (f r₂ - r₂) = crossE q (midpoint ℝ r₁ (f r₁) - midpoint ℝ r₂ (f r₂)) := by
  rw [hf r₁, hf r₂, crossE_sub_right]; abel

/-- Constant-projection law of the recapitulation: every displacement `f r - r` has the same
inner product `⟪q, Γ⟫` with the axis vector `q`, so displacement differences are orthogonal
to `q`. -/
theorem recapitulation_const_projection {f : E3 → E3} {Γ q : E3}
    (hf : ∀ r : E3, f r - r = Γ + crossE q (midpoint ℝ r (f r))) :
    (∀ r : E3, ⟪q, f r - r⟫_ℝ = ⟪q, Γ⟫_ℝ) ∧
      (∀ r₁ r₂ : E3, ⟪q, (f r₁ - r₁) - (f r₂ - r₂)⟫_ℝ = 0) := by
  have h1 : ∀ r : E3, ⟪q, f r - r⟫_ℝ = ⟪q, Γ⟫_ℝ := fun r ↦ by
    rw [hf r, inner_add_right, inner_self_crossE, add_zero]
  exact ⟨h1, fun r₁ r₂ ↦ by rw [inner_sub_right, h1 r₁, h1 r₂, sub_self]⟩

/-- Midpoint orthogonality, automatic isometry, and Pythagorean chord decomposition deduced
solely from the midpoint displacement equation `f r - r = Γ + q × midpoint(r, f r)`. -/
theorem recapitulation_isometry_and_midpoint_perp {f : E3 → E3} {Γ q : E3}
    (hf : ∀ r : E3, f r - r = Γ + crossE q (midpoint ℝ r (f r))) (r₁ r₂ : E3) :
    let Δ₁ := f r₁ - r₁
    let Δ₂ := f r₂ - r₂
    let ω₁ := midpoint ℝ r₁ (f r₁)
    let ω₂ := midpoint ℝ r₂ (f r₂)
    ⟪ω₁ - ω₂, Δ₁ - Δ₂⟫_ℝ = 0 ∧
      ‖f r₁ - f r₂‖ = ‖r₁ - r₂‖ ∧
      ‖r₁ - r₂‖ ^ 2 = ‖ω₁ - ω₂‖ ^ 2 + (1 / 4 : ℝ) * ‖Δ₁ - Δ₂‖ ^ 2 := by
  dsimp only
  set Δ₁ := f r₁ - r₁; set Δ₂ := f r₂ - r₂
  set ω₁ := midpoint ℝ r₁ (f r₁); set ω₂ := midpoint ℝ r₂ (f r₂)
  have horth : ⟪ω₁ - ω₂, Δ₁ - Δ₂⟫_ℝ = 0 := by
    rw [disp_sub_eq_cross_midpoint_sub hf r₁ r₂, inner_crossE_self]
  have hpyth : ‖r₁ - r₂‖ ^ 2 = ‖ω₁ - ω₂‖ ^ 2 + (1 / 4 : ℝ) * ‖Δ₁ - Δ₂‖ ^ 2 := by
    rw [sub_eq_midpoint_sub_half r₁ (f r₁) r₂ (f r₂), norm_sub_sq_real (ω₁ - ω₂),
      inner_smul_right, horth, norm_smul, Real.norm_of_nonneg (by norm_num)]
    ring
  have hpyth' : ‖f r₁ - f r₂‖ ^ 2 = ‖ω₁ - ω₂‖ ^ 2 + (1 / 4 : ℝ) * ‖Δ₁ - Δ₂‖ ^ 2 := by
    rw [sub_image_eq_midpoint_add_half r₁ (f r₁) r₂ (f r₂), norm_add_sq_real (ω₁ - ω₂),
      inner_smul_right, horth, norm_smul, Real.norm_of_nonneg (by norm_num)]
    ring
  exact ⟨horth, (norm_eq_iff_norm_sq_eq _ _).mpr (hpyth'.trans hpyth.symm), hpyth⟩

/-- Squared chord length formula expressing `‖Δ₁ - Δ₂‖²` in terms of `‖q‖²` and the squared
component of `ω₁ - ω₂` orthogonal to the unit axis `qu = ‖q‖⁻¹ • q`. -/
theorem recapitulation_chord_norm_sq {f : E3 → E3} {Γ q : E3}
    (hf : ∀ r : E3, f r - r = Γ + crossE q (midpoint ℝ r (f r))) (hq : q ≠ 0) (r₁ r₂ : E3) :
    let qu := ‖q‖⁻¹ • q
    let Δ₁ := f r₁ - r₁
    let Δ₂ := f r₂ - r₂
    let ω₁ := midpoint ℝ r₁ (f r₁)
    let ω₂ := midpoint ℝ r₂ (f r₂)
    ‖Δ₁ - Δ₂‖ ^ 2 = ‖q‖ ^ 2 * (‖ω₁ - ω₂‖ ^ 2 - ⟪ω₁ - ω₂, qu⟫_ℝ ^ 2) := by
  dsimp only
  set qu := ‖q‖⁻¹ • q
  set ω₁ := midpoint ℝ r₁ (f r₁); set ω₂ := midpoint ℝ r₂ (f r₂)
  have hqn : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  have hinner : ⟪q, ω₁ - ω₂⟫_ℝ = ‖q‖ * ⟪ω₁ - ω₂, qu⟫_ℝ := by
    rw [real_inner_comm qu (ω₁ - ω₂), inner_smul_left, conj_trivial]; field_simp [hqn]
  rw [disp_sub_eq_cross_midpoint_sub hf r₁ r₂, norm_crossE_sq, hinner]; ring

/-- Angular displacement law for a line within the solid: the angle `φ` with the unit axis `qu` is
preserved, and the angular displacement `ν` of `r₁ - r₂` satisfies
`sin(ν / 2) = sin φ * sin(θ / 2)` where `‖q‖ = 2 * |tan(θ / 2)|` and `0 < θ < π`. -/
theorem recapitulation_line_angle_formula {f : E3 → E3} {Γ q : E3}
    (hf : ∀ r : E3, f r - r = Γ + crossE q (midpoint ℝ r (f r)))
    {r₁ r₂ : E3} (hr : r₁ ≠ r₂) (hq : q ≠ 0) {θ : ℝ}
    (hθ0 : 0 < θ) (hθpi : θ < Real.pi) (hqnorm : ‖q‖ = 2 * |Real.tan (θ / 2)|) :
    let qu := ‖q‖⁻¹ • q
    ⟪f r₁ - f r₂, qu⟫_ℝ = ⟪r₁ - r₂, qu⟫_ℝ ∧
      Real.sin (InnerProductGeometry.angle (r₁ - r₂) (f r₁ - f r₂) / 2) =
        Real.sin (InnerProductGeometry.angle (r₁ - r₂) qu) * Real.sin (θ / 2) := by
  dsimp only
  set qu := ‖q‖⁻¹ • q; set d := r₁ - r₂; set d' := f r₁ - f r₂
  set Δ₁ := f r₁ - r₁; set Δ₂ := f r₂ - r₂
  set ω₁ := midpoint ℝ r₁ (f r₁); set ω₂ := midpoint ℝ r₂ (f r₂)
  have hqn : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  have hqu_norm : ‖qu‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hqn]
  have hΔqu : ⟪Δ₁ - Δ₂, qu⟫_ℝ = 0 := by
    have h0 := (recapitulation_const_projection hf).2 r₁ r₂
    rw [real_inner_comm, inner_smul_left, conj_trivial, h0, mul_zero]
  have hproj : ⟪d', qu⟫_ℝ = ⟪d, qu⟫_ℝ := by
    rw [show d' = d + (Δ₁ - Δ₂) by simp only [d, d', Δ₁, Δ₂]; abel,
      inner_add_left, hΔqu, add_zero]
  refine ⟨hproj, ?_⟩
  rcases recapitulation_isometry_and_midpoint_perp hf r₁ r₂ with ⟨horth, hiso, hpyth⟩
  have hchord := recapitulation_chord_norm_sq hf hq r₁ r₂
  have hdn : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hr)
  have hd_sub := sub_eq_midpoint_sub_half r₁ (f r₁) r₂ (f r₂)
  have hd_inner : ⟪d, d'⟫_ℝ = ‖ω₁ - ω₂‖ ^ 2 - (1 / 4 : ℝ) * ‖Δ₁ - Δ₂‖ ^ 2 := by
    rw [show d = (ω₁ - ω₂) - (1 / 2 : ℝ) • (Δ₁ - Δ₂) from hd_sub,
      show d' = (ω₁ - ω₂) + (1 / 2 : ℝ) • (Δ₁ - Δ₂) from
        sub_image_eq_midpoint_add_half r₁ (f r₁) r₂ (f r₂),
      inner_sub_left, inner_add_right, inner_add_right, inner_smul_right,
      inner_smul_left, inner_smul_left, inner_smul_right, conj_trivial,
      real_inner_comm (ω₁ - ω₂) (Δ₁ - Δ₂), horth, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
    ring
  have hsin_nu_sq : Real.sin (InnerProductGeometry.angle d d' / 2) ^ 2 =
      (1 / 4 : ℝ) * ‖Δ₁ - Δ₂‖ ^ 2 / ‖d‖ ^ 2 := by
    have hcos2 : Real.cos (InnerProductGeometry.angle d d') =
        1 - 2 * Real.sin (InnerProductGeometry.angle d d' / 2) ^ 2 := by
      have h := Real.cos_two_mul' (InnerProductGeometry.angle d d' / 2)
      rw [mul_div_cancel₀ _ two_ne_zero] at h
      linarith [Real.sin_sq_add_cos_sq (InnerProductGeometry.angle d d' / 2)]
    rw [InnerProductGeometry.cos_angle, hiso] at hcos2
    have hcos_eq : 1 - 2 * Real.sin (InnerProductGeometry.angle d d' / 2) ^ 2 =
        ⟪d, d'⟫_ℝ / ‖d‖ ^ 2 := by simpa [sq] using hcos2.symm
    have h1 : Real.sin (InnerProductGeometry.angle d d' / 2) ^ 2 =
        (‖d‖ ^ 2 - ⟪d, d'⟫_ℝ) / (2 * ‖d‖ ^ 2) := by
      have hden : ‖d‖ ^ 2 ≠ 0 := pow_ne_zero 2 hdn
      field_simp [hden] at hcos_eq ⊢; linarith
    rw [h1, hd_inner, hpyth]; field_simp [hdn]; ring
  have hωqu : ⟪ω₁ - ω₂, qu⟫_ℝ = ⟪d, qu⟫_ℝ := by
    rw [show ω₁ - ω₂ = d + (1 / 2 : ℝ) • (Δ₁ - Δ₂) by rw [show d = _ from hd_sub]; abel,
      inner_add_left, inner_smul_left, conj_trivial, hΔqu, mul_zero, add_zero]
  have hsin_phi_sq : Real.sin (InnerProductGeometry.angle d qu) ^ 2 =
      (‖d‖ ^ 2 - ⟪d, qu⟫_ℝ ^ 2) / ‖d‖ ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq (InnerProductGeometry.angle d qu)
    rw [InnerProductGeometry.cos_angle, hqu_norm, mul_one] at hsc
    field_simp [hdn] at hsc ⊢; linarith
  have htan_pos : 0 < Real.tan (θ / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  have hqnorm' : ‖q‖ = 2 * Real.tan (θ / 2) := by rwa [abs_of_pos htan_pos] at hqnorm
  have hcos_ne : Real.cos (θ / 2) ≠ 0 :=
    ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  have hqsq : ‖q‖ ^ 2 / (4 + ‖q‖ ^ 2) = Real.sin (θ / 2) ^ 2 := by
    rw [hqnorm', Real.tan_eq_sin_div_cos]
    have hc2 : Real.cos (θ / 2) ^ 2 = 1 - Real.sin (θ / 2) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    have hden : 4 + (2 * (Real.sin (θ / 2) / Real.cos (θ / 2))) ^ 2 ≠ 0 := by positivity
    field_simp [hcos_ne, hden]; linear_combination -4 * Real.sin (θ / 2) ^ 2 * hc2
  have hchord_perp : (1 / 4 : ℝ) * ‖Δ₁ - Δ₂‖ ^ 2 =
      Real.sin (θ / 2) ^ 2 * (‖d‖ ^ 2 - ⟪d, qu⟫_ℝ ^ 2) := by
    dsimp only at hchord
    change ‖Δ₁ - Δ₂‖ ^ 2 = ‖q‖ ^ 2 * (‖ω₁ - ω₂‖ ^ 2 - ⟪ω₁ - ω₂, qu⟫_ℝ ^ 2) at hchord
    change ‖d‖ ^ 2 = ‖ω₁ - ω₂‖ ^ 2 + (1 / 4 : ℝ) * ‖Δ₁ - Δ₂‖ ^ 2 at hpyth
    rw [hωqu] at hchord
    have h1 : (4 + ‖q‖ ^ 2) * ((1 / 4 : ℝ) * ‖Δ₁ - Δ₂‖ ^ 2) =
        ‖q‖ ^ 2 * (‖d‖ ^ 2 - ⟪d, qu⟫_ℝ ^ 2) := by
      linear_combination hchord - ‖q‖ ^ 2 * hpyth
    have hden : 4 + ‖q‖ ^ 2 ≠ 0 := by positivity
    rw [← hqsq]; field_simp [hden]; linarith only [h1]
  have hsq_eq : Real.sin (InnerProductGeometry.angle d d' / 2) ^ 2 =
      (Real.sin (InnerProductGeometry.angle d qu) * Real.sin (θ / 2)) ^ 2 := by
    rw [hsin_nu_sq, hchord_perp, mul_pow, hsin_phi_sq]; ring
  have hnn1 : 0 ≤ Real.sin (InnerProductGeometry.angle d d' / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [InnerProductGeometry.angle_nonneg d d'])
      (by linarith [InnerProductGeometry.angle_le_pi d d'])
  have hnn2 : 0 ≤ Real.sin (InnerProductGeometry.angle d qu) * Real.sin (θ / 2) :=
    mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
        (InnerProductGeometry.angle_nonneg d qu) (InnerProductGeometry.angle_le_pi d qu))
      (le_of_lt (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)))
  nlinarith only [hsq_eq, hnn1, hnn2]

/-- Central axis characterization in the recapitulation: for `q ≠ 0`, `qu = ‖q‖⁻¹ • q` is a unit
axis vector, `t = ⟪qu, Γ⟫` is the common axial projection, and a point `r` glides along the axis
(`f r - r = t • qu`) if and only if it satisfies `Γ + crossE q r = t • qu`. -/
theorem recapitulation_central_axis {f : E3 → E3} {Γ q : E3}
    (hf : ∀ r : E3, f r - r = Γ + crossE q (midpoint ℝ r (f r))) (hq : q ≠ 0) (r : E3) :
    let qu := ‖q‖⁻¹ • q
    let t := ⟪qu, Γ⟫_ℝ
    ‖qu‖ = 1 ∧ (f r - r = t • qu ↔ Γ + crossE q r = t • qu) := by
  dsimp only
  set qu := ‖q‖⁻¹ • q; set t := ⟪qu, Γ⟫_ℝ
  refine ⟨by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq)], ?_⟩
  have hqcross : crossE q (t • qu) = 0 := by
    simp only [qu, smul_smul, crossE_smul_right, crossE_self, smul_zero]
  have hfr : f r - r = (Γ + crossE q r) + (1 / 2 : ℝ) • crossE q (f r - r) := by
    have h := hf r
    rw [show midpoint ℝ r (f r) = r + (1 / 2 : ℝ) • (f r - r) by
        rw [midpoint_eq_smul_add, invOf_eq_inv]; module,
      crossE_add_right, crossE_smul_right] at h
    exact h.trans (by abel)
  refine ⟨fun h ↦ by rw [h, hqcross, smul_zero, add_zero] at hfr; exact hfr.symm, fun h ↦ ?_⟩
  set u := (f r - r) - t • qu
  have hu : u = (1 / 2 : ℝ) • crossE q u := by
    have h2 : crossE q (f r - r) = crossE q u := by
      rw [show f r - r = u + t • qu by simp only [u]; abel, crossE_add_right, hqcross, add_zero]
    rw [h, h2] at hfr; exact sub_eq_of_eq_add' hfr
  have hnorm : ‖u‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]; conv_lhs => rhs; rw [hu]
    rw [inner_smul_right, inner_crossE_self, mul_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))

end Papers.arxiv_2211_07787
