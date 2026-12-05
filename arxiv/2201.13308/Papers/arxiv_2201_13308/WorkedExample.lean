module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marina S. Apanovich, Alexander P. Lyapin,
   Konstantin V. Shadrin, "Solving the Cauchy problem for a three-dimensional difference
   equation in a parallelepiped", arXiv:2201.13308v1, https://arxiv.org/abs/2201.13308v1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_13308.BlockToeplitzSolver

import Mathlib.Basic.Real.Basic

/-!
# Worked Three-Dimensional Example and Algorithm Verification

This module formalizes the concrete worked example from Section 4 (lines 357–583) of Marina S.
Apanovich, Alexander P. Lyapin, and Konstantin V. Shadrin, *Solving the Cauchy problem for a
three-dimensional difference equation in a parallelepiped* (`arXiv:2201.13308v1`), together with
exact rational solutions on layers `z = 1, 2, 3, 4` and compiling counterexamples documenting the
discrepancies recorded in `README.md#formalization-notes`:

1. **Section 4 operator, initial data, coordinates, and solvability**:
   - Coefficient array `DifferenceOperator.exampleCoeff` (`b_x = 2`, `b_y = 2`, `m = 1`,
     `c_{111} = 80`) and initial data `DifferenceOperator.exampleInit` on `B_x = 4`, `B_y = 3`,
     `z ∈ {0, 1, 2, 3, 4}` with `β₀ = (1, 1, 1)` and query point `A = (2, 1, 4)`.
   - Verification of coordinate conversion (`β₀ ↦ (2, 2, 2)`, `A ↦ (2, 3, 5)`), strict top-layer
     diagonal dominance (`38 < 80`), and exact match of the `6 × 6` block-Toeplitz matrix
     `blockToeplitz3D` with blocks `T₋₁`, `T₀`, `T₁` from Equations (21)–(22).
2. **Exact Cauchy solution on layers `z = 1, 2, 3, 4`**:
   - Exact rational interior solutions `exampleExactLayer1`, `exampleExactLayer2`,
     `exampleExactLayer3`, `exampleExactLayer4` proved equal to `solveCauchy3D` on every interior
     point of layers `z = 1, 2, 3, 4`, with decimal enclosures including
     `f(2, 1, 4) = -16227913257416858626652709175 / 37200906988900807892470537284 ≈ -0.4362` and
     `f(1, 2, 4) ≈ -1.4509`.
3. **Compiling counterexamples for `README.md#formalization-notes`**:
   - **Loop-ordering mismatch in Section 4 & Section 5**: proof that the printed values `F₁` of
     Section 4, Equation (23) (lines 535–540) do **not** satisfy the difference equation
     `P(δ₁, δ₂, δ₃) f(x, y, 0) = 0` (`example_printed_layer1_not_solution`), whereas solving
     `T *ᵥ u = b_col` with `b_col` obtained by transposing `layerRhs3D` to column-major `(x, y)`
     order (Section 5, lines 725–741) reproduces the printed `F₁` rounded to 4 decimal places
     (`example_transposed_rhs_reproduces_printed_layer1`).
   - **Block dimension `p = size(Q, 2)` vs `n_x = B_x - b_x + 1` in Section 5**:
     for `B_x = 5`, `B_y = 3`, `b_x = 2`, `b_y = 2` with a valid diagonally dominant operator
     (`b_x < B_x`, `b_y < B_y`, `IsTopLayerDiagDominant3D`), the true block size is
     `n_x = 4 ≠ 3 = b_x + 1`, and `sizeTblock = 8` is not divisible by `size(Q, 2) = 3`
     (`erratum_section5_block_size_counterexample`).
   - **Strict vs non-strict rejection guard in Section 5, line 604**:
     under the standing hypothesis `c_{xβ, yβ, m} ≠ 0`, when equality holds
     `‖c_{1,1,1}‖ = 1 = ∑_{p ≠ (1,1)} ‖c_{p,1}‖` (e.g. `c_{1,1,1} = c_{0,1,1} = 1`), line 604's
     `<` guard fails to trigger (`¬ (1 < 1)`), yet Equation (10) fails, contradicting Section 3
     (line 348); at the same time `blockToeplitz3D` remains invertible via Taussky's theorem
     (`erratum_section5_strict_dom_guard_counterexample`).

## Main declarations

- `DifferenceOperator.exampleCoeff`, `DifferenceOperator.exampleInit`,
  `DifferenceOperator.example_cartesianToMatrix_beta`,
  `DifferenceOperator.example_cartesianToMatrix_A`,
  `DifferenceOperator.example_isTopLayerDiagDominant3D`,
  `DifferenceOperator.example_blockToeplitz3D_eq`.
- `DifferenceOperator.example_exact_layer1`, `DifferenceOperator.example_exact_layer2`,
  `DifferenceOperator.example_exact_layer3`, `DifferenceOperator.example_exact_layer4`,
  `DifferenceOperator.example_exact_A_value`, `DifferenceOperator.example_exact_A_approx`.
- `DifferenceOperator.example_printed_layer1_not_solution`,
  `DifferenceOperator.exampleColMajorIdx`,
  `DifferenceOperator.example_transposed_rhs_reproduces_printed_layer1`,
  `DifferenceOperator.erratum_section5_block_size_counterexample`,
  `DifferenceOperator.erratum_section5_strict_dom_guard_counterexample`.

## Source correspondence

`sn-article.tex` (`arXiv:2201.13308v1`, Sections 4–5):
- Section 4, Equations (17)–(19) and Equations (21)–(27) (lines 357–583):
  `DifferenceOperator.exampleCoeff`, `DifferenceOperator.exampleInit`,
  `DifferenceOperator.example_isTopLayerDiagDominant3D`,
  `DifferenceOperator.example_blockToeplitz3D_eq`,
  `DifferenceOperator.example_exact_layer1`–`DifferenceOperator.example_exact_layer4`,
  `DifferenceOperator.example_exact_A_value`.
- Section 5, lines 603–651, 725–741: `DifferenceOperator.example_printed_layer1_not_solution`,
  `DifferenceOperator.example_transposed_rhs_reproduces_printed_layer1`,
  `DifferenceOperator.erratum_section5_block_size_counterexample`,
  `DifferenceOperator.erratum_section5_strict_dom_guard_counterexample`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2201_13308

namespace DifferenceOperator

/-! ### Section 4 operator, initial data, and block-Toeplitz matrix -/

section WorkedExample

/-- Coefficient array `c_{ix, iy, j}` of the Section 4 polynomial difference operator
(Equation (17); `b_x = 2`, `b_y = 2`, `m = 1`, `c_{111} = 80`), over any ring `K`. -/
def exampleCoeff {K : Type*} [Ring K] (ix iy j : ℕ) : K :=
  match j with
  | 0 => match iy, ix with
    | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 3
    | 1, 0 => 4 | 1, 1 => 5 | 1, 2 => 6
    | 2, 0 => 1 | 2, 1 => 2 | 2, 2 => 3
    | _, _ => 0
  | 1 => match iy, ix with
    | 0, 0 => 3 | 0, 1 => 4 | 0, 2 => 5
    | 1, 0 => 6 | 1, 1 => 80 | 1, 2 => 8
    | 2, 0 => 3 | 2, 1 => 4 | 2, 2 => 5
    | _, _ => 0
  | _ => 0

/-- Initial data `φ(x, y, z)` of the Section 4 worked example (Equation (19), lines 441–483),
for `B_x = 4`, `B_y = 3`, `z ∈ {0, 1, 2, 3, 4}` (with `0` outside the listed boundary entries),
over any ring `K`. -/
def exampleInit {K : Type*} [Ring K] (x y z : ℕ) : K :=
  match z with
  | 0 => match y, x with
    | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 3 | 0, 3 => 4 | 0, 4 => 5
    | 1, 0 => 4 | 1, 1 => 5 | 1, 2 => 6 | 1, 3 => 1 | 1, 4 => 3
    | 2, 0 => 1 | 2, 1 => 2 | 2, 2 => 3 | 2, 3 => 8 | 2, 4 => 4
    | 3, 0 => 1 | 3, 1 => 2 | 3, 2 => 3 | 3, 3 => 4 | 3, 4 => 6
    | _, _ => 0
  | 1 => match y, x with
    | 0, 0 => 3 | 0, 1 => 4 | 0, 2 => 5 | 0, 3 => 7 | 0, 4 => 6
    | 1, 0 => 6 | 1, 4 => 8
    | 2, 0 => 3 | 2, 4 => 4
    | 3, 0 => 6 | 3, 1 => 5 | 3, 2 => 3 | 3, 3 => 2 | 3, 4 => 3
    | _, _ => 0
  | 2 => match y, x with
    | 0, 0 => 3 | 0, 1 => 4 | 0, 2 => 5 | 0, 3 => 7 | 0, 4 => 6
    | 1, 0 => 5 | 1, 4 => 2
    | 2, 0 => 3 | 2, 4 => 4
    | 3, 0 => 6 | 3, 1 => 8 | 3, 2 => 1 | 3, 3 => 4 | 3, 4 => 3
    | _, _ => 0
  | 3 => match y, x with
    | 0, 0 => 3 | 0, 1 => 4 | 0, 2 => 5 | 0, 3 => 7 | 0, 4 => 6
    | 1, 0 => 6 | 1, 4 => 1
    | 2, 0 => 3 | 2, 4 => 4
    | 3, 0 => 6 | 3, 1 => 6 | 3, 2 => 7 | 3, 3 => 1 | 3, 4 => 4
    | _, _ => 0
  | 4 => match y, x with
    | 0, 0 => 3 | 0, 1 => 4 | 0, 2 => 5 | 0, 3 => 7 | 0, 4 => 6
    | 1, 0 => 3 | 1, 4 => 8
    | 2, 0 => 3 | 2, 4 => 4
    | 3, 0 => 6 | 3, 1 => 2 | 3, 2 => 6 | 3, 3 => 7 | 3, 4 => 3
    | _, _ => 0
  | _ => 0

/-- Cartesian-to-matrix coordinate conversion of `β₀ = (1, 1, 1)` gives `(2, 2, 2)`
(Section 4, item 1, line 496). -/
theorem example_cartesianToMatrix_beta :
    cartesianToMatrix (1, 1, 1) = (2, 2, 2) := rfl

/-- Cartesian-to-matrix coordinate conversion of `A = (2, 1, 4)` gives `(2, 3, 5)`
(Section 4, item 1, line 496). -/
theorem example_cartesianToMatrix_A :
    cartesianToMatrix (2, 1, 4) = (2, 3, 5) := rfl

/-- Off-pivot top-layer norm sum for the Section 4 operator equals `38` (item 2, line 497). -/
theorem example_offPivot_sum_eq :
    ∑ p ∈ (Finset.Iic 2 ×ˢ Finset.Iic 2).erase (1, 1),
      ‖(exampleCoeff (K := ℝ) p.1 p.2 1)‖ = 38 := by
  have hmem : (1, 1) ∈ Finset.Iic 2 ×ˢ Finset.Iic 2 := by simp
  have hadd := Finset.add_sum_erase (Finset.Iic 2 ×ˢ Finset.Iic 2)
    (fun p : ℕ × ℕ ↦ ‖(exampleCoeff (K := ℝ) p.1 p.2 1)‖) hmem
  have htot :
      ∑ p ∈ Finset.Iic 2 ×ˢ Finset.Iic 2, ‖(exampleCoeff (K := ℝ) p.1 p.2 1)‖ = 118 := by
    have hIic : Finset.Iic 2 = Finset.range 3 := by decide
    rw [Finset.sum_product, hIic]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [exampleCoeff]
  have hpiv : ‖(exampleCoeff (K := ℝ) 1 1 1)‖ = 80 := by norm_num [exampleCoeff]
  linarith

/-- Solvability check (Section 4, item 2, line 497): `38 < 80`, so `exampleCoeff` satisfies
Apanovich's strict diagonal dominance condition `IsTopLayerDiagDominant3D`. -/
theorem example_isTopLayerDiagDominant3D :
    IsTopLayerDiagDominant3D 2 2 1 1 1 (exampleCoeff (K := ℝ)) := by
  rw [isTopLayerDiagDominant3D_iff, example_offPivot_sum_eq]
  norm_num [exampleCoeff]

/-- Explicit `3 × 3` off-diagonal Toeplitz block `T₋₁ = T₁` from Section 4, Equation (22). -/
def exampleT1 {K : Type*} [Ring K] : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 4 | 0, 1 => 5 | 0, 2 => 0
    | 1, 0 => 3 | 1, 1 => 4 | 1, 2 => 5
    | 2, 0 => 0 | 2, 1 => 3 | 2, 2 => 4
    | _, _ => 0

/-- Explicit `3 × 3` diagonal Toeplitz block `T₀` from Section 4, Equation (22). -/
def exampleT0 {K : Type*} [Ring K] : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 80 | 0, 1 => 8  | 0, 2 => 0
    | 1, 0 => 6  | 1, 1 => 80 | 1, 2 => 8
    | 2, 0 => 0  | 2, 1 => 6  | 2, 2 => 80
    | _, _ => 0

/-- The Toeplitz blocks of `blockToeplitz3D` for the Section 4 operator match `T₋₁`, `T₀`, `T₁`
from Section 4, Equations (21)–(22). -/
theorem example_toeplitzBlocks_eq {K : Type*} [Ring K] :
    toeplitzBlock3D 2 2 1 1 1 (exampleCoeff (K := K)) 3 (-1) = exampleT1 ∧
    toeplitzBlock3D 2 2 1 1 1 (exampleCoeff (K := K)) 3 0 = exampleT0 ∧
    toeplitzBlock3D 2 2 1 1 1 (exampleCoeff (K := K)) 3 1 = exampleT1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [toeplitzBlock3D_apply, topLayerCoeffOffset_def, exampleCoeff, exampleT0, exampleT1]

/-- Exact block-Toeplitz matrix `T` of the Section 4 system on `Fin 2 × Fin 3` equals
`[[T₀, T₁], [T₋₁, T₀]]` (Equations (21)–(22)). -/
theorem example_blockToeplitz3D_eq {K : Type*} [Ring K] (ry cy : Fin 2) (rx cx : Fin 3) :
    blockToeplitz3D 2 2 1 1 1 (exampleCoeff (K := K)) 2 3 (ry, rx) (cy, cx) =
      if ry = cy then exampleT0 rx cx else exampleT1 rx cx := by
  fin_cases ry <;> fin_cases cy <;> fin_cases rx <;> fin_cases cx <;>
    simp [blockToeplitz3D_apply, topLayerCoeffOffset_def, exampleCoeff, exampleT0, exampleT1]

/-! ### Exact Cauchy solution on layers `z = 1, 2, 3, 4` of the Section 4 example -/

/-- Helper characterizing `u = T⁻¹ *ᵥ b` via `T *ᵥ u = b` for the Section 4 system. -/
private theorem example_solve_eq_of_mulVec {u b : Fin 2 × Fin 3 → ℝ}
    (h : blockToeplitz3D 2 2 1 1 1 (exampleCoeff (K := ℝ)) 2 3 *ᵥ u = b) :
    (blockToeplitz3D 2 2 1 1 1 (exampleCoeff (K := ℝ)) 2 3)⁻¹ *ᵥ b = u := by
  have hdet : IsUnit (blockToeplitz3D 2 2 1 1 1 (exampleCoeff (K := ℝ)) 2 3).det :=
    (blockToeplitz3D_det_ne_zero (by omega) (by omega) example_isTopLayerDiagDominant3D 2 3).isUnit
  rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Exact rational interior solution vector on layer `z = 1` of the Section 4 Cauchy problem,
indexed by `(ry, rx) : Fin 2 × Fin 3` corresponding to `(x, y) = (1 + rx, 1 + ry)`. -/
noncomputable def exampleExactLayer1 : Fin 2 × Fin 3 → ℝ
  | (⟨0, _⟩, ⟨0, _⟩) => -68862093385 / 31346298648
  | (⟨0, _⟩, ⟨1, _⟩) => -28340135 / 19640538
  | (⟨0, _⟩, ⟨2, _⟩) => -3465891637 / 1160974024
  | (⟨1, _⟩, ⟨0, _⟩) => -55648322815 / 31346298648
  | (⟨1, _⟩, ⟨1, _⟩) => -22036607 / 19640538
  | (⟨1, _⟩, ⟨2, _⟩) => -2945940779 / 1160974024

/-- Exact rational interior solution vector on layer `z = 2` of the Section 4 Cauchy problem. -/
noncomputable def exampleExactLayer2 : Fin 2 × Fin 3 → ℝ
  | (⟨0, _⟩, ⟨0, _⟩) => -31869012344346383833 / 23395010450704919712
  | (⟨0, _⟩, ⟨1, _⟩) => -50906080535651 / 192875366464722
  | (⟨0, _⟩, ⟨2, _⟩) => -801178561714833017 / 371349372233411424
  | (⟨1, _⟩, ⟨0, _⟩) => -29541172243140321103 / 23395010450704919712
  | (⟨1, _⟩, ⟨1, _⟩) => 26914111842691 / 192875366464722
  | (⟨1, _⟩, ⟨2, _⟩) => -495874792297296431 / 371349372233411424

/-- Exact rational interior solution vector on layer `z = 3` of the Section 4 Cauchy problem. -/
noncomputable def exampleExactLayer3 : Fin 2 × Fin 3 → ℝ
  | (⟨0, _⟩, ⟨0, _⟩) => -26531700069170014405480330609 / 17460642487163749890838432128
  | (⟨0, _⟩, ⟨1, _⟩) => -1969969075269330925393 / 3788175964314298100436
  | (⟨0, _⟩, ⟨2, _⟩) => -3357050914908322878120470663 / 1940071387462638876759825792
  | (⟨1, _⟩, ⟨0, _⟩) => -29627543382424090314208142791 / 17460642487163749890838432128
  | (⟨1, _⟩, ⟨1, _⟩) => -749943893922466582483 / 3788175964314298100436
  | (⟨1, _⟩, ⟨2, _⟩) => -2658702998710271926551116129 / 1940071387462638876759825792

/-- Exact rational interior solution vector on layer `z = 4` of the Section 4 Cauchy problem. -/
noncomputable def exampleExactLayer4 : Fin 2 × Fin 3 → ℝ
  | (⟨0, _⟩, ⟨0, _⟩) =>
      -17038156246899720236086385403732126913 / 13031583666395057394233306966675384832
  | (⟨0, _⟩, ⟨1, _⟩) =>
      -16227913257416858626652709175 / 37200906988900807892470537284
  | (⟨0, _⟩, ⟨2, _⟩) =>
      -3384902815501535961819624833197461527 / 1447953740710561932692589662963931648
  | (⟨1, _⟩, ⟨0, _⟩) =>
      -18907113057022961151255394856645306407 / 13031583666395057394233306966675384832
  | (⟨1, _⟩, ⟨1, _⟩) =>
      -10456116392126604521470108723 / 37200906988900807892470537284
  | (⟨1, _⟩, ⟨2, _⟩) =>
      -2842139642109432234394695216759991649 / 1447953740710561932692589662963931648

/-- Abbreviation for the exact unique Cauchy solution of the Section 4 worked example. -/
noncomputable def exampleExactSol : ℕ → ℕ → ℕ → ℝ :=
  solveCauchy3D 4 3 2 2 1 1 1 exampleCoeff (fun _ _ _ ↦ 0) exampleInit

/-- Helper evaluating `sliceOp3D 2 2 exampleCoeff j f rx ry z` as an explicit 9-term sum. -/
private theorem example_sliceOp3D_expand (j : ℕ) (f : ℕ → ℕ → ℕ → ℝ) (rx ry z : ℕ) :
    sliceOp3D 2 2 exampleCoeff j f rx ry z =
      (exampleCoeff 0 0 j * f rx ry z + exampleCoeff 1 0 j * f (rx + 1) ry z +
        exampleCoeff 2 0 j * f (rx + 2) ry z) +
      (exampleCoeff 0 1 j * f rx (ry + 1) z + exampleCoeff 1 1 j * f (rx + 1) (ry + 1) z +
        exampleCoeff 2 1 j * f (rx + 2) (ry + 1) z) +
      (exampleCoeff 0 2 j * f rx (ry + 2) z + exampleCoeff 1 2 j * f (rx + 1) (ry + 2) z +
        exampleCoeff 2 2 j * f (rx + 2) (ry + 2) z) := by
  have hIic : Finset.Iic 2 = Finset.range 3 := by decide
  simp only [sliceOp3D_def, hIic, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.add_zero]

/-- Helper evaluating `(T *ᵥ u) r` for the Section 4 `6 × 6` block-Toeplitz matrix `T`. -/
private theorem example_T_mulVec_expand (u : Fin 2 × Fin 3 → ℝ) (r : Fin 2 × Fin 3) :
    (blockToeplitz3D 2 2 1 1 1 (exampleCoeff (K := ℝ)) 2 3 *ᵥ u) r =
      ∑ cy : Fin 2, ∑ cx : Fin 3,
        (if r.1 = cy then exampleT0 r.2 cx else exampleT1 r.2 cx) * u (cy, cx) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun cy _ ↦ Finset.sum_congr rfl fun cx _ ↦ ?_
  rw [example_blockToeplitz3D_eq]

/-- Helper evaluating `exampleExactSol x y 0 = exampleInit x y 0`. -/
private theorem exampleExactSol_layer0 (x y : ℕ) :
    exampleExactSol x y 0 = exampleInit x y 0 :=
  solveCauchy3D_of_lt _ _ _ (by omega)

/-- Shared layer-verification helper reducing `exampleExactSol ... (z + 1) = v` to `T *ᵥ v = b`. -/
private theorem exampleExactSol_interior_eq_of_mulVec (z : ℕ) (v : Fin 2 × Fin 3 → ℝ)
    (hmul :
      blockToeplitz3D 2 2 1 1 1 (exampleCoeff (K := ℝ)) 2 3 *ᵥ v =
        layerRhs3D 4 3 2 2 1 1 1 exampleCoeff (fun _ _ _ ↦ 0) exampleInit exampleExactSol z)
    (cIdx : Fin 2 × Fin 3) :
    exampleExactSol (1 + cIdx.2.1) (1 + cIdx.1.1) (z + 1) = v cIdx := by
  have hint :
      solveCauchy3D 4 3 2 2 1 1 1 exampleCoeff (fun _ _ _ ↦ 0) exampleInit
          (1 + cIdx.2.1) (1 + cIdx.1.1) (z + 1) =
        ((blockToeplitz3D 2 2 1 1 1 (exampleCoeff (K := ℝ)) 2 3)⁻¹ *ᵥ
          layerRhs3D 4 3 2 2 1 1 1 exampleCoeff (fun _ _ _ ↦ 0) exampleInit
            (solveCauchy3D 4 3 2 2 1 1 1 exampleCoeff (fun _ _ _ ↦ 0) exampleInit) z) cIdx :=
    solveCauchy3D_interior_eq_inv_mulVec (Bx := 4) (By := 3) (bx := 2) (by_ := 2) (m := 1)
      (xβ := 1) (yβ := 1) (by omega) (by omega) exampleCoeff (fun _ _ _ ↦ 0) exampleInit z cIdx
  rw [exampleExactSol, hint]
  exact congrFun (example_solve_eq_of_mulVec hmul) cIdx

/-- Pointwise layer verification helper normalizing `z + 0` to `z` before arithmetic check. -/
private theorem exampleExactSol_layer_eq_of_pointwise (z : ℕ) (v : Fin 2 × Fin 3 → ℝ)
    (h : ∀ (ry : Fin 2) (rx : Fin 3),
      (∑ cy : Fin 2, ∑ cx : Fin 3,
        (if ry = cy then exampleT0 rx cx else exampleT1 rx cx) * v (cy, cx)) =
      0 - sliceOp3D 2 2 exampleCoeff 0 exampleExactSol rx.1 ry.1 z -
        sliceOp3D 2 2 exampleCoeff 1 (boundaryMask3D 4 3 2 2 1 1 exampleInit)
          rx.1 ry.1 (z + 1))
    (cIdx : Fin 2 × Fin 3) :
    exampleExactSol (1 + cIdx.2.1) (1 + cIdx.1.1) (z + 1) = v cIdx := by
  refine exampleExactSol_interior_eq_of_mulVec z v ?_ cIdx
  funext ⟨ry, rx⟩
  rw [example_T_mulVec_expand, layerRhs3D_apply, Finset.sum_range_one]
  simpa only [Nat.add_zero] using h ry rx

/-- Shared pointwise evaluation helper for `exampleExactSol` on layer `z` given interior vector
`v`. -/
private theorem exampleExactSol_eval_eq_of_layer (z : ℕ) (v : Fin 2 × Fin 3 → ℝ)
    (hlayer : ∀ cIdx : Fin 2 × Fin 3,
      exampleExactSol (1 + cIdx.2.1) (1 + cIdx.1.1) z = v cIdx) (x y : ℕ) :
    exampleExactSol x y z =
      if isInteriorXY 4 3 2 2 1 1 x y then
        if hlt : y - 1 < 2 ∧ x - 1 < 3 then
          v (⟨y - 1, hlt.1⟩, ⟨x - 1, hlt.2⟩)
        else 0
      else exampleInit x y z := by
  by_cases hint : isInteriorXY 4 3 2 2 1 1 x y
  · have hlt : y - 1 < 2 ∧ x - 1 < 3 := by
      rw [isInteriorXY_iff] at hint
      omega
    have hx : 1 + (x - 1) = x := by rw [isInteriorXY_iff] at hint; omega
    have hy : 1 + (y - 1) = y := by rw [isInteriorXY_iff] at hint; omega
    have hpt := hlayer (⟨y - 1, hlt.1⟩, ⟨x - 1, hlt.2⟩)
    simp only [hx, hy] at hpt
    simp [hint, hlt, hpt]
  · simp [hint, exampleExactSol, solveCauchy3D_of_not_interiorXY _ _ _ hint]

/-- Exact verification of layer `z = 1` of the Section 4 Cauchy solution:
`exampleExactSol (1 + cx) (1 + cy) 1 = exampleExactLayer1 (cy, cx)`. -/
theorem example_exact_layer1 (cIdx : Fin 2 × Fin 3) :
    exampleExactSol (1 + cIdx.2.1) (1 + cIdx.1.1) 1 = exampleExactLayer1 cIdx := by
  refine exampleExactSol_layer_eq_of_pointwise 0 exampleExactLayer1 (fun ry rx ↦ ?_) cIdx
  fin_cases ry <;> fin_cases rx <;>
  · simp only [Fin.sum_univ_two, Fin.sum_univ_three, example_sliceOp3D_expand,
      exampleExactSol_layer0, boundaryMask3D_def, isInteriorXY_iff]
    norm_num [exampleT0, exampleT1, exampleExactLayer1, exampleCoeff, exampleInit]

/-- Evaluation of `exampleExactSol` at arbitrary `(x, y)` on layer `z = 1`. -/
private theorem exampleExactSol_layer1_eval (x y : ℕ) :
    exampleExactSol x y 1 =
      if isInteriorXY 4 3 2 2 1 1 x y then
        if hlt : y - 1 < 2 ∧ x - 1 < 3 then
          exampleExactLayer1 (⟨y - 1, hlt.1⟩, ⟨x - 1, hlt.2⟩)
        else 0
      else exampleInit x y 1 :=
  exampleExactSol_eval_eq_of_layer 1 exampleExactLayer1 example_exact_layer1 x y

/-- Exact verification of layer `z = 2` of the Section 4 Cauchy solution:
`exampleExactSol (1 + cx) (1 + cy) 2 = exampleExactLayer2 (cy, cx)`. -/
theorem example_exact_layer2 (cIdx : Fin 2 × Fin 3) :
    exampleExactSol (1 + cIdx.2.1) (1 + cIdx.1.1) 2 = exampleExactLayer2 cIdx := by
  refine exampleExactSol_layer_eq_of_pointwise 1 exampleExactLayer2 (fun ry rx ↦ ?_) cIdx
  fin_cases ry <;> fin_cases rx <;>
  · simp only [Fin.sum_univ_two, Fin.sum_univ_three, example_sliceOp3D_expand,
      exampleExactSol_layer1_eval, boundaryMask3D_def, isInteriorXY_iff]
    norm_num [exampleT0, exampleT1, exampleExactLayer2, exampleExactLayer1, exampleCoeff,
      exampleInit]

/-- Evaluation of `exampleExactSol` at arbitrary `(x, y)` on layer `z = 2`. -/
private theorem exampleExactSol_layer2_eval (x y : ℕ) :
    exampleExactSol x y 2 =
      if isInteriorXY 4 3 2 2 1 1 x y then
        if hlt : y - 1 < 2 ∧ x - 1 < 3 then
          exampleExactLayer2 (⟨y - 1, hlt.1⟩, ⟨x - 1, hlt.2⟩)
        else 0
      else exampleInit x y 2 :=
  exampleExactSol_eval_eq_of_layer 2 exampleExactLayer2 example_exact_layer2 x y

/-- Exact verification of layer `z = 3` of the Section 4 Cauchy solution:
`exampleExactSol (1 + cx) (1 + cy) 3 = exampleExactLayer3 (cy, cx)`. -/
theorem example_exact_layer3 (cIdx : Fin 2 × Fin 3) :
    exampleExactSol (1 + cIdx.2.1) (1 + cIdx.1.1) 3 = exampleExactLayer3 cIdx := by
  refine exampleExactSol_layer_eq_of_pointwise 2 exampleExactLayer3 (fun ry rx ↦ ?_) cIdx
  fin_cases ry <;> fin_cases rx <;>
  · simp only [Fin.sum_univ_two, Fin.sum_univ_three, example_sliceOp3D_expand,
      exampleExactSol_layer2_eval, boundaryMask3D_def, isInteriorXY_iff]
    norm_num [exampleT0, exampleT1, exampleExactLayer3, exampleExactLayer2, exampleCoeff,
      exampleInit]

/-- Evaluation of `exampleExactSol` at arbitrary `(x, y)` on layer `z = 3`. -/
private theorem exampleExactSol_layer3_eval (x y : ℕ) :
    exampleExactSol x y 3 =
      if isInteriorXY 4 3 2 2 1 1 x y then
        if hlt : y - 1 < 2 ∧ x - 1 < 3 then
          exampleExactLayer3 (⟨y - 1, hlt.1⟩, ⟨x - 1, hlt.2⟩)
        else 0
      else exampleInit x y 3 :=
  exampleExactSol_eval_eq_of_layer 3 exampleExactLayer3 example_exact_layer3 x y

/-- Exact verification of layer `z = 4` of the Section 4 Cauchy solution:
`exampleExactSol (1 + cx) (1 + cy) 4 = exampleExactLayer4 (cy, cx)`. -/
theorem example_exact_layer4 (cIdx : Fin 2 × Fin 3) :
    exampleExactSol (1 + cIdx.2.1) (1 + cIdx.1.1) 4 = exampleExactLayer4 cIdx := by
  refine exampleExactSol_layer_eq_of_pointwise 3 exampleExactLayer4 (fun ry rx ↦ ?_) cIdx
  fin_cases ry <;> fin_cases rx <;>
  · simp only [Fin.sum_univ_two, Fin.sum_univ_three, example_sliceOp3D_expand,
      exampleExactSol_layer3_eval, boundaryMask3D_def, isInteriorXY_iff]
    norm_num [exampleT0, exampleT1, exampleExactLayer4, exampleExactLayer3, exampleCoeff,
      exampleInit]

/-- Exact rational value at the target point `A = (2, 1, 4)` of the Section 4 Cauchy problem. -/
theorem example_exact_A_value :
    exampleExactSol 2 1 4 =
      -16227913257416858626652709175 / 37200906988900807892470537284 := by
  exact example_exact_layer4 (⟨0, by omega⟩, ⟨1, by omega⟩)

/-- Four-decimal-place enclosure of the exact value `f(2, 1, 4) ≈ -0.4362` (contrasting with the
transposed-loop output `-0.7080` printed in Section 4, line 582). -/
theorem example_exact_A_approx :
    |(exampleExactSol 2 1 4) - (-0.4362)| < 0.0001 := by
  rw [example_exact_A_value, abs_lt]
  norm_num

/-! ### Compiling counterexamples for `README.md#formalization-notes` -/

/-- The layer-1 values printed in Section 4, Equation (23) (lines 535–540). -/
def examplePrintedLayer1 (x y z : ℕ) : ℝ :=
  if z = 0 then exampleInit x y 0
  else if z = 1 then
    match y, x with
    | 1, 1 => -2.1249
    | 1, 2 => -1.8591
    | 1, 3 => -2.6440
    | 2, 1 => -1.4028
    | 2, 2 => -1.3917
    | 2, 3 => -2.4811
    | _, _ => exampleInit x y 1
  else exampleInit x y z

/-- **Note 1 (Counterexample)**: The printed layer-1 matrix `F₁` in Section 4, Equation (23)
(lines 535–540) does not solve `P(δ₁, δ₂, δ₃) f(x, y, 0) = 0`; in particular, at
`(x, y, z) = (1, 0, 0)` its residual has magnitude `|P f(1, 0, 0)| > 29`. -/
theorem example_printed_layer1_not_solution :
    29 < |eval3D 2 2 1 exampleCoeff examplePrintedLayer1 1 0 0| := by
  rw [eval3D_eq_lower_add_top, Finset.sum_range_one]
  simp only [example_sliceOp3D_expand]
  norm_num [exampleCoeff, examplePrintedLayer1, exampleInit]

/-- Column-major reindexing of the `2 × 3` grid `Fin 2 × Fin 3`: maps the `k`-th row-major entry
`(ry, rx)` (`k = 3 * ry + rx`) to the `k`-th column-major stencil index `(k % 2, k / 2)`, matching
the `i`-outer (`x`), `j`-inner (`y`) loop of Section 5 (lines 725–740). -/
def exampleColMajorIdx (idx : Fin 2 × Fin 3) : Fin 2 × Fin 3 :=
  let lin : ℕ := 3 * idx.1.1 + idx.2.1
  (⟨lin % 2, Nat.mod_lt _ (by omega)⟩, ⟨lin / 2, by omega⟩)

/-- Exact rational solution of `T *ᵥ u = b_col`, where `b_col` orders the 6 equations with `x`
outer (`i = 0, 1, 2`) and `y` inner (`j = 0, 1`), matching the loop nesting on lines 725–740 of
Section 5. -/
noncomputable def exampleTransposedLayer1 : Fin 2 × Fin 3 → ℝ
  | (⟨0, _⟩, ⟨0, _⟩) => -8325928027 / 3918287331
  | (⟨0, _⟩, ⟨1, _⟩) => -13775534 / 9820269
  | (⟨0, _⟩, ⟨2, _⟩) => -1079175079 / 580487012
  | (⟨1, _⟩, ⟨0, _⟩) => -43624116449 / 31346298648
  | (⟨1, _⟩, ⟨1, _⟩) => -51929485 / 19640538
  | (⟨1, _⟩, ⟨2, _⟩) => -2880541859 / 1160974024

/-- **Note 1 (Diagnosis)**: Solving the exact block-Toeplitz matrix `T` against the column-major
reindexed right-hand side `layerRhs3D ... 0 ∘ exampleColMajorIdx` produced by the `i`-outer /
`j`-inner loop of Section 5 (lines 725–731) and scattering the solution in the same column-major
order (lines 735–740) reproduces every interior entry of the printed `F₁` in Section 4,
Equation (23) (lines 537–538) to 4 decimal places. -/
theorem example_transposed_rhs_reproduces_printed_layer1 :
    let bCol : Fin 2 × Fin 3 → ℝ := fun idx ↦
      layerRhs3D 4 3 2 2 1 1 1 exampleCoeff (fun _ _ _ ↦ 0) exampleInit exampleInit 0
        (exampleColMajorIdx idx)
    blockToeplitz3D 2 2 1 1 1 (exampleCoeff (K := ℝ)) 2 3 *ᵥ exampleTransposedLayer1 = bCol ∧
      |exampleTransposedLayer1 (0, 0) - (-2.1249)| < 0.0001 ∧
      |exampleTransposedLayer1 (0, 2) - (-1.8591)| < 0.0001 ∧
      |exampleTransposedLayer1 (1, 1) - (-2.6440)| < 0.0001 ∧
      |exampleTransposedLayer1 (0, 1) - (-1.4028)| < 0.0001 ∧
      |exampleTransposedLayer1 (1, 0) - (-1.3917)| < 0.0001 ∧
      |exampleTransposedLayer1 (1, 2) - (-2.4811)| < 0.0001 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext ⟨ry, rx⟩
    rw [example_T_mulVec_expand, layerRhs3D_apply, Finset.sum_range_one]
    simp only [Nat.add_zero]
    fin_cases ry <;> fin_cases rx <;>
      · simp only [Fin.sum_univ_two, Fin.sum_univ_three, example_sliceOp3D_expand,
          exampleColMajorIdx, boundaryMask3D_def, isInteriorXY_iff]
        norm_num [exampleT0, exampleT1, exampleTransposedLayer1, exampleCoeff, exampleInit]
  · rw [abs_lt]; norm_num [exampleTransposedLayer1]
  · rw [abs_lt]; norm_num [exampleTransposedLayer1]
  · rw [abs_lt]; norm_num [exampleTransposedLayer1]
  · rw [abs_lt]; norm_num [exampleTransposedLayer1]
  · rw [abs_lt]; norm_num [exampleTransposedLayer1]
  · rw [abs_lt]; norm_num [exampleTransposedLayer1]

/-- **Note 2 (Counterexample)**: In Section 5 (lines 613–651), the pseudocode sets the diagonal
block size to `p = size(Q, 2) = b_x + 1` instead of `n_x = B_x + 1 - b_x`, and loops `i` up to
`sizeTblock / size(Q, 2) - 1`. For valid parameters `B_x = 5`, `B_y = 3`, `b_x = 2`, `b_y = 2`,
`(x_β, y_β, m) = (1, 1, 1)`, and a strictly diagonally dominant operator `c`, we have `b_x < B_x`,
`b_y < B_y`, `IsTopLayerDiagDominant3D`, true block size `n_x = 4 ≠ 3 = b_x + 1`, and
`sizeTblock = 8` not divisible by `b_x + 1 = 3`. -/
theorem erratum_section5_block_size_counterexample :
    let Bx := 5
    let By := 3
    let bx := 2
    let by_ := 2
    let sizeTblock := (By + 1) * (Bx + 1) - (By + 1) * bx - (Bx + 1 - bx) * by_
    bx < Bx ∧ by_ < By ∧
      IsTopLayerDiagDominant3D bx by_ 1 1 1 (exampleCoeff (K := ℝ)) ∧
      (Bx + 1 - bx) ≠ (bx + 1) ∧
      sizeTblock = 8 ∧
      ¬ ((bx + 1) ∣ sizeTblock) := by
  refine ⟨by decide, by decide, example_isTopLayerDiagDominant3D, by decide, by decide, by decide⟩

/-- **Note 3 (Counterexample)**: Section 5, line 604 uses strict `<` rather than `≤` in its
rejection guard `‖c_{xβ, yβ, m}‖ < ∑_{p ≠ (xβ, yβ)} ‖c_{p, m}‖`, thereby accepting the equality
case `‖c_{xβ, yβ, m}‖ = ∑_{p ≠ (xβ, yβ)} ‖c_{p, m}‖` even under the standing pivot assumption
`c_{xβ, yβ, m} ≠ 0` (Section 2, line 216). For `c_{1,1,1} = c_{0,1,1} = 1` (and `0` elsewhere),
`c_{1,1,1} ≠ 0` holds and line 604 fails to trigger (`¬ (1 < 1)`), yet `IsTopLayerDiagDominant3D`
(Equation (10), checked in Section 3, line 348) is false; meanwhile `blockToeplitz3D` remains
invertible on the finite parallelepiped via Taussky's theorem. -/
theorem erratum_section5_strict_dom_guard_counterexample :
    let c : ℕ → ℕ → ℕ → ℝ := fun ix iy j ↦ if j = 1 ∧ iy = 1 ∧ (ix = 1 ∨ ix = 0) then 1 else 0
    c 1 1 1 ≠ 0 ∧
      ¬ (‖c 1 1 1‖ < ∑ p ∈ (Finset.Iic 2 ×ˢ Finset.Iic 2).erase (1, 1), ‖c p.1 p.2 1‖) ∧
      ¬ IsTopLayerDiagDominant3D 2 2 1 1 1 c ∧
      IsUnit (blockToeplitz3D 2 2 1 1 1 c 2 3) := by
  dsimp only
  have hc :
      (if (1 : ℕ) = 1 ∧ (1 : ℕ) = 1 ∧ ((1 : ℕ) = 1 ∨ (1 : ℕ) = 0) then (1 : ℝ) else 0) ≠ 0 := by
    norm_num
  have hsum :
      ∑ p ∈ (Finset.Iic 2 ×ˢ Finset.Iic 2).erase (1, 1),
        ‖if (1 : ℕ) = 1 ∧ p.2 = 1 ∧ (p.1 = 1 ∨ p.1 = 0) then (1 : ℝ) else 0‖ = 1 := by
    have hmem : (1, 1) ∈ Finset.Iic 2 ×ˢ Finset.Iic 2 := by simp
    have hadd := Finset.add_sum_erase (Finset.Iic 2 ×ˢ Finset.Iic 2)
      (fun p : ℕ × ℕ ↦
        ‖if (1 : ℕ) = 1 ∧ p.2 = 1 ∧ (p.1 = 1 ∨ p.1 = 0) then (1 : ℝ) else 0‖) hmem
    have htot :
        ∑ p ∈ Finset.Iic 2 ×ˢ Finset.Iic 2,
          ‖if (1 : ℕ) = 1 ∧ p.2 = 1 ∧ (p.1 = 1 ∨ p.1 = 0) then (1 : ℝ) else 0‖ = 2 := by
      have hIic : Finset.Iic 2 = Finset.range 3 := by decide
      rw [Finset.sum_product, hIic]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      norm_num
    have hpiv :
        ‖if (1 : ℕ) = 1 ∧ (1 : ℕ) = 1 ∧ ((1 : ℕ) = 1 ∨ (1 : ℕ) = 0) then (1 : ℝ) else 0‖ =
          1 := by
      norm_num
    linarith
  refine ⟨hc, ?_, ?_, ?_⟩
  · rw [hsum]
    norm_num
  · rw [isTopLayerDiagDominant3D_iff, hsum]
    norm_num
  · exact blockToeplitz3D_isUnit_of_weakDiagDom (by omega) (by omega) hc
      (by rw [hsum]; norm_num) 2 3

end WorkedExample

end DifferenceOperator

end Papers.arxiv_2201_13308
