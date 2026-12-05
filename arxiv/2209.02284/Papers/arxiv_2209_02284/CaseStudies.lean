module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao Tan, Dimos V. Dimarogonas,
   "Compatibility checking of multiple control barrier functions for input constrained systems",
   arXiv:2209.02284 (v1), https://arxiv.org/abs/2209.02284. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02284.Verification

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Case Studies: Grid Sampling, Verification, and Counterexamples

This module formalizes Example 1 and Section V Case Studies
Examples 2, 3, and 4 (`\label{ex:example2}` and following examples) of Xiao Tan and Dimos V.
Dimarogonas, "Compatibility checking of multiple control barrier functions for input constrained
systems" (`arXiv:2209.02284v1`), in Lean with standard Lean axioms.

## Main declarations

1. **Concrete 2D benchmark system**:
   `exQ`, `exQuadForm`, `exDrift`, `exInputMat`, `exBarrier`, `exAlpha`, `exSafeSet`,
   `exInputSet2`, and `exInputSet3`, together with entry-wise simplifications and
   convexity/compactness properties of the input sets.
2. **Example 1 (2D annular ellipsoidal safe set and bounding box)**:
   Quadratic coercivity (`exQuadForm_ge`, `seven_fifteenths_sq_le_exQuadForm`,
   `seven_twentyfifths_sq_le_exQuadForm`), nonemptiness and compactness (`nonempty_exSafeSet`,
   `isClosed_exSafeSet`, `isBounded_exSafeSet`, `isCompact_exSafeSet`), bounding-box enclosure
   `boundBox_exSafeSet_subset_paperBox`, and finite grid-sampling over-approximation
   (`finite_gridSampling_exSafeSet`, `exSafeSet_subset_iUnion_nCube_gridPoints`).
3. **Example 2 (Lipschitz constants, CBF compatibility, and finite-step verification)**:
   Explicit Fréchet derivatives (`hasFDerivAt_exQuadForm`, `hasFDerivAt_exBarrier_zero`,
   `hasFDerivAt_exBarrier_one`), closed-form `cbfMatrix` and `cbfVector` formulas, exact matrix
   norm `matrixL1Norm_exQ`, global and box Lipschitz bounds (`exCbfMatrix_lipschitz`,
   `exCbfVector_lipschitzOn_paperBox`, `exHasCbfLipschitzBoundsOn`), constructive feedback
   proofs of compatibility (`ex2_areCompatibleCBFs`) and robust compatibility
   (`ex2_areRobustlyCompatibleCBFs`), and finite-step verification (`ex2_finite_step_termination`).
4. **Example 3 (Stringent input bounds and incompatibility witness)**:
   Exact barrier values at `exXin = (-1.5, -1.25)`, margin upper bound
   `compatMargin_exInputSet3_exXin_le` (`≤ -29 / 80`), empty admissible control set
   `cbfAdmissibleSet_exInputSet3_exXin_eq_empty`, and incompatibility
   `not_areCompatibleCBFsWithAlpha_exInputSet3`.
5. **Example 4 (Lattice lower-bound termination and robustness upper bound)**:
   Exact stopping round `M = 2` for `r₀ = 1 / 4`, `lam = 1 / 4`, `r_lb = 0.016`
   (`example4_lower_bound_round_two`), exact compatibility margin
   `compatMargin_exInputSet2_exXin_eq` (`= 1 / 2`), and refutation of uniform margin `> 0.6464`
   (`not_forall_boundBox_compatMargin_gt_etaPrime`).
-/

@[expose] public section

open Filter Metric Set
open scoped Matrix NNReal Topology

namespace Papers.arxiv_2209_02284

/-! ## 1. Concrete 2D Benchmark System -/

section BenchmarkSystem

/-- Symmetric positive-definite weight matrix `Q = [[0.5, 0.1], [0.1, 0.3]]` of the 2D
benchmark system. -/
def exQ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases 0.5 (fun _ ↦ 0.1) j) (fun _ ↦ Fin.cases 0.1 (fun _ ↦ 0.3) j) i

/-- Top-left entry `exQ 0 0 = 0.5`. -/
@[simp]
theorem exQ_zero_zero : exQ 0 0 = 0.5 := rfl

/-- Top-right entry `exQ 0 1 = 0.1`. -/
@[simp]
theorem exQ_zero_one : exQ 0 1 = 0.1 := rfl

/-- Bottom-left entry `exQ 1 0 = 0.1`. -/
@[simp]
theorem exQ_one_zero : exQ 1 0 = 0.1 := rfl

/-- Bottom-right entry `exQ 1 1 = 0.3`. -/
@[simp]
theorem exQ_one_one : exQ 1 1 = 0.3 := rfl

/-- Quadratic form `x ↦ xᵀ Q x` defining the annular ellipsoidal safety region. -/
def exQuadForm (x : Fin 2 → ℝ) : ℝ :=
  dotProduct x (exQ *ᵥ x)

/-- Defining equality for `exQuadForm`. -/
theorem exQuadForm_def (x : Fin 2 → ℝ) :
    exQuadForm x = dotProduct x (exQ *ᵥ x) :=
  rfl

/-- Polynomial expansion of `exQuadForm x`. -/
@[simp]
theorem exQuadForm_apply (x : Fin 2 → ℝ) :
    exQuadForm x = 0.5 * x 0 ^ 2 + 0.2 * x 0 * x 1 + 0.3 * x 1 ^ 2 := by
  simp only [exQuadForm_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
    exQ_zero_zero, exQ_zero_one, exQ_one_zero, exQ_one_one]
  ring

/-- Drift vector field `f(x) = (x₁ + x₂, -x₁² / 2)ᵀ` of the 2D benchmark system. -/
noncomputable def exDrift (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![x 0 + x 1, -(x 0) ^ 2 / 2]

/-- Defining equality for `exDrift`. -/
theorem exDrift_def (x : Fin 2 → ℝ) :
    exDrift x = ![x 0 + x 1, -(x 0) ^ 2 / 2] :=
  rfl

/-- First component of `exDrift x`. -/
@[simp]
theorem exDrift_zero (x : Fin 2 → ℝ) : exDrift x 0 = x 0 + x 1 := rfl

/-- Second component of `exDrift x`. -/
@[simp]
theorem exDrift_one (x : Fin 2 → ℝ) : exDrift x 1 = -(x 0) ^ 2 / 2 := rfl

/-- Control input matrix `g(x) = I₂` of the 2D benchmark system. -/
def exInputMat (_x : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ := 1

/-- Defining equality for `exInputMat`. -/
theorem exInputMat_def (x : Fin 2 → ℝ) : exInputMat x = 1 := rfl

/-- Simplification of `exInputMat x` to the identity matrix. -/
@[simp]
theorem exInputMat_apply (x : Fin 2 → ℝ) : exInputMat x = 1 := rfl

/-- Pair of candidate control barrier functions `h₁(x) = xᵀ Q x - 1` and
`h₂(x) = 2 - xᵀ Q x`. -/
def exBarrier : Fin 2 → (Fin 2 → ℝ) → ℝ :=
  ![fun x ↦ exQuadForm x - 1, fun x ↦ 2 - exQuadForm x]

/-- Defining equality for `exBarrier`. -/
theorem exBarrier_def :
    exBarrier = ![fun x ↦ exQuadForm x - 1, fun x ↦ 2 - exQuadForm x] :=
  rfl

/-- First barrier candidate `exBarrier 0 x = exQuadForm x - 1`. -/
@[simp]
theorem exBarrier_zero (x : Fin 2 → ℝ) : exBarrier 0 x = exQuadForm x - 1 := rfl

/-- Second barrier candidate `exBarrier 1 x = 2 - exQuadForm x`. -/
@[simp]
theorem exBarrier_one (x : Fin 2 → ℝ) : exBarrier 1 x = 2 - exQuadForm x := rfl

/-- Linear extended class `𝒦` functions `α₁(v) = v`, `α₂(v) = v`. -/
def exAlpha : Fin 2 → ℝ → ℝ := fun _ v ↦ v

/-- Defining equality for `exAlpha`. -/
theorem exAlpha_def : exAlpha = fun (_ : Fin 2) (v : ℝ) ↦ v := rfl

/-- Evaluation of `exAlpha`. -/
@[simp]
theorem exAlpha_apply (i : Fin 2) (v : ℝ) : exAlpha i v = v := rfl

/-- Each `exAlpha i` is a globally locally Lipschitz extended class `𝒦` function. -/
theorem isExtendedClassK_exAlpha (i : Fin 2) :
    IsExtendedClassK (exAlpha i) ∧ LocallyLipschitzOn univ (exAlpha i) :=
  ⟨isExtendedClassK_id, LipschitzWith.id.locallyLipschitz.locallyLipschitzOn⟩

/-- Annular ellipsoidal safety set `C = {x ∈ ℝ² | 1 ≤ xᵀ Q x ≤ 2}`. -/
def exSafeSet : Set (Fin 2 → ℝ) := safeSet exBarrier

/-- Defining equality for `exSafeSet`. -/
theorem exSafeSet_def : exSafeSet = safeSet exBarrier := rfl

/-- Membership characterization for `exSafeSet`. -/
@[simp, grind =]
theorem mem_exSafeSet_iff {x : Fin 2 → ℝ} :
    x ∈ exSafeSet ↔ 1 ≤ exQuadForm x ∧ exQuadForm x ≤ 2 := by
  simp only [exSafeSet_def, mem_safeSet_iff, Fin.forall_fin_two, exBarrier_zero, exBarrier_one]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Input constraint box `U = [-3, 3]²` used in Examples 2 and 4. -/
def exInputSet2 : Set (Fin 2 → ℝ) := nCube 0 6

/-- Defining equality for `exInputSet2`. -/
theorem exInputSet2_def : exInputSet2 = nCube 0 6 := rfl

/-- Coordinatewise membership characterization for `exInputSet2`. -/
@[simp, grind =]
theorem mem_exInputSet2_iff {u : Fin 2 → ℝ} :
    u ∈ exInputSet2 ↔ |u 0| ≤ 3 ∧ |u 1| ≤ 3 := by
  rw [exInputSet2_def, mem_nCube_iff_abs_sub_le (by norm_num : (0 : ℝ) ≤ 6), Fin.forall_fin_two]
  simp only [Pi.zero_apply, sub_zero]
  norm_num

/-- `exInputSet2` is nonempty. -/
theorem nonempty_exInputSet2 : exInputSet2.Nonempty :=
  ⟨0, self_mem_nCube 0 (by norm_num)⟩

/-- `exInputSet2` is compact. -/
theorem isCompact_exInputSet2 : IsCompact exInputSet2 :=
  isCompact_nCube 0 6

/-- `exInputSet2` is convex. -/
theorem convex_exInputSet2 : Convex ℝ exInputSet2 :=
  convex_nCube 0 6

/-- Every element of `exInputSet2` has `ℓ∞` norm at most `3`. -/
theorem norm_le_three_of_mem_exInputSet2 {u : Fin 2 → ℝ} (hu : u ∈ exInputSet2) :
    ‖u‖ ≤ 3 := by
  have h := (mem_nCube_iff_norm_sub_le (by norm_num : (0 : ℝ) ≤ 6)).mp hu
  rw [sub_zero] at h
  linarith

/-- Stringent input constraint box `U = [-2, 2]²` used in Example 3. -/
def exInputSet3 : Set (Fin 2 → ℝ) := nCube 0 4

/-- Defining equality for `exInputSet3`. -/
theorem exInputSet3_def : exInputSet3 = nCube 0 4 := rfl

/-- Coordinatewise membership characterization for `exInputSet3`. -/
@[simp, grind =]
theorem mem_exInputSet3_iff {u : Fin 2 → ℝ} :
    u ∈ exInputSet3 ↔ |u 0| ≤ 2 ∧ |u 1| ≤ 2 := by
  rw [exInputSet3_def, mem_nCube_iff_abs_sub_le (by norm_num : (0 : ℝ) ≤ 4), Fin.forall_fin_two]
  simp only [Pi.zero_apply, sub_zero]
  norm_num

/-- `exInputSet3` is nonempty. -/
theorem nonempty_exInputSet3 : exInputSet3.Nonempty :=
  ⟨0, self_mem_nCube 0 (by norm_num)⟩

/-- `exInputSet3` is compact. -/
theorem isCompact_exInputSet3 : IsCompact exInputSet3 :=
  isCompact_nCube 0 4

/-- `exInputSet3` is convex. -/
theorem convex_exInputSet3 : Convex ℝ exInputSet3 :=
  convex_nCube 0 4

end BenchmarkSystem

/-! ## 2. Example 1: Grid Sampling and Bounding Box of `exSafeSet` -/

section Example1

/-- Radial coercivity `(1 / 5) * (x 0 ^ 2 + x 1 ^ 2) ≤ exQuadForm x`. -/
theorem exQuadForm_ge (x : Fin 2 → ℝ) :
    (1 / 5 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) ≤ exQuadForm x := by
  simp only [exQuadForm_apply]
  nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]

/-- Sharp first-coordinate lower bound `(7 / 15) * x 0 ^ 2 ≤ exQuadForm x`. -/
theorem seven_fifteenths_sq_le_exQuadForm (x : Fin 2 → ℝ) :
    (7 / 15 : ℝ) * x 0 ^ 2 ≤ exQuadForm x := by
  simp only [exQuadForm_apply]
  nlinarith [sq_nonneg (x 1 + x 0 / 3)]

/-- Sharp second-coordinate lower bound `(7 / 25) * x 1 ^ 2 ≤ exQuadForm x`. -/
theorem seven_twentyfifths_sq_le_exQuadForm (x : Fin 2 → ℝ) :
    (7 / 25 : ℝ) * x 1 ^ 2 ≤ exQuadForm x := by
  simp only [exQuadForm_apply]
  nlinarith [sq_nonneg (x 0 + x 1 / 5)]

/-- `exSafeSet` is nonempty, witnessed by `(2, 0)`. -/
theorem nonempty_exSafeSet : exSafeSet.Nonempty := by
  refine ⟨![2, 0], mem_exSafeSet_iff.mpr ?_⟩
  simp only [exQuadForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num

/-- `exSafeSet` is closed in `Fin 2 → ℝ`. -/
theorem isClosed_exSafeSet : IsClosed exSafeSet := by
  refine isClosed_safeSet ?_
  rw [Fin.forall_fin_two]
  refine ⟨?_, ?_⟩
  · rw [show exBarrier 0 = fun x : Fin 2 → ℝ ↦
        0.5 * x 0 ^ 2 + 0.2 * x 0 * x 1 + 0.3 * x 1 ^ 2 - 1 from
      funext fun x ↦ by simp [exBarrier_zero, exQuadForm_apply]]
    fun_prop
  · rw [show exBarrier 1 = fun x : Fin 2 → ℝ ↦
        2 - (0.5 * x 0 ^ 2 + 0.2 * x 0 * x 1 + 0.3 * x 1 ^ 2) from
      funext fun x ↦ by simp [exBarrier_one, exQuadForm_apply]]
    fun_prop

/-- `exSafeSet` is bounded in `Fin 2 → ℝ`. -/
theorem isBounded_exSafeSet : Bornology.IsBounded exSafeSet := by
  refine (isCompact_nCube (0 : Fin 2 → ℝ) 8).isBounded.subset fun x hx ↦ ?_
  rw [mem_nCube_iff_abs_sub_le (by norm_num : (0 : ℝ) ≤ 8), Fin.forall_fin_two]
  have hle : exQuadForm x ≤ 2 := (mem_exSafeSet_iff.mp hx).2
  have hcoerc : (1 / 5 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) ≤ 2 := (exQuadForm_ge x).trans hle
  simp only [Pi.zero_apply, sub_zero]
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩ <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

/-- `exSafeSet` is compact in `Fin 2 → ℝ`. -/
theorem isCompact_exSafeSet : IsCompact exSafeSet :=
  Metric.isCompact_of_isClosed_isBounded isClosed_exSafeSet isBounded_exSafeSet

/-- Every state in `exSafeSet` has first coordinate in `[-2.075, 2.075]`. -/
theorem exSafeSet_coord0_bound {x : Fin 2 → ℝ} (hx : x ∈ exSafeSet) :
    x 0 ∈ Set.Icc (-2.075) 2.075 := by
  have hle : (7 / 15 : ℝ) * x 0 ^ 2 ≤ 2 :=
    (seven_fifteenths_sq_le_exQuadForm x).trans (mem_exSafeSet_iff.mp hx).2
  exact ⟨by nlinarith, by nlinarith⟩

/-- Every state in `exSafeSet` has second coordinate in `[-2.675, 2.675]`. -/
theorem exSafeSet_coord1_bound {x : Fin 2 → ℝ} (hx : x ∈ exSafeSet) :
    x 1 ∈ Set.Icc (-2.675) 2.675 := by
  have hle : (7 / 25 : ℝ) * x 1 ^ 2 ≤ 2 :=
    (seven_twentyfifths_sq_le_exQuadForm x).trans (mem_exSafeSet_iff.mp hx).2
  exact ⟨by nlinarith, by nlinarith⟩

/-- The inflated bounding box `boundBox exSafeSet (1 / 4)` lies inside
`[-2.2, 2.2] × [-2.8, 2.8]`. -/
theorem boundBox_exSafeSet_subset_paperBox :
    boundBox exSafeSet (1 / 4) ⊆ {x | x 0 ∈ Set.Icc (-2.2) 2.2 ∧ x 1 ∈ Set.Icc (-2.8) 2.8} := by
  obtain ⟨x₀_min, hx₀_min, hmin0⟩ :=
    exists_mem_coordMin isCompact_exSafeSet nonempty_exSafeSet 0
  obtain ⟨x₀_max, hx₀_max, hmax0⟩ :=
    exists_mem_coordMax isCompact_exSafeSet nonempty_exSafeSet 0
  obtain ⟨x₁_min, hx₁_min, hmin1⟩ :=
    exists_mem_coordMin isCompact_exSafeSet nonempty_exSafeSet 1
  obtain ⟨x₁_max, hx₁_max, hmax1⟩ :=
    exists_mem_coordMax isCompact_exSafeSet nonempty_exSafeSet 1
  have hb0_lo := (exSafeSet_coord0_bound hx₀_min).1
  have hb0_hi := (exSafeSet_coord0_bound hx₀_max).2
  have hb1_lo := (exSafeSet_coord1_bound hx₁_min).1
  have hb1_hi := (exSafeSet_coord1_bound hx₁_max).2
  intro x hx
  rcases hx 0 with ⟨hx0_lo, hx0_hi⟩
  rcases hx 1 with ⟨hx1_lo, hx1_hi⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

/-- For `r₀ = 1 / 4`, `gridSampling exSafeSet (1 / 4)` is finite. -/
theorem finite_gridSampling_exSafeSet :
    (gridSampling exSafeSet (1 / 4)).Finite :=
  finite_gridSampling isCompact_exSafeSet (by norm_num)

/-- For `r₀ = 1 / 4`, `exSafeSet` is covered by the union of sampled `2`-cubes. -/
theorem exSafeSet_subset_iUnion_nCube_gridPoints :
    exSafeSet ⊆ ⋃ p ∈ gridPoints exSafeSet (1 / 4), nCube p (1 / 4) :=
  subset_iUnion_nCube_gridPoints isCompact_exSafeSet (by norm_num)

end Example1

/-! ## 3. Example 2: Derivatives, Lipschitz Bounds, Compatibility, and Verification -/

section Example2

/-- Explicit Fréchet derivative of `exQuadForm` at `x`. -/
noncomputable def exQuadFormFDeriv (x : Fin 2 → ℝ) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  (x 0 + 0.2 * x 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
    (0.2 * x 0 + 0.6 * x 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1

/-- `exQuadForm` has Fréchet derivative `exQuadFormFDeriv x` at every `x`. -/
theorem hasFDerivAt_exQuadForm (x : Fin 2 → ℝ) :
    HasFDerivAt exQuadForm (exQuadFormFDeriv x) x := by
  have h0 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ z 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
  have h1 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ z 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
  have hsq0 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ 0.5 * z 0 ^ 2)
      ((0.5 : ℝ) • (((2 : ℕ) • x 0 ^ (2 - 1)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0)) x :=
    (h0.pow 2).const_mul 0.5
  have hmul : HasFDerivAt (fun z : Fin 2 → ℝ ↦ 0.2 * z 0 * z 1)
      (((0.2 * x 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) +
        (x 1 • ((0.2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0))) x :=
    (h0.const_mul 0.2).mul h1
  have hsq1 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ 0.3 * z 1 ^ 2)
      ((0.3 : ℝ) • (((2 : ℕ) • x 1 ^ (2 - 1)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)) x :=
    (h1.pow 2).const_mul 0.3
  have hsum : HasFDerivAt exQuadForm
      (((0.5 : ℝ) • (((2 : ℕ) • x 0 ^ (2 - 1)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0)) +
        (((0.2 * x 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) +
          (x 1 • ((0.2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0))) +
        ((0.3 : ℝ) • (((2 : ℕ) • x 1 ^ (2 - 1)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1))) x := by
    convert (hsq0.add hmul).add hsq1 using 1
    ext z
    exact exQuadForm_apply z
  convert hsum using 1
  ext v
  change (x 0 + 0.2 * x 1) * v 0 + (0.2 * x 0 + 0.6 * x 1) * v 1 =
    0.5 * (((2 : ℕ) • x 0 ^ (2 - 1)) * v 0) + ((0.2 * x 0) * v 1 + x 1 * (0.2 * v 0)) +
      0.3 * (((2 : ℕ) • x 1 ^ (2 - 1)) * v 1)
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- `exBarrier 0` has Fréchet derivative `exQuadFormFDeriv x` at every `x`. -/
theorem hasFDerivAt_exBarrier_zero (x : Fin 2 → ℝ) :
    HasFDerivAt (exBarrier 0) (exQuadFormFDeriv x) x :=
  (hasFDerivAt_exQuadForm x).sub_const 1

/-- `exBarrier 1` has Fréchet derivative `-exQuadFormFDeriv x` at every `x`. -/
theorem hasFDerivAt_exBarrier_one (x : Fin 2 → ℝ) :
    HasFDerivAt (exBarrier 1) (-exQuadFormFDeriv x) x := by
  convert (hasFDerivAt_const (2 : ℝ) x).sub (hasFDerivAt_exQuadForm x) using 1
  · rfl
  · exact (zero_sub (exQuadFormFDeriv x)).symm

private lemma fderiv_exBarrier_zero_apply (x v : Fin 2 → ℝ) :
    fderiv ℝ (exBarrier 0) x v =
      (x 0 + 0.2 * x 1) * v 0 + (0.2 * x 0 + 0.6 * x 1) * v 1 := by
  rw [(hasFDerivAt_exBarrier_zero x).fderiv]
  rfl

private lemma fderiv_exBarrier_one_apply (x v : Fin 2 → ℝ) :
    fderiv ℝ (exBarrier 1) x v =
      -((x 0 + 0.2 * x 1) * v 0 + (0.2 * x 0 + 0.6 * x 1) * v 1) := by
  rw [(hasFDerivAt_exBarrier_one x).fderiv]
  rfl

/-- Closed-form expression for `cbfMatrix exInputMat exBarrier x`. -/
theorem cbfMatrix_exInputMat_exBarrier (x : Fin 2 → ℝ) :
    cbfMatrix exInputMat exBarrier x =
      ![![x 0 + 0.2 * x 1, 0.2 * x 0 + 0.6 * x 1],
        ![-(x 0 + 0.2 * x 1), -(0.2 * x 0 + 0.6 * x 1)]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cbfMatrix_apply, lieDerivG_apply, fderiv_exBarrier_zero_apply,
      fderiv_exBarrier_one_apply, Matrix.one_apply]

/-- Closed-form expression for `cbfVector exDrift exBarrier exAlpha x`. -/
theorem cbfVector_exDrift_exBarrier_exAlpha (x : Fin 2 → ℝ) :
    cbfVector exDrift exBarrier exAlpha x =
      ![1.5 * x 0 ^ 2 + 1.4 * x 0 * x 1 + 0.5 * x 1 ^ 2 - 0.1 * x 0 ^ 3 - 0.3 * x 0 ^ 2 * x 1 - 1,
        -(1.5 * x 0 ^ 2 + 1.4 * x 0 * x 1 + 0.5 * x 1 ^ 2 - 0.1 * x 0 ^ 3 - 0.3 * x 0 ^ 2 * x 1) +
          2] := by
  ext i
  fin_cases i
  · change cbfVector exDrift exBarrier exAlpha x 0 =
      1.5 * x 0 ^ 2 + 1.4 * x 0 * x 1 + 0.5 * x 1 ^ 2 - 0.1 * x 0 ^ 3 - 0.3 * x 0 ^ 2 * x 1 - 1
    simp only [cbfVector_apply, lieDerivF_apply, fderiv_exBarrier_zero_apply,
      exDrift_zero, exDrift_one, exAlpha_apply, exBarrier_zero, exQuadForm_apply]
    ring
  · change cbfVector exDrift exBarrier exAlpha x 1 =
      -(1.5 * x 0 ^ 2 + 1.4 * x 0 * x 1 + 0.5 * x 1 ^ 2 - 0.1 * x 0 ^ 3 - 0.3 * x 0 ^ 2 * x 1) + 2
    simp only [cbfVector_apply, lieDerivF_apply, fderiv_exBarrier_one_apply,
      exDrift_zero, exDrift_one, exAlpha_apply, exBarrier_one, exQuadForm_apply]
    ring

/-- Exact induced `ℓ₁` matrix norm `matrixL1Norm exQ = 0.6`. -/
theorem matrixL1Norm_exQ : matrixL1Norm exQ = 0.6 := by
  apply le_antisymm
  · rw [matrixL1Norm_le_iff]
    refine ⟨by norm_num, fun j ↦ ?_⟩
    fin_cases j <;> simp [Fin.sum_univ_two] <;> norm_num
  · have hcol : (∑ i : Fin 2, |exQ i 0|) ≤ matrixL1Norm exQ :=
      (matrixL1Norm_le_iff.mp le_rfl).2 0
    simp only [Fin.sum_univ_two, exQ_zero_zero, exQ_one_zero] at hcol
    norm_num at hcol ⊢
    exact hcol

/-- `4 * matrixL1Norm exQ = 2.4`. -/
theorem four_mul_matrixL1Norm_exQ : 4 * matrixL1Norm exQ = 2.4 := by
  rw [matrixL1Norm_exQ]
  norm_num

/-- Global Lipschitz bound `2.4` for `cbfMatrix exInputMat exBarrier` in `matrixLinftyNorm`. -/
theorem exCbfMatrix_lipschitz (x x' : Fin 2 → ℝ) :
    matrixLinftyNorm (cbfMatrix exInputMat exBarrier x - cbfMatrix exInputMat exBarrier x') ≤
      2.4 * ‖x - x'‖ := by
  rw [matrixLinftyNorm_le_iff]
  refine ⟨by positivity, fun i ↦ ?_⟩
  have hd0 : |x 0 - x' 0| ≤ ‖x - x'‖ := by
    rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (x - x') 0
  have hd1 : |x 1 - x' 1| ≤ ‖x - x'‖ := by
    rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (x - x') 1
  have hrow :
      |(x 0 - x' 0) + 0.2 * (x 1 - x' 1)| + |0.2 * (x 0 - x' 0) + 0.6 * (x 1 - x' 1)| ≤
        2.4 * ‖x - x'‖ := by
    have h1 : |(x 0 - x' 0) + 0.2 * (x 1 - x' 1)| ≤ |x 0 - x' 0| + 0.2 * |x 1 - x' 1| :=
      (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 0.2)])
    have h2 : |0.2 * (x 0 - x' 0) + 0.6 * (x 1 - x' 1)| ≤ 0.2 * |x 0 - x' 0| + 0.6 * |x 1 - x' 1| :=
      (abs_add_le _ _).trans (by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 0.2),
          abs_of_pos (by norm_num : (0 : ℝ) < 0.6)])
    linarith [norm_nonneg (x - x')]
  have he00 :
      (cbfMatrix exInputMat exBarrier x - cbfMatrix exInputMat exBarrier x') 0 0 =
        (x 0 - x' 0) + 0.2 * (x 1 - x' 1) := by
    change cbfMatrix exInputMat exBarrier x 0 0 - cbfMatrix exInputMat exBarrier x' 0 0 = _
    simp only [cbfMatrix_exInputMat_exBarrier, Matrix.cons_val_zero]; ring
  have he01 :
      (cbfMatrix exInputMat exBarrier x - cbfMatrix exInputMat exBarrier x') 0 1 =
        0.2 * (x 0 - x' 0) + 0.6 * (x 1 - x' 1) := by
    change cbfMatrix exInputMat exBarrier x 0 1 - cbfMatrix exInputMat exBarrier x' 0 1 = _
    simp only [cbfMatrix_exInputMat_exBarrier, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  have he10 :
      (cbfMatrix exInputMat exBarrier x - cbfMatrix exInputMat exBarrier x') 1 0 =
        -((x 0 - x' 0) + 0.2 * (x 1 - x' 1)) := by
    change cbfMatrix exInputMat exBarrier x 1 0 - cbfMatrix exInputMat exBarrier x' 1 0 = _
    simp only [cbfMatrix_exInputMat_exBarrier, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  have he11 :
      (cbfMatrix exInputMat exBarrier x - cbfMatrix exInputMat exBarrier x') 1 1 =
        -(0.2 * (x 0 - x' 0) + 0.6 * (x 1 - x' 1)) := by
    change cbfMatrix exInputMat exBarrier x 1 1 - cbfMatrix exInputMat exBarrier x' 1 1 = _
    simp only [cbfMatrix_exInputMat_exBarrier, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; ring
  fin_cases i
  · change ∑ j : Fin 2,
        |(cbfMatrix exInputMat exBarrier x - cbfMatrix exInputMat exBarrier x') 0 j| ≤
      2.4 * ‖x - x'‖
    rw [Fin.sum_univ_two, he00, he01]
    exact hrow
  · change ∑ j : Fin 2,
        |(cbfMatrix exInputMat exBarrier x - cbfMatrix exInputMat exBarrier x') 1 j| ≤
      2.4 * ‖x - x'‖
    rw [Fin.sum_univ_two, he10, he11, abs_neg, abs_neg]
    exact hrow

/-- Rigorous Lipschitz bound `24` for `cbfVector exDrift exBarrier exAlpha` on
`[-2.2, 2.2] × [-2.8, 2.8]`. -/
theorem exCbfVector_lipschitzOn_paperBox :
    ∀ x ∈ ({x : Fin 2 → ℝ | x 0 ∈ Set.Icc (-2.2) 2.2 ∧ x 1 ∈ Set.Icc (-2.8) 2.8}),
      ∀ x' ∈ ({x : Fin 2 → ℝ | x 0 ∈ Set.Icc (-2.2) 2.2 ∧ x 1 ∈ Set.Icc (-2.8) 2.8}),
        ‖cbfVector exDrift exBarrier exAlpha x - cbfVector exDrift exBarrier exAlpha x'‖ ≤
          24 * ‖x - x'‖ := by
  intro x hx x' hx'
  have hx0 : |x 0| ≤ 2.2 := abs_le.mpr hx.1
  have hx'0 : |x' 0| ≤ 2.2 := abs_le.mpr hx'.1
  have hx1 : |x 1| ≤ 2.8 := abs_le.mpr hx.2
  have hx'1 : |x' 1| ≤ 2.8 := abs_le.mpr hx'.2
  have hx0sq : x 0 ^ 2 ≤ 2.2 ^ 2 := by rcases hx.1 with ⟨h1, h2⟩; nlinarith
  have hx'0sq : x' 0 ^ 2 ≤ 2.2 ^ 2 := by rcases hx'.1 with ⟨h1, h2⟩; nlinarith
  have hd0 : |x 0 - x' 0| ≤ ‖x - x'‖ := by
    rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (x - x') 0
  have hd1 : |x 1 - x' 1| ≤ ‖x - x'‖ := by
    rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (x - x') 1
  let A₀ : ℝ :=
    1.5 * (x 0 + x' 0) + 1.4 * x 1 - 0.1 * (x 0 ^ 2 + x 0 * x' 0 + x' 0 ^ 2) -
      0.3 * x 1 * (x 0 + x' 0)
  let A₁ : ℝ := 1.4 * x' 0 + 0.5 * (x 1 + x' 1) - 0.3 * x' 0 ^ 2
  have hA₀ : |A₀| ≤ 15.668 := by
    have htri : |A₀| ≤ 1.5 * (|x 0| + |x' 0|) + 1.4 * |x 1| +
        0.1 * (x 0 ^ 2 + |x 0| * |x' 0| + x' 0 ^ 2) + 0.3 * |x 1| * (|x 0| + |x' 0|) := by
      dsimp [A₀]
      calc
        |1.5 * (x 0 + x' 0) + 1.4 * x 1 - 0.1 * (x 0 ^ 2 + x 0 * x' 0 + x' 0 ^ 2) -
            0.3 * x 1 * (x 0 + x' 0)|
            ≤ |1.5 * (x 0 + x' 0) + 1.4 * x 1 - 0.1 * (x 0 ^ 2 + x 0 * x' 0 + x' 0 ^ 2)| +
                |0.3 * x 1 * (x 0 + x' 0)| := abs_sub _ _
        _ ≤ |1.5 * (x 0 + x' 0) + 1.4 * x 1| + |0.1 * (x 0 ^ 2 + x 0 * x' 0 + x' 0 ^ 2)| +
              |0.3 * x 1 * (x 0 + x' 0)| := add_le_add (abs_sub _ _) le_rfl
        _ ≤ |1.5 * (x 0 + x' 0)| + |1.4 * x 1| +
              0.1 * (|x 0 ^ 2 + x 0 * x' 0| + |x' 0 ^ 2|) +
              0.3 * |x 1| * |x 0 + x' 0| := by
            have h1 := abs_add_le (1.5 * (x 0 + x' 0)) (1.4 * x 1)
            have h2 : |0.1 * (x 0 ^ 2 + x 0 * x' 0 + x' 0 ^ 2)| ≤
                0.1 * (|x 0 ^ 2 + x 0 * x' 0| + |x' 0 ^ 2|) := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 0.1)]
              exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
            have h3 : |0.3 * x 1 * (x 0 + x' 0)| = 0.3 * |x 1| * |x 0 + x' 0| := by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 0.3)]
            linarith
        _ ≤ 1.5 * (|x 0| + |x' 0|) + 1.4 * |x 1| +
              0.1 * (x 0 ^ 2 + |x 0| * |x' 0| + x' 0 ^ 2) + 0.3 * |x 1| * (|x 0| + |x' 0|) := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1.5),
              abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1.4), abs_sq]
            have h1 := abs_add_le (x 0) (x' 0)
            have h2 : |x 0 ^ 2 + x 0 * x' 0| ≤ x 0 ^ 2 + |x 0| * |x' 0| := by
              calc |x 0 ^ 2 + x 0 * x' 0| ≤ |x 0 ^ 2| + |x 0 * x' 0| := abs_add_le _ _
                _ = x 0 ^ 2 + |x 0| * |x' 0| := by rw [abs_sq, abs_mul]
            have h3 := mul_le_mul_of_nonneg_left (abs_add_le (x 0) (x' 0))
              (by positivity : 0 ≤ 0.3 * |x 1|)
            linarith
    have hprod1 : |x 0| * |x' 0| ≤ 2.2 * 2.2 :=
      mul_le_mul hx0 hx'0 (abs_nonneg _) (by norm_num)
    have hprod2 : |x 1| * (|x 0| + |x' 0|) ≤ 2.8 * (2.2 + 2.2) :=
      mul_le_mul hx1 (add_le_add hx0 hx'0) (by positivity) (by norm_num)
    linarith
  have hA₁ : |A₁| ≤ 7.332 := by
    have htri : |A₁| ≤ 1.4 * |x' 0| + 0.5 * (|x 1| + |x' 1|) + 0.3 * x' 0 ^ 2 := by
      dsimp [A₁]
      calc
        |1.4 * x' 0 + 0.5 * (x 1 + x' 1) - 0.3 * x' 0 ^ 2|
            ≤ |1.4 * x' 0 + 0.5 * (x 1 + x' 1)| + |0.3 * x' 0 ^ 2| := abs_sub _ _
        _ ≤ |1.4 * x' 0| + |0.5 * (x 1 + x' 1)| + |0.3 * x' 0 ^ 2| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ ≤ 1.4 * |x' 0| + 0.5 * (|x 1| + |x' 1|) + 0.3 * x' 0 ^ 2 := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1.4),
              abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 0.5),
              abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 0.3), abs_sq]
            have h1 := abs_add_le (x 1) (x' 1)
            linarith
    linarith
  have hdiff_bound : |A₀ * (x 0 - x' 0) + A₁ * (x 1 - x' 1)| ≤ 24 * ‖x - x'‖ := by
    calc
      |A₀ * (x 0 - x' 0) + A₁ * (x 1 - x' 1)|
          ≤ |A₀ * (x 0 - x' 0)| + |A₁ * (x 1 - x' 1)| := abs_add_le _ _
      _ = |A₀| * |x 0 - x' 0| + |A₁| * |x 1 - x' 1| := by rw [abs_mul, abs_mul]
      _ ≤ 15.668 * ‖x - x'‖ + 7.332 * ‖x - x'‖ := by gcongr
      _ ≤ 24 * ‖x - x'‖ := by linarith [norm_nonneg (x - x')]
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs]
  have hid0 :
      cbfVector exDrift exBarrier exAlpha x 0 - cbfVector exDrift exBarrier exAlpha x' 0 =
        A₀ * (x 0 - x' 0) + A₁ * (x 1 - x' 1) := by
    simp only [cbfVector_exDrift_exBarrier_exAlpha, Matrix.cons_val_zero]
    dsimp [A₀, A₁]
    ring
  have hid1 :
      cbfVector exDrift exBarrier exAlpha x 1 - cbfVector exDrift exBarrier exAlpha x' 1 =
        -(A₀ * (x 0 - x' 0) + A₁ * (x 1 - x' 1)) := by
    simp only [cbfVector_exDrift_exBarrier_exAlpha, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    dsimp [A₀, A₁]
    ring
  fin_cases i
  · change |cbfVector exDrift exBarrier exAlpha x 0 -
        cbfVector exDrift exBarrier exAlpha x' 0| ≤ 24 * ‖x - x'‖
    rw [hid0]
    exact hdiff_bound
  · change |cbfVector exDrift exBarrier exAlpha x 1 -
        cbfVector exDrift exBarrier exAlpha x' 1| ≤ 24 * ‖x - x'‖
    rw [hid1, abs_neg]
    exact hdiff_bound

/-- `HasCbfLipschitzBoundsOn` holds on `boundBox exSafeSet (1 / 4)` with `LA = 2.4` and
`Lb = 24`. -/
theorem exHasCbfLipschitzBoundsOn :
    HasCbfLipschitzBoundsOn exDrift exInputMat exBarrier exAlpha
      (boundBox exSafeSet (1 / 4)) 2.4 24 :=
  ⟨by norm_num, by norm_num,
    fun x _ x' _ ↦ exCbfMatrix_lipschitz x x',
    fun x hx x' hx' ↦ exCbfVector_lipschitzOn_paperBox x (boundBox_exSafeSet_subset_paperBox hx)
      x' (boundBox_exSafeSet_subset_paperBox hx')⟩

private noncomputable def ex2Feedback (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-(1.48 - 0.65 / exQuadForm x) * x 0 - 0.94 * x 1,
    x 0 ^ 2 / 2 - 0.1 * x 0 + (0.65 / exQuadForm x - 0.52) * x 1]

private lemma ex2Feedback_mem_exInputSet2 {x : Fin 2 → ℝ}
    (hx_lo : 0.95 < exQuadForm x) (hx_hi : exQuadForm x < 2.001) :
    ex2Feedback x ∈ exInputSet2 := by
  have hq_pos : 0 < exQuadForm x := by linarith
  have hx0sq : x 0 ^ 2 < 4.30 := by
    have h7 : (7 / 15 : ℝ) * x 0 ^ 2 ≤ exQuadForm x := seven_fifteenths_sq_le_exQuadForm x
    linarith
  have hx1sq : x 1 ^ 2 < 7.15 := by
    have h7 : (7 / 25 : ℝ) * x 1 ^ 2 ≤ exQuadForm x := seven_twentyfifths_sq_le_exQuadForm x
    linarith
  have hx0 : |x 0| < 2.08 := abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  have hx1 : |x 1| < 2.68 := abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  have hdiv_lo : 0.3248 < 0.65 / exQuadForm x := by
    rw [lt_div_iff₀ hq_pos]; linarith
  have hdiv_hi : 0.65 / exQuadForm x < 0.6843 := by
    rw [div_lt_iff₀ hq_pos]; linarith
  rw [mem_exInputSet2_iff]
  refine ⟨?_, ?_⟩
  · dsimp [ex2Feedback]
    let α₀ : ℝ := 1.48 - 0.65 / exQuadForm x
    have hα_lo : 0.795 < α₀ := by dsimp [α₀]; linarith
    have hα_hi : α₀ < 1.1552 := by dsimp [α₀]; linarith
    have hq_exp : exQuadForm x = 0.5 * x 0 ^ 2 + 0.2 * x 0 * x 1 + 0.3 * x 1 ^ 2 :=
      exQuadForm_apply x
    have hcoeff : 0 ≤ 4.0473 - 1.8 * α₀ ^ 2 - (0.8994 - 1.88 * α₀) ^ 2 := by
      nlinarith [sq_nonneg (α₀ - 0.795), sq_nonneg (1.1552 - α₀)]
    have hsq_le : (α₀ * x 0 + 0.94 * x 1) ^ 2 ≤ 4.497 * exQuadForm x := by
      have hdiff :
          4.497 * (0.5 * x 0 ^ 2 + 0.2 * x 0 * x 1 + 0.3 * x 1 ^ 2) -
            (α₀ * x 0 + 0.94 * x 1) ^ 2 =
          0.45 * (x 1 + ((0.8994 - 1.88 * α₀) / 0.9) * x 0) ^ 2 +
            ((4.0473 - 1.8 * α₀ ^ 2 - (0.8994 - 1.88 * α₀) ^ 2) / 1.8) * x 0 ^ 2 +
            0.0155 * x 1 ^ 2 := by ring
      have ht1 : 0 ≤ 0.45 * (x 1 + ((0.8994 - 1.88 * α₀) / 0.9) * x 0) ^ 2 := by positivity
      have ht2 : 0 ≤ ((4.0473 - 1.8 * α₀ ^ 2 - (0.8994 - 1.88 * α₀) ^ 2) / 1.8) * x 0 ^ 2 :=
        mul_nonneg (div_nonneg hcoeff (by norm_num)) (sq_nonneg (x 0))
      have ht3 : 0 ≤ 0.0155 * x 1 ^ 2 := by positivity
      rw [hq_exp]
      linarith
    have hlt9 : (-(1.48 - 0.65 / exQuadForm x) * x 0 - 0.94 * x 1) ^ 2 < 9 := by
      have heq :
          (-(1.48 - 0.65 / exQuadForm x) * x 0 - 0.94 * x 1) ^ 2 =
            (α₀ * x 0 + 0.94 * x 1) ^ 2 := by
        dsimp [α₀]; ring
      rw [heq]
      linarith
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  · dsimp [ex2Feedback]
    have hpart1_lo : -0.01 ≤ x 0 ^ 2 / 2 - 0.1 * x 0 := by
      nlinarith [sq_nonneg (x 0 - 0.1)]
    have hpart1_hi : x 0 ^ 2 / 2 - 0.1 * x 0 ≤ 2.36 := by
      have := abs_lt.mp hx0
      nlinarith
    have hcoeff_abs : |0.65 / exQuadForm x - 0.52| ≤ 0.2 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hpart2_abs : |(0.65 / exQuadForm x - 0.52) * x 1| ≤ 0.54 := by
      rw [abs_mul]
      have := abs_nonneg (0.65 / exQuadForm x - 0.52)
      have := abs_nonneg (x 1)
      nlinarith
    have h2 := abs_le.mp hpart2_abs
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma ex2Feedback_margin {x : Fin 2 → ℝ} (hx_lo : 0.95 < exQuadForm x) :
    ∀ i, (3 / 10 : ℝ) ≤
      (cbfMatrix exInputMat exBarrier x *ᵥ ex2Feedback x +
        cbfVector exDrift exBarrier exAlpha x) i := by
  have hq_ne : exQuadForm x ≠ 0 := by linarith
  have hrow0 :
      (cbfMatrix exInputMat exBarrier x *ᵥ ex2Feedback x +
        cbfVector exDrift exBarrier exAlpha x) 0 = 0.3 := by
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      cbfMatrix_exInputMat_exBarrier, cbfVector_exDrift_exBarrier_exAlpha, ex2Feedback,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hq_exp : exQuadForm x = 0.5 * x 0 ^ 2 + 0.2 * x 0 * x 1 + 0.3 * x 1 ^ 2 :=
      exQuadForm_apply x
    field_simp [hq_ne]
    rw [hq_exp]
    ring
  have hrow1 :
      (cbfMatrix exInputMat exBarrier x *ᵥ ex2Feedback x +
        cbfVector exDrift exBarrier exAlpha x) 1 = 0.7 := by
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      cbfMatrix_exInputMat_exBarrier, cbfVector_exDrift_exBarrier_exAlpha, ex2Feedback,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hq_exp : exQuadForm x = 0.5 * x 0 ^ 2 + 0.2 * x 0 * x 1 + 0.3 * x 1 ^ 2 :=
      exQuadForm_apply x
    field_simp [hq_ne]
    rw [hq_exp]
    ring
  rw [Fin.forall_fin_two]
  exact ⟨by rw [hrow0]; norm_num, by rw [hrow1]; norm_num⟩

/-- In Example 2, `exBarrier` is robustly compatible with `exAlpha` at level `3 / 10` on the open
neighborhood `{x | 0.95 < exQuadForm x ∧ exQuadForm x < 2.001}` of `exSafeSet`. -/
theorem ex2_areRobustlyCompatibleCBFsWithAlpha :
    AreRobustlyCompatibleCBFsWithAlpha exDrift exInputMat exBarrier exAlpha
      exInputSet2 (3 / 10) := by
  refine ⟨by norm_num, isExtendedClassK_exAlpha,
    {x : Fin 2 → ℝ | 0.95 < exQuadForm x ∧ exQuadForm x < 2.001}, ?_, ?_, ?_⟩
  · have hcont : Continuous exQuadForm := by
      rw [show exQuadForm = fun x : Fin 2 → ℝ ↦ 0.5 * x 0 ^ 2 + 0.2 * x 0 * x 1 + 0.3 * x 1 ^ 2 from
        funext exQuadForm_apply]
      fun_prop
    exact (isOpen_lt continuous_const hcont).inter (isOpen_lt hcont continuous_const)
  · intro x hx
    rcases mem_exSafeSet_iff.mp hx with ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · intro x hx
    refine ⟨ex2Feedback x, ?_⟩
    rw [mem_robustCbfAdmissibleSet_iff_matrix]
    exact ⟨ex2Feedback_mem_exInputSet2 hx.1 hx.2, ex2Feedback_margin hx.1⟩

/-- Example 2 CBFs are robustly compatible (`∃ η > 0`). -/
theorem ex2_areRobustlyCompatibleCBFs :
    ∃ η > 0, AreRobustlyCompatibleCBFs exDrift exInputMat exBarrier exInputSet2 η :=
  ⟨3 / 10, by norm_num, exAlpha, ex2_areRobustlyCompatibleCBFsWithAlpha⟩

/-- Example 2 CBFs are compatible with `exAlpha`. -/
theorem ex2_areCompatibleCBFsWithAlpha :
    AreCompatibleCBFsWithAlpha exDrift exInputMat exBarrier exAlpha exInputSet2 := by
  obtain ⟨_, hα, D, hD_open, hsub, hrob⟩ := ex2_areRobustlyCompatibleCBFsWithAlpha
  refine ⟨hα, D, hD_open, hsub, fun x hx ↦ ?_⟩
  obtain ⟨u, hu⟩ := hrob x hx
  exact ⟨u, robustCbfAdmissibleSet_subset_cbfAdmissibleSet (by norm_num) x hu⟩

/-- Example 2 CBFs are compatible. -/
theorem ex2_areCompatibleCBFs :
    AreCompatibleCBFs exDrift exInputMat exBarrier exInputSet2 :=
  ⟨exAlpha, ex2_areCompatibleCBFsWithAlpha⟩

/-- Finite-step termination corollary of `theorem1_part2_termination` on the compact subset
`{![2, 0]} ⊆ exSafeSet` with `r₀ = 1 / 10000` and `lam = 1 / 4`. -/
theorem ex2_finite_step_termination :
    ∃ M : ℕ,
      algReturnsTrueAt exDrift exInputMat exBarrier exAlpha exInputSet2
        {![2, 0]} (1 / 10000) (1 / 4) 2.4 24 M ∧
      AreCompatibleCBFsWithAlphaOn exDrift exInputMat exBarrier exAlpha exInputSet2
        (interior (checkingKernel {![2, 0]} (1 / 10000) (1 / 4))) := by
  let C₀ : Set (Fin 2 → ℝ) := {![2, 0]}
  have hC₀_comp : IsCompact C₀ := isCompact_singleton
  have hC₀_mem : (![2, 0] : Fin 2 → ℝ) ∈ exSafeSet := by
    rw [mem_exSafeSet_iff, exQuadForm_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hC₀_sub : C₀ ⊆ exSafeSet := Set.singleton_subset_iff.mpr hC₀_mem
  have hbox_sub : boundBox C₀ (1 / 10000) ⊆ boundBox exSafeSet (1 / 4) :=
    boundBox_mono (Set.singleton_nonempty _) hC₀_sub isCompact_exSafeSet
      (by norm_num) (by norm_num)
  have hlip : HasCbfLipschitzBoundsOn exDrift exInputMat exBarrier exAlpha
      (boundBox C₀ (1 / 10000)) 2.4 24 :=
    exHasCbfLipschitzBoundsOn.mono hbox_sub
  have hrob : ∀ x ∈ boundBox C₀ (1 / 10000),
      (3 / 10 : ℝ) ≤ compatMargin exDrift exInputMat exBarrier exAlpha exInputSet2 x := by
    intro x hx
    have hx_cube : x ∈ nCube ![2, 0] (1 / 10000) := by
      rw [mem_nCube_iff_abs_sub_le (by norm_num : (0 : ℝ) ≤ 1 / 10000)]
      intro i
      have hmin : coordMin C₀ i = (![2, 0] : Fin 2 → ℝ) i := by
        rw [coordMin_eq_sInf (Set.singleton_nonempty _) i, Set.image_singleton, csInf_singleton]
      have hmax : coordMax C₀ i = (![2, 0] : Fin 2 → ℝ) i := by
        rw [coordMax_eq_sSup (Set.singleton_nonempty _) i, Set.image_singleton, csSup_singleton]
      have hxi := hx i
      rw [hmin, hmax] at hxi
      exact abs_le.mpr ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
    have hcoords := (mem_nCube_iff_abs_sub_le (by norm_num : (0 : ℝ) ≤ 1 / 10000)).mp hx_cube
    have hx0 := abs_le.mp (hcoords 0)
    have hx1 := abs_le.mp (hcoords 1)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hx0 hx1
    have hx0_lo : 1.9999 ≤ x 0 := by linarith
    have hx0_hi : x 0 ≤ 2.0001 := by linarith
    have hx1_lo : -0.0001 ≤ x 1 := by linarith
    have hx1_hi : x 1 ≤ 0.0001 := by linarith
    have hx0sq_lo : 1.9999 ^ 2 ≤ x 0 ^ 2 := by nlinarith
    have hx0sq_hi : x 0 ^ 2 ≤ 2.0001 ^ 2 := by nlinarith
    have hx1sq_hi : x 1 ^ 2 ≤ 0.0001 ^ 2 := by nlinarith
    have hprod_lo : -0.001 ≤ x 0 * x 1 := by nlinarith
    have hprod_hi : x 0 * x 1 ≤ 0.001 := by nlinarith
    have hq_lo : 0.95 < exQuadForm x := by
      simp only [exQuadForm_apply]
      nlinarith [sq_nonneg (x 1)]
    have hq_hi : exQuadForm x < 2.001 := by
      simp only [exQuadForm_apply]
      linarith
    exact (compatMargin_ge_iff nonempty_exInputSet2 isCompact_exInputSet2).mpr
      ⟨ex2Feedback x, mem_robustCbfAdmissibleSet_iff_matrix.mpr
        ⟨ex2Feedback_mem_exInputSet2 hq_lo hq_hi, ex2Feedback_margin hq_lo⟩⟩
  exact theorem1_part2_termination nonempty_exInputSet2 isCompact_exInputSet2 hC₀_comp
    (by norm_num) (by norm_num) (by norm_num) hlip (by norm_num) hrob

end Example2

/-! ## 4. Example 3: Stringent Input Set and Incompatibility Witness -/

section Example3

/-- Incompatible state witness `x_in = (-1.5, -1.25)` reported in Examples 3 and 4. -/
def exXin : Fin 2 → ℝ := ![-1.5, -1.25]

/-- Exact value `exBarrier 0 exXin = 31 / 32`. -/
theorem exBarrier_zero_exXin : exBarrier 0 exXin = 31 / 32 := by
  simp only [exBarrier_zero, exQuadForm_apply, exXin, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num

/-- Exact value `exBarrier 1 exXin = 1 / 32`. -/
theorem exBarrier_one_exXin : exBarrier 1 exXin = 1 / 32 := by
  simp only [exBarrier_one, exQuadForm_apply, exXin, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num

/-- `exXin` belongs to `exSafeSet`. -/
theorem exXin_mem_exSafeSet : exXin ∈ exSafeSet := by
  rw [mem_exSafeSet_iff, exQuadForm_apply]
  simp only [exXin, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num

private lemma exXin_cbf_row0 (u : Fin 2 → ℝ) :
    (cbfMatrix exInputMat exBarrier exXin *ᵥ u +
      cbfVector exDrift exBarrier exAlpha exXin) 0 =
      -(7 / 4 : ℝ) * u 0 - (21 / 20 : ℝ) * u 1 + 557 / 80 := by
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    cbfMatrix_exInputMat_exBarrier, cbfVector_exDrift_exBarrier_exAlpha, exXin,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num
  ring

private lemma exXin_cbf_row1 (u : Fin 2 → ℝ) :
    (cbfMatrix exInputMat exBarrier exXin *ᵥ u +
      cbfVector exDrift exBarrier exAlpha exXin) 1 =
      (7 / 4 : ℝ) * u 0 + (21 / 20 : ℝ) * u 1 - 477 / 80 := by
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    cbfMatrix_exInputMat_exBarrier, cbfVector_exDrift_exBarrier_exAlpha, exXin,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num
  ring

/-- Under `U = [-2, 2]²`, the compatibility margin at `exXin` is at most `-29 / 80 = -0.3625`. -/
theorem compatMargin_exInputSet3_exXin_le :
    compatMargin exDrift exInputMat exBarrier exAlpha exInputSet3 exXin ≤ -29 / 80 := by
  refine compatMargin_le_of_forall nonempty_exInputSet3 exXin fun u hu ↦ ?_
  rcases mem_exInputSet3_iff.mp hu with ⟨hu0, hu1⟩
  have hb0 := abs_le.mp hu0
  have hb1 := abs_le.mp hu1
  have hle1 : cbfPointwiseMargin exDrift exInputMat exBarrier exAlpha exXin u ≤
      (cbfMatrix exInputMat exBarrier exXin *ᵥ u +
        cbfVector exDrift exBarrier exAlpha exXin) 1 :=
    cbfPointwiseMargin_le exDrift exInputMat exBarrier exAlpha exXin u 1
  rw [exXin_cbf_row1] at hle1
  linarith

/-- Under `U = [-2, 2]²`, the admissible CBF control set at `exXin` is empty. -/
theorem cbfAdmissibleSet_exInputSet3_exXin_eq_empty :
    cbfAdmissibleSet exDrift exInputMat exBarrier exAlpha exInputSet3 exXin = ∅ := by
  rw [← Set.not_nonempty_iff_eq_empty, ← compatMargin_nonneg_iff nonempty_exInputSet3
    isCompact_exInputSet3]
  linarith [compatMargin_exInputSet3_exXin_le]

/-- Under `U = [-2, 2]²`, the candidate CBFs are incompatible with `exAlpha`. -/
theorem not_areCompatibleCBFsWithAlpha_exInputSet3 :
    ¬ AreCompatibleCBFsWithAlpha exDrift exInputMat exBarrier exAlpha exInputSet3 := by
  rintro ⟨_, D, _, hsub, hcompat⟩
  obtain ⟨u, hu⟩ := hcompat exXin (hsub exXin_mem_exSafeSet)
  rw [cbfAdmissibleSet_exInputSet3_exXin_eq_empty] at hu
  exact hu

end Example3

/-! ## 5. Example 4: Lower-Bound Termination and Robustness Upper Bound -/

section Example4

/-- For `r₀ = 1 / 4`, `lam = 1 / 4`, and `r_lb = 0.016`, the lattice lower bound triggers at
round `M = 2`. -/
theorem example4_lower_bound_round_two :
    1 ≤ (2 : ℕ) ∧
      (1 / 4 : ℝ) ^ (2 : ℕ) * (1 / 4) ≤ 0.016 ∧
      0.016 < (1 / 4 : ℝ) ^ ((2 : ℕ) - 1) * (1 / 4) := by
  norm_num

/-- Under `U = [-3, 3]²`, the compatibility margin at `exXin = (-1.5, -1.25)` equals `1 / 2`. -/
theorem compatMargin_exInputSet2_exXin_eq :
    compatMargin exDrift exInputMat exBarrier exAlpha exInputSet2 exXin = 1 / 2 := by
  apply le_antisymm
  · refine compatMargin_le_of_forall nonempty_exInputSet2 exXin fun u _ ↦ ?_
    have h0 := cbfPointwiseMargin_le exDrift exInputMat exBarrier exAlpha exXin u 0
    have h1 := cbfPointwiseMargin_le exDrift exInputMat exBarrier exAlpha exXin u 1
    rw [exXin_cbf_row0] at h0
    rw [exXin_cbf_row1] at h1
    linarith
  · let uAtt : Fin 2 → ℝ := ![3, 97 / 84]
    have huAtt_mem : uAtt ∈ exInputSet2 := by
      rw [mem_exInputSet2_iff]
      simp only [uAtt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
    have hpt : (1 / 2 : ℝ) ≤
        cbfPointwiseMargin exDrift exInputMat exBarrier exAlpha exXin uAtt := by
      rw [le_cbfPointwiseMargin_iff, Fin.forall_fin_two]
      refine ⟨?_, ?_⟩
      · rw [exXin_cbf_row0]
        simp only [uAtt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        norm_num
      · rw [exXin_cbf_row1]
        simp only [uAtt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        norm_num
    exact hpt.trans (le_compatMargin_of_mem isCompact_exInputSet2 exXin huAtt_mem)

/-- The CBFs with `exAlpha` do not achieve uniform robustness level `> 0.6464` on
`boundBox exSafeSet (1 / 4)`. -/
theorem not_forall_boundBox_compatMargin_gt_etaPrime :
    ¬ ∀ x ∈ boundBox exSafeSet (1 / 4),
      0.6464 < compatMargin exDrift exInputMat exBarrier exAlpha exInputSet2 x := by
  intro hgt
  have hxin_box : exXin ∈ boundBox exSafeSet (1 / 4) :=
    subset_boundBox isCompact_exSafeSet (by norm_num) exXin_mem_exSafeSet
  have hlt := hgt exXin hxin_box
  rw [compatMargin_exInputSet2_exXin_eq] at hlt
  norm_num at hlt

end Example4

end Papers.arxiv_2209_02284
