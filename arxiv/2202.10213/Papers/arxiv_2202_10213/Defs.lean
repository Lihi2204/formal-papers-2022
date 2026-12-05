module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia Ferrandi, Michiel E. Hochstenbach,
   Natasa Krejic, "A harmonic framework for stepsize selection in gradient methods",
   arXiv:2202.10213, https://arxiv.org/abs/2202.10213. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.Optimization.FirstOrder.BarzilaiBorwein
public import PaperLib.Optimization.FirstOrder.SubspaceGradientDescent

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Core Definitions for the Harmonic Stepsize Framework

This module defines the canonical objects, stepsize formulas, harmonic Rayleigh–Ritz extraction
relations, sorted spectral decompositions, and iterative gradient schemes studied in Sections 1–4
and 6 of Ferrandi, Hochstenbach, and Krejić (`arXiv:2202.10213`).

## Main declarations

- `bb1InvStep`, `bb1Step`, `bb2InvStep`, `bb2Step`, `tbbInvStep`, `tbbStep`: generic secant-based
  Barzilai–Borwein (`Optimization.bbStepLong`, `Optimization.bbStepShort`) and target
  Barzilai–Borwein (TBB) inverse stepsizes and stepsizes.
- `quadBB1InvStep`, `quadBB1Step`, `quadBB2InvStep`, `quadBB2Step`, `quadTBBInvStep`,
  `quadTBBStep`: strictly convex quadratic specializations (`y = A s`) on
  `EuclideanSpace ℝ (Fin n)`, linked to `ContinuousLinearMap.rayleighQuotient` and
  `Matrix.rayleighQuotient`.
- `IsStandardRitzPair`, `IsHarmonicRitzPair`, `harmonicRitz_galerkin_tfae`,
  `harmonicRitz_pencil_iff`, `harmonicRitzValue_eq_add_target`: harmonic Rayleigh–Ritz Galerkin
  conditions, matrix-pencil characterization, and the harmonic Ritz value identity (Section 2,
  Eq. (2)).
- `sortedEigenvalues`, `sortedEigenvectorBasis`, `lambdaMin`, `lambdaMax`,
  `l2CondNumber_eq_lambdaMax_div_lambdaMin`, `shiftedCondNumber`: ascending eigenvalues
  `0 < λ₁ ≤ ⋯ ≤ λₙ`, orthonormal eigenbasis, extreme eigenvalues
  (`Matrix.IsHermitian.minEigenvalue`, `Matrix.IsHermitian.maxEigenvalue`), spectral bridge for
  `Matrix.l2CondNumber A = λₙ / λ₁`, and shifted condition number `κ(A - τ I)`.
- `NotEigenvector`, `NotEigenvector.inner_sq_lt`, `bb1InvStep_div_bb2InvStep_eq_cos_sq`,
  `NotEigenvector.quadBB2Step_lt_quadBB1Step`: non-eigenvector characterization and strict BB1/BB2
  separation.
- `convexCombStep`, `convexCombTarget`, `posTarget`, `iterTarget`, `abbStep`, `abbMinStep`,
  `abbBonStep`, `cotTarget`: target selection strategies and ABB / cotangent stepsize families.
- `quadObj`, `quadIterates`, `quadGradSeq`, `quadTBBState`, `quadStoppingPred`: quadratic energy
  (`Optimization.quadraticEnergy`) and Algorithm 1 quadratic TBB iteration
  (`Optimization.gradStepSeq`).
-/

public section

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator Real

namespace Papers.arxiv_2202_10213

section GenericStepsizes

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Generic BB1 inverse stepsize `α^{BB1}(s, y) = ⟪s, y⟫ / ⟪s, s⟫` (Section 1). -/
@[expose] noncomputable def bb1InvStep (s y : H) : ℝ :=
  ⟪s, y⟫_ℝ / ⟪s, s⟫_ℝ

theorem bb1InvStep_def (s y : H) :
    bb1InvStep s y = ⟪s, y⟫_ℝ / ⟪s, s⟫_ℝ := rfl

/-- Generic BB1 stepsize `β^{BB1}(s, y) = ‖s‖² / ⟪s, y⟫` (`Optimization.bbStepLong`, Section 1). -/
noncomputable abbrev bb1Step (s y : H) : ℝ :=
  Optimization.bbStepLong s y

theorem bb1Step_eq_bbStepLong (s y : H) :
    bb1Step s y = Optimization.bbStepLong s y := rfl

theorem bb1Step_def (s y : H) :
    bb1Step s y = ⟪s, s⟫_ℝ / ⟪s, y⟫_ℝ := by
  rw [bb1Step_eq_bbStepLong, Optimization.bbStepLong_def, real_inner_self_eq_norm_sq]

/-- Generic BB2 inverse stepsize `α^{BB2}(s, y) = ⟪y, y⟫ / ⟪s, y⟫` (Section 1). -/
@[expose] noncomputable def bb2InvStep (s y : H) : ℝ :=
  ⟪y, y⟫_ℝ / ⟪s, y⟫_ℝ

theorem bb2InvStep_def (s y : H) :
    bb2InvStep s y = ⟪y, y⟫_ℝ / ⟪s, y⟫_ℝ := rfl

/-- Generic BB2 stepsize `β^{BB2}(s, y) = ⟪s, y⟫ / ‖y‖²` (`Optimization.bbStepShort`,
Section 1). -/
noncomputable abbrev bb2Step (s y : H) : ℝ :=
  Optimization.bbStepShort s y

theorem bb2Step_eq_bbStepShort (s y : H) :
    bb2Step s y = Optimization.bbStepShort s y := rfl

theorem bb2Step_def (s y : H) :
    bb2Step s y = ⟪s, y⟫_ℝ / ⟪y, y⟫_ℝ := by
  rw [bb2Step_eq_bbStepShort, Optimization.bbStepShort_def, real_inner_self_eq_norm_sq]

theorem bb2Step_le_bb1Step {s y : H} (h : 0 ≤ ⟪s, y⟫_ℝ) :
    bb2Step s y ≤ bb1Step s y :=
  Optimization.bbStepShort_le_bbStepLong h

/-- Generic secant TBB inverse stepsize `α(s, y, τ) = ⟪y, y - τ • s⟫ / ⟪s, y - τ • s⟫`
(Section 3.4, Eq. (9)). -/
@[expose] noncomputable def tbbInvStep (s y : H) (τ : ℝ) : ℝ :=
  ⟪y, y - τ • s⟫_ℝ / ⟪s, y - τ • s⟫_ℝ

theorem tbbInvStep_def (s y : H) (τ : ℝ) :
    tbbInvStep s y τ = ⟪y, y - τ • s⟫_ℝ / ⟪s, y - τ • s⟫_ℝ := rfl

/-- Generic secant TBB stepsize `β(s, y, τ) = ⟪s, y - τ • s⟫ / ⟪y, y - τ • s⟫`
(Section 3.4, Eq. (6)). -/
@[expose] noncomputable def tbbStep (s y : H) (τ : ℝ) : ℝ :=
  ⟪s, y - τ • s⟫_ℝ / ⟪y, y - τ • s⟫_ℝ

theorem tbbStep_def (s y : H) (τ : ℝ) :
    tbbStep s y τ = ⟪s, y - τ • s⟫_ℝ / ⟪y, y - τ • s⟫_ℝ := rfl

@[simp]
theorem tbbInvStep_zero (s y : H) :
    tbbInvStep s y 0 = bb2InvStep s y := by
  simp [tbbInvStep_def, bb2InvStep_def]

@[simp]
theorem tbbStep_zero (s y : H) :
    tbbStep s y 0 = bb2Step s y := by
  simp [tbbStep_def, bb2Step_def]

theorem bb1Step_mul_bb1InvStep {s y : H} (hsy : ⟪s, y⟫_ℝ ≠ 0) (hss : ⟪s, s⟫_ℝ ≠ 0) :
    bb1Step s y * bb1InvStep s y = 1 := by
  rw [bb1Step_def, bb1InvStep_def]
  field_simp [hsy, hss]

theorem bb2Step_mul_bb2InvStep {s y : H} (hsy : ⟪s, y⟫_ℝ ≠ 0) (hyy : ⟪y, y⟫_ℝ ≠ 0) :
    bb2Step s y * bb2InvStep s y = 1 := by
  rw [bb2Step_def, bb2InvStep_def]
  field_simp [hsy, hyy]

theorem tbbStep_mul_tbbInvStep {s y : H} {τ : ℝ}
    (h1 : ⟪s, y - τ • s⟫_ℝ ≠ 0) (h2 : ⟪y, y - τ • s⟫_ℝ ≠ 0) :
    tbbStep s y τ * tbbInvStep s y τ = 1 := by
  rw [tbbStep_def, tbbInvStep_def]
  field_simp [h1, h2]

theorem bb1InvStep_div_bb2InvStep_eq_cos_sq {s y : H} (hs : s ≠ 0) (hy : y ≠ 0)
    (hsy : ⟪s, y⟫_ℝ ≠ 0) :
    bb1InvStep s y / bb2InvStep s y = Real.cos (InnerProductGeometry.angle s y) ^ 2 := by
  rw [bb1InvStep_def, bb2InvStep_def, InnerProductGeometry.cos_angle,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hs0 : ‖s‖ ≠ 0 := norm_ne_zero_iff.mpr hs
  have hy0 : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  field_simp [hs0, hy0, hsy]

theorem bb2Step_div_bb1Step_eq_cos_sq {s y : H} (hs : s ≠ 0) (hy : y ≠ 0)
    (hsy : ⟪s, y⟫_ℝ ≠ 0) :
    bb2Step s y / bb1Step s y = Real.cos (InnerProductGeometry.angle s y) ^ 2 := by
  rw [bb2Step_def, bb1Step_def, InnerProductGeometry.cos_angle,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hs0 : ‖s‖ ≠ 0 := norm_ne_zero_iff.mpr hs
  have hy0 : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  field_simp [hs0, hy0, hsy]

end GenericStepsizes

section QuadraticStepsizes

variable {n d : ℕ}

/-- Rectangular matrix operator `U.toEuclideanLin.toContinuousLinearMap` from
`EuclideanSpace ℝ (Fin d)` to `EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def rectOp (U : Matrix (Fin n) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  U.toEuclideanLin.toContinuousLinearMap

theorem rectOp_def (U : Matrix (Fin n) (Fin d) ℝ) :
    rectOp U = U.toEuclideanLin.toContinuousLinearMap := rfl

theorem rectOp_apply (U : Matrix (Fin n) (Fin d) ℝ) (c : EuclideanSpace ℝ (Fin d)) :
    rectOp U c = U.toEuclideanLin c := rfl

/-- Square matrix operator `A.toEuclideanLin.toContinuousLinearMap` on
`EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def matOp (A : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  A.toEuclideanLin.toContinuousLinearMap

theorem matOp_def (A : Matrix (Fin n) (Fin n) ℝ) :
    matOp A = A.toEuclideanLin.toContinuousLinearMap := rfl

theorem matOp_apply (A : Matrix (Fin n) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    matOp A s = A.toEuclideanLin s := rfl

theorem matOp_isSelfAdjoint {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    IsSelfAdjoint (matOp A) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  exact Matrix.isSymmetric_toEuclideanLin_iff.mpr hA

theorem matOp_isSPD {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    Optimization.IsSPD (matOp A) :=
  Optimization.isSPD_toEuclideanCLM_of_posDef hA

/-- Quadratic BB1 inverse stepsize `α^{BB1}_A(s) = ⟪s, A s⟫ / ⟪s, s⟫`. -/
@[expose] noncomputable def quadBB1InvStep (A : Matrix (Fin n) (Fin n) ℝ)
    (s : EuclideanSpace ℝ (Fin n)) : ℝ :=
  bb1InvStep s (matOp A s)

theorem quadBB1InvStep_def (A : Matrix (Fin n) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    quadBB1InvStep A s = ⟪s, matOp A s⟫_ℝ / ⟪s, s⟫_ℝ := rfl

theorem quadBB1InvStep_eq_rayleighQuotient (A : Matrix (Fin n) (Fin n) ℝ)
    (s : EuclideanSpace ℝ (Fin n)) :
    quadBB1InvStep A s = (matOp A).rayleighQuotient s := by
  rw [quadBB1InvStep_def, ContinuousLinearMap.rayleighQuotient,
    ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real, real_inner_comm,
    real_inner_self_eq_norm_sq]

theorem quadBB1InvStep_eq_matrix_rayleighQuotient (A : Matrix (Fin n) (Fin n) ℝ)
    (s : EuclideanSpace ℝ (Fin n)) :
    quadBB1InvStep A s = Matrix.rayleighQuotient A s.ofLp := by
  rw [quadBB1InvStep_eq_rayleighQuotient, Matrix.rayleighQuotient_eq_re_inner_div_sq_norm A s,
    RCLike.re_to_real, matOp_def]
  rfl

/-- Quadratic BB1 stepsize `β^{BB1}_A(s) = ‖s‖² / ⟪s, A s⟫`. -/
@[expose] noncomputable def quadBB1Step (A : Matrix (Fin n) (Fin n) ℝ)
    (s : EuclideanSpace ℝ (Fin n)) : ℝ :=
  bb1Step s (matOp A s)

theorem quadBB1Step_def (A : Matrix (Fin n) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    quadBB1Step A s = ⟪s, s⟫_ℝ / ⟪s, matOp A s⟫_ℝ :=
  bb1Step_def s (matOp A s)

/-- Quadratic BB2 inverse stepsize `α^{BB2}_A(s) = ⟪A s, A s⟫ / ⟪s, A s⟫`. -/
@[expose] noncomputable def quadBB2InvStep (A : Matrix (Fin n) (Fin n) ℝ)
    (s : EuclideanSpace ℝ (Fin n)) : ℝ :=
  bb2InvStep s (matOp A s)

theorem quadBB2InvStep_def (A : Matrix (Fin n) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    quadBB2InvStep A s = ⟪matOp A s, matOp A s⟫_ℝ / ⟪s, matOp A s⟫_ℝ := rfl

/-- Quadratic BB2 stepsize `β^{BB2}_A(s) = ⟪s, A s⟫ / ‖A s‖²`. -/
@[expose] noncomputable def quadBB2Step (A : Matrix (Fin n) (Fin n) ℝ)
    (s : EuclideanSpace ℝ (Fin n)) : ℝ :=
  bb2Step s (matOp A s)

theorem quadBB2Step_def (A : Matrix (Fin n) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    quadBB2Step A s = ⟪s, matOp A s⟫_ℝ / ⟪matOp A s, matOp A s⟫_ℝ :=
  bb2Step_def s (matOp A s)

/-- Quadratic TBB inverse stepsize `α_A(s, τ) = ⟪(A - τ I) s, A s⟫ / ⟪s, (A - τ I) s⟫`
(Section 3, Eq. (3)). -/
@[expose] noncomputable def quadTBBInvStep (A : Matrix (Fin n) (Fin n) ℝ)
    (s : EuclideanSpace ℝ (Fin n)) (τ : ℝ) : ℝ :=
  tbbInvStep s (matOp A s) τ

theorem quadTBBInvStep_def (A : Matrix (Fin n) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin n))
    (τ : ℝ) :
    quadTBBInvStep A s τ =
      ⟪matOp A s, matOp A s - τ • s⟫_ℝ / ⟪s, matOp A s - τ • s⟫_ℝ := rfl

/-- Quadratic TBB stepsize `β_A(s, τ) = ⟪s, (A - τ I) s⟫ / ⟪(A - τ I) s, A s⟫`
(Section 3, Eq. (4)). -/
@[expose] noncomputable def quadTBBStep (A : Matrix (Fin n) (Fin n) ℝ)
    (s : EuclideanSpace ℝ (Fin n)) (τ : ℝ) : ℝ :=
  tbbStep s (matOp A s) τ

theorem quadTBBStep_def (A : Matrix (Fin n) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin n))
    (τ : ℝ) :
    quadTBBStep A s τ =
      ⟪s, matOp A s - τ • s⟫_ℝ / ⟪matOp A s, matOp A s - τ • s⟫_ℝ := rfl

@[simp]
theorem quadTBBInvStep_zero (A : Matrix (Fin n) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    quadTBBInvStep A s 0 = quadBB2InvStep A s :=
  tbbInvStep_zero s (matOp A s)

@[simp]
theorem quadTBBStep_zero (A : Matrix (Fin n) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    quadTBBStep A s 0 = quadBB2Step A s :=
  tbbStep_zero s (matOp A s)

theorem quadTBBInvStep_eq_shifted_quad (A : Matrix (Fin n) (Fin n) ℝ)
    (s : EuclideanSpace ℝ (Fin n)) (τ : ℝ) :
    quadTBBInvStep A s τ =
      (⟪matOp A s, matOp A s⟫_ℝ - τ * ⟪matOp A s, s⟫_ℝ) /
        (⟪s, matOp A s⟫_ℝ - τ * ⟪s, s⟫_ℝ) := by
  rw [quadTBBInvStep_def, inner_sub_right, inner_smul_right, inner_sub_right, inner_smul_right]

theorem quadTBBStep_eq_shifted_quad (A : Matrix (Fin n) (Fin n) ℝ)
    (s : EuclideanSpace ℝ (Fin n)) (τ : ℝ) :
    quadTBBStep A s τ =
      (⟪s, matOp A s⟫_ℝ - τ * ⟪s, s⟫_ℝ) /
        (⟪matOp A s, matOp A s⟫_ℝ - τ * ⟪matOp A s, s⟫_ℝ) := by
  rw [quadTBBStep_def, inner_sub_right, inner_smul_right, inner_sub_right, inner_smul_right]

theorem quadTBBInvStep_eq_harmonic_rayleigh {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (s : EuclideanSpace ℝ (Fin n)) (τ : ℝ)
    (hden : ⟪s, matOp A s - τ • s⟫_ℝ ≠ 0) :
    quadTBBInvStep A s τ =
      ⟪matOp A s - τ • s, matOp A s - τ • s⟫_ℝ / ⟪s, matOp A s - τ • s⟫_ℝ + τ := by
  have hsymm : ⟪s, matOp A s⟫_ℝ = ⟪matOp A s, s⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, (matOp_isSelfAdjoint hA).adjoint_eq]
  have hnum : ⟪matOp A s - τ • s, matOp A s - τ • s⟫_ℝ + τ * ⟪s, matOp A s - τ • s⟫_ℝ =
      ⟪matOp A s, matOp A s - τ • s⟫_ℝ := by
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial]
    rw [hsymm]
    ring
  rw [quadTBBInvStep_def]
  field_simp [hden]
  linarith

end QuadraticStepsizes

section HarmonicRayleighRitz

variable {n d : ℕ}

/-- Standard Rayleigh–Ritz Galerkin condition for subspace basis `U : Matrix (Fin n) (Fin d) ℝ`
and pair `(θ, c)` (Section 2): `A U c - θ U c ⊥ range U`. -/
def IsStandardRitzPair (A : Matrix (Fin n) (Fin n) ℝ) (U : Matrix (Fin n) (Fin d) ℝ)
    (θ : ℝ) (c : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ w : EuclideanSpace ℝ (Fin d),
    ⟪rectOp U w, matOp A (rectOp U c) - θ • rectOp U c⟫_ℝ = 0

/-- Standard Rayleigh–Ritz Galerkin condition is equivalent to the projected eigenvalue equation
`Uᵀ A U c = θ Uᵀ U c` (Section 2). -/
theorem isStandardRitzPair_iff_mulVec (A : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix (Fin n) (Fin d) ℝ) (θ : ℝ) (c : EuclideanSpace ℝ (Fin d)) :
    IsStandardRitzPair A U θ c ↔
      (Uᵀ * A * U).toEuclideanLin c = θ • (Uᵀ * U).toEuclideanLin c := by
  unfold IsStandardRitzPair
  have h1 : ∀ w : EuclideanSpace ℝ (Fin d),
      ⟪w, (Uᵀ * A * U).toEuclideanLin c⟫_ℝ = ⟪rectOp U w, matOp A (rectOp U c)⟫_ℝ := by
    intro w
    have hred := Optimization.reducedOp_toEuclideanCLM A U
    have h2 := congr_arg (fun T ↦ ⟪w, T c⟫_ℝ) hred
    simpa [Optimization.reducedOp_apply, ContinuousLinearMap.adjoint_inner_right,
      rectOp_apply, matOp_apply] using h2.symm
  have h2 : ∀ w : EuclideanSpace ℝ (Fin d),
      ⟪w, (Uᵀ * U).toEuclideanLin c⟫_ℝ = ⟪rectOp U w, rectOp U c⟫_ℝ := by
    intro w
    have hred := Optimization.reducedOp_toEuclideanCLM (1 : Matrix (Fin n) (Fin n) ℝ) U
    have h3 := congr_arg (fun T ↦ ⟪w, T c⟫_ℝ) hred
    simpa [Optimization.reducedOp_apply, ContinuousLinearMap.adjoint_inner_right,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, rectOp_apply] using h3.symm
  refine ⟨fun h ↦ ?_, fun h w ↦ ?_⟩
  · apply ext_inner_left ℝ
    intro w
    have hw := h w
    rw [inner_sub_right, inner_smul_right, sub_eq_zero] at hw
    rw [inner_smul_right, h1, h2]
    exact hw
  · have hw := congr_arg (fun z ↦ ⟪w, z⟫_ℝ) h
    rw [inner_smul_right, h1, h2] at hw
    rw [inner_sub_right, inner_smul_right, sub_eq_zero]
    exact hw

/-- Harmonic Rayleigh–Ritz Galerkin condition with target `τ`:
`(A - τ I)⁻¹ U c - (θ - τ)⁻¹ U c ⊥ (A - τ I)² (range U)` (Section 2). -/
def IsHarmonicRitzPair (A : Matrix (Fin n) (Fin n) ℝ) (U : Matrix (Fin n) (Fin d) ℝ)
    (τ θ : ℝ) (c : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ w : EuclideanSpace ℝ (Fin d),
    ⟪matOp ((A - τ • 1) ^ 2) (rectOp U w),
      matOp (A - τ • 1)⁻¹ (rectOp U c) - (θ - τ)⁻¹ • rectOp U c⟫_ℝ = 0

/-- Equivalence of the three harmonic Rayleigh–Ritz formulations in Section 2:
1. `(A - τ I)⁻¹ U c - (θ - τ)⁻¹ U c ⊥ (A - τ I)² (range U)`,
2. `(A - τ I)⁻¹ u - (θ - τ)⁻¹ u ⊥ (A - τ I) (range U)` for `u = (A - τ I) U c` when `A` is
   symmetric,
3. Generalized pencil condition `Uᵀ (A - τ I) A U c = θ Uᵀ (A - τ I) U c` (for `θ ≠ τ`). -/
theorem harmonicRitz_galerkin_tfae {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (U : Matrix (Fin n) (Fin d) ℝ) {τ θ : ℝ} (hτ : IsUnit (A - τ • 1).det) (hθ : θ ≠ τ)
    (c : EuclideanSpace ℝ (Fin d)) :
    List.TFAE
      [ IsHarmonicRitzPair A U τ θ c,
        ∀ w : EuclideanSpace ℝ (Fin d),
          ⟪matOp (A - τ • 1) (rectOp U w),
            matOp (A - τ • 1)⁻¹ (matOp (A - τ • 1) (rectOp U c)) -
              (θ - τ)⁻¹ • matOp (A - τ • 1) (rectOp U c)⟫_ℝ = 0,
        ∀ w : EuclideanSpace ℝ (Fin d),
          ⟪rectOp U w,
            matOp ((A - τ • 1) * A) (rectOp U c) -
              θ • matOp (A - τ • 1) (rectOp U c)⟫_ℝ = 0 ] := by
  have hshift_symm : (A - τ • 1).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hA.eq, star_trivial]
  have hinv_cancel : ∀ z : EuclideanSpace ℝ (Fin n),
      matOp (A - τ • 1) (matOp (A - τ • 1)⁻¹ z) = z := by
    intro z
    ext i
    simp only [matOp_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    rw [Matrix.mul_nonsing_inv _ hτ, Matrix.one_mulVec]
  have hsq_apply : ∀ z : EuclideanSpace ℝ (Fin n),
      matOp ((A - τ • 1) ^ 2) z = matOp (A - τ • 1) (matOp (A - τ • 1) z) := by
    intro z
    ext i
    simp [pow_two, matOp_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hadj_shift : ∀ x y : EuclideanSpace ℝ (Fin n),
      ⟪matOp (A - τ • 1) x, y⟫_ℝ = ⟪x, matOp (A - τ • 1) y⟫_ℝ := by
    intro x y
    rw [← ContinuousLinearMap.adjoint_inner_right, (matOp_isSelfAdjoint hshift_symm).adjoint_eq]
  have hθτ : θ - τ ≠ 0 := sub_ne_zero.mpr hθ
  have hid_second : matOp (A - τ • 1)
      (rectOp U c - (θ - τ)⁻¹ • matOp (A - τ • 1) (rectOp U c)) =
      -(θ - τ)⁻¹ • (matOp ((A - τ • 1) * A) (rectOp U c) -
        θ • matOp (A - τ • 1) (rectOp U c)) := by
    have hcoeff : (1 : ℝ) + (θ - τ)⁻¹ * τ = (θ - τ)⁻¹ * θ := by
      field_simp [hθτ]
      ring
    ext i
    simp only [matOp_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      PiLp.sub_apply, PiLp.smul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_toLp,
      Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul,
      Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
    linear_combination ((A *ᵥ (rectOp U c).ofLp) i - τ * (rectOp U c).ofLp i) * hcoeff
  tfae_have 1 → 3 := by
    intro h1 w
    have hw := h1 w
    rw [hsq_apply, hadj_shift, hadj_shift] at hw
    simp only [map_sub, map_smul, hinv_cancel] at hw
    rw [← map_smul (matOp (A - τ • 1)), ← map_sub (matOp (A - τ • 1)),
      hid_second, inner_smul_right, mul_eq_zero, neg_eq_zero, inv_eq_zero] at hw
    exact hw.resolve_left hθτ
  tfae_have 3 → 2 := by
    intro h3 w
    rw [hadj_shift]
    simp only [map_sub, map_smul, hinv_cancel]
    rw [← map_smul (matOp (A - τ • 1)), ← map_sub (matOp (A - τ • 1)),
      hid_second, inner_smul_right, h3 w, mul_zero]
  tfae_have 2 → 1 := by
    intro h2 w
    have hw := h2 w
    rw [hadj_shift] at hw
    simp only [map_sub, map_smul, hinv_cancel] at hw
    rw [← map_smul (matOp (A - τ • 1)), ← map_sub (matOp (A - τ • 1)),
      hid_second, inner_smul_right, mul_eq_zero, neg_eq_zero, inv_eq_zero] at hw
    have hstep3 := hw.resolve_left hθτ
    rw [hsq_apply, hadj_shift, hadj_shift]
    simp only [map_sub, map_smul, hinv_cancel]
    rw [← map_smul (matOp (A - τ • 1)), ← map_sub (matOp (A - τ • 1)),
      hid_second, inner_smul_right, hstep3, mul_zero]
  tfae_finish

/-- Harmonic Ritz value formula (Section 2, Eq. (2)):
`θ̃ = ⟪(A - τ I) ũ, (A - τ I) ũ⟫ / ⟪ũ, (A - τ I) ũ⟫ + τ =
⟪(A - τ I) ũ, A ũ⟫ / ⟪ũ, (A - τ I) ũ⟫`. -/
theorem harmonicRitzValue_eq_add_target {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {U : Matrix (Fin n) (Fin d) ℝ} {τ θ : ℝ} {c : EuclideanSpace ℝ (Fin d)}
    (hpair : ∀ w : EuclideanSpace ℝ (Fin d),
      ⟪rectOp U w,
        matOp ((A - τ • 1) * A) (rectOp U c) -
          θ • matOp (A - τ • 1) (rectOp U c)⟫_ℝ = 0)
    (hden : ⟪rectOp U c, matOp (A - τ • 1) (rectOp U c)⟫_ℝ ≠ 0) :
    θ = ⟪matOp (A - τ • 1) (rectOp U c), matOp (A - τ • 1) (rectOp U c)⟫_ℝ /
          ⟪rectOp U c, matOp (A - τ • 1) (rectOp U c)⟫_ℝ + τ ∧
      θ = ⟪matOp (A - τ • 1) (rectOp U c), matOp A (rectOp U c)⟫_ℝ /
          ⟪rectOp U c, matOp (A - τ • 1) (rectOp U c)⟫_ℝ := by
  have hc := hpair c
  rw [inner_sub_right, inner_smul_right, sub_eq_zero] at hc
  have hshift_symm : (A - τ • 1).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hA.eq, star_trivial]
  have hadj : ⟪rectOp U c, matOp ((A - τ • 1) * A) (rectOp U c)⟫_ℝ =
      ⟪matOp (A - τ • 1) (rectOp U c), matOp A (rectOp U c)⟫_ℝ := by
    have hmul : matOp ((A - τ • 1) * A) (rectOp U c) =
        matOp (A - τ • 1) (matOp A (rectOp U c)) := by
      ext i
      simp [matOp_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    rw [hmul, real_inner_comm, ← ContinuousLinearMap.adjoint_inner_right,
      (matOp_isSelfAdjoint hshift_symm).adjoint_eq, real_inner_comm]
  have hθ2 : θ = ⟪matOp (A - τ • 1) (rectOp U c), matOp A (rectOp U c)⟫_ℝ /
      ⟪rectOp U c, matOp (A - τ • 1) (rectOp U c)⟫_ℝ := by
    rw [← hadj, hc]
    field_simp [hden]
  have hsub : matOp (A - τ • 1) (rectOp U c) = matOp A (rectOp U c) - τ • rectOp U c := by
    ext i
    simp [matOp_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hθ1 : θ = ⟪matOp (A - τ • 1) (rectOp U c), matOp (A - τ • 1) (rectOp U c)⟫_ℝ /
      ⟪rectOp U c, matOp (A - τ • 1) (rectOp U c)⟫_ℝ + τ := by
    rw [hθ2]
    field_simp [hden]
    simp only [hsub, inner_sub_right, inner_smul_right, inner_sub_left, inner_smul_left,
      conj_trivial, real_inner_comm (matOp A (rectOp U c)) (rectOp U c)]
    ring
  exact ⟨hθ1, hθ2⟩

/-- Equivalence of the third harmonic Rayleigh–Ritz Galerkin condition with the matrix-pencil
eigenvalue problem `Uᵀ (A - τ I) A U c = θ Uᵀ (A - τ I) U c` (Section 2). -/
theorem harmonicRitz_pencil_iff (A : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix (Fin n) (Fin d) ℝ) (τ θ : ℝ) (c : EuclideanSpace ℝ (Fin d)) :
    (∀ w : EuclideanSpace ℝ (Fin d),
      ⟪rectOp U w,
        matOp ((A - τ • 1) * A) (rectOp U c) -
          θ • matOp (A - τ • 1) (rectOp U c)⟫_ℝ = 0) ↔
    (Uᵀ * (A - τ • 1) * A * U).toEuclideanLin c =
      θ • (Uᵀ * (A - τ • 1) * U).toEuclideanLin c := by
  have h1 : ∀ w : EuclideanSpace ℝ (Fin d),
      ⟪w, (Uᵀ * (A - τ • 1) * A * U).toEuclideanLin c⟫_ℝ =
        ⟪rectOp U w, matOp ((A - τ • 1) * A) (rectOp U c)⟫_ℝ := by
    intro w
    have hassoc : Uᵀ * (A - τ • 1) * A * U = Uᵀ * ((A - τ • 1) * A) * U := by
      simp only [Matrix.mul_assoc]
    rw [hassoc]
    have hred := Optimization.reducedOp_toEuclideanCLM ((A - τ • 1) * A) U
    have h2 := congr_arg (fun T ↦ ⟪w, T c⟫_ℝ) hred
    dsimp [Optimization.reducedOp_apply] at h2
    rw [ContinuousLinearMap.adjoint_inner_right] at h2
    exact h2.symm
  have h2 : ∀ w : EuclideanSpace ℝ (Fin d),
      ⟪w, (Uᵀ * (A - τ • 1) * U).toEuclideanLin c⟫_ℝ =
        ⟪rectOp U w, matOp (A - τ • 1) (rectOp U c)⟫_ℝ := by
    intro w
    have hred := Optimization.reducedOp_toEuclideanCLM (A - τ • 1) U
    have h3 := congr_arg (fun T ↦ ⟪w, T c⟫_ℝ) hred
    dsimp [Optimization.reducedOp_apply] at h3
    rw [ContinuousLinearMap.adjoint_inner_right] at h3
    exact h3.symm
  refine ⟨fun h ↦ ?_, fun h w ↦ ?_⟩
  · apply ext_inner_left ℝ
    intro w
    have hw := h w
    rw [inner_sub_right, inner_smul_right, sub_eq_zero] at hw
    rw [inner_smul_right, h1, h2]
    exact hw
  · have hw := congr_arg (fun z ↦ ⟪w, z⟫_ℝ) h
    rw [inner_smul_right, h1, h2] at hw
    rw [inner_sub_right, inner_smul_right, sub_eq_zero]
    exact hw

/-- Equivalence between `IsHarmonicRitzPair` and the matrix-pencil eigenvalue problem
`Uᵀ (A - τ I) A U c = θ Uᵀ (A - τ I) U c` (Section 2). -/
theorem isHarmonicRitzPair_iff_pencil {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (U : Matrix (Fin n) (Fin d) ℝ) {τ θ : ℝ} (hτ : IsUnit (A - τ • 1).det) (hθ : θ ≠ τ)
    (c : EuclideanSpace ℝ (Fin d)) :
    IsHarmonicRitzPair A U τ θ c ↔
      (Uᵀ * (A - τ • 1) * A * U).toEuclideanLin c =
        θ • (Uᵀ * (A - τ • 1) * U).toEuclideanLin c :=
  ((harmonicRitz_galerkin_tfae hA U hτ hθ c).out 1 3).trans
    (harmonicRitz_pencil_iff A U τ θ c)

end HarmonicRayleighRitz

section SpectrumAndCondition

variable {n : ℕ}

private theorem eigenvalues_fin_cast {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric)
    {m k : ℕ} (hm : Module.finrank ℝ E = m) (hk : Module.finrank ℝ E = k)
    (heq : m = k) (j : Fin k) :
    hT.eigenvalues hk j = hT.eigenvalues hm (j.cast heq.symm) := by
  subst heq
  rfl

/-- Ascending eigenvalues `0 < λ₁ ≤ λ₂ ≤ ⋯ ≤ λₙ` of a real symmetric matrix
`A : Matrix (Fin n) (Fin n) ℝ` (Section 2, `0 < λ₁ ≤ ⋯ ≤ λₙ`). -/
noncomputable def sortedEigenvalues {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (i : Fin n) : ℝ :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues finrank_euclideanSpace_fin i.rev

theorem sortedEigenvalues_eq_eigenvaluesInc {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (i : Fin n) :
    sortedEigenvalues hA i = hA.eigenvaluesInc (i.cast (Fintype.card_fin n).symm) := by
  rw [sortedEigenvalues, Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvalues₀]
  have hcast := eigenvalues_fin_cast (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA)
    finrank_euclideanSpace finrank_euclideanSpace_fin (Fintype.card_fin n) i.rev
  have hrev : (i.cast (Fintype.card_fin n).symm).rev = i.rev.cast (Fintype.card_fin n).symm :=
    Fin.ext (by simp [Fintype.card_fin])
  rwa [← hrev] at hcast

theorem sortedEigenvalues_monotone {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    Monotone (sortedEigenvalues hA) := fun _ _ hij ↦
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues_antitone
    finrank_euclideanSpace_fin (Fin.rev_le_rev.mpr hij)

/-- Orthonormal basis of eigenvectors `v₁, …, vₙ` corresponding to `sortedEigenvalues hA`
(Section 5). -/
noncomputable def sortedEigenvectorBasis {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis
    finrank_euclideanSpace_fin).reindex Fin.revPerm

theorem matOp_sortedEigenvectorBasis {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (i : Fin n) :
    matOp A (sortedEigenvectorBasis hA i) =
      sortedEigenvalues hA i • sortedEigenvectorBasis hA i := by
  simp [sortedEigenvectorBasis, sortedEigenvalues, matOp_apply]

theorem sortedEigenvalues_pos {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (i : Fin n) :
    0 < sortedEigenvalues hA.isHermitian i := by
  have hspd := matOp_isSPD hA
  have hv_ne : sortedEigenvectorBasis hA.isHermitian i ≠ 0 :=
    (sortedEigenvectorBasis hA.isHermitian).orthonormal.ne_zero i
  have hv_norm : ‖sortedEigenvectorBasis hA.isHermitian i‖ = 1 :=
    (sortedEigenvectorBasis hA.isHermitian).orthonormal.1 i
  have hpos := hspd.inner_pos hv_ne
  rw [matOp_sortedEigenvectorBasis, inner_smul_right, real_inner_self_eq_norm_sq, hv_norm] at hpos
  simpa using hpos

/-- Smallest eigenvalue `λ₁` of an SPD matrix `A : Matrix (Fin n) (Fin n) ℝ`
(`Matrix.IsHermitian.minEigenvalue`, for `n > 0`). -/
noncomputable abbrev lambdaMin {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) [NeZero n] : ℝ :=
  hA.isHermitian.minEigenvalue

/-- Largest eigenvalue `λₙ` of an SPD matrix `A : Matrix (Fin n) (Fin n) ℝ`
(`Matrix.IsHermitian.maxEigenvalue`, for `n > 0`). -/
noncomputable abbrev lambdaMax {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) [NeZero n] : ℝ :=
  hA.isHermitian.maxEigenvalue

theorem lambdaMin_eq_sortedEigenvalues {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) [NeZero n] :
    lambdaMin hA = sortedEigenvalues hA.isHermitian ⟨0, NeZero.pos n⟩ := by
  dsimp only [lambdaMin]
  rw [Matrix.IsHermitian.minEigenvalue_def, sortedEigenvalues_eq_eigenvaluesInc]
  congr 1

theorem lambdaMax_eq_sortedEigenvalues {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) [NeZero n] :
    lambdaMax hA =
      sortedEigenvalues hA.isHermitian ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ := by
  dsimp only [lambdaMax]
  rw [Matrix.IsHermitian.maxEigenvalue_eq_eigenvaluesInc_last, sortedEigenvalues_eq_eigenvaluesInc]
  congr 1
  ext
  simp [Fintype.card_fin]

theorem lambdaMin_pos {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) [NeZero n] :
    0 < lambdaMin hA :=
  hA.minEigenvalue_pos

theorem lambdaMax_pos {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) [NeZero n] :
    0 < lambdaMax hA :=
  lt_of_lt_of_le (lambdaMin_pos hA) hA.isHermitian.minEigenvalue_le_maxEigenvalue

theorem lambdaMin_le_sortedEigenvalues {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) [NeZero n]
    (i : Fin n) :
    lambdaMin hA ≤ sortedEigenvalues hA.isHermitian i := by
  rw [sortedEigenvalues_eq_eigenvaluesInc]
  exact hA.isHermitian.minEigenvalue_le_eigenvaluesInc _

theorem sortedEigenvalues_le_lambdaMax {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) [NeZero n]
    (i : Fin n) :
    sortedEigenvalues hA.isHermitian i ≤ lambdaMax hA := by
  rw [sortedEigenvalues_eq_eigenvaluesInc]
  exact hA.isHermitian.eigenvaluesInc_le_maxEigenvalue _

theorem lambdaMin_le_lambdaMax {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) [NeZero n] :
    lambdaMin hA ≤ lambdaMax hA :=
  hA.isHermitian.minEigenvalue_le_maxEigenvalue

/-- Spectral characterization `Matrix.l2CondNumber A = λₙ / λ₁` of the Euclidean condition
number `‖A‖ * ‖A⁻¹‖` for an SPD matrix `A` (Section 3.5, Eq. (11)). -/
theorem l2CondNumber_eq_lambdaMax_div_lambdaMin {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    [NeZero n] :
    A.l2CondNumber = lambdaMax hA / lambdaMin hA := by
  rw [Matrix.l2CondNumber_def]
  exact Matrix.PosDef.l2_opNorm_mul_l2_opNorm_inv hA

/-- Shifted Euclidean spectral condition number
`κ(A - τ I) = (max_i |λ_i - τ|) / (min_i |λ_i - τ|)` (Section 3.5), equalling
`(λₙ - τ) / (λ₁ - τ)` when `τ < λ₁` and `(τ - λ₁) / (τ - λₙ)` when `τ > λₙ`. -/
noncomputable def shiftedCondNumber {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) [NeZero n]
    (τ : ℝ) : ℝ :=
  (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |sortedEigenvalues hA.isHermitian i - τ|) /
    (Finset.univ.inf' Finset.univ_nonempty fun i ↦ |sortedEigenvalues hA.isHermitian i - τ|)

theorem shiftedCondNumber_of_lt {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) [NeZero n]
    {τ : ℝ} (hτ : τ < lambdaMin hA) :
    shiftedCondNumber hA τ = (lambdaMax hA - τ) / (lambdaMin hA - τ) := by
  have hsup : (Finset.univ.sup' Finset.univ_nonempty fun i ↦
      |sortedEigenvalues hA.isHermitian i - τ|) = lambdaMax hA - τ := by
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro i _
      have hpos : 0 ≤ sortedEigenvalues hA.isHermitian i - τ :=
        sub_nonneg.mpr (hτ.le.trans (lambdaMin_le_sortedEigenvalues hA i))
      rw [abs_of_nonneg hpos]
      exact sub_le_sub_right (sortedEigenvalues_le_lambdaMax hA i) τ
    · have hmem := Finset.le_sup' (fun i ↦ |sortedEigenvalues hA.isHermitian i - τ|)
        (Finset.mem_univ ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)
      have hpos : 0 ≤ lambdaMax hA - τ := sub_nonneg.mpr (hτ.le.trans (lambdaMin_le_lambdaMax hA))
      rwa [← lambdaMax_eq_sortedEigenvalues hA, abs_of_nonneg hpos] at hmem
  have hinf : (Finset.univ.inf' Finset.univ_nonempty fun i ↦
      |sortedEigenvalues hA.isHermitian i - τ|) = lambdaMin hA - τ := by
    apply le_antisymm
    · have hmem := Finset.inf'_le (fun i ↦ |sortedEigenvalues hA.isHermitian i - τ|)
        (Finset.mem_univ ⟨0, NeZero.pos n⟩)
      have hpos : 0 ≤ lambdaMin hA - τ := sub_nonneg.mpr hτ.le
      rwa [← lambdaMin_eq_sortedEigenvalues hA, abs_of_nonneg hpos] at hmem
    · rw [Finset.le_inf'_iff]
      intro i _
      have hpos : 0 ≤ sortedEigenvalues hA.isHermitian i - τ :=
        sub_nonneg.mpr (hτ.le.trans (lambdaMin_le_sortedEigenvalues hA i))
      rw [abs_of_nonneg hpos]
      exact sub_le_sub_right (lambdaMin_le_sortedEigenvalues hA i) τ
  rw [shiftedCondNumber, hsup, hinf]

theorem shiftedCondNumber_of_gt {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) [NeZero n]
    {τ : ℝ} (hτ : lambdaMax hA < τ) :
    shiftedCondNumber hA τ = (τ - lambdaMin hA) / (τ - lambdaMax hA) := by
  have hsup : (Finset.univ.sup' Finset.univ_nonempty fun i ↦
      |sortedEigenvalues hA.isHermitian i - τ|) = τ - lambdaMin hA := by
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro i _
      have hnonpos : sortedEigenvalues hA.isHermitian i - τ ≤ 0 :=
        sub_nonpos.mpr ((sortedEigenvalues_le_lambdaMax hA i).trans hτ.le)
      rw [abs_of_nonpos hnonpos, neg_sub]
      exact sub_le_sub_left (lambdaMin_le_sortedEigenvalues hA i) τ
    · have hmem := Finset.le_sup' (fun i ↦ |sortedEigenvalues hA.isHermitian i - τ|)
        (Finset.mem_univ ⟨0, NeZero.pos n⟩)
      have hnonpos : lambdaMin hA - τ ≤ 0 :=
        sub_nonpos.mpr ((lambdaMin_le_lambdaMax hA).trans hτ.le)
      rw [← lambdaMin_eq_sortedEigenvalues hA, abs_of_nonpos hnonpos, neg_sub] at hmem
      exact hmem
  have hinf : (Finset.univ.inf' Finset.univ_nonempty fun i ↦
      |sortedEigenvalues hA.isHermitian i - τ|) = τ - lambdaMax hA := by
    apply le_antisymm
    · have hmem := Finset.inf'_le (fun i ↦ |sortedEigenvalues hA.isHermitian i - τ|)
        (Finset.mem_univ ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)
      have hnonpos : lambdaMax hA - τ ≤ 0 := sub_nonpos.mpr hτ.le
      rw [← lambdaMax_eq_sortedEigenvalues hA, abs_of_nonpos hnonpos, neg_sub] at hmem
      exact hmem
    · rw [Finset.le_inf'_iff]
      intro i _
      have hnonpos : sortedEigenvalues hA.isHermitian i - τ ≤ 0 :=
        sub_nonpos.mpr ((sortedEigenvalues_le_lambdaMax hA i).trans hτ.le)
      rw [abs_of_nonpos hnonpos, neg_sub]
      exact sub_le_sub_left (sortedEigenvalues_le_lambdaMax hA i) τ
  rw [shiftedCondNumber, hsup, hinf]

@[simp]
theorem shiftedCondNumber_zero {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) [NeZero n] :
    shiftedCondNumber hA 0 = A.l2CondNumber := by
  rw [shiftedCondNumber_of_lt hA (lambdaMin_pos hA), l2CondNumber_eq_lambdaMax_div_lambdaMin hA]
  ring

private theorem sortedEigenvectorBasis_repr_matOp {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (s : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (sortedEigenvectorBasis hA).repr (matOp A s) i =
      sortedEigenvalues hA i * (sortedEigenvectorBasis hA).repr s i := by
  rw [OrthonormalBasis.repr_apply_apply, ← (matOp_isSelfAdjoint hA).adjoint_eq,
    ContinuousLinearMap.adjoint_inner_right, matOp_sortedEigenvectorBasis,
    inner_smul_left, conj_trivial, OrthonormalBasis.repr_apply_apply]

private theorem inner_self_eq_sum_repr_sq {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (s : EuclideanSpace ℝ (Fin n)) :
    ⟪s, s⟫_ℝ = ∑ i : Fin n, ((sortedEigenvectorBasis hA).repr s i) ^ 2 := by
  rw [← (sortedEigenvectorBasis hA).repr.inner_map_map s s, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [sq]

private theorem inner_matOp_eq_sum_repr_sq {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (s : EuclideanSpace ℝ (Fin n)) :
    ⟪s, matOp A s⟫_ℝ =
      ∑ i : Fin n, sortedEigenvalues hA i * ((sortedEigenvectorBasis hA).repr s i) ^ 2 := by
  rw [← (sortedEigenvectorBasis hA).repr.inner_map_map s (matOp A s), PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sortedEigenvectorBasis_repr_matOp]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private theorem inner_matOp_self_eq_sum_repr_sq {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (s : EuclideanSpace ℝ (Fin n)) :
    ⟪matOp A s, matOp A s⟫_ℝ =
      ∑ i : Fin n, sortedEigenvalues hA i ^ 2 * ((sortedEigenvectorBasis hA).repr s i) ^ 2 := by
  rw [← (sortedEigenvectorBasis hA).repr.inner_map_map (matOp A s) (matOp A s), PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sortedEigenvectorBasis_repr_matOp]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- Rayleigh quotient lower and upper bounds `λ₁ ≤ ⟪s, A s⟫ / ⟪s, s⟫ ≤ λₙ` for `s ≠ 0`. -/
theorem lambdaMin_le_quadBB1InvStep {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) [NeZero n]
    {s : EuclideanSpace ℝ (Fin n)} (hs : s ≠ 0) :
    lambdaMin hA ≤ quadBB1InvStep A s := by
  have hss : 0 < ⟪s, s⟫_ℝ := real_inner_self_pos.mpr hs
  rw [quadBB1InvStep_def, le_div_iff₀ hss, inner_self_eq_sum_repr_sq hA.isHermitian,
    inner_matOp_eq_sum_repr_sq hA.isHermitian, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (lambdaMin_le_sortedEigenvalues hA i) (sq_nonneg _)

theorem quadBB1InvStep_le_lambdaMax {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) [NeZero n]
    {s : EuclideanSpace ℝ (Fin n)} (hs : s ≠ 0) :
    quadBB1InvStep A s ≤ lambdaMax hA := by
  have hss : 0 < ⟪s, s⟫_ℝ := real_inner_self_pos.mpr hs
  rw [quadBB1InvStep_def, div_le_iff₀ hss, inner_self_eq_sum_repr_sq hA.isHermitian,
    inner_matOp_eq_sum_repr_sq hA.isHermitian, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (sortedEigenvalues_le_lambdaMax hA i) (sq_nonneg _)

end SpectrumAndCondition

section NonEigenvectorAPI

variable {n : ℕ}

/-- `s` is not a scalar multiple of any eigenvector of `A` (Proposition 1 hypothesis). -/
@[expose] def NotEigenvector (A : Matrix (Fin n) (Fin n) ℝ)
    (s : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ μ : ℝ, matOp A s ≠ μ • s

theorem notEigenvector_iff (A : Matrix (Fin n) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    NotEigenvector A s ↔ ∀ μ : ℝ, matOp A s ≠ μ • s := Iff.rfl

theorem NotEigenvector.ne_zero {A : Matrix (Fin n) (Fin n) ℝ} {s : EuclideanSpace ℝ (Fin n)}
    (hs : NotEigenvector A s) : s ≠ 0 := by
  intro h0
  apply hs 0
  simp [h0]

theorem NotEigenvector.map_ne_zero {A : Matrix (Fin n) (Fin n) ℝ} {s : EuclideanSpace ℝ (Fin n)}
    (hs : NotEigenvector A s) : matOp A s ≠ 0 := by
  intro h0
  apply hs 0
  simpa using h0

theorem NotEigenvector.inner_pos {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {s : EuclideanSpace ℝ (Fin n)} (hs : NotEigenvector A s) :
    0 < ⟪s, matOp A s⟫_ℝ :=
  (matOp_isSPD hA).inner_pos hs.ne_zero

theorem NotEigenvector.inner_ne_zero {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {s : EuclideanSpace ℝ (Fin n)} (hs : NotEigenvector A s) :
    ⟪s, matOp A s⟫_ℝ ≠ 0 :=
  (hs.inner_pos hA).ne'

/-- Strict Cauchy–Schwarz inequality `(⟪s, A s⟫)² < ⟪s, s⟫ * ⟪A s, A s⟫` when `s` is not a
scalar multiple of an eigenvector of `A` (Proposition 1 proof). -/
theorem NotEigenvector.inner_sq_lt {A : Matrix (Fin n) (Fin n) ℝ}
    {s : EuclideanSpace ℝ (Fin n)} (hs : NotEigenvector A s) :
    ⟪s, matOp A s⟫_ℝ ^ 2 < ⟪s, s⟫_ℝ * ⟪matOp A s, matOp A s⟫_ℝ := by
  have hle : ⟪s, matOp A s⟫_ℝ ^ 2 ≤ ⟪s, s⟫_ℝ * ⟪matOp A s, matOp A s⟫_ℝ := by
    rw [sq]
    exact real_inner_mul_inner_self_le s (matOp A s)
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hss : 0 < ⟪s, s⟫_ℝ := real_inner_self_pos.mpr hs.ne_zero
  let μ : ℝ := ⟪s, matOp A s⟫_ℝ / ⟪s, s⟫_ℝ
  have h0 : ⟪matOp A s, matOp A s⟫_ℝ * ⟪s, s⟫_ℝ -
      ⟪s, matOp A s⟫_ℝ * ⟪s, matOp A s⟫_ℝ = 0 := by
    have heq' : ⟪s, matOp A s⟫_ℝ ^ 2 =
        ⟪s, s⟫_ℝ * ⟪matOp A s, matOp A s⟫_ℝ := heq
    rw [← sq, heq']
    ring
  have hnorm : ⟪matOp A s - μ • s, matOp A s - μ • s⟫_ℝ = 0 := by
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial]
    dsimp [μ]
    field_simp [hss.ne']
    rw [real_inner_comm (matOp A s) s, sq] at *
    linarith [h0]
  have hzero : matOp A s - μ • s = 0 := inner_self_eq_zero.mp hnorm
  exact hs μ (sub_eq_zero.mp hzero)

theorem NotEigenvector.quadBB1InvStep_pos {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {s : EuclideanSpace ℝ (Fin n)} (hs : NotEigenvector A s) :
    0 < quadBB1InvStep A s :=
  div_pos (hs.inner_pos hA) (real_inner_self_pos.mpr hs.ne_zero)

theorem NotEigenvector.quadBB1Step_pos {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {s : EuclideanSpace ℝ (Fin n)} (hs : NotEigenvector A s) :
    0 < quadBB1Step A s :=
  Optimization.bbStepLong_pos (hs.inner_pos hA)

theorem NotEigenvector.quadBB2InvStep_pos {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {s : EuclideanSpace ℝ (Fin n)} (hs : NotEigenvector A s) :
    0 < quadBB2InvStep A s :=
  div_pos (real_inner_self_pos.mpr hs.map_ne_zero) (hs.inner_pos hA)

theorem NotEigenvector.quadBB2Step_pos {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {s : EuclideanSpace ℝ (Fin n)} (hs : NotEigenvector A s) :
    0 < quadBB2Step A s :=
  Optimization.bbStepShort_pos (hs.inner_pos hA)

theorem NotEigenvector.quadBB1InvStep_lt_quadBB2InvStep {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {s : EuclideanSpace ℝ (Fin n)} (hs : NotEigenvector A s) :
    quadBB1InvStep A s < quadBB2InvStep A s := by
  have hss : 0 < ⟪s, s⟫_ℝ := real_inner_self_pos.mpr hs.ne_zero
  have hsAs : 0 < ⟪s, matOp A s⟫_ℝ := hs.inner_pos hA
  rw [quadBB1InvStep_def, quadBB2InvStep_def, div_lt_div_iff₀ hss hsAs]
  have hsq := hs.inner_sq_lt
  rw [sq] at hsq
  linarith

theorem NotEigenvector.quadBB2Step_lt_quadBB1Step {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {s : EuclideanSpace ℝ (Fin n)} (hs : NotEigenvector A s) :
    quadBB2Step A s < quadBB1Step A s := by
  have hsAs : 0 < ⟪s, matOp A s⟫_ℝ := hs.inner_pos hA
  have hAsAs : 0 < ⟪matOp A s, matOp A s⟫_ℝ := real_inner_self_pos.mpr hs.map_ne_zero
  rw [quadBB2Step_def, quadBB1Step_def, div_lt_div_iff₀ hAsAs hsAs]
  have hsq := hs.inner_sq_lt
  rw [sq] at hsq
  linarith

theorem NotEigenvector.lambdaMin_lt_quadBB1InvStep {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) [NeZero n] {s : EuclideanSpace ℝ (Fin n)} (hs : NotEigenvector A s) :
    lambdaMin hA < quadBB1InvStep A s := by
  refine lt_of_le_of_ne (lambdaMin_le_quadBB1InvStep hA hs.ne_zero) fun heq ↦ ?_
  let b := sortedEigenvectorBasis hA.isHermitian
  have hss : ⟪s, s⟫_ℝ ≠ 0 := (real_inner_self_pos.mpr hs.ne_zero).ne'
  rw [quadBB1InvStep_def, eq_div_iff hss, inner_matOp_eq_sum_repr_sq hA.isHermitian,
    inner_self_eq_sum_repr_sq hA.isHermitian, Finset.mul_sum] at heq
  have hdiff_zero : ∑ i : Fin n,
      (sortedEigenvalues hA.isHermitian i - lambdaMin hA) * (b.repr s i) ^ 2 = 0 := by
    simp only [sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
    exact heq.symm
  have hterm : ∀ i : Fin n,
      (sortedEigenvalues hA.isHermitian i - lambdaMin hA) * (b.repr s i) ^ 2 = 0 := by
    rw [Finset.sum_eq_zero_iff_of_nonneg] at hdiff_zero
    · exact fun i ↦ hdiff_zero i (Finset.mem_univ i)
    · intro i _
      exact mul_nonneg (sub_nonneg.mpr (lambdaMin_le_sortedEigenvalues hA i)) (sq_nonneg _)
  apply hs (lambdaMin hA)
  apply b.repr.injective
  ext i
  rw [sortedEigenvectorBasis_repr_matOp, map_smul, PiLp.smul_apply, smul_eq_mul]
  rcases mul_eq_zero.mp (hterm i) with h_eig | hcomp
  · rw [sub_eq_zero.mp h_eig]
  · simp [b, sq_eq_zero_iff.mp hcomp]

theorem NotEigenvector.quadBB1InvStep_lt_lambdaMax {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) [NeZero n] {s : EuclideanSpace ℝ (Fin n)} (hs : NotEigenvector A s) :
    quadBB1InvStep A s < lambdaMax hA := by
  refine lt_of_le_of_ne (quadBB1InvStep_le_lambdaMax hA hs.ne_zero) fun heq ↦ ?_
  let b := sortedEigenvectorBasis hA.isHermitian
  have hss : ⟪s, s⟫_ℝ ≠ 0 := (real_inner_self_pos.mpr hs.ne_zero).ne'
  rw [quadBB1InvStep_def, div_eq_iff hss, inner_matOp_eq_sum_repr_sq hA.isHermitian,
    inner_self_eq_sum_repr_sq hA.isHermitian, Finset.mul_sum] at heq
  have hdiff_zero : ∑ i : Fin n,
      (lambdaMax hA - sortedEigenvalues hA.isHermitian i) * (b.repr s i) ^ 2 = 0 := by
    simp only [sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
    exact heq.symm
  have hterm : ∀ i : Fin n,
      (lambdaMax hA - sortedEigenvalues hA.isHermitian i) * (b.repr s i) ^ 2 = 0 := by
    rw [Finset.sum_eq_zero_iff_of_nonneg] at hdiff_zero
    · exact fun i ↦ hdiff_zero i (Finset.mem_univ i)
    · intro i _
      exact mul_nonneg (sub_nonneg.mpr (sortedEigenvalues_le_lambdaMax hA i)) (sq_nonneg _)
  apply hs (lambdaMax hA)
  apply b.repr.injective
  ext i
  rw [sortedEigenvectorBasis_repr_matOp, map_smul, PiLp.smul_apply, smul_eq_mul]
  rcases mul_eq_zero.mp (hterm i) with h_eig | hcomp
  · rw [sub_eq_zero.mp h_eig]
  · simp [b, sq_eq_zero_iff.mp hcomp]

theorem NotEigenvector.quadBB2InvStep_le_lambdaMax {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) [NeZero n] {s : EuclideanSpace ℝ (Fin n)} (hs : NotEigenvector A s) :
    quadBB2InvStep A s ≤ lambdaMax hA := by
  let b := sortedEigenvectorBasis hA.isHermitian
  have hsAs : 0 < ⟪s, matOp A s⟫_ℝ := hs.inner_pos hA
  rw [quadBB2InvStep_def, div_le_iff₀ hsAs, inner_matOp_self_eq_sum_repr_sq hA.isHermitian,
    inner_matOp_eq_sum_repr_sq hA.isHermitian, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hle := sortedEigenvalues_le_lambdaMax hA i
  have hpos := (sortedEigenvalues_pos hA i).le
  have hmul : sortedEigenvalues hA.isHermitian i ^ 2 ≤
      lambdaMax hA * sortedEigenvalues hA.isHermitian i := by
    nlinarith
  calc
    sortedEigenvalues hA.isHermitian i ^ 2 * (b.repr s i) ^ 2
        ≤ (lambdaMax hA * sortedEigenvalues hA.isHermitian i) * (b.repr s i) ^ 2 :=
      mul_le_mul_of_nonneg_right hmul (sq_nonneg _)
    _ = lambdaMax hA * (sortedEigenvalues hA.isHermitian i * (b.repr s i) ^ 2) := by
      ring

theorem NotEigenvector.quadBB2InvStep_lt_lambdaMax {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) [NeZero n] {s : EuclideanSpace ℝ (Fin n)} (hs : NotEigenvector A s) :
    quadBB2InvStep A s < lambdaMax hA := by
  refine lt_of_le_of_ne (hs.quadBB2InvStep_le_lambdaMax hA) fun heq ↦ ?_
  let b := sortedEigenvectorBasis hA.isHermitian
  have hsAs : ⟪s, matOp A s⟫_ℝ ≠ 0 := hs.inner_ne_zero hA
  rw [quadBB2InvStep_def, div_eq_iff hsAs, inner_matOp_self_eq_sum_repr_sq hA.isHermitian,
    inner_matOp_eq_sum_repr_sq hA.isHermitian, Finset.mul_sum] at heq
  have hdiff_zero : ∑ i : Fin n,
      ((lambdaMax hA - sortedEigenvalues hA.isHermitian i) *
        sortedEigenvalues hA.isHermitian i * (b.repr s i) ^ 2) = 0 := by
    have hrew : ∀ i : Fin n,
        (lambdaMax hA - sortedEigenvalues hA.isHermitian i) *
          sortedEigenvalues hA.isHermitian i * (b.repr s i) ^ 2 =
        lambdaMax hA * (sortedEigenvalues hA.isHermitian i * (b.repr s i) ^ 2) -
          sortedEigenvalues hA.isHermitian i ^ 2 * (b.repr s i) ^ 2 := fun i ↦ by ring
    simp_rw [hrew, Finset.sum_sub_distrib, sub_eq_zero]
    exact heq.symm
  have hterm : ∀ i : Fin n,
      (lambdaMax hA - sortedEigenvalues hA.isHermitian i) *
        sortedEigenvalues hA.isHermitian i * (b.repr s i) ^ 2 = 0 := by
    rw [Finset.sum_eq_zero_iff_of_nonneg] at hdiff_zero
    · exact fun i ↦ hdiff_zero i (Finset.mem_univ i)
    · intro i _
      exact mul_nonneg
        (mul_nonneg (sub_nonneg.mpr (sortedEigenvalues_le_lambdaMax hA i))
          (sortedEigenvalues_pos hA i).le)
        (sq_nonneg _)
  apply hs (lambdaMax hA)
  apply b.repr.injective
  ext i
  rw [sortedEigenvectorBasis_repr_matOp, map_smul, PiLp.smul_apply, smul_eq_mul]
  rcases mul_eq_zero.mp (hterm i) with h1 | hcomp
  · rcases mul_eq_zero.mp h1 with h_eig | h_pos
    · rw [sub_eq_zero.mp h_eig]
    · exact absurd h_pos (sortedEigenvalues_pos hA i).ne'
  · simp [b, sq_eq_zero_iff.mp hcomp]

theorem NotEigenvector.lambdaMin_lt_quadBB2InvStep {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) [NeZero n] {s : EuclideanSpace ℝ (Fin n)} (hs : NotEigenvector A s) :
    lambdaMin hA < quadBB2InvStep A s :=
  lt_trans (hs.lambdaMin_lt_quadBB1InvStep hA) (hs.quadBB1InvStep_lt_quadBB2InvStep hA)

theorem NotEigenvector.lambdaMin_lt_lambdaMax {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) [NeZero n] {s : EuclideanSpace ℝ (Fin n)} (hs : NotEigenvector A s) :
    lambdaMin hA < lambdaMax hA :=
  lt_trans (hs.lambdaMin_lt_quadBB1InvStep hA) (hs.quadBB1InvStep_lt_lambdaMax hA)

/-- Degenerate eigenvector case (Section 3.1 remark after Proposition 1): if `A s = λ s` with
`s ≠ 0` and `τ ≠ λ`, then `β_A(s, τ) = λ⁻¹`. -/
theorem quadTBBStep_of_eigenvector {A : Matrix (Fin n) (Fin n) ℝ} {s : EuclideanSpace ℝ (Fin n)}
    (hs : s ≠ 0) {μ τ : ℝ} (heig : matOp A s = μ • s) (hμ : μ ≠ 0) (hτ : τ ≠ μ) :
    quadTBBStep A s τ = μ⁻¹ := by
  have hss : ⟪s, s⟫_ℝ ≠ 0 := (real_inner_self_pos.mpr hs).ne'
  have hμτ : μ - τ ≠ 0 := sub_ne_zero.mpr (Ne.symm hτ)
  rw [quadTBBStep_def, heig]
  simp only [inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial]
  field_simp [hss, hμ, hμτ]

end NonEigenvectorAPI

section TargetStrategies

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Convex combination stepsize `β^{CON}(ζ) = ζ β^{BB1} + (1 - ζ) β^{BB2}` of Dai–Zhang–Liu
(Section 3.6). -/
noncomputable def convexCombStep (s y : H) (ζ : ℝ) : ℝ :=
  ζ * bb1Step s y + (1 - ζ) * bb2Step s y

theorem convexCombStep_def (s y : H) (ζ : ℝ) :
    convexCombStep s y ζ = ζ * bb1Step s y + (1 - ζ) * bb2Step s y := by
  unfold convexCombStep
  rfl

/-- Target parameter `τ(ζ) = -(ζ / (1 - ζ)) α^{BB2}` realizing `β^{CON}(ζ)` as a TBB step
(Section 3.7, Eq. (13)). -/
noncomputable def convexCombTarget (s y : H) (ζ : ℝ) : ℝ :=
  -(ζ / (1 - ζ)) * bb2InvStep s y

theorem convexCombTarget_def (s y : H) (ζ : ℝ) :
    convexCombTarget s y ζ = -(ζ / (1 - ζ)) * bb2InvStep s y := by
  unfold convexCombTarget
  rfl

/-- Positive target `τ = ρ α^{BB2}` for `ρ > 1` (Section 3.7, Eq. (14), `IBB2 ρ`). -/
@[expose] noncomputable def posTarget (s y : H) (ρ : ℝ) : ℝ :=
  ρ * bb2InvStep s y

theorem posTarget_def (s y : H) (ρ : ℝ) :
    posTarget s y ρ = ρ * bb2InvStep s y := rfl

/-- Iteration-dependent target `τ_k = k α^{BB2}_k` (Section 3.7, Eq. (15), `ITER`). -/
@[expose] noncomputable def iterTarget (s y : H) (k : ℕ) : ℝ :=
  (k : ℝ) * bb2InvStep s y

theorem iterTarget_def (s y : H) (k : ℕ) :
    iterTarget s y k = (k : ℝ) * bb2InvStep s y := rfl

/-- Adaptive Barzilai–Borwein (`ABB`) stepsize with threshold `η` (Section 4). -/
noncomputable def abbStep (s y : H) (η : ℝ) : ℝ :=
  if bb2Step s y < η * bb1Step s y then bb2Step s y else bb1Step s y

theorem abbStep_def (s y : H) (η : ℝ) :
    abbStep s y η = if bb2Step s y < η * bb1Step s y then bb2Step s y else bb1Step s y := by
  unfold abbStep
  rfl

/-- Cotangent-family target `τ = - cos^q(∠(s, y)) / sin^r(∠(s, y))` for `q, r > 0`
(Section 4.3, Eq. (16)). -/
@[expose] noncomputable def cotTarget (s y : H) (q r : ℝ) : ℝ :=
  -(Real.cos (InnerProductGeometry.angle s y) ^ q /
    Real.sin (InnerProductGeometry.angle s y) ^ r)

theorem cotTarget_def (s y : H) (q r : ℝ) :
    cotTarget s y q r =
      -(Real.cos (InnerProductGeometry.angle s y) ^ q /
        Real.sin (InnerProductGeometry.angle s y) ^ r) := rfl

/-- `ABB_{min}` stepsize choosing the minimum of the last `min (k + 1) (m + 1)` BB2 stepsizes
(over 0-based indices `j ∈ [k - m, k]`, i.e., `max 0 (k - m) ≤ j ≤ k`) when
`β^{BB2}_k < η β^{BB1}_k` (Section 7.1). -/
noncomputable def abbMinStep (s y : ℕ → H) (η : ℝ) (m k : ℕ) : ℝ :=
  if bb2Step (s k) (y k) < η * bb1Step (s k) (y k) then
    ((Finset.Icc (k - m) k).image fun j ↦ bb2Step (s j) (y j)).min'
      (Finset.image_nonempty.mpr ⟨k, Finset.mem_Icc.mpr ⟨Nat.sub_le k m, le_rfl⟩⟩)
  else
    bb1Step (s k) (y k)

/-- Adaptive threshold sequence `η_k` for `ABB_{bon}` starting from `η₀` (Section 7.1). -/
noncomputable def abbBonThreshold (s y : ℕ → H) (η₀ : ℝ) : ℕ → ℝ
  | 0 => η₀
  | k + 1 =>
    if bb2Step (s k) (y k) < abbBonThreshold s y η₀ k * bb1Step (s k) (y k) then
      0.9 * abbBonThreshold s y η₀ k
    else
      1.1 * abbBonThreshold s y η₀ k

/-- `ABB_{bon}` stepsize using adaptive threshold `abbBonThreshold` (Section 7.1). -/
noncomputable def abbBonStep (s y : ℕ → H) (η₀ : ℝ) (m k : ℕ) : ℝ :=
  abbMinStep s y (abbBonThreshold s y η₀ k) m k

end TargetStrategies

section QuadraticIteration

variable {n : ℕ}

/-- Gradient `g(x) = A x - b` of the strictly convex quadratic `(1 / 2) xᵀ A x - bᵀ x`
(Section 1, Eq. (1)). -/
@[expose] noncomputable def quadGrad (A : Matrix (Fin n) (Fin n) ℝ)
    (b x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  matOp A x - b

theorem quadGrad_def (A : Matrix (Fin n) (Fin n) ℝ) (b x : EuclideanSpace ℝ (Fin n)) :
    quadGrad A b x = matOp A x - b := rfl

theorem quadGrad_eq_neg_linearResidual (A : Matrix (Fin n) (Fin n) ℝ)
    (b x : EuclideanSpace ℝ (Fin n)) :
    quadGrad A b x = -Optimization.linearResidual (matOp A) b x := by
  rw [quadGrad_def, Optimization.linearResidual_def, neg_sub]

/-- Quadratic objective `f(x) = (1 / 2) ⟪x, A x⟫ - ⟪x, b⟫` (`Optimization.quadraticEnergy`,
Section 1, Eq. (1)). -/
noncomputable abbrev quadObj (A : Matrix (Fin n) (Fin n) ℝ)
    (b x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Optimization.quadraticEnergy (matOp A) b x

theorem quadObj_def (A : Matrix (Fin n) (Fin n) ℝ) (b x : EuclideanSpace ℝ (Fin n)) :
    quadObj A b x = (1 / 2 : ℝ) * ⟪x, matOp A x⟫_ℝ - ⟪x, b⟫_ℝ :=
  Optimization.quadraticEnergy_def (matOp A) b x

theorem hasGradientAt_quadObj {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (b x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (quadObj A b) (quadGrad A b x) x :=
  Optimization.hasGradientAt_quadraticEnergy (matOp_isSelfAdjoint hA) b x

/-- Quadratic gradient method iterates `x_{k+1} = x_k - β_k (A x_k - b)` given a stepsize sequence
`β : ℕ → ℝ` (`Optimization.gradStepSeq`, Algorithm 1, Section 3.3). -/
noncomputable abbrev quadIterates (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (β : ℕ → ℝ) : ℕ → EuclideanSpace ℝ (Fin n) :=
  Optimization.gradStepSeq (quadGrad A b) β x₀

theorem quadIterates_eq_gradStepSeq (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (β : ℕ → ℝ) :
    quadIterates A b x₀ β = Optimization.gradStepSeq (quadGrad A b) β x₀ := rfl

theorem quadIterates_zero (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (β : ℕ → ℝ) :
    quadIterates A b x₀ β 0 = x₀ := rfl

theorem quadIterates_succ (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (β : ℕ → ℝ) (k : ℕ) :
    quadIterates A b x₀ β (k + 1) =
      quadIterates A b x₀ β k - β k • quadGrad A b (quadIterates A b x₀ β k) := rfl

/-- Gradient sequence `g_k = A x_k - b` generated by `quadIterates` (Algorithm 1). -/
noncomputable def quadGradSeq (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (β : ℕ → ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  quadGrad A b (quadIterates A b x₀ β k)

theorem quadGradSeq_def (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (β : ℕ → ℝ) (k : ℕ) :
    quadGradSeq A b x₀ β k = quadGrad A b (quadIterates A b x₀ β k) := by
  unfold quadGradSeq
  rfl

/-- Recursive gradient relation `g_{k+1} = g_k - β_k A g_k` (Section 5, Eq. (20)). -/
theorem quadGradSeq_succ (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (β : ℕ → ℝ) (k : ℕ) :
    quadGradSeq A b x₀ β (k + 1) =
      quadGradSeq A b x₀ β k - β k • matOp A (quadGradSeq A b x₀ β k) := by
  simp only [quadGradSeq_def, quadIterates_succ, quadGrad_def, map_sub, map_smul]
  abel

/-- Coupled Algorithm 1 state `(x_k, β_k)` updating `β_{k+1} = quadTBBStep A (-β_k g_k) (τ (k + 1))`
when `g_{k+1} ≠ 0` and `β_k ≠ 0` (Section 3.3, Algorithm 1). -/
@[expose] noncomputable def quadTBBState (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (β₀ : ℝ) (τ : ℕ → ℝ) :
    ℕ → EuclideanSpace ℝ (Fin n) × ℝ
  | 0 => (x₀, β₀)
  | k + 1 =>
    let st := quadTBBState A b x₀ β₀ τ k
    let gk := quadGrad A b st.1
    let sk := -st.2 • gk
    let xnext := st.1 + sk
    let βnext := if quadGrad A b xnext = 0 ∨ st.2 = 0 then st.2
      else quadTBBStep A sk (τ (k + 1))
    (xnext, βnext)

/-- Relative gradient norm stopping predicate `‖g_k‖ ≤ tol * ‖g_0‖` (Algorithm 1, Line 4). -/
@[expose] def quadStoppingPred (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (β : ℕ → ℝ) (tol : ℝ) (k : ℕ) : Prop :=
  ‖quadGradSeq A b x₀ β k‖ ≤ tol * ‖quadGradSeq A b x₀ β 0‖

end QuadraticIteration

end Papers.arxiv_2202_10213

end
