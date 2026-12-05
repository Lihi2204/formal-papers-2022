module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Al-Zoubi, Alev Kelleci, Tareq
   Hamadneh, "Surfaces of coordinate finite type in the Lorentz-Minkowski 3-space",
   arXiv:2208.12578 (v1), https://arxiv.org/abs/2208.12578. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.MinkowskiSpace
public import PaperLib.Geometry.PseudoRiemannian.ThirdFundamentalForm

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Order.Interval.Set.Infinite

/-!
# Shared Definitions, Parametrizations, and Analytic Tools

Shared ambient Lorentz--Minkowski 3-space structures, surface-of-revolution parametrizations and
unit normals, coordinate finite-type predicates, target minimal and quadric surface families, and
elementary real-analysis helpers for `arXiv:2208.12578v1` (Sections 1--3).

## Main declarations

- `lorentzPPMSign`, `lorentzMPPSign`, `swapCoordEquiv`, `swapMatrix`,
  `signedInner_swapCoordEquiv_ppm_mpp`
- `paramRect`, `SatisfiesMatrixLaplaceIII`, `IsCoordFiniteTypeIII`, `IsNonParabolicOn`,
  `IsOnPseudosphere`, `IsOnHyperbolicSpace`
- `typeIParam`, `typeINormal`, `typeIBParam`, `typeIBNormal`, `typeIIParam`, `typeIINormal`,
  `typeIIIParam`, `typeIIISpacelikeNormal`, `typeIIITimelikeNormal`, `typeIIINormal`,
  `typeIIIGenParam`, `typeIIIGenPermParam`
- `IsCatenoidFirstKind`, `IsCatenoidSecondKind`, `IsCatenoidThirdKind`, `IsCatenoidFifthKind`,
  `IsCatenoidFourthKind`, `enneperSurfaceSetMPP`, `enneperSurfaceSetPPM`, `IsEnneperSecondKind`,
  `IsEnneperThirdKind`
- `eq_zero_of_one_cosh_sinh_of_isOpen`, `eq_zero_of_one_cos_sin_of_isOpen`,
  `eq_zero_of_quad_poly_of_isOpen`, `isConst_of_poly_eval_eq_zero_on_Ioo`,
  `exists_subinterval_ne_zero`, `exists_angle_of_sq_add_sq_eq_one`,
  `exists_hypAngle_of_sq_sub_sq_eq_one`

## Source correspondence

- `main.tex` (`arXiv:2208.12578v1`):
  - Section 1 (lines 80--129): `lorentzMPPSign`, `SatisfiesMatrixLaplaceIII`,
    `IsCoordFiniteTypeIII`
  - Section 2 (lines 132--191): `lorentzPPMSign`, `typeIParam` (eq. 2.1), `typeIBParam` (line 141),
    `typeIIParam` (eq. 2.2), `typeIIIGenParam` (eq. 2.3), `IsNonParabolicOn`
  - Section 3 (lines 1889--2096): `typeIIIGenPermParam`, `typeIIIParam` (eq. 4.43),
    `typeIIISpacelikeNormal` (eq. `case3N`), `IsCatenoid*Kind`, `IsEnneper*Kind`

## Formalization notes

Section 1 (line 83) defines $ds^2 = -dx^2 + dy^2 + dz^2$ (`lorentzMPPSign`), whereas Section 2 and
the Type I and Type II sections compute with $ds^2 = dx^2 + dy^2 - dz^2$ (`lorentzPPMSign`), and
Type III permutes coordinates back to `lorentzMPPSign`. Both signatures and the linear Lorentz
isometry `swapCoordEquiv` intertwining them are provided here. See
`Papers/arxiv_2208_12578/README.md` (`## Formalization Notes`).
-/

public section

open scoped BigOperators Matrix
open PseudoEuclidean

namespace Papers.arxiv_2208_12578

/-! ### 1. Lorentz--Minkowski 3-Space Signatures and Coordinate-Swap Isometry -/

/-- Lorentz--Minkowski signature `(+, +, -)` corresponding to `ds^2 = dx^2 + dy^2 - dz^2`. -/
def lorentzPPMSign : Fin 3 → ℝ := ![1, 1, -1]

theorem lorentzPPMSign_def : lorentzPPMSign = ![1, 1, -1] := by rfl
@[simp, grind =] theorem lorentzPPMSign_zero : lorentzPPMSign 0 = 1 := by rfl
@[simp, grind =] theorem lorentzPPMSign_one : lorentzPPMSign 1 = 1 := by rfl
@[simp, grind =] theorem lorentzPPMSign_two : lorentzPPMSign 2 = -1 := by rfl

/-- `lorentzPPMSign` is a causal sign vector. -/
theorem isCausalSignVec_lorentzPPMSign : IsCausalSignVec lorentzPPMSign :=
  fun i ↦ by fin_cases i <;> norm_num [lorentzPPMSign]

/-- Lorentz--Minkowski signature `(-, +, +)` corresponding to `ds^2 = -dx^2 + dy^2 + dz^2`. -/
def lorentzMPPSign : Fin 3 → ℝ := ![-1, 1, 1]

theorem lorentzMPPSign_def : lorentzMPPSign = ![-1, 1, 1] := by rfl
@[simp, grind =] theorem lorentzMPPSign_zero : lorentzMPPSign 0 = -1 := by rfl
@[simp, grind =] theorem lorentzMPPSign_one : lorentzMPPSign 1 = 1 := by rfl
@[simp, grind =] theorem lorentzMPPSign_two : lorentzMPPSign 2 = 1 := by rfl

/-- `lorentzMPPSign` is a causal sign vector. -/
theorem isCausalSignVec_lorentzMPPSign : IsCausalSignVec lorentzMPPSign :=
  fun i ↦ by fin_cases i <;> norm_num [lorentzMPPSign]

/-- Expanded inner product for `lorentzPPMSign`. -/
theorem signedInner_lorentzPPMSign (u v : Fin 3 → ℝ) :
    signedInner lorentzPPMSign u v = u 0 * v 0 + u 1 * v 1 - u 2 * v 2 := by
  rw [signedInner_apply, Fin.sum_univ_three]
  simp only [lorentzPPMSign_zero, lorentzPPMSign_one, lorentzPPMSign_two]
  ring

/-- Expanded inner product for `lorentzMPPSign`. -/
theorem signedInner_lorentzMPPSign (u v : Fin 3 → ℝ) :
    signedInner lorentzMPPSign u v = -u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [signedInner_apply, Fin.sum_univ_three]
  simp only [lorentzMPPSign_zero, lorentzMPPSign_one, lorentzMPPSign_two]
  ring

/-- Linear involution `(x, y, z) ↦ (z, y, x)` intertwining `lorentzPPMSign` and
`lorentzMPPSign`. -/
def swapCoordEquiv : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v := ![v 2, v 1, v 0]
  invFun v := ![v 2, v 1, v 0]
  left_inv v := by ext i; fin_cases i <;> rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' u v := by ext i; fin_cases i <;> rfl
  map_smul' c v := by ext i; fin_cases i <;> rfl

@[simp, grind =] theorem swapCoordEquiv_apply (v : Fin 3 → ℝ) :
    swapCoordEquiv v = ![v 2, v 1, v 0] := by rfl

@[simp, grind =] theorem swapCoordEquiv_symm_apply (v : Fin 3 → ℝ) :
    swapCoordEquiv.symm v = ![v 2, v 1, v 0] := by rfl

theorem swapCoordEquiv_swapCoordEquiv (v : Fin 3 → ℝ) :
    swapCoordEquiv (swapCoordEquiv v) = v := swapCoordEquiv.left_inv v

/-- Matrix representation of `swapCoordEquiv`. -/
def swapMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 0, 1], ![0, 1, 0], ![1, 0, 0]]

theorem swapMatrix_def :
    swapMatrix = Matrix.of ![![0, 0, 1], ![0, 1, 0], ![1, 0, 0]] := by rfl

/-- `swapCoordEquiv` agrees with left multiplication by `swapMatrix`. -/
theorem swapCoordEquiv_eq_mulVec (v : Fin 3 → ℝ) :
    swapCoordEquiv v = swapMatrix.mulVec v := by
  ext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  fin_cases i <;> simp [swapMatrix]

/-- `swapMatrix` is involutive: `swapMatrix * swapMatrix = 1`. -/
theorem swapMatrix_mul_self : swapMatrix * swapMatrix = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [swapMatrix]

/-- `swapCoordEquiv` is an isometry from `lorentzPPMSign` to `lorentzMPPSign`. -/
theorem signedInner_swapCoordEquiv_ppm_mpp (u v : Fin 3 → ℝ) :
    signedInner lorentzMPPSign (swapCoordEquiv u) (swapCoordEquiv v) =
      signedInner lorentzPPMSign u v := by
  simp only [signedInner_lorentzMPPSign, signedInner_lorentzPPMSign, swapCoordEquiv_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

/-- `swapCoordEquiv` is an isometry from `lorentzMPPSign` to `lorentzPPMSign`. -/
theorem signedInner_swapCoordEquiv_mpp_ppm (u v : Fin 3 → ℝ) :
    signedInner lorentzPPMSign (swapCoordEquiv u) (swapCoordEquiv v) =
      signedInner lorentzMPPSign u v := by
  simp only [signedInner_lorentzMPPSign, signedInner_lorentzPPMSign, swapCoordEquiv_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

/-- `swapCoordEquiv` maps `pseudoSphere lorentzPPMSign 0 c` onto
`pseudoSphere lorentzMPPSign 0 c`. -/
theorem swapCoordEquiv_mem_pseudoSphere_iff (v : Fin 3 → ℝ) (c : ℝ) :
    swapCoordEquiv v ∈ pseudoSphere lorentzMPPSign 0 c ↔ v ∈ pseudoSphere lorentzPPMSign 0 c := by
  simp only [mem_pseudoSphere_iff, sub_zero, signedInner_swapCoordEquiv_ppm_mpp]

/-- `swapCoordEquiv` maps `pseudoHyperbolicSphere lorentzPPMSign 0 c` onto
`pseudoHyperbolicSphere lorentzMPPSign 0 c`. -/
theorem swapCoordEquiv_mem_pseudoHyperbolicSphere_iff (v : Fin 3 → ℝ) (c : ℝ) :
    swapCoordEquiv v ∈ pseudoHyperbolicSphere lorentzMPPSign 0 c ↔
      v ∈ pseudoHyperbolicSphere lorentzPPMSign 0 c := by
  simp only [mem_pseudoHyperbolicSphere_iff, sub_zero, signedInner_swapCoordEquiv_ppm_mpp]

/-! ### 2. Parameter Rectangles and Coordinate Finite-Type Predicates -/

/-- Parameter rectangle `{y : Fin 2 → ℝ | y 0 ∈ I ∧ y 1 ∈ J}` in `ℝ²`. -/
def paramRect (I J : Set ℝ) : Set (Fin 2 → ℝ) := {y | y 0 ∈ I ∧ y 1 ∈ J}

theorem paramRect_def (I J : Set ℝ) : paramRect I J = {y | y 0 ∈ I ∧ y 1 ∈ J} := by rfl

@[simp, grind =] theorem mem_paramRect_iff {I J : Set ℝ} {y : Fin 2 → ℝ} :
    y ∈ paramRect I J ↔ y 0 ∈ I ∧ y 1 ∈ J := Iff.rfl

/-- Openness of `paramRect I J` when `I` and `J` are open. -/
theorem isOpen_paramRect {I J : Set ℝ} (hI : IsOpen I) (hJ : IsOpen J) :
    IsOpen (paramRect I J) :=
  (hI.preimage (continuous_apply 0)).inter (hJ.preimage (continuous_apply 1))

/-- Condition `(1.6)` for the third fundamental form: `Δ^{III} Ψ = A Ψ` on `U`. -/
def SatisfiesMatrixLaplaceIII (ε : Fin 3 → ℝ) (Ψ N : (Fin 2 → ℝ) → Fin 3 → ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) (U : Set (Fin 2 → ℝ)) : Prop :=
  ∀ x ∈ U, thirdFundLaplacianVec ε N Ψ x = A.mulVec (Ψ x)

theorem satisfiesMatrixLaplaceIII_def (ε : Fin 3 → ℝ) (Ψ N : (Fin 2 → ℝ) → Fin 3 → ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) (U : Set (Fin 2 → ℝ)) :
    SatisfiesMatrixLaplaceIII ε Ψ N A U =
      (∀ x ∈ U, thirdFundLaplacianVec ε N Ψ x = A.mulVec (Ψ x)) := by rfl

@[simp, grind =] theorem satisfiesMatrixLaplaceIII_iff {ε : Fin 3 → ℝ}
    {Ψ N : (Fin 2 → ℝ) → Fin 3 → ℝ} {A : Matrix (Fin 3) (Fin 3) ℝ} {U : Set (Fin 2 → ℝ)} :
    SatisfiesMatrixLaplaceIII ε Ψ N A U ↔
      ∀ x ∈ U, thirdFundLaplacianVec ε N Ψ x = A.mulVec (Ψ x) := Iff.rfl

/-- Surface `Ψ` is of coordinate finite `III`-type on `U` if `Δ^{III} Ψ = A Ψ` for some
`3 × 3` real matrix `A`. -/
def IsCoordFiniteTypeIII (ε : Fin 3 → ℝ) (Ψ N : (Fin 2 → ℝ) → Fin 3 → ℝ)
    (U : Set (Fin 2 → ℝ)) : Prop :=
  ∃ A : Matrix (Fin 3) (Fin 3) ℝ, SatisfiesMatrixLaplaceIII ε Ψ N A U

theorem isCoordFiniteTypeIII_def (ε : Fin 3 → ℝ) (Ψ N : (Fin 2 → ℝ) → Fin 3 → ℝ)
    (U : Set (Fin 2 → ℝ)) :
    IsCoordFiniteTypeIII ε Ψ N U =
      ∃ A : Matrix (Fin 3) (Fin 3) ℝ, SatisfiesMatrixLaplaceIII ε Ψ N A U := by rfl

@[simp, grind =] theorem isCoordFiniteTypeIII_iff {ε : Fin 3 → ℝ}
    {Ψ N : (Fin 2 → ℝ) → Fin 3 → ℝ} {U : Set (Fin 2 → ℝ)} :
    IsCoordFiniteTypeIII ε Ψ N U ↔
      ∃ A : Matrix (Fin 3) (Fin 3) ℝ, SatisfiesMatrixLaplaceIII ε Ψ N A U := Iff.rfl

/-- Non-degenerate surface without parabolic points (`K ≠ 0`) on `U`. -/
def IsNonParabolicOn (ε : Fin 3 → ℝ) (Ψ N : (Fin 2 → ℝ) → Fin 3 → ℝ)
    (U : Set (Fin 2 → ℝ)) : Prop :=
  ∀ x ∈ U, IsNonDegenerateAt ε Ψ x ∧ IsUnitNormalAt ε Ψ N x ∧ gaussCurv ε Ψ N x ≠ 0

theorem isNonParabolicOn_def (ε : Fin 3 → ℝ) (Ψ N : (Fin 2 → ℝ) → Fin 3 → ℝ)
    (U : Set (Fin 2 → ℝ)) :
    IsNonParabolicOn ε Ψ N U =
      (∀ x ∈ U, IsNonDegenerateAt ε Ψ x ∧ IsUnitNormalAt ε Ψ N x ∧ gaussCurv ε Ψ N x ≠ 0) := by rfl

@[simp, grind =] theorem isNonParabolicOn_iff {ε : Fin 3 → ℝ}
    {Ψ N : (Fin 2 → ℝ) → Fin 3 → ℝ} {U : Set (Fin 2 → ℝ)} :
    IsNonParabolicOn ε Ψ N U ↔
      ∀ x ∈ U, IsNonDegenerateAt ε Ψ x ∧ IsUnitNormalAt ε Ψ N x ∧ gaussCurv ε Ψ N x ≠ 0 := Iff.rfl

/-- Surface `Ψ` on `U` lies on the origin-centered pseudosphere `S^2_1(0, c)`. -/
def IsOnPseudosphere (ε : Fin 3 → ℝ) (Ψ : (Fin 2 → ℝ) → Fin 3 → ℝ)
    (U : Set (Fin 2 → ℝ)) (c : ℝ) : Prop :=
  ∀ x ∈ U, Ψ x ∈ pseudoSphere ε 0 c

theorem isOnPseudosphere_def (ε : Fin 3 → ℝ) (Ψ : (Fin 2 → ℝ) → Fin 3 → ℝ)
    (U : Set (Fin 2 → ℝ)) (c : ℝ) :
    IsOnPseudosphere ε Ψ U c = (∀ x ∈ U, Ψ x ∈ pseudoSphere ε 0 c) := by rfl

@[simp, grind =] theorem isOnPseudosphere_iff {ε : Fin 3 → ℝ} {Ψ : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {U : Set (Fin 2 → ℝ)} {c : ℝ} :
    IsOnPseudosphere ε Ψ U c ↔ ∀ x ∈ U, Ψ x ∈ pseudoSphere ε 0 c := Iff.rfl

/-- Surface `Ψ` on `U` lies on the origin-centered hyperbolic space `H^2(0, c)`. -/
def IsOnHyperbolicSpace (ε : Fin 3 → ℝ) (Ψ : (Fin 2 → ℝ) → Fin 3 → ℝ)
    (U : Set (Fin 2 → ℝ)) (c : ℝ) : Prop :=
  ∀ x ∈ U, Ψ x ∈ pseudoHyperbolicSphere ε 0 c

theorem isOnHyperbolicSpace_def (ε : Fin 3 → ℝ) (Ψ : (Fin 2 → ℝ) → Fin 3 → ℝ)
    (U : Set (Fin 2 → ℝ)) (c : ℝ) :
    IsOnHyperbolicSpace ε Ψ U c = (∀ x ∈ U, Ψ x ∈ pseudoHyperbolicSphere ε 0 c) := by rfl

@[simp, grind =] theorem isOnHyperbolicSpace_iff {ε : Fin 3 → ℝ} {Ψ : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {U : Set (Fin 2 → ℝ)} {c : ℝ} :
    IsOnHyperbolicSpace ε Ψ U c ↔ ∀ x ∈ U, Ψ x ∈ pseudoHyperbolicSphere ε 0 c := Iff.rfl

/-! ### 3. Surface-of-Revolution Parametrizations and Canonical Unit Normals -/

/-- Type I surface of revolution `(2.1)` with spacelike axis and spacelike profile plane:
`x(s, θ) = (f(s) cosh θ, g(s), f(s) sinh θ)`. -/
noncomputable def typeIParam (f g : ℝ → ℝ) (y : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![f (y 0) * Real.cosh (y 1), g (y 0), f (y 0) * Real.sinh (y 1)]

theorem typeIParam_def (f g : ℝ → ℝ) (y : Fin 2 → ℝ) :
    typeIParam f g y = ![f (y 0) * Real.cosh (y 1), g (y 0), f (y 0) * Real.sinh (y 1)] := by rfl

@[simp, grind =] theorem typeIParam_zero (f g : ℝ → ℝ) (y : Fin 2 → ℝ) :
    typeIParam f g y 0 = f (y 0) * Real.cosh (y 1) := by rfl
@[simp, grind =] theorem typeIParam_one (f g : ℝ → ℝ) (y : Fin 2 → ℝ) :
    typeIParam f g y 1 = g (y 0) := by rfl
@[simp, grind =] theorem typeIParam_two (f g : ℝ → ℝ) (y : Fin 2 → ℝ) :
    typeIParam f g y 2 = f (y 0) * Real.sinh (y 1) := by rfl

/-- Canonical unit spacelike normal for `typeIParam f g` under `lorentzPPMSign` when
`f'^2 + g'^2 = 1`: `n(s, θ) = (g'(s) cosh θ, -f'(s), g'(s) sinh θ)`. -/
noncomputable def typeINormal (f g : ℝ → ℝ) (y : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![deriv g (y 0) * Real.cosh (y 1), -deriv f (y 0), deriv g (y 0) * Real.sinh (y 1)]

theorem typeINormal_def (f g : ℝ → ℝ) (y : Fin 2 → ℝ) :
    typeINormal f g y =
      ![deriv g (y 0) * Real.cosh (y 1), -deriv f (y 0), deriv g (y 0) * Real.sinh (y 1)] := by rfl

@[simp, grind =] theorem typeINormal_zero (f g : ℝ → ℝ) (y : Fin 2 → ℝ) :
    typeINormal f g y 0 = deriv g (y 0) * Real.cosh (y 1) := by rfl
@[simp, grind =] theorem typeINormal_one (f g : ℝ → ℝ) (y : Fin 2 → ℝ) :
    typeINormal f g y 1 = -deriv f (y 0) := by rfl
@[simp, grind =] theorem typeINormal_two (f g : ℝ → ℝ) (y : Fin 2 → ℝ) :
    typeINormal f g y 2 = deriv g (y 0) * Real.sinh (y 1) := by rfl

/-- Companion Type I surface of revolution with spacelike axis and timelike profile plane:
`x(s, θ) = (f(s) sinh θ, g(s), f(s) cosh θ)`. -/
noncomputable def typeIBParam (f g : ℝ → ℝ) (y : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![f (y 0) * Real.sinh (y 1), g (y 0), f (y 0) * Real.cosh (y 1)]

theorem typeIBParam_def (f g : ℝ → ℝ) (y : Fin 2 → ℝ) :
    typeIBParam f g y = ![f (y 0) * Real.sinh (y 1), g (y 0), f (y 0) * Real.cosh (y 1)] := by rfl

@[simp, grind =] theorem typeIBParam_zero (f g : ℝ → ℝ) (y : Fin 2 → ℝ) :
    typeIBParam f g y 0 = f (y 0) * Real.sinh (y 1) := by rfl
@[simp, grind =] theorem typeIBParam_one (f g : ℝ → ℝ) (y : Fin 2 → ℝ) :
    typeIBParam f g y 1 = g (y 0) := by rfl
@[simp, grind =] theorem typeIBParam_two (f g : ℝ → ℝ) (y : Fin 2 → ℝ) :
    typeIBParam f g y 2 = f (y 0) * Real.cosh (y 1) := by rfl

/-- Canonical unit normal for `typeIBParam f g` under `lorentzPPMSign` when `g'^2 - f'^2 = ±1`:
`n(s, θ) = (g'(s) sinh θ, f'(s), g'(s) cosh θ)`. -/
noncomputable def typeIBNormal (f g : ℝ → ℝ) (y : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![deriv g (y 0) * Real.sinh (y 1), deriv f (y 0), deriv g (y 0) * Real.cosh (y 1)]

theorem typeIBNormal_def (f g : ℝ → ℝ) (y : Fin 2 → ℝ) :
    typeIBNormal f g y =
      ![deriv g (y 0) * Real.sinh (y 1), deriv f (y 0), deriv g (y 0) * Real.cosh (y 1)] := by rfl

@[simp, grind =] theorem typeIBNormal_zero (f g : ℝ → ℝ) (y : Fin 2 → ℝ) :
    typeIBNormal f g y 0 = deriv g (y 0) * Real.sinh (y 1) := by rfl
@[simp, grind =] theorem typeIBNormal_one (f g : ℝ → ℝ) (y : Fin 2 → ℝ) :
    typeIBNormal f g y 1 = deriv f (y 0) := by rfl
@[simp, grind =] theorem typeIBNormal_two (f g : ℝ → ℝ) (y : Fin 2 → ℝ) :
    typeIBNormal f g y 2 = deriv g (y 0) * Real.cosh (y 1) := by rfl

/-- Type II surface of revolution `(2.2)` with timelike axis:
`x(s, θ) = (f(s) cos θ, f(s) sin θ, g(s))`. -/
noncomputable def typeIIParam (f g : ℝ → ℝ) (y : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![f (y 0) * Real.cos (y 1), f (y 0) * Real.sin (y 1), g (y 0)]

theorem typeIIParam_def (f g : ℝ → ℝ) (y : Fin 2 → ℝ) :
    typeIIParam f g y = ![f (y 0) * Real.cos (y 1), f (y 0) * Real.sin (y 1), g (y 0)] := by rfl

@[simp, grind =] theorem typeIIParam_zero (f g : ℝ → ℝ) (y : Fin 2 → ℝ) :
    typeIIParam f g y 0 = f (y 0) * Real.cos (y 1) := by rfl
@[simp, grind =] theorem typeIIParam_one (f g : ℝ → ℝ) (y : Fin 2 → ℝ) :
    typeIIParam f g y 1 = f (y 0) * Real.sin (y 1) := by rfl
@[simp, grind =] theorem typeIIParam_two (f g : ℝ → ℝ) (y : Fin 2 → ℝ) :
    typeIIParam f g y 2 = g (y 0) := by rfl

/-- Canonical unit normal for `typeIIParam f g` under `lorentzPPMSign` when `f'^2 - g'^2 = ±1`:
`n(s, θ) = (-g'(s) cos θ, -g'(s) sin θ, -f'(s))`. -/
noncomputable def typeIINormal (f g : ℝ → ℝ) (y : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![-deriv g (y 0) * Real.cos (y 1), -deriv g (y 0) * Real.sin (y 1), -deriv f (y 0)]

theorem typeIINormal_def (f g : ℝ → ℝ) (y : Fin 2 → ℝ) :
    typeIINormal f g y =
      ![-deriv g (y 0) * Real.cos (y 1), -deriv g (y 0) * Real.sin (y 1), -deriv f (y 0)] := by rfl

@[simp, grind =] theorem typeIINormal_zero (f g : ℝ → ℝ) (y : Fin 2 → ℝ) :
    typeIINormal f g y 0 = -deriv g (y 0) * Real.cos (y 1) := by rfl
@[simp, grind =] theorem typeIINormal_one (f g : ℝ → ℝ) (y : Fin 2 → ℝ) :
    typeIINormal f g y 1 = -deriv g (y 0) * Real.sin (y 1) := by rfl
@[simp, grind =] theorem typeIINormal_two (f g : ℝ → ℝ) (y : Fin 2 → ℝ) :
    typeIINormal f g y 2 = -deriv f (y 0) := by rfl

/-- Reparametrized Type III surface of revolution `(4.43)` with null axis under `lorentzMPPSign`:
`x(s, θ) = (k(s) - s - θ^2 s, k(s) + s - θ^2 s, -2 s θ)`. -/
def typeIIIParam (k : ℝ → ℝ) (y : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![k (y 0) - y 0 - y 1 ^ 2 * y 0, k (y 0) + y 0 - y 1 ^ 2 * y 0, -2 * y 0 * y 1]

theorem typeIIIParam_def (k : ℝ → ℝ) (y : Fin 2 → ℝ) :
    typeIIIParam k y =
      ![k (y 0) - y 0 - y 1 ^ 2 * y 0, k (y 0) + y 0 - y 1 ^ 2 * y 0, -2 * y 0 * y 1] := by rfl

@[simp, grind =] theorem typeIIIParam_zero (k : ℝ → ℝ) (y : Fin 2 → ℝ) :
    typeIIIParam k y 0 = k (y 0) - y 0 - y 1 ^ 2 * y 0 := by rfl
@[simp, grind =] theorem typeIIIParam_one (k : ℝ → ℝ) (y : Fin 2 → ℝ) :
    typeIIIParam k y 1 = k (y 0) + y 0 - y 1 ^ 2 * y 0 := by rfl
@[simp, grind =] theorem typeIIIParam_two (k : ℝ → ℝ) (y : Fin 2 → ℝ) :
    typeIIIParam k y 2 = -2 * y 0 * y 1 := by rfl

/-- Timelike unit normal for spacelike `typeIIIParam k` (`k' > 0`) under `lorentzMPPSign`. -/
noncomputable def typeIIISpacelikeNormal (k : ℝ → ℝ) (y : Fin 2 → ℝ) : Fin 3 → ℝ :=
  let r := Real.sqrt (deriv k (y 0))
  ![(y 1 ^ 2 + 1) / (2 * r) + r / 2, (y 1 ^ 2 - 1) / (2 * r) + r / 2, y 1 / r]

theorem typeIIISpacelikeNormal_def (k : ℝ → ℝ) (y : Fin 2 → ℝ) :
    typeIIISpacelikeNormal k y =
      let r := Real.sqrt (deriv k (y 0))
      ![(y 1 ^ 2 + 1) / (2 * r) + r / 2, (y 1 ^ 2 - 1) / (2 * r) + r / 2, y 1 / r] := by rfl

/-- Spacelike unit normal for timelike `typeIIIParam k` (`k' < 0`) under `lorentzMPPSign`. -/
noncomputable def typeIIITimelikeNormal (k : ℝ → ℝ) (y : Fin 2 → ℝ) : Fin 3 → ℝ :=
  let r := Real.sqrt (-deriv k (y 0))
  ![(y 1 ^ 2 + 1) / (2 * r) - r / 2, (y 1 ^ 2 - 1) / (2 * r) - r / 2, y 1 / r]

theorem typeIIITimelikeNormal_def (k : ℝ → ℝ) (y : Fin 2 → ℝ) :
    typeIIITimelikeNormal k y =
      let r := Real.sqrt (-deriv k (y 0))
      ![(y 1 ^ 2 + 1) / (2 * r) - r / 2, (y 1 ^ 2 - 1) / (2 * r) - r / 2, y 1 / r] := by rfl

/-- Unified unit normal for non-degenerate `typeIIIParam k` (`k' > 0` or `k' < 0`) under
`lorentzMPPSign`. -/
noncomputable def typeIIINormal (k : ℝ → ℝ) (y : Fin 2 → ℝ) : Fin 3 → ℝ :=
  if 0 < deriv k (y 0) then typeIIISpacelikeNormal k y else typeIIITimelikeNormal k y

theorem typeIIINormal_def (k : ℝ → ℝ) (y : Fin 2 → ℝ) :
    typeIIINormal k y =
      if 0 < deriv k (y 0) then typeIIISpacelikeNormal k y else typeIIITimelikeNormal k y := by
  rfl

theorem typeIIINormal_eq_spacelike {k : ℝ → ℝ} {y : Fin 2 → ℝ} (hk : 0 < deriv k (y 0)) :
    typeIIINormal k y = typeIIISpacelikeNormal k y := by
  simp [typeIIINormal_def, hk]

theorem typeIIINormal_eq_timelike {k : ℝ → ℝ} {y : Fin 2 → ℝ} (hk : deriv k (y 0) < 0) :
    typeIIINormal k y = typeIIITimelikeNormal k y := by
  simp [typeIIINormal_def, not_lt.mpr (le_of_lt hk)]

/-- General Type III surface of revolution `(2.3)` with null axis `(0, 1, 1)` under
`lorentzPPMSign`. -/
noncomputable def typeIIIGenParam (f g : ℝ → ℝ) (y : Fin 2 → ℝ) : Fin 3 → ℝ :=
  let h := f (y 0) - g (y 0)
  ![y 1 * h, g (y 0) + (1 / 2) * y 1 ^ 2 * h, f (y 0) + (1 / 2) * y 1 ^ 2 * h]

theorem typeIIIGenParam_def (f g : ℝ → ℝ) (y : Fin 2 → ℝ) :
    typeIIIGenParam f g y =
      let h := f (y 0) - g (y 0)
      ![y 1 * h, g (y 0) + (1 / 2) * y 1 ^ 2 * h, f (y 0) + (1 / 2) * y 1 ^ 2 * h] := by rfl

/-- Permuted general Type III surface of revolution (line 1891) with null axis `(1, 1, 0)` under
`lorentzMPPSign`. -/
noncomputable def typeIIIGenPermParam (f g : ℝ → ℝ) (y : Fin 2 → ℝ) : Fin 3 → ℝ :=
  let h := f (y 0) - g (y 0)
  ![f (y 0) + (1 / 2) * y 1 ^ 2 * h, g (y 0) + (1 / 2) * y 1 ^ 2 * h, y 1 * h]

theorem typeIIIGenPermParam_def (f g : ℝ → ℝ) (y : Fin 2 → ℝ) :
    typeIIIGenPermParam f g y =
      let h := f (y 0) - g (y 0)
      ![f (y 0) + (1 / 2) * y 1 ^ 2 * h, g (y 0) + (1 / 2) * y 1 ^ 2 * h, y 1 * h] := by rfl

/-- `swapCoordEquiv` carries `typeIIIGenParam f g` to `typeIIIGenPermParam f g`. -/
theorem swapCoordEquiv_typeIIIGenParam (f g : ℝ → ℝ) (y : Fin 2 → ℝ) :
    swapCoordEquiv (typeIIIGenParam f g y) = typeIIIGenPermParam f g y := by
  ext i; fin_cases i <;> rfl

/-- Specializing `f(s) = k(s) - s` and `g(s) = k(s) + s` in `typeIIIGenPermParam` gives
`typeIIIParam k`. -/
theorem typeIIIGenPermParam_eq_typeIIIParam (k : ℝ → ℝ) (y : Fin 2 → ℝ) :
    typeIIIGenPermParam (fun s ↦ k s - s) (fun s ↦ k s + s) y = typeIIIParam k y := by
  ext i; fin_cases i <;> simp [typeIIIGenPermParam_def] <;> ring

/-! ### 4. Target Minimal Surfaces in `E_1^3` (Van De Woestijne Classification) -/

/-- Open part of a catenoid of the 1st kind in `(ℝ³, dx² + dy² - dz²)` (spacelike, timelike axis):
`x² + y² = (a sinh((z - g₀)/a))²`. -/
def IsCatenoidFirstKind (Ψ : (Fin 2 → ℝ) → Fin 3 → ℝ) (U : Set (Fin 2 → ℝ)) : Prop :=
  ∃ (a g₀ : ℝ), 0 < a ∧ ∀ y ∈ U,
    (Ψ y 0) ^ 2 + (Ψ y 1) ^ 2 = (a * Real.sinh ((Ψ y 2 - g₀) / a)) ^ 2

theorem isCatenoidFirstKind_def (Ψ : (Fin 2 → ℝ) → Fin 3 → ℝ) (U : Set (Fin 2 → ℝ)) :
    IsCatenoidFirstKind Ψ U =
      (∃ (a g₀ : ℝ), 0 < a ∧ ∀ y ∈ U,
        (Ψ y 0) ^ 2 + (Ψ y 1) ^ 2 = (a * Real.sinh ((Ψ y 2 - g₀) / a)) ^ 2) := by rfl

/-- Open part of a catenoid of the 2nd kind in `(ℝ³, dx² + dy² - dz²)` (spacelike, spacelike axis):
`z² - x² = (a cos((y - g₀)/a))²`. -/
def IsCatenoidSecondKind (Ψ : (Fin 2 → ℝ) → Fin 3 → ℝ) (U : Set (Fin 2 → ℝ)) : Prop :=
  ∃ (a g₀ : ℝ), 0 < a ∧ ∀ y ∈ U,
    (Ψ y 2) ^ 2 - (Ψ y 0) ^ 2 = (a * Real.cos ((Ψ y 1 - g₀) / a)) ^ 2

theorem isCatenoidSecondKind_def (Ψ : (Fin 2 → ℝ) → Fin 3 → ℝ) (U : Set (Fin 2 → ℝ)) :
    IsCatenoidSecondKind Ψ U =
      (∃ (a g₀ : ℝ), 0 < a ∧ ∀ y ∈ U,
        (Ψ y 2) ^ 2 - (Ψ y 0) ^ 2 = (a * Real.cos ((Ψ y 1 - g₀) / a)) ^ 2) := by rfl

/-- Open part of a catenoid of the 3rd kind in `(ℝ³, dx² + dy² - dz²)` (timelike, timelike axis):
`x² + y² = (a cos((z - g₀)/a))²`. -/
def IsCatenoidThirdKind (Ψ : (Fin 2 → ℝ) → Fin 3 → ℝ) (U : Set (Fin 2 → ℝ)) : Prop :=
  ∃ (a g₀ : ℝ), 0 < a ∧ ∀ y ∈ U,
    (Ψ y 0) ^ 2 + (Ψ y 1) ^ 2 = (a * Real.cos ((Ψ y 2 - g₀) / a)) ^ 2

theorem isCatenoidThirdKind_def (Ψ : (Fin 2 → ℝ) → Fin 3 → ℝ) (U : Set (Fin 2 → ℝ)) :
    IsCatenoidThirdKind Ψ U =
      (∃ (a g₀ : ℝ), 0 < a ∧ ∀ y ∈ U,
        (Ψ y 0) ^ 2 + (Ψ y 1) ^ 2 = (a * Real.cos ((Ψ y 2 - g₀) / a)) ^ 2) := by rfl

/-- Open part of a catenoid of the 4th kind in `(ℝ³, dx² + dy² - dz²)` (timelike, spacelike axis,
timelike profile): `z² - x² = (a sinh((y - g₀)/a))²`. -/
def IsCatenoidFourthKind (Ψ : (Fin 2 → ℝ) → Fin 3 → ℝ) (U : Set (Fin 2 → ℝ)) : Prop :=
  ∃ (a g₀ : ℝ), 0 < a ∧ ∀ y ∈ U,
    (Ψ y 2) ^ 2 - (Ψ y 0) ^ 2 = (a * Real.sinh ((Ψ y 1 - g₀) / a)) ^ 2

theorem isCatenoidFourthKind_def (Ψ : (Fin 2 → ℝ) → Fin 3 → ℝ) (U : Set (Fin 2 → ℝ)) :
    IsCatenoidFourthKind Ψ U =
      (∃ (a g₀ : ℝ), 0 < a ∧ ∀ y ∈ U,
        (Ψ y 2) ^ 2 - (Ψ y 0) ^ 2 = (a * Real.sinh ((Ψ y 1 - g₀) / a)) ^ 2) := by rfl

/-- Open part of a catenoid of the 5th kind in `(ℝ³, dx² + dy² - dz²)` (timelike, spacelike axis,
spacelike profile): `x² - z² = (a cosh((y - g₀)/a))²`. -/
def IsCatenoidFifthKind (Ψ : (Fin 2 → ℝ) → Fin 3 → ℝ) (U : Set (Fin 2 → ℝ)) : Prop :=
  ∃ (a g₀ : ℝ), 0 < a ∧ ∀ y ∈ U,
    (Ψ y 0) ^ 2 - (Ψ y 2) ^ 2 = (a * Real.cosh ((Ψ y 1 - g₀) / a)) ^ 2

theorem isCatenoidFifthKind_def (Ψ : (Fin 2 → ℝ) → Fin 3 → ℝ) (U : Set (Fin 2 → ℝ)) :
    IsCatenoidFifthKind Ψ U =
      (∃ (a g₀ : ℝ), 0 < a ∧ ∀ y ∈ U,
        (Ψ y 0) ^ 2 - (Ψ y 2) ^ 2 = (a * Real.cosh ((Ψ y 1 - g₀) / a)) ^ 2) := by rfl

/-- Image set in `(ℝ³, -dx² + dy² + dz²)` of the cubic null-axis Enneper surface with
`k(s) = a s^3 + b` (`a > 0`: 2nd kind; `a < 0`: 3rd kind). -/
def enneperSurfaceSetMPP (a b : ℝ) : Set (Fin 3 → ℝ) :=
  {p | ∃ s θ : ℝ, s ≠ 0 ∧ p = typeIIIParam (fun t ↦ a * t ^ 3 + b) ![s, θ]}

theorem enneperSurfaceSetMPP_def (a b : ℝ) :
    enneperSurfaceSetMPP a b =
      {p | ∃ s θ : ℝ, s ≠ 0 ∧ p = typeIIIParam (fun t ↦ a * t ^ 3 + b) ![s, θ]} := by rfl

theorem mem_enneperSurfaceSetMPP_iff {a b : ℝ} {p : Fin 3 → ℝ} :
    p ∈ enneperSurfaceSetMPP a b ↔
      ∃ s θ : ℝ, s ≠ 0 ∧ p = typeIIIParam (fun t ↦ a * t ^ 3 + b) ![s, θ] := Iff.rfl

/-- Image set in `(ℝ³, dx² + dy² - dz²)` of the cubic null-axis Enneper surface (obtained from
`enneperSurfaceSetMPP` via `swapCoordEquiv`). -/
def enneperSurfaceSetPPM (a b : ℝ) : Set (Fin 3 → ℝ) :=
  swapCoordEquiv '' enneperSurfaceSetMPP a b

theorem enneperSurfaceSetPPM_def (a b : ℝ) :
    enneperSurfaceSetPPM a b = swapCoordEquiv '' enneperSurfaceSetMPP a b := by rfl

theorem mem_enneperSurfaceSetPPM_iff {a b : ℝ} {p : Fin 3 → ℝ} :
    p ∈ enneperSurfaceSetPPM a b ↔ swapCoordEquiv p ∈ enneperSurfaceSetMPP a b :=
  ⟨fun ⟨q, hq, hqp⟩ ↦ by rw [← hqp, swapCoordEquiv_swapCoordEquiv]; exact hq,
    fun hp ↦ ⟨swapCoordEquiv p, hp, swapCoordEquiv_swapCoordEquiv p⟩⟩

/-- Surface `Ψ` on `U` is an open part of the surface of Enneper of the 2nd kind
(in `(ℝ³, dx² + dy² - dz²)`). -/
def IsEnneperSecondKind (Ψ : (Fin 2 → ℝ) → Fin 3 → ℝ) (U : Set (Fin 2 → ℝ)) : Prop :=
  ∃ (a b : ℝ), 0 < a ∧ ∀ y ∈ U, Ψ y ∈ enneperSurfaceSetPPM a b

theorem isEnneperSecondKind_def (Ψ : (Fin 2 → ℝ) → Fin 3 → ℝ) (U : Set (Fin 2 → ℝ)) :
    IsEnneperSecondKind Ψ U =
      (∃ (a b : ℝ), 0 < a ∧ ∀ y ∈ U, Ψ y ∈ enneperSurfaceSetPPM a b) := by rfl

theorem isEnneperSecondKind_iff {Ψ : (Fin 2 → ℝ) → Fin 3 → ℝ} {U : Set (Fin 2 → ℝ)} :
    IsEnneperSecondKind Ψ U ↔
      ∃ (a b : ℝ), 0 < a ∧ ∀ y ∈ U, Ψ y ∈ enneperSurfaceSetPPM a b := Iff.rfl

/-- Surface `Ψ` on `U` is an open part of the surface of Enneper of the 3rd kind
(in `(ℝ³, dx² + dy² - dz²)`). -/
def IsEnneperThirdKind (Ψ : (Fin 2 → ℝ) → Fin 3 → ℝ) (U : Set (Fin 2 → ℝ)) : Prop :=
  ∃ (a b : ℝ), a < 0 ∧ ∀ y ∈ U, Ψ y ∈ enneperSurfaceSetPPM a b

theorem isEnneperThirdKind_def (Ψ : (Fin 2 → ℝ) → Fin 3 → ℝ) (U : Set (Fin 2 → ℝ)) :
    IsEnneperThirdKind Ψ U =
      (∃ (a b : ℝ), a < 0 ∧ ∀ y ∈ U, Ψ y ∈ enneperSurfaceSetPPM a b) := by rfl

theorem isEnneperThirdKind_iff {Ψ : (Fin 2 → ℝ) → Fin 3 → ℝ} {U : Set (Fin 2 → ℝ)} :
    IsEnneperThirdKind Ψ U ↔
      ∃ (a b : ℝ), a < 0 ∧ ∀ y ∈ U, Ψ y ∈ enneperSurfaceSetPPM a b := Iff.rfl

/-! ### 5. Linear Independence, Polynomial-Root Constancy, and Angle Lifts -/

/-- Linear independence of `{1, cosh θ, sinh θ}` on any nonempty open set `J ⊆ ℝ`. -/
theorem eq_zero_of_one_cosh_sinh_of_isOpen {J : Set ℝ} (hJ : IsOpen J) (hJne : J.Nonempty)
    {c₀ c₁ c₂ : ℝ} (h : ∀ θ ∈ J, c₀ + c₁ * Real.cosh θ + c₂ * Real.sinh θ = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  have hd : ∀ θ ∈ J, c₂ * Real.cosh θ + c₁ * Real.sinh θ = 0 := by
    intro θ hθ
    have h1 : HasDerivAt (fun t ↦ c₀ + c₁ * Real.cosh t + c₂ * Real.sinh t)
        (c₁ * Real.sinh θ + c₂ * Real.cosh θ) θ := by
      have h' := ((hasDerivAt_const θ c₀).fun_add
        ((Real.hasDerivAt_cosh θ).const_mul c₁)).fun_add ((Real.hasDerivAt_sinh θ).const_mul c₂)
      simpa using h'
    have h0 : HasDerivAt (fun t ↦ c₀ + c₁ * Real.cosh t + c₂ * Real.sinh t) 0 θ :=
      (hasDerivAt_const θ (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hJ.mem_nhds hθ) h)
    linarith [h1.unique h0]
  obtain ⟨hc₂, hc₁⟩ := eq_zero_of_coshSinh_combo_of_isOpen hJ hJne hd
  obtain ⟨θ₀, hθ₀⟩ := hJne
  have h0 := h θ₀ hθ₀
  rw [hc₁, hc₂] at h0
  exact ⟨by linarith, hc₁, hc₂⟩

/-- Linear independence of `{1, cos θ, sin θ}` on any nonempty open set `J ⊆ ℝ`. -/
theorem eq_zero_of_one_cos_sin_of_isOpen {J : Set ℝ} (hJ : IsOpen J) (hJne : J.Nonempty)
    {c₀ c₁ c₂ : ℝ} (h : ∀ θ ∈ J, c₀ + c₁ * Real.cos θ + c₂ * Real.sin θ = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  have hd : ∀ θ ∈ J, c₂ * Real.cos θ + (-c₁) * Real.sin θ = 0 := by
    intro θ hθ
    have h1 : HasDerivAt (fun t ↦ c₀ + c₁ * Real.cos t + c₂ * Real.sin t)
        (c₁ * (-Real.sin θ) + c₂ * Real.cos θ) θ := by
      have h' := ((hasDerivAt_const θ c₀).fun_add
        ((Real.hasDerivAt_cos θ).const_mul c₁)).fun_add ((Real.hasDerivAt_sin θ).const_mul c₂)
      simpa using h'
    have h0 : HasDerivAt (fun t ↦ c₀ + c₁ * Real.cos t + c₂ * Real.sin t) 0 θ :=
      (hasDerivAt_const θ (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hJ.mem_nhds hθ) h)
    linarith [h1.unique h0]
  obtain ⟨hc₂, hnc₁⟩ := eq_zero_of_cosSin_combo_of_isOpen hJ hJne hd
  have hc₁ : c₁ = 0 := by linarith
  obtain ⟨θ₀, hθ₀⟩ := hJne
  have h0 := h θ₀ hθ₀
  rw [hc₁, hc₂] at h0
  exact ⟨by linarith, hc₁, hc₂⟩

/-- A quadratic polynomial vanishing on a nonempty open set `J ⊆ ℝ` has all zero coefficients. -/
theorem eq_zero_of_quad_poly_of_isOpen {J : Set ℝ} (hJ : IsOpen J) (hJne : J.Nonempty)
    {c₀ c₁ c₂ : ℝ} (h : ∀ θ ∈ J, c₀ + c₁ * θ + c₂ * θ ^ 2 = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  have hd1 : ∀ θ ∈ J, c₁ + 2 * c₂ * θ = 0 := by
    intro θ hθ
    have h1 : HasDerivAt (fun t ↦ c₀ + c₁ * t + c₂ * t ^ 2) (c₁ + 2 * c₂ * θ) θ := by
      have h' := ((hasDerivAt_const θ c₀).fun_add ((hasDerivAt_id' θ).const_mul c₁)).fun_add
        ((hasDerivAt_pow 2 θ).const_mul c₂)
      convert h' using 1; ring
    have h0 : HasDerivAt (fun t ↦ c₀ + c₁ * t + c₂ * t ^ 2) 0 θ :=
      (hasDerivAt_const θ (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hJ.mem_nhds hθ) h)
    exact h1.unique h0
  obtain ⟨θ₀, hθ₀⟩ := hJne
  have hd2 : 2 * c₂ = 0 := by
    have h1 : HasDerivAt (fun t ↦ c₁ + 2 * c₂ * t) (2 * c₂) θ₀ := by
      have h' := (hasDerivAt_const θ₀ c₁).fun_add ((hasDerivAt_id' θ₀).const_mul (2 * c₂))
      simpa using h'
    have h0 : HasDerivAt (fun t ↦ c₁ + 2 * c₂ * t) 0 θ₀ :=
      (hasDerivAt_const θ₀ (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hJ.mem_nhds hθ₀) hd1)
    exact h1.unique h0
  have hc₂ : c₂ = 0 := by linarith
  have hc₁ : c₁ = 0 := by have := hd1 θ₀ hθ₀; rw [hc₂] at this; linarith
  have hc₀ : c₀ = 0 := by have := h θ₀ hθ₀; rw [hc₁, hc₂] at this; linarith
  exact ⟨hc₀, hc₁, hc₂⟩

/-- Any continuous function on an open interval `(a, b)` that is pointwise a root of a nonzero
real polynomial `P` is constant on `(a, b)`. -/
theorem isConst_of_poly_eval_eq_zero_on_Ioo {a b : ℝ} {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Ioo a b)) {P : Polynomial ℝ} (hP : P ≠ 0)
    (heval : ∀ s ∈ Set.Ioo a b, P.eval (h s) = 0) :
    ∀ s ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo a b, h s = h t := by
  intro s hs t ht
  by_contra hne
  have hconn : IsPreconnected (h '' Set.Ioo a b) := isPreconnected_Ioo.image h hh
  have hsub : h '' Set.Ioo a b ⊆ (P.roots.toFinset : Set ℝ) := by
    rintro _ ⟨u, hu, rfl⟩
    simp [Polynomial.mem_roots hP, heval u hu]
  have hfin : (h '' Set.Ioo a b).Finite := (P.roots.toFinset.finite_toSet).subset hsub
  have hhs : h s ∈ h '' Set.Ioo a b := ⟨s, hs, rfl⟩
  have hht : h t ∈ h '' Set.Ioo a b := ⟨t, ht, rfl⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hIcc : Set.Icc (h s) (h t) ⊆ h '' Set.Ioo a b :=
      hconn.ordConnected.out hhs hht
    exact Set.Icc_infinite hlt (hfin.subset hIcc)
  · have hIcc : Set.Icc (h t) (h s) ⊆ h '' Set.Ioo a b :=
      hconn.ordConnected.out hht hhs
    exact Set.Icc_infinite hgt (hfin.subset hIcc)

/-- If a continuous function on `(a, b)` is nonzero at some point `s₀ ∈ (a, b)`, then it is
nowhere vanishing on some nonempty open subinterval `(a', b') ⊆ (a, b)`. -/
theorem exists_subinterval_ne_zero {a b : ℝ} {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Ioo a b)) {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Ioo a b) (hne : h s₀ ≠ 0) :
    ∃ a' b' : ℝ, a' < b' ∧ Set.Ioo a' b' ⊆ Set.Ioo a b ∧ ∀ s ∈ Set.Ioo a' b', h s ≠ 0 := by
  have hcont : ContinuousAt h s₀ := hh.continuousAt (isOpen_Ioo.mem_nhds hs₀)
  have hev : ∀ᶠ s in nhds s₀, s ∈ Set.Ioo a b ∧ h s ≠ 0 :=
    Filter.inter_mem (isOpen_Ioo.mem_nhds hs₀) (hcont.eventually_ne hne)
  rcases Metric.eventually_nhds_iff.mp hev with ⟨δ, hδ, hball⟩
  refine ⟨s₀ - δ / 2, s₀ + δ / 2, by linarith, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · exact (hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])).1
  · exact (hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])).2

/-- Smooth angle lift for unit-speed Euclidean profile curves `(f, g)` with `g' ≠ 0` on `(a, b)`:
produces a `C²` function `φ` with `f' = cos φ` and `g' = sin φ` on `(a, b)`. -/
theorem exists_angle_of_sq_add_sq_eq_one {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hunit : ∀ s ∈ Set.Ioo a b, deriv f s ^ 2 + deriv g s ^ 2 = 1)
    (hg' : ∀ s ∈ Set.Ioo a b, deriv g s ≠ 0) :
    ∃ φ : ℝ → ℝ, ContDiffOn ℝ 2 φ (Set.Ioo a b) ∧
      (∀ s ∈ Set.Ioo a b, deriv f s = Real.cos (φ s)) ∧
      (∀ s ∈ Set.Ioo a b, deriv g s = Real.sin (φ s)) := by
  have hf1 : ContDiffOn ℝ 2 (deriv f) (Set.Ioo a b) :=
    hf.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hg1 : ContDiffOn ℝ 2 (deriv g) (Set.Ioo a b) :=
    hg.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hlt1 : ∀ s ∈ Set.Ioo a b, -1 < deriv f s ∧ deriv f s < 1 := by
    intro s hs
    have hu := hunit s hs
    have hpos : 0 < deriv g s ^ 2 := sq_pos_of_ne_zero (hg' s hs)
    have hsq : deriv f s ^ 2 < 1 := by linarith
    have habs : |deriv f s| < 1 := by
      have := Real.sqrt_lt_sqrt (sq_nonneg (deriv f s)) hsq
      simpa [Real.sqrt_sq_eq_abs] using this
    exact abs_lt.mp habs
  have harccos : ContDiffOn ℝ 2 (fun s ↦ Real.arccos (deriv f s)) (Set.Ioo a b) := by
    intro s hs
    have h1 := hlt1 s hs
    have ha : ContDiffAt ℝ 2 Real.arccos (deriv f s) :=
      (Real.contDiffAt_arccos (ne_of_gt h1.1) (ne_of_lt h1.2)).of_le le_top
    exact (ha.comp s (hf1.contDiffAt (isOpen_Ioo.mem_nhds hs))).contDiffWithinAt
  have hsin_arccos : ∀ s ∈ Set.Ioo a b, Real.sin (Real.arccos (deriv f s)) = |deriv g s| := by
    intro s hs
    rw [Real.sin_arccos]
    have h1 : 1 - deriv f s ^ 2 = deriv g s ^ 2 := by linarith [hunit s hs]
    rw [h1, Real.sqrt_sq_eq_abs]
  have hcos_arccos : ∀ s ∈ Set.Ioo a b, Real.cos (Real.arccos (deriv f s)) = deriv f s := by
    intro s hs
    have h1 := hlt1 s hs
    exact Real.cos_arccos (le_of_lt h1.1) (le_of_lt h1.2)
  have hsign : (∀ s ∈ Set.Ioo a b, 0 < deriv g s) ∨ (∀ s ∈ Set.Ioo a b, deriv g s < 0) := by
    by_cases hne : (Set.Ioo a b).Nonempty
    · obtain ⟨s₀, hs₀⟩ := hne
      rcases lt_or_gt_of_ne (hg' s₀ hs₀) with hneg | hpos
      · right
        intro s hs
        by_contra hge
        push Not at hge
        have hmem : (0 : ℝ) ∈ Set.Icc (deriv g s₀) (deriv g s) := ⟨le_of_lt hneg, hge⟩
        have hconn : IsPreconnected (deriv g '' Set.Ioo a b) :=
          isPreconnected_Ioo.image (deriv g) hg1.continuousOn
        rcases hconn.ordConnected.out ⟨s₀, hs₀, rfl⟩ ⟨s, hs, rfl⟩ hmem with ⟨u, hu, hu0⟩
        exact hg' u hu hu0
      · left
        intro s hs
        by_contra hle
        push Not at hle
        have hmem : (0 : ℝ) ∈ Set.Icc (deriv g s) (deriv g s₀) := ⟨hle, le_of_lt hpos⟩
        have hconn : IsPreconnected (deriv g '' Set.Ioo a b) :=
          isPreconnected_Ioo.image (deriv g) hg1.continuousOn
        rcases hconn.ordConnected.out ⟨s, hs, rfl⟩ ⟨s₀, hs₀, rfl⟩ hmem with ⟨u, hu, hu0⟩
        exact hg' u hu hu0
    · left; intro s hs; exact False.elim (hne ⟨s, hs⟩)
  rcases hsign with hpos | hneg
  · refine ⟨fun s ↦ Real.arccos (deriv f s), harccos,
      fun s hs ↦ (hcos_arccos s hs).symm, fun s hs ↦ ?_⟩
    rw [hsin_arccos s hs, abs_of_pos (hpos s hs)]
  · refine ⟨fun s ↦ -Real.arccos (deriv f s), harccos.neg, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · rw [Real.cos_neg, hcos_arccos s hs]
    · rw [Real.sin_neg, hsin_arccos s hs, abs_of_neg (hneg s hs), neg_neg]

/-- Smooth hyperbolic-angle lift for unit-speed Lorentzian profile curves with `u'^2 - v'^2 = 1`
and `u' > 0` on `(a, b)`: `φ = Real.arsinh ∘ deriv v` is `C²` with `u' = cosh φ` and
`v' = sinh φ`. -/
theorem exists_hypAngle_of_sq_sub_sq_eq_one {a b : ℝ} {u v : ℝ → ℝ}
    (hv : ContDiffOn ℝ 3 v (Set.Ioo a b))
    (hunit : ∀ s ∈ Set.Ioo a b, deriv u s ^ 2 - deriv v s ^ 2 = 1)
    (hu_pos : ∀ s ∈ Set.Ioo a b, 0 < deriv u s) :
    ∃ φ : ℝ → ℝ, ContDiffOn ℝ 2 φ (Set.Ioo a b) ∧
      (∀ s ∈ Set.Ioo a b, deriv u s = Real.cosh (φ s)) ∧
      (∀ s ∈ Set.Ioo a b, deriv v s = Real.sinh (φ s)) := by
  have hv1 : ContDiffOn ℝ 2 (deriv v) (Set.Ioo a b) :=
    hv.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have harsinh : ContDiffOn ℝ 2 (fun s ↦ Real.arsinh (deriv v s)) (Set.Ioo a b) := by
    have ha : ContDiff ℝ 2 Real.arsinh := by
      have hsq : ContDiff ℝ 2 (fun x : ℝ ↦ Real.sqrt (1 + x ^ 2)) :=
        ContDiff.sqrt (contDiff_const.add (contDiff_id.pow 2)) fun x ↦ by positivity
      have harg : ∀ x : ℝ, x + Real.sqrt (1 + x ^ 2) ≠ 0 := fun x ↦ ne_of_gt <| by
        have hlt : |x| < Real.sqrt (1 + x ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_lt_sqrt (sq_nonneg x) (by linarith)
        linarith [neg_abs_le x]
      have hlog : ContDiff ℝ 2 (fun x : ℝ ↦ Real.log (x + Real.sqrt (1 + x ^ 2))) :=
        ContDiff.log (contDiff_id.add hsq) harg
      have heq : (fun x : ℝ ↦ Real.log (x + Real.sqrt (1 + x ^ 2))) = Real.arsinh := by
        ext x; unfold Real.arsinh; ring_nf
      rwa [heq] at hlog
    exact ha.comp_contDiffOn hv1
  refine ⟨fun s ↦ Real.arsinh (deriv v s), harsinh, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · rw [Real.cosh_arsinh]
    have hsq : 1 + deriv v s ^ 2 = deriv u s ^ 2 := by linarith [hunit s hs]
    rw [hsq, Real.sqrt_sq (le_of_lt (hu_pos s hs))]
  · rw [Real.sinh_arsinh]

end Papers.arxiv_2208_12578
