module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustav Eriksson, Jonatan Werpers, David
   Niemelä, Niklas Wik, Valter Zethrin, Ken Mattsson, "Boundary and interface methods for energy
   stable finite difference discretizations of the dynamic beam equation", arXiv:2210.13131,
   https://arxiv.org/abs/2210.13131, DOI: https://doi.org/10.1016/j.jcp.2023.111907. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Definitions for SBP Discretizations of the Dynamic Beam Equation

Core continuous and semi-discrete definitions for the Euler--Bernoulli dynamic beam equation (DBE)
and diagonal-norm fourth-derivative summation-by-parts (SBP) operators with projection and
simultaneous-approximation-term (SAT) boundary/interface treatments.

## Main declarations

- **Continuous inner product, PDE, boundary/interface conditions, and energy**:
  `l2Inner`, `l2NormSq`, `l2Inner_symm`, `l2Inner_self_nonneg`, `l2NormSq_nonneg`,
  `timeDeriv`, `timeDeriv2`, `spaceDeriv`, `mixedTimeSpaceDeriv`,
  `IsBeamSmoothOn`, `IsHomogBeamSol`, `HasClampedBC`, `HasFreeBC`, `HasBeamInterfaceConds`,
  `contHomogEnergy`, `contHomogEnergy_nonneg`, `contPiecewiseEnergy`, `contPiecewiseEnergy_nonneg`.
- **Discrete SBP operators and quadratic-form calculus**:
  `equidistantGrid`, `hInner`, `hNormSq`, `hInner_symm`, `hNormSq_nonneg`, `hNormSq_pos`,
  `hasDerivAt_quadForm`, `hasDerivAt_hNormSq`, `blockNormMatrix`, `blockNormMatrix_posDef`,
  `boundaryLeftVec`, `boundaryRightVec`, `FourthDerivSbpOp`, `HasSbpSplit`.
- **Weighted orthogonal constraint projection**:
  `sbpProj`, `linearIndependent_rows_iff_injective_transpose_mulVec`,
  `posDef_mul_inv_mul_transpose`, `isUnit_mul_inv_mul_transpose`,
  `sbpProj_mul_self`, `mul_sbpProj_symm`, `hInner_sbpProj_left`, `hInner_sbpProj_right`,
  `mul_sbpProj_eq_zero`, `mulVec_sbpProj_eq_zero`, `row_dotProduct_sbpProj_eq_zero`.

## Source correspondence

- `report.tex` (`arXiv:2210.13131v1`):
  - Section `\label{sec: probdesc}` (`\label{eq: cont_DBE}`, `\label{eq: cont_DBE_math}`):
    `IsBeamSmoothOn`, `IsHomogBeamSol`.
  - Section `\label{sec: defs}` (`\label{def: D4_def}`, `\label{eq: N_split}`):
    `l2Inner`, `l2NormSq`, `equidistantGrid`, `hInner`, `hNormSq`, `blockNormMatrix`,
    `boundaryLeftVec`, `boundaryRightVec`, `FourthDerivSbpOp`, `HasSbpSplit`.
  - Section `\label{sec: hom_beam}` (`\label{eq: cont_BC}`, `\label{eq: P_clamp}`,
    `\label{eq: P_free}`): `HasClampedBC`, `HasFreeBC`, `contHomogEnergy`, `sbpProj`.
  - Section `\label{sec: p_hom_beam}` (`\label{eq: cont_distcont_energy}`,
    `\label{eq: cont_int_cond}`, `\label{eq: disc_syst_P}`, `\label{eq: disc_syst_Phyb}`):
    `contPiecewiseEnergy`, `HasBeamInterfaceConds`, `sbpProj`.
-/

@[expose] public section

namespace Papers.arxiv_2210_13131

open scoped Matrix

/-! ### Continuous Inner Product, Derivatives, Beam PDE, and Energy -/

section ContinuousBeam

/-- Continuous $L^2$ inner product $(u, v) = \int_{x_L}^{x_R} u(x) v(x)\,dx$. -/
noncomputable def l2Inner (xL xR : ℝ) (u v : ℝ → ℝ) : ℝ := ∫ x in xL..xR, u x * v x

theorem l2Inner_def (xL xR : ℝ) (u v : ℝ → ℝ) :
    l2Inner xL xR u v = ∫ x in xL..xR, u x * v x := rfl

/-- Continuous squared $L^2$ norm $\|u\|^2 = (u, u) = \int_{x_L}^{x_R} u(x)^2\,dx$. -/
noncomputable def l2NormSq (xL xR : ℝ) (u : ℝ → ℝ) : ℝ := l2Inner xL xR u u

theorem l2NormSq_def (xL xR : ℝ) (u : ℝ → ℝ) : l2NormSq xL xR u = l2Inner xL xR u u := rfl

/-- Symmetry of the continuous $L^2$ inner product: $(u, v) = (v, u)$. -/
theorem l2Inner_symm (xL xR : ℝ) (u v : ℝ → ℝ) : l2Inner xL xR u v = l2Inner xL xR v u := by
  simp only [l2Inner_def, mul_comm]

/-- Nonnegativity of $(u, u)$ whenever $x_L \le x_R$. -/
theorem l2Inner_self_nonneg {xL xR : ℝ} (hx : xL ≤ xR) (u : ℝ → ℝ) :
    0 ≤ l2Inner xL xR u u :=
  intervalIntegral.integral_nonneg hx fun x _ ↦ mul_self_nonneg (u x)

/-- Nonnegativity of $\|u\|^2$ whenever $x_L \le x_R$. -/
theorem l2NormSq_nonneg {xL xR : ℝ} (hx : xL ≤ xR) (u : ℝ → ℝ) : 0 ≤ l2NormSq xL xR u :=
  l2Inner_self_nonneg hx u

@[simp, grind =] theorem l2Inner_zero_left (xL xR : ℝ) (v : ℝ → ℝ) :
    l2Inner xL xR 0 v = 0 := by simp [l2Inner_def]
@[simp, grind =] theorem l2Inner_zero_right (xL xR : ℝ) (u : ℝ → ℝ) :
    l2Inner xL xR u 0 = 0 := by simp [l2Inner_def]
@[simp, grind =] theorem l2Inner_neg_left (xL xR : ℝ) (u v : ℝ → ℝ) :
    l2Inner xL xR (-u) v = -l2Inner xL xR u v := by
  simp [l2Inner_def, neg_mul, intervalIntegral.integral_neg]
@[simp, grind =] theorem l2Inner_neg_right (xL xR : ℝ) (u v : ℝ → ℝ) :
    l2Inner xL xR u (-v) = -l2Inner xL xR u v := by
  simp [l2Inner_def, mul_neg, intervalIntegral.integral_neg]
@[simp, grind =] theorem l2Inner_smul_left (xL xR c : ℝ) (u v : ℝ → ℝ) :
    l2Inner xL xR (c • u) v = c * l2Inner xL xR u v := by
  simp only [l2Inner_def, Pi.smul_apply, smul_eq_mul, mul_assoc,
    intervalIntegral.integral_const_mul]
@[simp, grind =] theorem l2Inner_smul_right (xL xR c : ℝ) (u v : ℝ → ℝ) :
    l2Inner xL xR u (c • v) = c * l2Inner xL xR u v := by
  rw [l2Inner_symm, l2Inner_smul_left, l2Inner_symm]
@[simp, grind =] theorem l2NormSq_zero (xL xR : ℝ) : l2NormSq xL xR 0 = 0 := by
  simp [l2NormSq_def]
@[simp, grind =] theorem l2NormSq_neg (xL xR : ℝ) (u : ℝ → ℝ) :
    l2NormSq xL xR (-u) = l2NormSq xL xR u := by simp [l2NormSq_def]
@[simp, grind =] theorem l2NormSq_smul (xL xR c : ℝ) (u : ℝ → ℝ) :
    l2NormSq xL xR (c • u) = c ^ 2 * l2NormSq xL xR u := by simp [l2NormSq_def]; ring

/-- First partial time derivative $u_t(x, t)$. -/
noncomputable def timeDeriv (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := deriv (u x) t

theorem timeDeriv_def (u : ℝ → ℝ → ℝ) : timeDeriv u = fun x t ↦ deriv (u x) t := rfl
@[simp, grind =] theorem timeDeriv_apply (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    timeDeriv u x t = deriv (u x) t := rfl
@[simp, grind =] theorem timeDeriv_zero : timeDeriv 0 = 0 := by
  ext x t; simp [timeDeriv_apply]
@[simp] theorem timeDeriv_const (c : ℝ) : timeDeriv (fun _ _ ↦ c) = 0 := by
  ext x t; simp [timeDeriv_apply]

/-- Second partial time derivative $u_{tt}(x, t)$. -/
noncomputable def timeDeriv2 (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := iteratedDeriv 2 (u x) t

theorem timeDeriv2_def (u : ℝ → ℝ → ℝ) :
    timeDeriv2 u = fun x t ↦ iteratedDeriv 2 (u x) t := rfl
@[simp, grind =] theorem timeDeriv2_apply (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    timeDeriv2 u x t = iteratedDeriv 2 (u x) t := rfl
@[simp, grind =] theorem timeDeriv2_zero : timeDeriv2 0 = 0 := by
  ext x t; simp [timeDeriv2_apply]
@[simp] theorem timeDeriv2_const (c : ℝ) : timeDeriv2 (fun _ _ ↦ c) = 0 := by
  ext x t; simp [timeDeriv2_apply, iteratedDeriv_const]

/-- $k$-th partial spatial derivative $\partial_x^k u(x, t)$. -/
noncomputable def spaceDeriv (k : ℕ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  iteratedDeriv k (fun y ↦ u y t) x

theorem spaceDeriv_def (k : ℕ) (u : ℝ → ℝ → ℝ) :
    spaceDeriv k u = fun x t ↦ iteratedDeriv k (fun y ↦ u y t) x := rfl
@[simp, grind =] theorem spaceDeriv_apply (k : ℕ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    spaceDeriv k u x t = iteratedDeriv k (fun y ↦ u y t) x := rfl
@[simp, grind =] theorem spaceDeriv_zero (u : ℝ → ℝ → ℝ) : spaceDeriv 0 u = u := by
  ext x t; simp [spaceDeriv_apply]
theorem spaceDeriv_succ (k : ℕ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    spaceDeriv (k + 1) u x t = deriv (fun y ↦ spaceDeriv k u y t) x := by
  simp only [spaceDeriv_apply, iteratedDeriv_succ]

/-- Mixed time-space partial derivative $\partial_x^k u_t(x, t)$. -/
noncomputable def mixedTimeSpaceDeriv (k : ℕ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  iteratedDeriv k (fun y ↦ deriv (u y) t) x

theorem mixedTimeSpaceDeriv_def (k : ℕ) (u : ℝ → ℝ → ℝ) :
    mixedTimeSpaceDeriv k u = fun x t ↦ iteratedDeriv k (fun y ↦ deriv (u y) t) x := rfl
@[simp, grind =] theorem mixedTimeSpaceDeriv_apply (k : ℕ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    mixedTimeSpaceDeriv k u x t = iteratedDeriv k (fun y ↦ deriv (u y) t) x := rfl
@[simp, grind =] theorem mixedTimeSpaceDeriv_zero (u : ℝ → ℝ → ℝ) :
    mixedTimeSpaceDeriv 0 u = timeDeriv u := by
  ext x t; simp [mixedTimeSpaceDeriv_apply, timeDeriv_apply]
theorem mixedTimeSpaceDeriv_succ (k : ℕ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    mixedTimeSpaceDeriv (k + 1) u x t = deriv (fun y ↦ mixedTimeSpaceDeriv k u y t) x := by
  simp only [mixedTimeSpaceDeriv_apply, iteratedDeriv_succ]

/-- $C^4$ spacetime regularity of $u(x, t)$ on $[x_L, x_R] \times I$. -/
def IsBeamSmoothOn (xL xR : ℝ) (I : Set ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ Set.Icc xL xR, ∀ t ∈ I, ContDiffAt ℝ 4 (Function.uncurry u) (x, t)

theorem isBeamSmoothOn_def (xL xR : ℝ) (I : Set ℝ) (u : ℝ → ℝ → ℝ) :
    IsBeamSmoothOn xL xR I u =
      (∀ x ∈ Set.Icc xL xR, ∀ t ∈ I, ContDiffAt ℝ 4 (Function.uncurry u) (x, t)) := rfl
@[simp, grind =] theorem isBeamSmoothOn_iff (xL xR : ℝ) (I : Set ℝ) (u : ℝ → ℝ → ℝ) :
    IsBeamSmoothOn xL xR I u ↔
      ∀ x ∈ Set.Icc xL xR, ∀ t ∈ I, ContDiffAt ℝ 4 (Function.uncurry u) (x, t) := Iff.rfl

/-- Classical $C^4$ solution predicate for the homogeneous dynamic beam equation
$b u_{tt} = -a u_{xxxx}$ on $[x_L, x_R] \times I$. -/
def IsHomogBeamSol (a b xL xR : ℝ) (I : Set ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  IsBeamSmoothOn xL xR I u ∧
    ∀ x ∈ Set.Icc xL xR, ∀ t ∈ I, b * timeDeriv2 u x t = -a * spaceDeriv 4 u x t

theorem isHomogBeamSol_def (a b xL xR : ℝ) (I : Set ℝ) (u : ℝ → ℝ → ℝ) :
    IsHomogBeamSol a b xL xR I u = (IsBeamSmoothOn xL xR I u ∧
      ∀ x ∈ Set.Icc xL xR, ∀ t ∈ I, b * timeDeriv2 u x t = -a * spaceDeriv 4 u x t) := rfl
@[simp, grind =] theorem isHomogBeamSol_iff (a b xL xR : ℝ) (I : Set ℝ) (u : ℝ → ℝ → ℝ) :
    IsHomogBeamSol a b xL xR I u ↔ IsBeamSmoothOn xL xR I u ∧
      ∀ x ∈ Set.Icc xL xR, ∀ t ∈ I, b * timeDeriv2 u x t = -a * spaceDeriv 4 u x t := Iff.rfl

/-- Homogeneous clamped boundary conditions $u = u_x = 0$ at $x = x_L, x_R$ for $t \in I$. -/
def HasClampedBC (xL xR : ℝ) (I : Set ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ I, u xL t = 0 ∧ spaceDeriv 1 u xL t = 0 ∧ u xR t = 0 ∧ spaceDeriv 1 u xR t = 0

theorem hasClampedBC_def (xL xR : ℝ) (I : Set ℝ) (u : ℝ → ℝ → ℝ) :
    HasClampedBC xL xR I u = (∀ t ∈ I,
      u xL t = 0 ∧ spaceDeriv 1 u xL t = 0 ∧ u xR t = 0 ∧ spaceDeriv 1 u xR t = 0) := rfl
@[simp, grind =] theorem hasClampedBC_iff (xL xR : ℝ) (I : Set ℝ) (u : ℝ → ℝ → ℝ) :
    HasClampedBC xL xR I u ↔ ∀ t ∈ I,
      u xL t = 0 ∧ spaceDeriv 1 u xL t = 0 ∧ u xR t = 0 ∧ spaceDeriv 1 u xR t = 0 := Iff.rfl

/-- Homogeneous free boundary conditions $u_{xx} = u_{xxx} = 0$ at $x = x_L, x_R$ for $t \in I$. -/
def HasFreeBC (xL xR : ℝ) (I : Set ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ I, spaceDeriv 2 u xL t = 0 ∧ spaceDeriv 3 u xL t = 0 ∧
    spaceDeriv 2 u xR t = 0 ∧ spaceDeriv 3 u xR t = 0

theorem hasFreeBC_def (xL xR : ℝ) (I : Set ℝ) (u : ℝ → ℝ → ℝ) :
    HasFreeBC xL xR I u = (∀ t ∈ I, spaceDeriv 2 u xL t = 0 ∧ spaceDeriv 3 u xL t = 0 ∧
      spaceDeriv 2 u xR t = 0 ∧ spaceDeriv 3 u xR t = 0) := rfl
@[simp, grind =] theorem hasFreeBC_iff (xL xR : ℝ) (I : Set ℝ) (u : ℝ → ℝ → ℝ) :
    HasFreeBC xL xR I u ↔ ∀ t ∈ I, spaceDeriv 2 u xL t = 0 ∧ spaceDeriv 3 u xL t = 0 ∧
      spaceDeriv 2 u xR t = 0 ∧ spaceDeriv 3 u xR t = 0 := Iff.rfl

/-- Interface coupling conditions at $x = 0$ for the piecewise homogeneous beam:
continuity of $u, u_x, a u_{xx}, a u_{xxx}$ across $x = 0$ for $t \in I$. -/
def HasBeamInterfaceConds (a₁ a₂ : ℝ) (I : Set ℝ) (u₁ u₂ : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ I, u₁ 0 t = u₂ 0 t ∧ spaceDeriv 1 u₁ 0 t = spaceDeriv 1 u₂ 0 t ∧
    a₁ * spaceDeriv 2 u₁ 0 t = a₂ * spaceDeriv 2 u₂ 0 t ∧
    a₁ * spaceDeriv 3 u₁ 0 t = a₂ * spaceDeriv 3 u₂ 0 t

theorem hasBeamInterfaceConds_def (a₁ a₂ : ℝ) (I : Set ℝ) (u₁ u₂ : ℝ → ℝ → ℝ) :
    HasBeamInterfaceConds a₁ a₂ I u₁ u₂ = (∀ t ∈ I,
      u₁ 0 t = u₂ 0 t ∧ spaceDeriv 1 u₁ 0 t = spaceDeriv 1 u₂ 0 t ∧
        a₁ * spaceDeriv 2 u₁ 0 t = a₂ * spaceDeriv 2 u₂ 0 t ∧
        a₁ * spaceDeriv 3 u₁ 0 t = a₂ * spaceDeriv 3 u₂ 0 t) := rfl
@[simp, grind =] theorem hasBeamInterfaceConds_iff (a₁ a₂ : ℝ) (I : Set ℝ) (u₁ u₂ : ℝ → ℝ → ℝ) :
    HasBeamInterfaceConds a₁ a₂ I u₁ u₂ ↔ ∀ t ∈ I,
      u₁ 0 t = u₂ 0 t ∧ spaceDeriv 1 u₁ 0 t = spaceDeriv 1 u₂ 0 t ∧
        a₁ * spaceDeriv 2 u₁ 0 t = a₂ * spaceDeriv 2 u₂ 0 t ∧
        a₁ * spaceDeriv 3 u₁ 0 t = a₂ * spaceDeriv 3 u₂ 0 t := Iff.rfl

/-- Continuous homogeneous beam energy
$E(t) = b \|u_t(\cdot, t)\|^2 + a \|u_{xx}(\cdot, t)\|^2$ on $[x_L, x_R]$. -/
noncomputable def contHomogEnergy (a b xL xR : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  b * l2NormSq xL xR (fun x ↦ timeDeriv u x t) + a * l2NormSq xL xR (fun x ↦ spaceDeriv 2 u x t)

theorem contHomogEnergy_def (a b xL xR : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    contHomogEnergy a b xL xR u t =
      b * l2NormSq xL xR (fun x ↦ timeDeriv u x t) +
        a * l2NormSq xL xR (fun x ↦ spaceDeriv 2 u x t) := rfl

/-- Nonnegativity of `contHomogEnergy` for nonnegative parameters and $x_L \le x_R$. -/
theorem contHomogEnergy_nonneg {a b xL xR : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : xL ≤ xR)
    (u : ℝ → ℝ → ℝ) (t : ℝ) : 0 ≤ contHomogEnergy a b xL xR u t :=
  add_nonneg (mul_nonneg hb (l2NormSq_nonneg hx _)) (mul_nonneg ha (l2NormSq_nonneg hx _))

/-- Continuous piecewise homogeneous beam energy
$E^{(a,b)}(t) = b^{(1)} \|u^{(1)}_t\|^2_{[x_L,0]} + a^{(1)} \|u^{(1)}_{xx}\|^2_{[x_L,0]} +
b^{(2)} \|u^{(2)}_t\|^2_{[0,x_R]} + a^{(2)} \|u^{(2)}_{xx}\|^2_{[0,x_R]}$. -/
noncomputable def contPiecewiseEnergy (a₁ a₂ b₁ b₂ xL xR : ℝ) (u₁ u₂ : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  contHomogEnergy a₁ b₁ xL 0 u₁ t + contHomogEnergy a₂ b₂ 0 xR u₂ t

theorem contPiecewiseEnergy_def (a₁ a₂ b₁ b₂ xL xR : ℝ) (u₁ u₂ : ℝ → ℝ → ℝ) (t : ℝ) :
    contPiecewiseEnergy a₁ a₂ b₁ b₂ xL xR u₁ u₂ t =
      contHomogEnergy a₁ b₁ xL 0 u₁ t + contHomogEnergy a₂ b₂ 0 xR u₂ t := rfl

/-- Nonnegativity of `contPiecewiseEnergy` for nonnegative parameters and $x_L \le 0 \le x_R$. -/
theorem contPiecewiseEnergy_nonneg {a₁ a₂ b₁ b₂ xL xR : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hxL : xL ≤ 0) (hxR : 0 ≤ xR)
    (u₁ u₂ : ℝ → ℝ → ℝ) (t : ℝ) : 0 ≤ contPiecewiseEnergy a₁ a₂ b₁ b₂ xL xR u₁ u₂ t :=
  add_nonneg (contHomogEnergy_nonneg ha₁ hb₁ hxL u₁ t)
    (contHomogEnergy_nonneg ha₂ hb₂ hxR u₂ t)

end ContinuousBeam

/-! ### Discrete Grids, Weighted Inner Products, and Quadratic-Form Derivatives -/

section DiscreteInner

/-- $m$-point equidistant grid on $[x_L, x_R]$, with $x_i = x_L + i h$ and
$h = (x_R - x_L) / (m - 1)$ for $0$-based index $i : \mathrm{Fin}\;m$. -/
noncomputable def equidistantGrid (xL xR : ℝ) (m : ℕ) (i : Fin m) : ℝ :=
  xL + (i.1 : ℝ) * ((xR - xL) / ((m : ℝ) - 1))

theorem equidistantGrid_def (xL xR : ℝ) (m : ℕ) :
    equidistantGrid xL xR m = fun i : Fin m ↦ xL + (i.1 : ℝ) * ((xR - xL) / ((m : ℝ) - 1)) := rfl
@[simp, grind =] theorem equidistantGrid_apply (xL xR : ℝ) (m : ℕ) (i : Fin m) :
    equidistantGrid xL xR m i = xL + (i.1 : ℝ) * ((xR - xL) / ((m : ℝ) - 1)) := rfl

/-- Left endpoint of `equidistantGrid` for $m > 0$. -/
theorem equidistantGrid_zero (xL xR : ℝ) {m : ℕ} (hm : 0 < m) :
    equidistantGrid xL xR m ⟨0, hm⟩ = xL := by simp [equidistantGrid_apply]

/-- Right endpoint of `equidistantGrid` for $m \ge 2$. -/
theorem equidistantGrid_last (xL xR : ℝ) {m : ℕ} (hm : 2 ≤ m) :
    equidistantGrid xL xR m ⟨m - 1, by omega⟩ = xR := by
  have hm1 : (m : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : m ≠ 1))
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [equidistantGrid_apply, hcast, mul_div_cancel₀ _ hm1, add_sub_cancel]

/-- Consecutive step size of `equidistantGrid`. -/
theorem equidistantGrid_succ (xL xR : ℝ) {m i : ℕ} (hi : i + 1 < m) :
    equidistantGrid xL xR m ⟨i + 1, hi⟩ - equidistantGrid xL xR m ⟨i, by omega⟩ =
      (xR - xL) / ((m : ℝ) - 1) := by
  simp only [equidistantGrid_apply, Nat.cast_add, Nat.cast_one]; ring

/-- Strict monotonicity of `equidistantGrid` when $x_L < x_R$ and $m \ge 2$. -/
theorem equidistantGrid_strictMono {xL xR : ℝ} {m : ℕ} (hx : xL < xR) (hm : 2 ≤ m) :
    StrictMono (equidistantGrid xL xR m) := by
  intro i j hij
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < m))
  have hh : 0 < (xR - xL) / ((m : ℝ) - 1) := div_pos (sub_pos.mpr hx) hm1
  simpa only [equidistantGrid_apply] using
    add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hh) xL

/-- Every point of `equidistantGrid` lies in $[x_L, x_R]$ when $x_L \le x_R$ and $m \ge 2$. -/
theorem equidistantGrid_mem_Icc {xL xR : ℝ} {m : ℕ} (hx : xL ≤ xR) (hm : 2 ≤ m) (i : Fin m) :
    equidistantGrid xL xR m i ∈ Set.Icc xL xR := by
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < m))
  have hh : 0 ≤ (xR - xL) / ((m : ℝ) - 1) := div_nonneg (sub_nonneg.mpr hx) hm1.le
  have hi_le : (i.1 : ℝ) ≤ (m : ℝ) - 1 := by
    have h2 : (i.1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at h2
  refine ⟨?_, ?_⟩
  · rw [equidistantGrid_apply]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh)
  · rw [equidistantGrid_apply]
    have hmul := mul_le_mul_of_nonneg_right hi_le hh
    rw [mul_div_cancel₀ _ hm1.ne'] at hmul
    linarith

/-- Discrete matrix-weighted inner product $(u, v)_H = u^\top H v$. -/
noncomputable def hInner {ι : Type*} [Fintype ι] (H : Matrix ι ι ℝ) (u v : ι → ℝ) : ℝ :=
  dotProduct u (H *ᵥ v)

theorem hInner_def {ι : Type*} [Fintype ι] (H : Matrix ι ι ℝ) (u v : ι → ℝ) :
    hInner H u v = dotProduct u (H *ᵥ v) := rfl

/-- Discrete matrix-weighted squared norm $\|u\|_H^2 = u^\top H u$. -/
noncomputable def hNormSq {ι : Type*} [Fintype ι] (H : Matrix ι ι ℝ) (u : ι → ℝ) : ℝ :=
  hInner H u u

theorem hNormSq_def {ι : Type*} [Fintype ι] (H : Matrix ι ι ℝ) (u : ι → ℝ) :
    hNormSq H u = hInner H u u := rfl

theorem hNormSq_eq_dotProduct {ι : Type*} [Fintype ι] (H : Matrix ι ι ℝ) (u : ι → ℝ) :
    hNormSq H u = dotProduct u (H *ᵥ u) := rfl

section HInnerAlgebra

variable {ι : Type*} [Fintype ι] (H : Matrix ι ι ℝ)

@[simp, grind =] theorem hInner_zero_left (v : ι → ℝ) : hInner H 0 v = 0 := by simp [hInner_def]
@[simp, grind =] theorem hInner_zero_right (u : ι → ℝ) : hInner H u 0 = 0 := by simp [hInner_def]
@[simp, grind =] theorem hInner_neg_left (u v : ι → ℝ) : hInner H (-u) v = -hInner H u v := by
  simp [hInner_def]
@[simp, grind =] theorem hInner_neg_right (u v : ι → ℝ) : hInner H u (-v) = -hInner H u v := by
  simp [hInner_def, Matrix.mulVec_neg]
@[simp, grind =] theorem hInner_smul_left (c : ℝ) (u v : ι → ℝ) :
    hInner H (c • u) v = c * hInner H u v := by simp [hInner_def]
@[simp, grind =] theorem hInner_smul_right (c : ℝ) (u v : ι → ℝ) :
    hInner H u (c • v) = c * hInner H u v := by simp [hInner_def, Matrix.mulVec_smul]
@[simp, grind =] theorem hInner_add_left (u₁ u₂ v : ι → ℝ) :
    hInner H (u₁ + u₂) v = hInner H u₁ v + hInner H u₂ v := by simp [hInner_def, add_dotProduct]
@[simp, grind =] theorem hInner_add_right (u v₁ v₂ : ι → ℝ) :
    hInner H u (v₁ + v₂) = hInner H u v₁ + hInner H u v₂ := by
  simp [hInner_def, Matrix.mulVec_add, dotProduct_add]
@[simp, grind =] theorem hInner_sub_left (u₁ u₂ v : ι → ℝ) :
    hInner H (u₁ - u₂) v = hInner H u₁ v - hInner H u₂ v := by simp [hInner_def, sub_dotProduct]
@[simp, grind =] theorem hInner_sub_right (u v₁ v₂ : ι → ℝ) :
    hInner H u (v₁ - v₂) = hInner H u v₁ - hInner H u v₂ := by
  simp [hInner_def, Matrix.mulVec_sub, dotProduct_sub]
@[simp, grind =] theorem hNormSq_zero : hNormSq H 0 = 0 := by simp [hNormSq_def]
@[simp, grind =] theorem hNormSq_neg (u : ι → ℝ) : hNormSq H (-u) = hNormSq H u := by
  simp [hNormSq_def]
@[simp, grind =] theorem hNormSq_smul (c : ℝ) (u : ι → ℝ) :
    hNormSq H (c • u) = c ^ 2 * hNormSq H u := by simp [hNormSq_def]; ring

end HInnerAlgebra

/-- Symmetry of `hInner` when $H$ is symmetric: $(u, v)_H = (v, u)_H$. -/
theorem hInner_symm {ι : Type*} [Fintype ι] {H : Matrix ι ι ℝ} (hH : H.IsSymm)
    (u v : ι → ℝ) : hInner H u v = hInner H v u := by
  rw [hInner_def, hInner_def, dotProduct_comm u, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, hH.eq]

/-- Nonnegativity of $\|u\|_H^2$ when $H$ is positive semidefinite. -/
theorem hNormSq_nonneg {ι : Type*} [Fintype ι] {H : Matrix ι ι ℝ} (hH : H.PosSemidef)
    (u : ι → ℝ) : 0 ≤ hNormSq H u := by
  simpa [hNormSq_def, hInner_def] using hH.dotProduct_mulVec_nonneg u

/-- Strict positivity of $\|u\|_H^2$ for nonzero $u$ when $H$ is positive definite. -/
theorem hNormSq_pos {ι : Type*} [Fintype ι] {H : Matrix ι ι ℝ} (hH : H.PosDef)
    {u : ι → ℝ} (hu : u ≠ 0) : 0 < hNormSq H u := by
  simpa [hNormSq_def, hInner_def] using hH.dotProduct_mulVec_pos hu

/-- Definiteness of `hNormSq` when $H$ is positive definite: $\|u\|_H^2 = 0 \iff u = 0$. -/
theorem hNormSq_eq_zero_iff {ι : Type*} [Fintype ι] {H : Matrix ι ι ℝ} (hH : H.PosDef)
    (u : ι → ℝ) : hNormSq H u = 0 ↔ u = 0 := by
  refine ⟨fun hu ↦ ?_, fun hu ↦ by simp [hu]⟩
  by_contra hne
  exact (hNormSq_pos hH hne).ne' hu

/-- Product rule for the dot product of two differentiable vector-valued functions. -/
theorem hasDerivAt_dotProduct {ι : Type*} [Fintype ι] {u v : ℝ → ι → ℝ} {u' v' : ι → ℝ} {t : ℝ}
    (hu : ∀ i, HasDerivAt (fun s ↦ u s i) (u' i) t)
    (hv : ∀ i, HasDerivAt (fun s ↦ v s i) (v' i) t) :
    HasDerivAt (fun s ↦ dotProduct (u s) (v s)) (dotProduct u' (v t) + dotProduct (u t) v') t := by
  have hterm : ∀ i ∈ (Finset.univ : Finset ι),
      HasDerivAt (fun s ↦ u s i * v s i) (u' i * v t i + u t i * v' i) t :=
    fun i _ ↦ (hu i).mul (hv i)
  simpa [dotProduct, Finset.sum_add_distrib] using HasDerivAt.fun_sum hterm

private theorem hasDerivAt_mulVec {ι κ : Type*} [Fintype ι] (Q : Matrix κ ι ℝ)
    {v : ℝ → ι → ℝ} {v' : ι → ℝ} {t : ℝ} (hv : ∀ j, HasDerivAt (fun s ↦ v s j) (v' j) t)
    (i : κ) : HasDerivAt (fun s ↦ (Q *ᵥ v s) i) ((Q *ᵥ v') i) t := by
  have hterm : ∀ j ∈ (Finset.univ : Finset ι),
      HasDerivAt (fun s ↦ Q i j * v s j) (Q i j * v' j) t :=
    fun j _ ↦ (hv j).const_mul (Q i j)
  simpa [Matrix.mulVec, dotProduct] using HasDerivAt.fun_sum hterm

/-- Product rule for the matrix-weighted inner product $s \mapsto (u(s), v(s))_H$. -/
theorem hasDerivAt_hInner {ι : Type*} [Fintype ι] (H : Matrix ι ι ℝ)
    {u v : ℝ → ι → ℝ} {u' v' : ι → ℝ} {t : ℝ}
    (hu : ∀ i, HasDerivAt (fun s ↦ u s i) (u' i) t)
    (hv : ∀ i, HasDerivAt (fun s ↦ v s i) (v' i) t) :
    HasDerivAt (fun s ↦ hInner H (u s) (v s)) (hInner H u' (v t) + hInner H (u t) v') t := by
  simpa only [hInner_def] using hasDerivAt_dotProduct hu (hasDerivAt_mulVec H hv)

/-- Chain/product rule for a symmetric quadratic form:
$\frac{d}{dt} (v(t)^\top Q v(t)) = 2 v'(t)^\top Q v(t)$ when $Q = Q^\top$. -/
theorem hasDerivAt_quadForm {ι : Type*} [Fintype ι] {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm)
    {v : ℝ → ι → ℝ} {v' : ι → ℝ} {t : ℝ}
    (hv : ∀ i, HasDerivAt (fun s ↦ v s i) (v' i) t) :
    HasDerivAt (fun s ↦ dotProduct (v s) (Q *ᵥ v s)) (2 * dotProduct v' (Q *ᵥ v t)) t := by
  have hder := hasDerivAt_dotProduct hv (hasDerivAt_mulVec Q hv)
  have hsym : dotProduct (v t) (Q *ᵥ v') = dotProduct v' (Q *ᵥ v t) := by
    rw [dotProduct_comm (v t), Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQ.eq]
  simpa only [hsym, two_mul] using hder

/-- Specialization of `hasDerivAt_quadForm` to `hNormSq` for a symmetric matrix $H$. -/
theorem hasDerivAt_hNormSq {ι : Type*} [Fintype ι] {H : Matrix ι ι ℝ} (hH : H.IsSymm)
    {v : ℝ → ι → ℝ} {v' : ι → ℝ} {t : ℝ}
    (hv : ∀ i, HasDerivAt (fun s ↦ v s i) (v' i) t) :
    HasDerivAt (fun s ↦ hNormSq H (v s)) (2 * hInner H v' (v t)) t :=
  hasDerivAt_quadForm hH hv

end DiscreteInner

/-! ### Block Norm Matrix, Boundary Vectors, and Fourth-Derivative SBP Operators -/

section SbpOperator

/-- Dual-block norm matrix $\bar{H} = \mathrm{diag}(H, H)$ on
$\mathrm{Fin}\;m \oplus \mathrm{Fin}\;m$. -/
def blockNormMatrix {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  Matrix.fromBlocks H 0 0 H

theorem blockNormMatrix_def {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) :
    blockNormMatrix H = Matrix.fromBlocks H 0 0 H := rfl

@[simp, grind =]
theorem blockNormMatrix_transpose {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) :
    (blockNormMatrix H)ᵀ = blockNormMatrix Hᵀ := by
  simp only [blockNormMatrix_def, Matrix.fromBlocks_transpose, Matrix.transpose_zero]

theorem blockNormMatrix_isSymm {m : ℕ} {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.IsSymm) :
    (blockNormMatrix H).IsSymm := by
  rw [Matrix.IsSymm, blockNormMatrix_transpose, hH.eq]

@[simp, grind =]
theorem blockNormMatrix_inv {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) :
    (blockNormMatrix H)⁻¹ = blockNormMatrix H⁻¹ := by
  by_cases hdet : IsUnit H.det
  · refine Matrix.inv_eq_right_inv ?_
    simp only [blockNormMatrix_def, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, Matrix.mul_nonsing_inv H hdet, Matrix.fromBlocks_one]
  · have hdet_blk : ¬ IsUnit (blockNormMatrix H).det := by
      rw [blockNormMatrix_def, Matrix.det_fromBlocks_zero₂₁, isUnit_iff_ne_zero]
      have h0 : H.det = 0 := by simpa [isUnit_iff_ne_zero] using hdet
      simp [h0]
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet_blk,
      Matrix.nonsing_inv_apply_not_isUnit _ hdet, blockNormMatrix_def, Matrix.fromBlocks_zero]

/-- Invertibility of `blockNormMatrix H` when $H$ is invertible. -/
theorem blockNormMatrix_isUnit {m : ℕ} {H : Matrix (Fin m) (Fin m) ℝ} (hH : IsUnit H) :
    IsUnit (blockNormMatrix H) := by
  have hdet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH
  refine ⟨⟨blockNormMatrix H, blockNormMatrix H⁻¹, ?_, ?_⟩, rfl⟩
  · simp only [blockNormMatrix_def, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, Matrix.mul_nonsing_inv H hdet, Matrix.fromBlocks_one]
  · simp only [blockNormMatrix_def, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, Matrix.nonsing_inv_mul H hdet, Matrix.fromBlocks_one]

/-- Positive definiteness of `blockNormMatrix H` when $H$ is positive definite. -/
theorem blockNormMatrix_posDef {m : ℕ} {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.PosDef) :
    (blockNormMatrix H).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    exact blockNormMatrix_isSymm hH.isHermitian
  · have hsum : star x ⬝ᵥ blockNormMatrix H *ᵥ x =
        (x ∘ Sum.inl) ⬝ᵥ (H *ᵥ (x ∘ Sum.inl)) + (x ∘ Sum.inr) ⬝ᵥ (H *ᵥ (x ∘ Sum.inr)) := by
      simp only [star_trivial, blockNormMatrix_def, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec,
        add_zero, zero_add, Matrix.dotProduct_block]
      rfl
    rw [hsum]
    by_cases hL : x ∘ Sum.inl = 0
    · have hR : x ∘ Sum.inr ≠ 0 := by
        intro hR; apply hx; ext i; rcases i with i | i
        · exact congr_fun hL i
        · exact congr_fun hR i
      exact add_pos_of_nonneg_of_pos
        (by simpa [star_trivial] using hH.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inl))
        (by simpa [star_trivial] using hH.dotProduct_mulVec_pos hR)
    · exact add_pos_of_pos_of_nonneg
        (by simpa [star_trivial] using hH.dotProduct_mulVec_pos hL)
        (by simpa [star_trivial] using hH.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inr))

@[simp, grind =]
theorem hInner_blockNormMatrix {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ)
    (u v : Fin m ⊕ Fin m → ℝ) :
    hInner (blockNormMatrix H) u v =
      hInner H (u ∘ Sum.inl) (v ∘ Sum.inl) + hInner H (u ∘ Sum.inr) (v ∘ Sum.inr) := by
  simp only [hInner_def, blockNormMatrix_def, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec,
    add_zero, zero_add, Matrix.dotProduct_block]
  rfl

@[simp, grind =]
theorem hNormSq_blockNormMatrix {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ)
    (u : Fin m ⊕ Fin m → ℝ) :
    hNormSq (blockNormMatrix H) u = hNormSq H (u ∘ Sum.inl) + hNormSq H (u ∘ Sum.inr) :=
  hInner_blockNormMatrix H u u

/-- Left boundary indicator vector $e_l = [1, 0, \dots, 0]^\top \in \mathbb{R}^m$. -/
def boundaryLeftVec (m : ℕ) : Fin m → ℝ := fun i ↦ if i.1 = 0 then 1 else 0

theorem boundaryLeftVec_def (m : ℕ) :
    boundaryLeftVec m = fun i ↦ if i.1 = 0 then 1 else 0 := rfl
@[simp, grind =] theorem boundaryLeftVec_apply (m : ℕ) (i : Fin m) :
    boundaryLeftVec m i = if i.1 = 0 then 1 else 0 := rfl

/-- Right boundary indicator vector $e_r = [0, \dots, 0, 1]^\top \in \mathbb{R}^m$. -/
def boundaryRightVec (m : ℕ) : Fin m → ℝ := fun i ↦ if i.1 = m - 1 then 1 else 0

theorem boundaryRightVec_def (m : ℕ) :
    boundaryRightVec m = fun i ↦ if i.1 = m - 1 then 1 else 0 := rfl
@[simp, grind =] theorem boundaryRightVec_apply (m : ℕ) (i : Fin m) :
    boundaryRightVec m i = if i.1 = m - 1 then 1 else 0 := rfl

@[simp]
theorem dotProduct_boundaryLeftVec {m : ℕ} (hm : 0 < m) (v : Fin m → ℝ) :
    dotProduct (boundaryLeftVec m) v = v ⟨0, hm⟩ := by
  rw [dotProduct, Finset.sum_eq_single ⟨0, hm⟩]
  · simp [boundaryLeftVec_apply]
  · intro i _ hi; simp [boundaryLeftVec_apply, show i.1 ≠ 0 from fun h ↦ hi (Fin.ext h)]
  · simp

@[simp]
theorem dotProduct_boundaryLeftVec_right {m : ℕ} (hm : 0 < m) (v : Fin m → ℝ) :
    dotProduct v (boundaryLeftVec m) = v ⟨0, hm⟩ := by
  rw [dotProduct_comm, dotProduct_boundaryLeftVec hm]

@[simp]
theorem dotProduct_boundaryRightVec {m : ℕ} (hm : 0 < m) (v : Fin m → ℝ) :
    dotProduct (boundaryRightVec m) v = v ⟨m - 1, by omega⟩ := by
  rw [dotProduct, Finset.sum_eq_single ⟨m - 1, by omega⟩]
  · simp [boundaryRightVec_apply]
  · intro i _ hi; simp [boundaryRightVec_apply, show i.1 ≠ m - 1 from fun h ↦ hi (Fin.ext h)]
  · simp

@[simp]
theorem dotProduct_boundaryRightVec_right {m : ℕ} (hm : 0 < m) (v : Fin m → ℝ) :
    dotProduct v (boundaryRightVec m) = v ⟨m - 1, by omega⟩ := by
  rw [dotProduct_comm, dotProduct_boundaryRightVec hm]

@[simp]
theorem boundaryLeftVec_dotProduct_boundaryRightVec {m : ℕ} (hm : 2 ≤ m) :
    dotProduct (boundaryLeftVec m) (boundaryRightVec m) = 0 := by
  rw [dotProduct_boundaryLeftVec (by omega), boundaryRightVec_apply]
  simp [show (0 : ℕ) ≠ m - 1 by omega]

@[simp]
theorem boundaryRightVec_dotProduct_boundaryLeftVec {m : ℕ} (hm : 2 ≤ m) :
    dotProduct (boundaryRightVec m) (boundaryLeftVec m) = 0 := by
  rw [dotProduct_comm, boundaryLeftVec_dotProduct_boundaryRightVec hm]

/-- Distinctness $e_l \neq e_r$ when $m \ge 2$. -/
theorem boundaryLeftVec_ne_boundaryRightVec {m : ℕ} (hm : 2 ≤ m) :
    boundaryLeftVec m ≠ boundaryRightVec m := by
  intro h
  have h0 := congr_fun h ⟨0, by omega⟩
  have hne : (0 : ℕ) ≠ m - 1 := by omega
  simp [boundaryLeftVec_apply, boundaryRightVec_apply, hne] at h0

/-- A diagonal-norm fourth-derivative summation-by-parts (SBP) operator
$D_4 = H^{-1}(N + e_l d_{3;l}^\top + d_{1;l} d_{2;l}^\top +
e_r d_{3;r}^\top - d_{1;r} d_{2;r}^\top)$ on an $m$-point grid with spacing $h > 0$. -/
@[ext]
structure FourthDerivSbpOp (m : ℕ) where
  /-- Positive grid spacing $h > 0$. -/
  h : ℝ
  /-- Strict positivity of the grid spacing. -/
  h_pos : 0 < h
  /-- Diagonal positive-definite SBP norm matrix $H$. -/
  H : Matrix (Fin m) (Fin m) ℝ
  /-- Off-diagonal entries of $H$ vanish. -/
  H_diag : ∀ i j, i ≠ j → H i j = 0
  /-- Positive definiteness of the norm matrix $H$. -/
  H_posDef : H.PosDef
  /-- Positive-semidefinite interior symmetric operator $N = N^\top \ge 0$. -/
  N : Matrix (Fin m) (Fin m) ℝ
  /-- Positive semidefiniteness of $N$. -/
  N_posSemidef : N.PosSemidef
  /-- Left first-derivative boundary stencil vector $d_{1;l}$ (approximating $-u_x|_{x_L}$). -/
  d1L : Fin m → ℝ
  /-- Right first-derivative boundary stencil vector $d_{1;r}$ (approximating $u_x|_{x_R}$). -/
  d1R : Fin m → ℝ
  /-- Left second-derivative boundary stencil vector $d_{2;l}$ (approximating $-u_{xx}|_{x_L}$). -/
  d2L : Fin m → ℝ
  /-- Right second-derivative boundary stencil vector $d_{2;r}$ (approximating $u_{xx}|_{x_R}$). -/
  d2R : Fin m → ℝ
  /-- Left third-derivative boundary stencil vector $d_{3;l}$ (approximating $-u_{xxx}|_{x_L}$). -/
  d3L : Fin m → ℝ
  /-- Right third-derivative boundary stencil vector $d_{3;r}$ (approximating $u_{xxx}|_{x_R}$). -/
  d3R : Fin m → ℝ
  /-- Fourth-derivative SBP finite-difference matrix $D_4$. -/
  D4 : Matrix (Fin m) (Fin m) ℝ
  /-- SBP decomposition identity for $D_4$. -/
  D4_eq :
    D4 =
      H⁻¹ *
        (N + Matrix.vecMulVec (boundaryLeftVec m) d3L + Matrix.vecMulVec d1L d2L +
          Matrix.vecMulVec (boundaryRightVec m) d3R - Matrix.vecMulVec d1R d2R)

namespace FourthDerivSbpOp

variable {m : ℕ} (S : FourthDerivSbpOp m)

/-- Symmetry of the norm matrix $H$. -/
theorem H_isSymm : S.H.IsSymm := Matrix.isHermitian_iff_isSymm.mp S.H_posDef.isHermitian

/-- Symmetry of the interior operator $N$. -/
theorem N_isSymm : S.N.IsSymm := Matrix.isHermitian_iff_isSymm.mp S.N_posSemidef.isHermitian

/-- Invertibility of the norm matrix $H$. -/
theorem H_isUnit : IsUnit S.H := S.H_posDef.isUnit

/-- Positive definiteness of $H^{-1}$. -/
theorem H_inv_posDef : S.H⁻¹.PosDef := S.H_posDef.inv

/-- Symmetry of $H^{-1}$. -/
theorem H_inv_isSymm : S.H⁻¹.IsSymm := Matrix.isHermitian_iff_isSymm.mp S.H_inv_posDef.isHermitian

/-- Strict positivity of diagonal entries of $H$. -/
theorem H_diag_pos (i : Fin m) : 0 < S.H i i := S.H_posDef.diag_pos

/-- Right-inverse identity $H H^{-1} = I$. -/
@[simp] theorem H_mul_H_inv : S.H * S.H⁻¹ = 1 :=
  Matrix.mul_nonsing_inv S.H ((Matrix.isUnit_iff_isUnit_det S.H).mp S.H_isUnit)

/-- Left-inverse identity $H^{-1} H = I$. -/
@[simp] theorem H_inv_mul_H : S.H⁻¹ * S.H = 1 :=
  Matrix.nonsing_inv_mul S.H ((Matrix.isUnit_iff_isUnit_det S.H).mp S.H_isUnit)

/-- Product $H D_4$ cleared of $H^{-1}$. -/
theorem H_mul_D4 :
    S.H * S.D4 =
      S.N + Matrix.vecMulVec (boundaryLeftVec m) S.d3L + Matrix.vecMulVec S.d1L S.d2L +
        Matrix.vecMulVec (boundaryRightVec m) S.d3R - Matrix.vecMulVec S.d1R S.d2R := by
  rw [S.D4_eq, ← Matrix.mul_assoc, S.H_mul_H_inv, Matrix.one_mul]

private theorem dotProduct_vecMulVec_mulVec (a b u v : Fin m → ℝ) :
    dotProduct u (Matrix.vecMulVec a b *ᵥ v) = dotProduct a u * dotProduct b v := by
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Summation-by-parts bilinear identity for $(u, D_4 v)_H$:
$(u, D_4 v)_H = u^\top N v + (e_l^\top u)(d_{3;l}^\top v) + (d_{1;l}^\top u)(d_{2;l}^\top v)
+ (e_r^\top u)(d_{3;r}^\top v) - (d_{1;r}^\top u)(d_{2;r}^\top v)$. -/
theorem hInner_H_D4 (u v : Fin m → ℝ) :
    hInner S.H u (S.D4 *ᵥ v) =
      dotProduct u (S.N *ᵥ v) +
        dotProduct (boundaryLeftVec m) u * dotProduct S.d3L v +
        dotProduct S.d1L u * dotProduct S.d2L v +
        dotProduct (boundaryRightVec m) u * dotProduct S.d3R v -
        dotProduct S.d1R u * dotProduct S.d2R v := by
  rw [hInner_def, Matrix.mulVec_mulVec, S.H_mul_D4]
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add,
    dotProduct_vecMulVec_mulVec]

end FourthDerivSbpOp

/-- Decomposition of $N$ into a positive-semidefinite remainder $\tilde{N}$ and boundary second-
and third-derivative rank-one terms with positive weights $\alpha_{II}, \alpha_{III} > 0$. -/
def HasSbpSplit {m : ℕ} (S : FourthDerivSbpOp m) (Ntilde : Matrix (Fin m) (Fin m) ℝ)
    (αII αIII : ℝ) : Prop :=
  0 < αII ∧ 0 < αIII ∧ Ntilde.PosSemidef ∧
    S.N =
      Ntilde +
        (S.h * αII) • (Matrix.vecMulVec S.d2L S.d2L + Matrix.vecMulVec S.d2R S.d2R) +
        (S.h ^ 3 * αIII) • (Matrix.vecMulVec S.d3L S.d3L + Matrix.vecMulVec S.d3R S.d3R)

theorem hasSbpSplit_def {m : ℕ} (S : FourthDerivSbpOp m) (Ntilde : Matrix (Fin m) (Fin m) ℝ)
    (αII αIII : ℝ) :
    HasSbpSplit S Ntilde αII αIII =
      (0 < αII ∧ 0 < αIII ∧ Ntilde.PosSemidef ∧ S.N = Ntilde +
        (S.h * αII) • (Matrix.vecMulVec S.d2L S.d2L + Matrix.vecMulVec S.d2R S.d2R) +
        (S.h ^ 3 * αIII) • (Matrix.vecMulVec S.d3L S.d3L + Matrix.vecMulVec S.d3R S.d3R)) := rfl

@[simp, grind =]
theorem hasSbpSplit_iff {m : ℕ} (S : FourthDerivSbpOp m) (Ntilde : Matrix (Fin m) (Fin m) ℝ)
    (αII αIII : ℝ) :
    HasSbpSplit S Ntilde αII αIII ↔
      0 < αII ∧ 0 < αIII ∧ Ntilde.PosSemidef ∧ S.N = Ntilde +
        (S.h * αII) • (Matrix.vecMulVec S.d2L S.d2L + Matrix.vecMulVec S.d2R S.d2R) +
        (S.h ^ 3 * αIII) • (Matrix.vecMulVec S.d3L S.d3L + Matrix.vecMulVec S.d3R S.d3R) :=
  Iff.rfl

namespace HasSbpSplit

variable {m : ℕ} {S : FourthDerivSbpOp m} {Ntilde : Matrix (Fin m) (Fin m) ℝ} {αII αIII : ℝ}

/-- Strict positivity of $\alpha_{II}$ in an SBP split. -/
theorem alphaII_pos (h : HasSbpSplit S Ntilde αII αIII) : 0 < αII := h.1

/-- Strict positivity of $\alpha_{III}$ in an SBP split. -/
theorem alphaIII_pos (h : HasSbpSplit S Ntilde αII αIII) : 0 < αIII := h.2.1

/-- Positive semidefiniteness of $\tilde{N}$ in an SBP split. -/
theorem Ntilde_posSemidef (h : HasSbpSplit S Ntilde αII αIII) : Ntilde.PosSemidef := h.2.2.1

/-- Explicit splitting identity for $S.N$. -/
theorem N_eq (h : HasSbpSplit S Ntilde αII αIII) :
    S.N =
      Ntilde +
        (S.h * αII) • (Matrix.vecMulVec S.d2L S.d2L + Matrix.vecMulVec S.d2R S.d2R) +
        (S.h ^ 3 * αIII) • (Matrix.vecMulVec S.d3L S.d3L + Matrix.vecMulVec S.d3R S.d3R) :=
  h.2.2.2

end HasSbpSplit

end SbpOperator

/-! ### Weighted Orthogonal Constraint Projection -/

section WeightedProjection

/-- $M$-orthogonal projection $P = I - M^{-1} L^\top (L M^{-1} L^\top)^{-1} L$ onto $\ker(L)$. -/
noncomputable def sbpProj {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (L : Matrix κ ι ℝ) : Matrix ι ι ℝ :=
  1 - M⁻¹ * Lᵀ * (L * M⁻¹ * Lᵀ)⁻¹ * L

theorem sbpProj_def {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (L : Matrix κ ι ℝ) :
    sbpProj M L = 1 - M⁻¹ * Lᵀ * (L * M⁻¹ * Lᵀ)⁻¹ * L := rfl

/-- Linear independence of the rows of $L$ is equivalent to injectivity of $y \mapsto L^\top y$. -/
theorem linearIndependent_rows_iff_injective_transpose_mulVec
    {κ ι : Type*} [Fintype κ] (L : Matrix κ ι ℝ) :
    LinearIndependent ℝ (fun i : κ ↦ L i) ↔ Function.Injective (fun y : κ → ℝ ↦ Lᵀ *ᵥ y) := by
  simp_rw [Matrix.mulVec_transpose]
  exact Matrix.vecMul_injective_iff.symm

/-- Positive definiteness of $L M^{-1} L^\top$ when $M$ is positive definite and $L$ has
full row rank (equivalently, $y \mapsto L^\top y$ is injective). -/
theorem posDef_mul_inv_mul_transpose {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {L : Matrix κ ι ℝ} (hM : M.PosDef)
    (hL : Function.Injective (fun y : κ → ℝ ↦ Lᵀ *ᵥ y)) :
    (L * M⁻¹ * Lᵀ).PosDef := by
  have hL_vecMul : Function.Injective L.vecMul := by
    simpa only [← Matrix.mulVec_transpose] using hL
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hM.inv.mul_mul_conjTranspose_same hL_vecMul

section ProjectionProperties

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
variable {M : Matrix ι ι ℝ} {L : Matrix κ ι ℝ}

/-- Invertibility of $L M^{-1} L^\top$ when $M$ is positive definite and $L$ has full row rank. -/
theorem isUnit_mul_inv_mul_transpose (hM : M.PosDef)
    (hL : Function.Injective (fun y : κ → ℝ ↦ Lᵀ *ᵥ y)) :
    IsUnit (L * M⁻¹ * Lᵀ) :=
  (posDef_mul_inv_mul_transpose hM hL).isUnit

/-- Constraint annihilation $L P = 0$ for `sbpProj M L`. -/
theorem mul_sbpProj_eq_zero (hM : M.PosDef)
    (hL : Function.Injective (fun y : κ → ℝ ↦ Lᵀ *ᵥ y)) :
    L * sbpProj M L = 0 := by
  have hdet : IsUnit (L * M⁻¹ * Lᵀ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_mul_inv_mul_transpose hM hL)
  rw [sbpProj_def, Matrix.mul_sub, Matrix.mul_one]
  have hassoc :
      L * (M⁻¹ * Lᵀ * (L * M⁻¹ * Lᵀ)⁻¹ * L) = ((L * M⁻¹ * Lᵀ) * (L * M⁻¹ * Lᵀ)⁻¹) * L := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul, sub_self]

/-- Idempotence $P^2 = P$ of `sbpProj M L`. -/
theorem sbpProj_mul_self (hM : M.PosDef)
    (hL : Function.Injective (fun y : κ → ℝ ↦ Lᵀ *ᵥ y)) :
    sbpProj M L * sbpProj M L = sbpProj M L := by
  calc
    sbpProj M L * sbpProj M L
      = (1 - M⁻¹ * Lᵀ * (L * M⁻¹ * Lᵀ)⁻¹ * L) * sbpProj M L := by rw [sbpProj_def]
    _ = sbpProj M L - M⁻¹ * Lᵀ * (L * M⁻¹ * Lᵀ)⁻¹ * (L * sbpProj M L) := by
          rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    _ = sbpProj M L := by rw [mul_sbpProj_eq_zero hM hL, Matrix.mul_zero, sub_zero]

/-- $M$-self-adjointness matrix identity $M P = P^\top M$ for `sbpProj M L`. -/
theorem mul_sbpProj_symm (hM : M.PosDef)
    (hL : Function.Injective (fun y : κ → ℝ ↦ Lᵀ *ᵥ y)) :
    M * sbpProj M L = (sbpProj M L)ᵀ * M := by
  have hMdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit
  have hMinvsym : (M⁻¹)ᵀ = M⁻¹ := Matrix.isHermitian_iff_isSymm.mp hM.inv.isHermitian
  have hAsym : (L * M⁻¹ * Lᵀ)ᵀ = L * M⁻¹ * Lᵀ :=
    Matrix.isHermitian_iff_isSymm.mp (posDef_mul_inv_mul_transpose hM hL).isHermitian
  have hAinvsym : ((L * M⁻¹ * Lᵀ)⁻¹)ᵀ = (L * M⁻¹ * Lᵀ)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hAsym]
  have hLhs : M * sbpProj M L = M - Lᵀ * (L * M⁻¹ * Lᵀ)⁻¹ * L := by
    rw [sbpProj_def, Matrix.mul_sub, Matrix.mul_one]
    have hassoc :
        M * (M⁻¹ * Lᵀ * (L * M⁻¹ * Lᵀ)⁻¹ * L) =
          (M * M⁻¹) * (Lᵀ * (L * M⁻¹ * Lᵀ)⁻¹ * L) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, Matrix.mul_nonsing_inv M hMdet, Matrix.one_mul]
  have hRhs : (sbpProj M L)ᵀ * M = M - Lᵀ * (L * M⁻¹ * Lᵀ)⁻¹ * L := by
    rw [sbpProj_def, Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul, Matrix.one_mul]
    have hT :
        (M⁻¹ * Lᵀ * (L * M⁻¹ * Lᵀ)⁻¹ * L)ᵀ = Lᵀ * (L * M⁻¹ * Lᵀ)⁻¹ * L * M⁻¹ := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hMinvsym]
      simp only [← Matrix.mul_assoc, hAinvsym]
    rw [hT]
    have hassoc :
        Lᵀ * (L * M⁻¹ * Lᵀ)⁻¹ * L * M⁻¹ * M =
          Lᵀ * (L * M⁻¹ * Lᵀ)⁻¹ * L * (M⁻¹ * M) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, Matrix.nonsing_inv_mul M hMdet, Matrix.mul_one]
  exact hLhs.trans hRhs.symm

/-- $M$-self-adjointness of `sbpProj M L`: $(P u, v)_M = (u, P v)_M$. -/
theorem hInner_sbpProj_left (hM : M.PosDef)
    (hL : Function.Injective (fun y : κ → ℝ ↦ Lᵀ *ᵥ y)) (u v : ι → ℝ) :
    hInner M (sbpProj M L *ᵥ u) v = hInner M u (sbpProj M L *ᵥ v) := by
  rw [hInner_def, hInner_def, ← Matrix.vecMul_transpose (sbpProj M L) u,
    ← Matrix.dotProduct_mulVec u (sbpProj M L)ᵀ (M *ᵥ v), Matrix.mulVec_mulVec,
    ← mul_sbpProj_symm hM hL, ← Matrix.mulVec_mulVec]

/-- Orthogonal-projection inner product identity $(u, P v)_M = (P u, P v)_M$. -/
theorem hInner_sbpProj_right (hM : M.PosDef)
    (hL : Function.Injective (fun y : κ → ℝ ↦ Lᵀ *ᵥ y)) (u v : ι → ℝ) :
    hInner M u (sbpProj M L *ᵥ v) = hInner M (sbpProj M L *ᵥ u) (sbpProj M L *ᵥ v) := by
  rw [hInner_sbpProj_left hM hL u (sbpProj M L *ᵥ v), Matrix.mulVec_mulVec,
    sbpProj_mul_self hM hL]

/-- Vector constraint annihilation $L (P v) = 0$. -/
theorem mulVec_sbpProj_eq_zero (hM : M.PosDef)
    (hL : Function.Injective (fun y : κ → ℝ ↦ Lᵀ *ᵥ y)) (v : ι → ℝ) :
    L *ᵥ (sbpProj M L *ᵥ v) = 0 := by
  rw [Matrix.mulVec_mulVec, mul_sbpProj_eq_zero hM hL, Matrix.zero_mulVec]

/-- Row-wise constraint annihilation $L_i \cdot (P v) = 0$ for all $i : \kappa$. -/
theorem row_dotProduct_sbpProj_eq_zero (hM : M.PosDef)
    (hL : Function.Injective (fun y : κ → ℝ ↦ Lᵀ *ᵥ y)) (v : ι → ℝ) (i : κ) :
    dotProduct (L i) (sbpProj M L *ᵥ v) = 0 :=
  congr_fun (mulVec_sbpProj_eq_zero hM hL v) i

/-- Vectors already in $\ker(L)$ are fixed by `sbpProj M L`: $L v = 0 \implies P v = v$. -/
theorem sbpProj_mulVec_of_mulVec_eq_zero (M : Matrix ι ι ℝ) (L : Matrix κ ι ℝ)
    {v : ι → ℝ} (hv : L *ᵥ v = 0) :
    sbpProj M L *ᵥ v = v := by
  rw [sbpProj_def, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hv,
    Matrix.mulVec_zero, sub_zero]

end ProjectionProperties

end WeightedProjection

end Papers.arxiv_2210_13131
