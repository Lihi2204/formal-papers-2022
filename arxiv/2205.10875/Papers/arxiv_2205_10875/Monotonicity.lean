module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. R. Rajagopal, Casey Rodriguez, "On an
   elastic strain-limiting special Cosserat rod model", arXiv:2205.10875 (v2),
   https://arxiv.org/abs/2205.10875. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2205_10875.Constitutive

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Monotonicity and Stored-Energy Hessian Positive-Definiteness

This module formalizes Section 3.4 ("Monotonicity", Proposition 3.1) of K. R. Rajagopal and
Casey Rodriguez, *"On an elastic strain-limiting special Cosserat rod model"*
(`arXiv:2205.10875v2`), under standard Lean axioms. All results are proved for arbitrary material
parameters `P : RodMaterialConstants` (`P.γ > 0`, which specializes directly to the
nondimensionalized scale `P.γ = 1`) and for every exponent `P.p > 0` across the entire admissible
strain domain `{ (u, v) | strainQuadForm P u v < 1 }`, including the unstressed reference strain
`(0, ![0, 0, 1])` where `Q(u, v) = 0`.

## Main declarations

- `Papers.arxiv_2205_10875.jacobianMU`, `Papers.arxiv_2205_10875.jacobianMV`,
  `Papers.arxiv_2205_10875.jacobianNU`, `Papers.arxiv_2205_10875.jacobianNV`: the four `3 × 3`
  partial-derivative Jacobian blocks `∂m/∂u`, `∂m/∂v`, `∂n/∂u`, `∂n/∂v`.
- `Papers.arxiv_2205_10875.storedEnergyHessian`: the `6 × 6` stored-energy Hessian block matrix
  `D²W(u, v)` on `Fin 3 ⊕ Fin 3`.
- `Papers.arxiv_2205_10875.stressDifferential` and
  `Papers.arxiv_2205_10875.hasFDerivAt_stressFromStrain`: full Fréchet differentiability of
  `(u, v) ↦ (stressFromStrainM P u v, stressFromStrainN P u v)` at every admissible strain state
  `Q(u, v) < 1` for all `P.p > 0`.
- `Papers.arxiv_2205_10875.storedEnergyHessian_quadForm_mul_eq` and
  `Papers.arxiv_2205_10875.storedEnergyHessian_zero_unit_quadForm`: the quadratic-form
  identities for `D²W(u, v)` on `{0 < Q(u, v) < 1}` and at `(0, ![0, 0, 1])`.
- `Papers.arxiv_2205_10875.storedEnergyHessian_isHermitian` and
  `Papers.arxiv_2205_10875.storedEnergyHessian_posDef`: symmetry and positive-definiteness of
  `D²W(u, v)` on `{Q(u, v) < 1}`.
- `Papers.arxiv_2205_10875.convex_admissibleStrainSet`,
  `Papers.arxiv_2205_10875.stressFromStrain_strictMonotone`,
  `Papers.arxiv_2205_10875.stressFromStrainM_coord_strictMonoOn`, and
  `Papers.arxiv_2205_10875.stressFromStrainN_coord_strictMonoOn`: convexity of `{Q < 1}`,
  global strict monotonicity of `(m, n)`, and coordinatewise strict monotonicity of each stress
  component with respect to its conjugate strain component.

## Source correspondence

- Section 3.4 (`Strain_Limited_SCRod.tex`, lines 759–861): nondimensional force scaling `γ = 1`
  (lines 761–765, proved here for general `P.γ > 0` with `P.γ = 1` specialization), monotonicity
  discussion (lines 767–769), Proposition 3.1 and block Hessian definition (lines 770–781),
  closed-form partial derivatives (lines 785–840), and Hessian quadratic-form identity
  (lines 841–860).

## Formalization Notes

Minor typographical slips in the proof of Proposition 3.1 (`Strain_Limited_SCRod.tex`,
Section 3.4) are noted and repaired in the closed-form intermediate formulas:
1. Line 805 omits `+` between `(1 - Q(u, v) ^ (p / 2)) * β ^ 2` and
   `Q(u, v) ^ (p / 2 - 1) * (β ^ 2 * u₃ + ι * (v₃ - 1)) ^ 2` in `∂m₃ / ∂u₃`.
2. Line 819 writes `Q(u, v₃ - 1) ^ (p / 2 - 1)` in place of `Q(u, v) ^ (p / 2 - 1)` in
   `∂m₃ / ∂v₃`.
3. Line 843 writes `(1 - Q(u, v)) ^ (1 / p + 1)` in place of
   `(1 - Q(u, v) ^ (p / 2)) ^ (1 / p + 1)` on the left-hand side of the quadratic-form identity,
   and line 853 writes `Q(a, b)` for the homogeneous quadratic form
   `strainQuadForm P a (b + ![0, 0, 1])` (since `Q(u, v)` in Section 3.1 shifts the third
   argument by `1`).
4. For `0 < p < 2`, the factor `Q(u, v) ^ (p / 2 - 1)` in the intermediate display formulas is
   singular at `(u, v) = (0, (0, 0, 1))` where `Q(u, v) = 0`; Proposition 3.1 holds across all of
   `{Q(u, v) < 1}` for every `p > 0` because the linear stress core vanishes at `(0, (0, 0, 1))`
   while `stiffnessFactor` is continuous there with value `γ`.
-/

public section

namespace Papers.arxiv_2205_10875

open Real Filter Set Matrix
open scoped Topology

/-! ## Jacobian blocks and stored-energy Hessian matrix -/

/-- Partial-derivative Jacobian block `∂m/∂u` at `(u, v)`. -/
noncomputable def jacobianMU (P : RodMaterialConstants) (u v : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ deriv (fun s ↦ stressFromStrainM P (Function.update u j s) v i) (u j)

/-- Definitional formula for `jacobianMU`. -/
theorem jacobianMU_def (P : RodMaterialConstants) (u v : Fin 3 → ℝ) :
    jacobianMU P u v =
      Matrix.of fun i j ↦
        deriv (fun s ↦ stressFromStrainM P (Function.update u j s) v i) (u j) := by rfl

@[simp]
theorem jacobianMU_apply (P : RodMaterialConstants) (u v : Fin 3 → ℝ) (i j : Fin 3) :
    jacobianMU P u v i j =
      deriv (fun s ↦ stressFromStrainM P (Function.update u j s) v i) (u j) := by rfl

/-- Partial-derivative Jacobian block `∂m/∂v` at `(u, v)`. -/
noncomputable def jacobianMV (P : RodMaterialConstants) (u v : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ deriv (fun s ↦ stressFromStrainM P u (Function.update v j s) i) (v j)

/-- Definitional formula for `jacobianMV`. -/
theorem jacobianMV_def (P : RodMaterialConstants) (u v : Fin 3 → ℝ) :
    jacobianMV P u v =
      Matrix.of fun i j ↦
        deriv (fun s ↦ stressFromStrainM P u (Function.update v j s) i) (v j) := by rfl

@[simp]
theorem jacobianMV_apply (P : RodMaterialConstants) (u v : Fin 3 → ℝ) (i j : Fin 3) :
    jacobianMV P u v i j =
      deriv (fun s ↦ stressFromStrainM P u (Function.update v j s) i) (v j) := by rfl

/-- Partial-derivative Jacobian block `∂n/∂u` at `(u, v)`. -/
noncomputable def jacobianNU (P : RodMaterialConstants) (u v : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ deriv (fun s ↦ stressFromStrainN P (Function.update u j s) v i) (u j)

/-- Definitional formula for `jacobianNU`. -/
theorem jacobianNU_def (P : RodMaterialConstants) (u v : Fin 3 → ℝ) :
    jacobianNU P u v =
      Matrix.of fun i j ↦
        deriv (fun s ↦ stressFromStrainN P (Function.update u j s) v i) (u j) := by rfl

@[simp]
theorem jacobianNU_apply (P : RodMaterialConstants) (u v : Fin 3 → ℝ) (i j : Fin 3) :
    jacobianNU P u v i j =
      deriv (fun s ↦ stressFromStrainN P (Function.update u j s) v i) (u j) := by rfl

/-- Partial-derivative Jacobian block `∂n/∂v` at `(u, v)`. -/
noncomputable def jacobianNV (P : RodMaterialConstants) (u v : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ deriv (fun s ↦ stressFromStrainN P u (Function.update v j s) i) (v j)

/-- Definitional formula for `jacobianNV`. -/
theorem jacobianNV_def (P : RodMaterialConstants) (u v : Fin 3 → ℝ) :
    jacobianNV P u v =
      Matrix.of fun i j ↦
        deriv (fun s ↦ stressFromStrainN P u (Function.update v j s) i) (v j) := by rfl

@[simp]
theorem jacobianNV_apply (P : RodMaterialConstants) (u v : Fin 3 → ℝ) (i j : Fin 3) :
    jacobianNV P u v i j =
      deriv (fun s ↦ stressFromStrainN P u (Function.update v j s) i) (v j) := by rfl

/-- Stored-energy Hessian block matrix `D²W(u, v)` formed from `(∂m/∂u, ∂m/∂v; ∂n/∂u, ∂n/∂v)`. -/
noncomputable def storedEnergyHessian (P : RodMaterialConstants) (u v : Fin 3 → ℝ) :
    Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
  Matrix.fromBlocks (jacobianMU P u v) (jacobianMV P u v) (jacobianNU P u v) (jacobianNV P u v)

/-- Definitional formula for `storedEnergyHessian`. -/
theorem storedEnergyHessian_def (P : RodMaterialConstants) (u v : Fin 3 → ℝ) :
    storedEnergyHessian P u v =
      Matrix.fromBlocks (jacobianMU P u v) (jacobianMV P u v)
        (jacobianNU P u v) (jacobianNV P u v) := by rfl

@[simp]
theorem storedEnergyHessian_inl_inl (P : RodMaterialConstants) (u v : Fin 3 → ℝ) (i j : Fin 3) :
    storedEnergyHessian P u v (Sum.inl i) (Sum.inl j) = jacobianMU P u v i j := by rfl

@[simp]
theorem storedEnergyHessian_inl_inr (P : RodMaterialConstants) (u v : Fin 3 → ℝ) (i j : Fin 3) :
    storedEnergyHessian P u v (Sum.inl i) (Sum.inr j) = jacobianMV P u v i j := by rfl

@[simp]
theorem storedEnergyHessian_inr_inl (P : RodMaterialConstants) (u v : Fin 3 → ℝ) (i j : Fin 3) :
    storedEnergyHessian P u v (Sum.inr i) (Sum.inl j) = jacobianNU P u v i j := by rfl

@[simp]
theorem storedEnergyHessian_inr_inr (P : RodMaterialConstants) (u v : Fin 3 → ℝ) (i j : Fin 3) :
    storedEnergyHessian P u v (Sum.inr i) (Sum.inr j) = jacobianNV P u v i j := by rfl

/-- Action of `storedEnergyHessian` on a block vector `Sum.elim a b`. -/
theorem storedEnergyHessian_mulVec_elim (P : RodMaterialConstants) (u v a b : Fin 3 → ℝ) :
    storedEnergyHessian P u v *ᵥ Sum.elim a b =
      Sum.elim (jacobianMU P u v *ᵥ a + jacobianMV P u v *ᵥ b)
        (jacobianNU P u v *ᵥ a + jacobianNV P u v *ᵥ b) := by
  rw [storedEnergyHessian_def, Matrix.fromBlocks_mulVec]
  simp

/-- Continuous linear map giving the Jacobian action of `(stressFromStrainM, stressFromStrainN)`
at `(u, v)`. -/
noncomputable def stressDifferential (P : RodMaterialConstants) (u v : Fin 3 → ℝ) :
    ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
  let rowCLM (M N : Matrix (Fin 3) (Fin 3) ℝ) :
      ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearMap.pi fun i ↦
      (∑ j : Fin 3, M i j • (ContinuousLinearMap.proj j).comp
        (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ))) +
      (∑ j : Fin 3, N i j • (ContinuousLinearMap.proj j).comp
        (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)))
  (rowCLM (jacobianMU P u v) (jacobianMV P u v)).prod
    (rowCLM (jacobianNU P u v) (jacobianNV P u v))

@[simp]
theorem stressDifferential_apply (P : RodMaterialConstants) (u v du dv : Fin 3 → ℝ) :
    stressDifferential P u v (du, dv) =
      (jacobianMU P u v *ᵥ du + jacobianMV P u v *ᵥ dv,
        jacobianNU P u v *ᵥ du + jacobianNV P u v *ᵥ dv) := by
  ext i <;> simp [stressDifferential, Matrix.mulVec, dotProduct]

/-! ## Linear stress core and convexity of the admissible strain domain -/

private def linearM (P : RodMaterialConstants) (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![P.α ^ 2 * u 0, P.α ^ 2 * u 1, P.β ^ 2 * u 2 + P.ι * (v 2 - 1)]

private def linearN (P : RodMaterialConstants) (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![P.ζ ^ 2 * v 0, P.ζ ^ 2 * v 1, P.ι * u 2 + P.η ^ 2 * (v 2 - 1)]

private theorem stressFromStrainM_eq_smul_linearM (P : RodMaterialConstants)
    (u v : Fin 3 → ℝ) (i : Fin 3) :
    stressFromStrainM P u v i = stiffnessFactor P u v * linearM P u v i := by
  fin_cases i <;> simp [linearM] <;> ring

private theorem stressFromStrainN_eq_smul_linearN (P : RodMaterialConstants)
    (u v : Fin 3 → ℝ) (i : Fin 3) :
    stressFromStrainN P u v i = stiffnessFactor P u v * linearN P u v i := by
  fin_cases i <;> simp [linearN] <;> ring

private theorem linearM_zero_unit (P : RodMaterialConstants) (i : Fin 3) :
    linearM P 0 ![0, 0, 1] i = 0 := by
  fin_cases i <;> simp [linearM]

private theorem linearN_zero_unit (P : RodMaterialConstants) (i : Fin 3) :
    linearN P 0 ![0, 0, 1] i = 0 := by
  fin_cases i <;> simp [linearN]

private theorem strainQuadForm_shift_eq (P : RodMaterialConstants) (a b : Fin 3 → ℝ) :
    strainQuadForm P a (b + ![0, 0, 1]) =
      P.α ^ 2 * (a 0 ^ 2 + a 1 ^ 2) + P.β ^ 2 * a 2 ^ 2 +
        P.ζ ^ 2 * (b 0 ^ 2 + b 1 ^ 2) + P.η ^ 2 * b 2 ^ 2 + 2 * P.ι * a 2 * b 2 := by
  rw [strainQuadForm_def]
  simp [Pi.add_apply]

private theorem continuous_strainQuadForm (P : RodMaterialConstants) :
    Continuous (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ strainQuadForm P p.1 p.2) := by
  have hu : ∀ i : Fin 3, Continuous (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ p.1 i) :=
    fun i ↦ (continuous_apply i).comp continuous_fst
  have hv : ∀ i : Fin 3, Continuous (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ p.2 i) :=
    fun i ↦ (continuous_apply i).comp continuous_snd
  have hdef : (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ strainQuadForm P p.1 p.2) =
      fun p ↦ P.α ^ 2 * (p.1 0 ^ 2 + p.1 1 ^ 2) + P.β ^ 2 * p.1 2 ^ 2 +
        P.ζ ^ 2 * (p.2 0 ^ 2 + p.2 1 ^ 2) + P.η ^ 2 * (p.2 2 - 1) ^ 2 +
        2 * P.ι * p.1 2 * (p.2 2 - 1) := by
    ext p; exact strainQuadForm_def P p.1 p.2
  rw [hdef]
  have h0 := hu 0; have h1 := hu 1; have h2 := hu 2
  have k0 := hv 0; have k1 := hv 1; have k2 := hv 2
  fun_prop

/-- The admissible strain set `{ (u, v) | Q(u, v) < 1 }` is open in `(Fin 3 → ℝ) × (Fin 3 → ℝ)`. -/
theorem isOpen_admissibleStrainSet (P : RodMaterialConstants) :
    IsOpen { p : (Fin 3 → ℝ) × (Fin 3 → ℝ) | strainQuadForm P p.1 p.2 < 1 } :=
  isOpen_lt (continuous_strainQuadForm P) continuous_const

/-- The admissible strain set `{ (u, v) | Q(u, v) < 1 }` is convex. -/
theorem convex_admissibleStrainSet (P : RodMaterialConstants) :
    Convex ℝ { p : (Fin 3 → ℝ) × (Fin 3 → ℝ) | strainQuadForm P p.1 p.2 < 1 } := by
  rintro ⟨u₁, v₁⟩ hq₁ ⟨u₂, v₂⟩ hq₂ a b ha hb hab
  change strainQuadForm P u₁ v₁ < 1 at hq₁
  change strainQuadForm P u₂ v₂ < 1 at hq₂
  change strainQuadForm P (a • u₁ + b • u₂) (a • v₁ + b • v₂) < 1
  have hid :
      strainQuadForm P (a • u₁ + b • u₂) (a • v₁ + b • v₂) =
        a * strainQuadForm P u₁ v₁ + b * strainQuadForm P u₂ v₂ -
          a * b * strainQuadForm P (u₁ - u₂) (v₁ - v₂ + ![0, 0, 1]) := by
    have hb_eq : b = 1 - a := by linarith
    rw [strainQuadForm_shift_eq]
    simp only [strainQuadForm_def, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hb_eq]
    ring
  have hnonneg : 0 ≤ a * b * strainQuadForm P (u₁ - u₂) (v₁ - v₂ + ![0, 0, 1]) :=
    mul_nonneg (mul_nonneg ha hb) (strainQuadForm_nonneg P _ _)
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simpa using hq₂
  · have hlt : a * strainQuadForm P u₁ v₁ + b * strainQuadForm P u₂ v₂ < a * 1 + b * 1 :=
      add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hq₁ ha_pos)
        (mul_le_mul_of_nonneg_left (le_of_lt hq₂) hb)
    linarith

/-! ## Fréchet differentiability and partial derivatives across `{Q(u, v) < 1}` -/

private def evalU (i : Fin 3) : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ))

private def evalV (i : Fin 3) : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → ℝ))

@[simp]
private theorem evalU_apply (i : Fin 3) (p : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    evalU i p = p.1 i := by
  simp [evalU]

@[simp]
private theorem evalV_apply (i : Fin 3) (p : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    evalV i p = p.2 i := by
  simp [evalV]

private def linearMHom (P : RodMaterialConstants) (du dv : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  match i with
  | 0 => P.α ^ 2 * du 0
  | 1 => P.α ^ 2 * du 1
  | 2 => P.β ^ 2 * du 2 + P.ι * dv 2

private def linearNHom (P : RodMaterialConstants) (du dv : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  match i with
  | 0 => P.ζ ^ 2 * dv 0
  | 1 => P.ζ ^ 2 * dv 1
  | 2 => P.ι * du 2 + P.η ^ 2 * dv 2

private def linearMCLM (P : RodMaterialConstants) (i : Fin 3) :
    ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ :=
  match i with
  | 0 => P.α ^ 2 • evalU 0
  | 1 => P.α ^ 2 • evalU 1
  | 2 => P.β ^ 2 • evalU 2 + P.ι • evalV 2

private def linearNCLM (P : RodMaterialConstants) (i : Fin 3) :
    ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ :=
  match i with
  | 0 => P.ζ ^ 2 • evalV 0
  | 1 => P.ζ ^ 2 • evalV 1
  | 2 => P.ι • evalU 2 + P.η ^ 2 • evalV 2

@[simp]
private theorem linearMCLM_apply (P : RodMaterialConstants) (i : Fin 3)
    (p : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    linearMCLM P i p = linearMHom P p.1 p.2 i := by
  fin_cases i <;> simp [linearMCLM, linearMHom]

@[simp]
private theorem linearNCLM_apply (P : RodMaterialConstants) (i : Fin 3)
    (p : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    linearNCLM P i p = linearNHom P p.1 p.2 i := by
  fin_cases i <;> simp [linearNCLM, linearNHom]

private def quadBilinCLM (P : RodMaterialConstants) (u v : Fin 3 → ℝ) :
    ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ :=
  (P.α ^ 2 * u 0) • evalU 0 + (P.α ^ 2 * u 1) • evalU 1 +
    (P.ζ ^ 2 * v 0) • evalV 0 + (P.ζ ^ 2 * v 1) • evalV 1 +
    (P.β ^ 2 * u 2 + P.ι * (v 2 - 1)) • evalU 2 +
    (P.ι * u 2 + P.η ^ 2 * (v 2 - 1)) • evalV 2

@[simp]
private theorem quadBilinCLM_apply (P : RodMaterialConstants) (u v : Fin 3 → ℝ)
    (p : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    quadBilinCLM P u v p =
      P.α ^ 2 * (p.1 0 * u 0 + p.1 1 * u 1) + P.ζ ^ 2 * (p.2 0 * v 0 + p.2 1 * v 1) +
        p.1 2 * (P.β ^ 2 * u 2 + P.ι * (v 2 - 1)) +
        p.2 2 * (P.ι * u 2 + P.η ^ 2 * (v 2 - 1)) := by
  simp only [quadBilinCLM, add_apply, smul_apply, evalU_apply, evalV_apply, smul_eq_mul]
  ring

private noncomputable def stressDiffMCLM (P : RodMaterialConstants) (u v : Fin 3 → ℝ)
    (i : Fin 3) : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ :=
  let q := strainQuadForm P u v
  (P.γ * (1 - q ^ (P.p / 2)) ^ (-(1 / P.p) - 1)) •
    ((1 - q ^ (P.p / 2)) • linearMCLM P i +
      (q ^ (P.p / 2 - 1) * linearM P u v i) • quadBilinCLM P u v)

private noncomputable def stressDiffNCLM (P : RodMaterialConstants) (u v : Fin 3 → ℝ)
    (i : Fin 3) : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ :=
  let q := strainQuadForm P u v
  (P.γ * (1 - q ^ (P.p / 2)) ^ (-(1 / P.p) - 1)) •
    ((1 - q ^ (P.p / 2)) • linearNCLM P i +
      (q ^ (P.p / 2 - 1) * linearN P u v i) • quadBilinCLM P u v)

private theorem stressDiffMCLM_apply (P : RodMaterialConstants) (u v : Fin 3 → ℝ)
    (i : Fin 3) (p : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    stressDiffMCLM P u v i p =
      P.γ * (1 - (strainQuadForm P u v) ^ (P.p / 2)) ^ (-(1 / P.p) - 1) *
        ((1 - (strainQuadForm P u v) ^ (P.p / 2)) * linearMHom P p.1 p.2 i +
          (strainQuadForm P u v) ^ (P.p / 2 - 1) * linearM P u v i *
            (P.α ^ 2 * (p.1 0 * u 0 + p.1 1 * u 1) + P.ζ ^ 2 * (p.2 0 * v 0 + p.2 1 * v 1) +
              p.1 2 * (P.β ^ 2 * u 2 + P.ι * (v 2 - 1)) +
              p.2 2 * (P.ι * u 2 + P.η ^ 2 * (v 2 - 1)))) := by
  simp only [stressDiffMCLM, add_apply, smul_apply, linearMCLM_apply, quadBilinCLM_apply,
    smul_eq_mul]

private theorem stressDiffNCLM_apply (P : RodMaterialConstants) (u v : Fin 3 → ℝ)
    (i : Fin 3) (p : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    stressDiffNCLM P u v i p =
      P.γ * (1 - (strainQuadForm P u v) ^ (P.p / 2)) ^ (-(1 / P.p) - 1) *
        ((1 - (strainQuadForm P u v) ^ (P.p / 2)) * linearNHom P p.1 p.2 i +
          (strainQuadForm P u v) ^ (P.p / 2 - 1) * linearN P u v i *
            (P.α ^ 2 * (p.1 0 * u 0 + p.1 1 * u 1) + P.ζ ^ 2 * (p.2 0 * v 0 + p.2 1 * v 1) +
              p.1 2 * (P.β ^ 2 * u 2 + P.ι * (v 2 - 1)) +
              p.2 2 * (P.ι * u 2 + P.η ^ 2 * (v 2 - 1)))) := by
  simp only [stressDiffNCLM, add_apply, smul_apply, linearNCLM_apply, quadBilinCLM_apply,
    smul_eq_mul]

private theorem clm_pair_eq_sum (L : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ)
    (du dv : Fin 3 → ℝ) :
    L (du, dv) =
      (∑ j : Fin 3, L (Pi.single j 1, 0) * du j) +
        (∑ j : Fin 3, L (0, Pi.single j 1) * dv j) := by
  have hp : (du, dv) =
      du 0 • ((Pi.single 0 1 : Fin 3 → ℝ), (0 : Fin 3 → ℝ)) +
        du 1 • ((Pi.single 1 1 : Fin 3 → ℝ), (0 : Fin 3 → ℝ)) +
        du 2 • ((Pi.single 2 1 : Fin 3 → ℝ), (0 : Fin 3 → ℝ)) +
        dv 0 • ((0 : Fin 3 → ℝ), (Pi.single 0 1 : Fin 3 → ℝ)) +
        dv 1 • ((0 : Fin 3 → ℝ), (Pi.single 1 1 : Fin 3 → ℝ)) +
        dv 2 • ((0 : Fin 3 → ℝ), (Pi.single 2 1 : Fin 3 → ℝ)) := by
    ext i <;> fin_cases i <;> simp
  conv_lhs => rw [hp]
  simp only [map_add, map_smul, smul_eq_mul, Fin.sum_univ_three]
  ring

private theorem hasFDerivAt_linearM (P : RodMaterialConstants) (u v : Fin 3 → ℝ) (i : Fin 3) :
    HasFDerivAt (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ linearM P p.1 p.2 i)
      (linearMCLM P i) (u, v) := by
  fin_cases i
  · exact (linearMCLM P 0).hasFDerivAt
  · exact (linearMCLM P 1).hasFDerivAt
  · change HasFDerivAt (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ linearM P p.1 p.2 2)
      (linearMCLM P 2) (u, v)
    have hfn : (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ linearM P p.1 p.2 2) =
        fun p ↦ linearMCLM P 2 p - P.ι := by
      ext p; rw [linearMCLM_apply]; dsimp [linearM, linearMHom]; ring
    rw [hfn]
    exact (linearMCLM P 2).hasFDerivAt.sub_const P.ι

private theorem hasFDerivAt_linearN (P : RodMaterialConstants) (u v : Fin 3 → ℝ) (i : Fin 3) :
    HasFDerivAt (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ linearN P p.1 p.2 i)
      (linearNCLM P i) (u, v) := by
  fin_cases i
  · exact (linearNCLM P 0).hasFDerivAt
  · exact (linearNCLM P 1).hasFDerivAt
  · change HasFDerivAt (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ linearN P p.1 p.2 2)
      (linearNCLM P 2) (u, v)
    have hfn : (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ linearN P p.1 p.2 2) =
        fun p ↦ linearNCLM P 2 p - P.η ^ 2 := by
      ext p; rw [linearNCLM_apply]; dsimp [linearN, linearNHom]; ring
    rw [hfn]
    exact (linearNCLM P 2).hasFDerivAt.sub_const (P.η ^ 2)

private theorem hasFDerivAt_strainQuadForm (P : RodMaterialConstants) (u v : Fin 3 → ℝ) :
    HasFDerivAt (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ strainQuadForm P p.1 p.2)
      ((2 : ℝ) • quadBilinCLM P u v) (u, v) := by
  have hdef : (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ strainQuadForm P p.1 p.2) =
      fun p ↦ P.α ^ 2 * ((evalU 0 p) ^ 2 + (evalU 1 p) ^ 2) +
        P.β ^ 2 * (evalU 2 p) ^ 2 +
        P.ζ ^ 2 * ((evalV 0 p) ^ 2 + (evalV 1 p) ^ 2) +
        P.η ^ 2 * (evalV 2 p - 1) ^ 2 +
        (2 * P.ι * evalU 2 p) * (evalV 2 p - 1) := by
    ext p; simp only [strainQuadForm_def, evalU_apply, evalV_apply]
  rw [hdef]
  have hu0 := (evalU 0).hasFDerivAt (x := (u, v))
  have hu1 := (evalU 1).hasFDerivAt (x := (u, v))
  have hu2 := (evalU 2).hasFDerivAt (x := (u, v))
  have hv0 := (evalV 0).hasFDerivAt (x := (u, v))
  have hv1 := (evalV 1).hasFDerivAt (x := (u, v))
  have hv2 := ((evalV 2).hasFDerivAt (x := (u, v))).sub_const 1
  have h1 := ((hu0.pow 2).add (hu1.pow 2)).const_mul (P.α ^ 2)
  have h2 := (hu2.pow 2).const_mul (P.β ^ 2)
  have h3 := ((hv0.pow 2).add (hv1.pow 2)).const_mul (P.ζ ^ 2)
  have h4 := (hv2.pow 2).const_mul (P.η ^ 2)
  have h5 := (hu2.const_mul (2 * P.ι)).mul hv2
  convert (((h1.add h2).add h3).add h4).add h5 using 1
  apply ContinuousLinearMap.ext
  rintro ⟨du, dv⟩
  simp only [add_apply, smul_apply, quadBilinCLM_apply, evalU_apply, evalV_apply,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  ring

private theorem hasFDerivAt_mul_of_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g Φ : E → ℝ} {Φ' : E →L[ℝ] ℝ} {x₀ : E} (hg : ContinuousAt g x₀)
    (hΦ : HasFDerivAt Φ Φ' x₀) (hΦ0 : Φ x₀ = 0) :
    HasFDerivAt (fun x ↦ g x * Φ x) (g x₀ • Φ') x₀ := by
  rw [hasFDerivAt_iff_isLittleO, ← Asymptotics.isLittleO_norm_right]
  have h1 : (fun x ↦ g x - g x₀) =o[𝓝 x₀] (fun _ : E ↦ (1 : ℝ)) := by
    rw [Asymptotics.isLittleO_one_iff, ← sub_self (g x₀)]
    exact hg.tendsto.sub tendsto_const_nhds
  have h2 : (fun x ↦ Φ' (x - x₀)) =O[𝓝 x₀] (fun x ↦ ‖x - x₀‖) :=
    (Φ'.isBigO_comp (fun x ↦ x - x₀) (𝓝 x₀)).norm_right
  have h3 : (fun x ↦ (g x - g x₀) * Φ' (x - x₀)) =o[𝓝 x₀] (fun x ↦ ‖x - x₀‖) := by
    simpa using h1.mul_isBigO h2
  have h4 : (fun x ↦ g x) =O[𝓝 x₀] (fun _ : E ↦ (1 : ℝ)) :=
    hg.norm.isBoundedUnder_le.isBigO_one ℝ
  have h5 : (fun x ↦ g x * (Φ x - Φ x₀ - Φ' (x - x₀))) =o[𝓝 x₀] (fun x ↦ ‖x - x₀‖) := by
    simpa using h4.mul_isLittleO hΦ.isLittleO.norm_right
  convert h5.add h3 using 1
  ext x
  simp only [smul_apply, smul_eq_mul, hΦ0, mul_zero, sub_zero]
  ring

private theorem continuousAt_stiffnessFactor_zero_unit (P : RodMaterialConstants) :
    ContinuousAt (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ stiffnessFactor P p.1 p.2)
      (0, ![0, 0, 1]) := by
  have hdef : (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ stiffnessFactor P p.1 p.2) =
      fun p ↦ P.γ * (1 - (strainQuadForm P p.1 p.2) ^ (P.p / 2)) ^ (-(1 / P.p)) := by
    ext p; exact stiffnessFactor_def P p.1 p.2
  rw [hdef]
  have hp2 : 0 < P.p / 2 := half_pos P.hp
  have hq_cont : ContinuousAt (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ strainQuadForm P p.1 p.2)
      (0, ![0, 0, 1]) := (continuous_strainQuadForm P).continuousAt
  have hrpow1 : ContinuousAt
      (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ (strainQuadForm P p.1 p.2) ^ (P.p / 2))
      (0, ![0, 0, 1]) := hq_cont.rpow_const (Or.inr hp2.le)
  have hsub : ContinuousAt
      (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ 1 - (strainQuadForm P p.1 p.2) ^ (P.p / 2))
      (0, ![0, 0, 1]) := continuousAt_const.sub hrpow1
  have hval : 1 - (strainQuadForm P (0 : Fin 3 → ℝ) ![0, 0, 1]) ^ (P.p / 2) ≠ 0 := by
    rw [strainQuadForm_zero_unit, Real.zero_rpow hp2.ne', sub_zero]
    exact one_ne_zero
  exact continuousAt_const.mul (hsub.rpow_const (Or.inl hval))

private theorem stiffnessFactor_zero_unit (P : RodMaterialConstants) :
    stiffnessFactor P 0 ![0, 0, 1] = P.γ := by
  rw [stiffnessFactor_def, strainQuadForm_zero_unit,
    Real.zero_rpow (half_pos P.hp).ne', sub_zero, Real.one_rpow, mul_one]

private theorem rpow_sub_one_mul {A : ℝ} (hA : 0 < A) (r : ℝ) :
    A ^ (r - 1) * A = A ^ r := by
  calc
    A ^ (r - 1) * A = A ^ (r - 1) * A ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = A ^ ((r - 1) + 1) := (Real.rpow_add hA (r - 1) 1).symm
    _ = A ^ r := by ring_nf

private theorem hasFDerivAt_stiffnessFactor_of_pos (P : RodMaterialConstants)
    {u v : Fin 3 → ℝ} (hq0 : 0 < strainQuadForm P u v) (hq1 : strainQuadForm P u v < 1) :
    HasFDerivAt (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ stiffnessFactor P p.1 p.2)
      ((P.γ * (1 - (strainQuadForm P u v) ^ (P.p / 2)) ^ (-(1 / P.p) - 1) *
        (strainQuadForm P u v) ^ (P.p / 2 - 1)) • quadBilinCLM P u v) (u, v) := by
  have hdef : (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ stiffnessFactor P p.1 p.2) =
      fun p ↦ P.γ * (1 - (strainQuadForm P p.1 p.2) ^ (P.p / 2)) ^ (-(1 / P.p)) := by
    ext p; exact stiffnessFactor_def P p.1 p.2
  rw [hdef]
  have hp_ne : P.p ≠ 0 := P.hp.ne'
  have hA : 0 < 1 - (strainQuadForm P u v) ^ (P.p / 2) :=
    one_sub_strainQuadForm_rpow_pos P hq1
  have h1 := (hasFDerivAt_strainQuadForm P u v).rpow_const (Or.inl hq0.ne') (p := P.p / 2)
  have h2 := (hasFDerivAt_const (1 : ℝ) (u, v)).sub h1
  have h3 := (h2.rpow_const (Or.inl hA.ne') (p := -(1 / P.p))).const_mul P.γ
  convert h3 using 1
  apply ContinuousLinearMap.ext
  rintro ⟨du, dv⟩
  simp only [smul_apply, neg_apply, Pi.sub_apply, smul_eq_mul, zero_sub]
  field_simp

private theorem hasFDerivAt_stressFromStrainM_of_pos (P : RodMaterialConstants)
    {u v : Fin 3 → ℝ} (hq0 : 0 < strainQuadForm P u v) (hq1 : strainQuadForm P u v < 1)
    (i : Fin 3) :
    HasFDerivAt (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ stressFromStrainM P p.1 p.2 i)
      (stressDiffMCLM P u v i) (u, v) := by
  have hfn : (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ stressFromStrainM P p.1 p.2 i) =
      fun p ↦ stiffnessFactor P p.1 p.2 * linearM P p.1 p.2 i := by
    ext p; exact stressFromStrainM_eq_smul_linearM P p.1 p.2 i
  rw [hfn]
  have hA : 0 < 1 - (strainQuadForm P u v) ^ (P.p / 2) :=
    one_sub_strainQuadForm_rpow_pos P hq1
  have hs_eq : stiffnessFactor P u v =
      P.γ * (1 - (strainQuadForm P u v) ^ (P.p / 2)) ^ (-(1 / P.p) - 1) *
        (1 - (strainQuadForm P u v) ^ (P.p / 2)) := by
    rw [stiffnessFactor_def, mul_assoc, rpow_sub_one_mul hA]
  convert (hasFDerivAt_stiffnessFactor_of_pos P hq0 hq1).mul
    (hasFDerivAt_linearM P u v i) using 1
  apply ContinuousLinearMap.ext
  rintro ⟨du, dv⟩
  rw [stressDiffMCLM_apply]
  simp only [add_apply, smul_apply, linearMCLM_apply, quadBilinCLM_apply, smul_eq_mul, hs_eq]
  ring

private theorem hasFDerivAt_stressFromStrainN_of_pos (P : RodMaterialConstants)
    {u v : Fin 3 → ℝ} (hq0 : 0 < strainQuadForm P u v) (hq1 : strainQuadForm P u v < 1)
    (i : Fin 3) :
    HasFDerivAt (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ stressFromStrainN P p.1 p.2 i)
      (stressDiffNCLM P u v i) (u, v) := by
  have hfn : (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ stressFromStrainN P p.1 p.2 i) =
      fun p ↦ stiffnessFactor P p.1 p.2 * linearN P p.1 p.2 i := by
    ext p; exact stressFromStrainN_eq_smul_linearN P p.1 p.2 i
  rw [hfn]
  have hA : 0 < 1 - (strainQuadForm P u v) ^ (P.p / 2) :=
    one_sub_strainQuadForm_rpow_pos P hq1
  have hs_eq : stiffnessFactor P u v =
      P.γ * (1 - (strainQuadForm P u v) ^ (P.p / 2)) ^ (-(1 / P.p) - 1) *
        (1 - (strainQuadForm P u v) ^ (P.p / 2)) := by
    rw [stiffnessFactor_def, mul_assoc, rpow_sub_one_mul hA]
  convert (hasFDerivAt_stiffnessFactor_of_pos P hq0 hq1).mul
    (hasFDerivAt_linearN P u v i) using 1
  apply ContinuousLinearMap.ext
  rintro ⟨du, dv⟩
  rw [stressDiffNCLM_apply]
  simp only [add_apply, smul_apply, linearNCLM_apply, quadBilinCLM_apply, smul_eq_mul, hs_eq]
  ring

private theorem hasFDerivAt_stressFromStrainM_coord (P : RodMaterialConstants)
    {u v : Fin 3 → ℝ} (hq : strainQuadForm P u v < 1) (i : Fin 3) :
    HasFDerivAt (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ stressFromStrainM P p.1 p.2 i)
      (stressDiffMCLM P u v i) (u, v) := by
  rcases eq_or_lt_of_le (strainQuadForm_nonneg P u v) with hq0 | hq_pos
  · rcases (strainQuadForm_eq_zero_iff P u v).mp hq0.symm with ⟨rfl, rfl⟩
    have hfn : (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ stressFromStrainM P p.1 p.2 i) =
        fun p ↦ stiffnessFactor P p.1 p.2 * linearM P p.1 p.2 i := by
      ext p; exact stressFromStrainM_eq_smul_linearM P p.1 p.2 i
    rw [hfn]
    have h0 := hasFDerivAt_mul_of_eq_zero (continuousAt_stiffnessFactor_zero_unit P)
      (hasFDerivAt_linearM P 0 ![0, 0, 1] i) (linearM_zero_unit P i)
    convert h0 using 1
    apply ContinuousLinearMap.ext
    rintro ⟨du, dv⟩
    simp [stressDiffMCLM, stiffnessFactor_zero_unit, linearM_zero_unit,
      Real.zero_rpow (half_pos P.hp).ne']
  · exact hasFDerivAt_stressFromStrainM_of_pos P hq_pos hq i

private theorem hasFDerivAt_stressFromStrainN_coord (P : RodMaterialConstants)
    {u v : Fin 3 → ℝ} (hq : strainQuadForm P u v < 1) (i : Fin 3) :
    HasFDerivAt (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ stressFromStrainN P p.1 p.2 i)
      (stressDiffNCLM P u v i) (u, v) := by
  rcases eq_or_lt_of_le (strainQuadForm_nonneg P u v) with hq0 | hq_pos
  · rcases (strainQuadForm_eq_zero_iff P u v).mp hq0.symm with ⟨rfl, rfl⟩
    have hfn : (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ stressFromStrainN P p.1 p.2 i) =
        fun p ↦ stiffnessFactor P p.1 p.2 * linearN P p.1 p.2 i := by
      ext p; exact stressFromStrainN_eq_smul_linearN P p.1 p.2 i
    rw [hfn]
    have h0 := hasFDerivAt_mul_of_eq_zero (continuousAt_stiffnessFactor_zero_unit P)
      (hasFDerivAt_linearN P 0 ![0, 0, 1] i) (linearN_zero_unit P i)
    convert h0 using 1
    apply ContinuousLinearMap.ext
    rintro ⟨du, dv⟩
    simp [stressDiffNCLM, stiffnessFactor_zero_unit, linearN_zero_unit,
      Real.zero_rpow (half_pos P.hp).ne']
  · exact hasFDerivAt_stressFromStrainN_of_pos P hq_pos hq i

private theorem jacobianMU_eq_stressDiff_of_pos (P : RodMaterialConstants) {u v : Fin 3 → ℝ}
    (hq0 : 0 < strainQuadForm P u v) (hq1 : strainQuadForm P u v < 1) (i j : Fin 3) :
    jacobianMU P u v i j = stressDiffMCLM P u v i (Pi.single j 1, 0) := by
  have hpath : HasDerivAt (fun s ↦ (Function.update u j s, v)) (Pi.single j 1, 0) (u j) :=
    (hasDerivAt_update u j (u j)).prodMk (hasDerivAt_const (u j) v)
  have hf : HasFDerivAt (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ stressFromStrainM P p.1 p.2 i)
      (stressDiffMCLM P u v i) (Function.update u j (u j), v) := by
    rw [Function.update_eq_self]
    exact hasFDerivAt_stressFromStrainM_of_pos P hq0 hq1 i
  exact (hf.comp_hasDerivAt (u j) hpath).deriv

private theorem jacobianMV_eq_stressDiff_of_pos (P : RodMaterialConstants) {u v : Fin 3 → ℝ}
    (hq0 : 0 < strainQuadForm P u v) (hq1 : strainQuadForm P u v < 1) (i j : Fin 3) :
    jacobianMV P u v i j = stressDiffMCLM P u v i (0, Pi.single j 1) := by
  have hpath : HasDerivAt (fun s ↦ (u, Function.update v j s)) (0, Pi.single j 1) (v j) :=
    (hasDerivAt_const (v j) u).prodMk (hasDerivAt_update v j (v j))
  have hf : HasFDerivAt (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ stressFromStrainM P p.1 p.2 i)
      (stressDiffMCLM P u v i) (u, Function.update v j (v j)) := by
    rw [Function.update_eq_self]
    exact hasFDerivAt_stressFromStrainM_of_pos P hq0 hq1 i
  exact (hf.comp_hasDerivAt (v j) hpath).deriv

private theorem jacobianNU_eq_stressDiff_of_pos (P : RodMaterialConstants) {u v : Fin 3 → ℝ}
    (hq0 : 0 < strainQuadForm P u v) (hq1 : strainQuadForm P u v < 1) (i j : Fin 3) :
    jacobianNU P u v i j = stressDiffNCLM P u v i (Pi.single j 1, 0) := by
  have hpath : HasDerivAt (fun s ↦ (Function.update u j s, v)) (Pi.single j 1, 0) (u j) :=
    (hasDerivAt_update u j (u j)).prodMk (hasDerivAt_const (u j) v)
  have hf : HasFDerivAt (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ stressFromStrainN P p.1 p.2 i)
      (stressDiffNCLM P u v i) (Function.update u j (u j), v) := by
    rw [Function.update_eq_self]
    exact hasFDerivAt_stressFromStrainN_of_pos P hq0 hq1 i
  exact (hf.comp_hasDerivAt (u j) hpath).deriv

private theorem jacobianNV_eq_stressDiff_of_pos (P : RodMaterialConstants) {u v : Fin 3 → ℝ}
    (hq0 : 0 < strainQuadForm P u v) (hq1 : strainQuadForm P u v < 1) (i j : Fin 3) :
    jacobianNV P u v i j = stressDiffNCLM P u v i (0, Pi.single j 1) := by
  have hpath : HasDerivAt (fun s ↦ (u, Function.update v j s)) (0, Pi.single j 1) (v j) :=
    (hasDerivAt_const (v j) u).prodMk (hasDerivAt_update v j (v j))
  have hf : HasFDerivAt (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ stressFromStrainN P p.1 p.2 i)
      (stressDiffNCLM P u v i) (u, Function.update v j (v j)) := by
    rw [Function.update_eq_self]
    exact hasFDerivAt_stressFromStrainN_of_pos P hq0 hq1 i
  exact (hf.comp_hasDerivAt (v j) hpath).deriv

private theorem hasDerivAt_stressFromStrainM_updateU_aux (P : RodMaterialConstants)
    {u v : Fin 3 → ℝ} (hq : strainQuadForm P u v < 1) (i j : Fin 3) :
    HasDerivAt (fun s ↦ stressFromStrainM P (Function.update u j s) v i)
      (stressDiffMCLM P u v i (Pi.single j 1, 0)) (u j) := by
  have hpath : HasDerivAt (fun s ↦ (Function.update u j s, v)) (Pi.single j 1, 0) (u j) :=
    (hasDerivAt_update u j (u j)).prodMk (hasDerivAt_const (u j) v)
  have hf : HasFDerivAt (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ stressFromStrainM P p.1 p.2 i)
      (stressDiffMCLM P u v i) (Function.update u j (u j), v) := by
    rw [Function.update_eq_self]
    exact hasFDerivAt_stressFromStrainM_coord P hq i
  exact hf.comp_hasDerivAt (u j) hpath

private theorem hasDerivAt_stressFromStrainM_updateV_aux (P : RodMaterialConstants)
    {u v : Fin 3 → ℝ} (hq : strainQuadForm P u v < 1) (i j : Fin 3) :
    HasDerivAt (fun s ↦ stressFromStrainM P u (Function.update v j s) i)
      (stressDiffMCLM P u v i (0, Pi.single j 1)) (v j) := by
  have hpath : HasDerivAt (fun s ↦ (u, Function.update v j s)) (0, Pi.single j 1) (v j) :=
    (hasDerivAt_const (v j) u).prodMk (hasDerivAt_update v j (v j))
  have hf : HasFDerivAt (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ stressFromStrainM P p.1 p.2 i)
      (stressDiffMCLM P u v i) (u, Function.update v j (v j)) := by
    rw [Function.update_eq_self]
    exact hasFDerivAt_stressFromStrainM_coord P hq i
  exact hf.comp_hasDerivAt (v j) hpath

private theorem hasDerivAt_stressFromStrainN_updateU_aux (P : RodMaterialConstants)
    {u v : Fin 3 → ℝ} (hq : strainQuadForm P u v < 1) (i j : Fin 3) :
    HasDerivAt (fun s ↦ stressFromStrainN P (Function.update u j s) v i)
      (stressDiffNCLM P u v i (Pi.single j 1, 0)) (u j) := by
  have hpath : HasDerivAt (fun s ↦ (Function.update u j s, v)) (Pi.single j 1, 0) (u j) :=
    (hasDerivAt_update u j (u j)).prodMk (hasDerivAt_const (u j) v)
  have hf : HasFDerivAt (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ stressFromStrainN P p.1 p.2 i)
      (stressDiffNCLM P u v i) (Function.update u j (u j), v) := by
    rw [Function.update_eq_self]
    exact hasFDerivAt_stressFromStrainN_coord P hq i
  exact hf.comp_hasDerivAt (u j) hpath

private theorem hasDerivAt_stressFromStrainN_updateV_aux (P : RodMaterialConstants)
    {u v : Fin 3 → ℝ} (hq : strainQuadForm P u v < 1) (i j : Fin 3) :
    HasDerivAt (fun s ↦ stressFromStrainN P u (Function.update v j s) i)
      (stressDiffNCLM P u v i (0, Pi.single j 1)) (v j) := by
  have hpath : HasDerivAt (fun s ↦ (u, Function.update v j s)) (0, Pi.single j 1) (v j) :=
    (hasDerivAt_const (v j) u).prodMk (hasDerivAt_update v j (v j))
  have hf : HasFDerivAt (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ stressFromStrainN P p.1 p.2 i)
      (stressDiffNCLM P u v i) (u, Function.update v j (v j)) := by
    rw [Function.update_eq_self]
    exact hasFDerivAt_stressFromStrainN_coord P hq i
  exact hf.comp_hasDerivAt (v j) hpath

private theorem jacobianMU_eq_stressDiff (P : RodMaterialConstants) {u v : Fin 3 → ℝ}
    (hq : strainQuadForm P u v < 1) (i j : Fin 3) :
    jacobianMU P u v i j = stressDiffMCLM P u v i (Pi.single j 1, 0) :=
  (hasDerivAt_stressFromStrainM_updateU_aux P hq i j).deriv

private theorem jacobianMV_eq_stressDiff (P : RodMaterialConstants) {u v : Fin 3 → ℝ}
    (hq : strainQuadForm P u v < 1) (i j : Fin 3) :
    jacobianMV P u v i j = stressDiffMCLM P u v i (0, Pi.single j 1) :=
  (hasDerivAt_stressFromStrainM_updateV_aux P hq i j).deriv

private theorem jacobianNU_eq_stressDiff (P : RodMaterialConstants) {u v : Fin 3 → ℝ}
    (hq : strainQuadForm P u v < 1) (i j : Fin 3) :
    jacobianNU P u v i j = stressDiffNCLM P u v i (Pi.single j 1, 0) :=
  (hasDerivAt_stressFromStrainN_updateU_aux P hq i j).deriv

private theorem jacobianNV_eq_stressDiff (P : RodMaterialConstants) {u v : Fin 3 → ℝ}
    (hq : strainQuadForm P u v < 1) (i j : Fin 3) :
    jacobianNV P u v i j = stressDiffNCLM P u v i (0, Pi.single j 1) :=
  (hasDerivAt_stressFromStrainN_updateV_aux P hq i j).deriv

/-- Coordinate partial derivative `∂m_i / ∂u_j` exists at every admissible strain state
`Q(u, v) < 1` and equals `jacobianMU P u v i j`. -/
theorem hasDerivAt_stressFromStrainM_updateU (P : RodMaterialConstants) {u v : Fin 3 → ℝ}
    (hq : strainQuadForm P u v < 1) (i j : Fin 3) :
    HasDerivAt (fun s ↦ stressFromStrainM P (Function.update u j s) v i)
      (jacobianMU P u v i j) (u j) := by
  rw [jacobianMU_eq_stressDiff P hq]
  exact hasDerivAt_stressFromStrainM_updateU_aux P hq i j

/-- Coordinate partial derivative `∂m_i / ∂v_j` exists at every admissible strain state
`Q(u, v) < 1` and equals `jacobianMV P u v i j`. -/
theorem hasDerivAt_stressFromStrainM_updateV (P : RodMaterialConstants) {u v : Fin 3 → ℝ}
    (hq : strainQuadForm P u v < 1) (i j : Fin 3) :
    HasDerivAt (fun s ↦ stressFromStrainM P u (Function.update v j s) i)
      (jacobianMV P u v i j) (v j) := by
  rw [jacobianMV_eq_stressDiff P hq]
  exact hasDerivAt_stressFromStrainM_updateV_aux P hq i j

/-- Coordinate partial derivative `∂n_i / ∂u_j` exists at every admissible strain state
`Q(u, v) < 1` and equals `jacobianNU P u v i j`. -/
theorem hasDerivAt_stressFromStrainN_updateU (P : RodMaterialConstants) {u v : Fin 3 → ℝ}
    (hq : strainQuadForm P u v < 1) (i j : Fin 3) :
    HasDerivAt (fun s ↦ stressFromStrainN P (Function.update u j s) v i)
      (jacobianNU P u v i j) (u j) := by
  rw [jacobianNU_eq_stressDiff P hq]
  exact hasDerivAt_stressFromStrainN_updateU_aux P hq i j

/-- Coordinate partial derivative `∂n_i / ∂v_j` exists at every admissible strain state
`Q(u, v) < 1` and equals `jacobianNV P u v i j`. -/
theorem hasDerivAt_stressFromStrainN_updateV (P : RodMaterialConstants) {u v : Fin 3 → ℝ}
    (hq : strainQuadForm P u v < 1) (i j : Fin 3) :
    HasDerivAt (fun s ↦ stressFromStrainN P u (Function.update v j s) i)
      (jacobianNV P u v i j) (v j) := by
  rw [jacobianNV_eq_stressDiff P hq]
  exact hasDerivAt_stressFromStrainN_updateV_aux P hq i j

/-- Full Fréchet differentiability of `(u, v) ↦ (stressFromStrainM P u v, stressFromStrainN P u v)`
at every admissible strain state `Q(u, v) < 1` and for every `P.p > 0`. -/
theorem hasFDerivAt_stressFromStrain (P : RodMaterialConstants) {u v : Fin 3 → ℝ}
    (hq : strainQuadForm P u v < 1) :
    HasFDerivAt
      (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
        (stressFromStrainM P p.1 p.2, stressFromStrainN P p.1 p.2))
      (stressDifferential P u v) (u, v) := by
  have hM : HasFDerivAt (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ stressFromStrainM P p.1 p.2)
      (ContinuousLinearMap.pi (stressDiffMCLM P u v)) (u, v) :=
    hasFDerivAt_pi.mpr (hasFDerivAt_stressFromStrainM_coord P hq)
  have hN : HasFDerivAt (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ stressFromStrainN P p.1 p.2)
      (ContinuousLinearMap.pi (stressDiffNCLM P u v)) (u, v) :=
    hasFDerivAt_pi.mpr (hasFDerivAt_stressFromStrainN_coord P hq)
  convert hM.prodMk hN using 1
  apply ContinuousLinearMap.ext
  rintro ⟨du, dv⟩
  ext i
  · simp only [stressDifferential_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.pi_apply, Pi.add_apply, Matrix.mulVec, dotProduct,
      jacobianMU_eq_stressDiff P hq, jacobianMV_eq_stressDiff P hq]
    exact (clm_pair_eq_sum (stressDiffMCLM P u v i) du dv).symm
  · simp only [stressDifferential_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.pi_apply, Pi.add_apply, Matrix.mulVec, dotProduct,
      jacobianNU_eq_stressDiff P hq, jacobianNV_eq_stressDiff P hq]
    exact (clm_pair_eq_sum (stressDiffNCLM P u v i) du dv).symm

/-- Differentiability of `(u, v) ↦ (stressFromStrainM P u v, stressFromStrainN P u v)` at any
admissible strain state `Q(u, v) < 1`. -/
theorem differentiableAt_stressFromStrain (P : RodMaterialConstants) {u v : Fin 3 → ℝ}
    (hq : strainQuadForm P u v < 1) :
    DifferentiableAt ℝ
      (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
        (stressFromStrainM P p.1 p.2, stressFromStrainN P p.1 p.2))
      (u, v) :=
  (hasFDerivAt_stressFromStrain P hq).differentiableAt

/-! ## Explicit closed-form partial derivatives on `{0 < Q(u, v) < 1}` -/

/-- Closed-form flexural partial derivatives `∂m_μ / ∂u_ν` (`μ, ν ∈ {0, 1}`) on
`{0 < Q(u, v) < 1}`. -/
theorem jacobianMU_flexural_eq (P : RodMaterialConstants) {u v : Fin 3 → ℝ}
    (hq0 : 0 < strainQuadForm P u v) (hq1 : strainQuadForm P u v < 1)
    {μ ν : Fin 3} (hμ : μ ≠ 2) (hν : ν ≠ 2) :
    jacobianMU P u v μ ν =
      P.γ * (1 - (strainQuadForm P u v) ^ (P.p / 2)) ^ (-(1 / P.p) - 1) *
        ((1 - (strainQuadForm P u v) ^ (P.p / 2)) * P.α ^ 2 * (if μ = ν then 1 else 0) +
          (strainQuadForm P u v) ^ (P.p / 2 - 1) * (P.α ^ 2 * u μ) * (P.α ^ 2 * u ν)) := by
  rw [jacobianMU_eq_stressDiff_of_pos P hq0 hq1, stressDiffMCLM_apply]
  fin_cases μ <;> fin_cases ν <;> try contradiction
  all_goals
    dsimp [linearMHom, linearM, Pi.single, Function.update]
    ring

/-- Closed-form flexure-twist cross partial derivatives `∂m_μ / ∂u_3` and `∂m_3 / ∂u_μ`
(`μ ∈ {0, 1}`) on `{0 < Q(u, v) < 1}`. -/
theorem jacobianMU_flexure_twist_eq (P : RodMaterialConstants) {u v : Fin 3 → ℝ}
    (hq0 : 0 < strainQuadForm P u v) (hq1 : strainQuadForm P u v < 1)
    {μ : Fin 3} (hμ : μ ≠ 2) :
    jacobianMU P u v μ 2 =
        P.γ * (1 - (strainQuadForm P u v) ^ (P.p / 2)) ^ (-(1 / P.p) - 1) *
          (strainQuadForm P u v) ^ (P.p / 2 - 1) * (P.α ^ 2 * u μ) *
          (P.β ^ 2 * u 2 + P.ι * (v 2 - 1)) ∧
      jacobianMU P u v 2 μ = jacobianMU P u v μ 2 := by
  rw [jacobianMU_eq_stressDiff_of_pos P hq0 hq1, jacobianMU_eq_stressDiff_of_pos P hq0 hq1,
    stressDiffMCLM_apply, stressDiffMCLM_apply]
  fin_cases μ <;> try contradiction
  all_goals
    dsimp [linearMHom, linearM, Pi.single, Function.update]
    constructor <;> ring

/-- Closed-form torsional partial derivative `∂m_3 / ∂u_3` on `{0 < Q(u, v) < 1}`. -/
theorem jacobianMU_twist_eq (P : RodMaterialConstants) {u v : Fin 3 → ℝ}
    (hq0 : 0 < strainQuadForm P u v) (hq1 : strainQuadForm P u v < 1) :
    jacobianMU P u v 2 2 =
      P.γ * (1 - (strainQuadForm P u v) ^ (P.p / 2)) ^ (-(1 / P.p) - 1) *
        ((1 - (strainQuadForm P u v) ^ (P.p / 2)) * P.β ^ 2 +
          (strainQuadForm P u v) ^ (P.p / 2 - 1) * (P.β ^ 2 * u 2 + P.ι * (v 2 - 1)) ^ 2) := by
  rw [jacobianMU_eq_stressDiff_of_pos P hq0 hq1, stressDiffMCLM_apply]
  dsimp [linearMHom, linearM, Pi.single, Function.update]
  ring

/-- Closed-form flexure-shear cross partial derivatives `∂m_μ / ∂v_ν = ∂n_ν / ∂u_μ`
(`μ, ν ∈ {0, 1}`) on `{0 < Q(u, v) < 1}`. -/
theorem jacobianMV_flexure_shear_eq (P : RodMaterialConstants) {u v : Fin 3 → ℝ}
    (hq0 : 0 < strainQuadForm P u v) (hq1 : strainQuadForm P u v < 1)
    {μ ν : Fin 3} (hμ : μ ≠ 2) (hν : ν ≠ 2) :
    jacobianMV P u v μ ν =
        P.γ * (1 - (strainQuadForm P u v) ^ (P.p / 2)) ^ (-(1 / P.p) - 1) *
          (strainQuadForm P u v) ^ (P.p / 2 - 1) * (P.α ^ 2 * u μ) * (P.ζ ^ 2 * v ν) ∧
      jacobianNU P u v ν μ = jacobianMV P u v μ ν := by
  rw [jacobianMV_eq_stressDiff_of_pos P hq0 hq1, jacobianNU_eq_stressDiff_of_pos P hq0 hq1,
    stressDiffMCLM_apply, stressDiffNCLM_apply]
  fin_cases μ <;> fin_cases ν <;> try contradiction
  all_goals
    dsimp [linearMHom, linearNHom, linearM, linearN, Pi.single, Function.update]
    constructor <;> ring

/-- Closed-form flexure-extension cross partial derivatives `∂m_μ / ∂v_3 = ∂n_3 / ∂u_μ`
(`μ ∈ {0, 1}`) on `{0 < Q(u, v) < 1}`. -/
theorem jacobianMV_flexure_extension_eq (P : RodMaterialConstants) {u v : Fin 3 → ℝ}
    (hq0 : 0 < strainQuadForm P u v) (hq1 : strainQuadForm P u v < 1)
    {μ : Fin 3} (hμ : μ ≠ 2) :
    jacobianMV P u v μ 2 =
        P.γ * (1 - (strainQuadForm P u v) ^ (P.p / 2)) ^ (-(1 / P.p) - 1) *
          (strainQuadForm P u v) ^ (P.p / 2 - 1) * (P.α ^ 2 * u μ) *
          (P.ι * u 2 + P.η ^ 2 * (v 2 - 1)) ∧
      jacobianNU P u v 2 μ = jacobianMV P u v μ 2 := by
  rw [jacobianMV_eq_stressDiff_of_pos P hq0 hq1, jacobianNU_eq_stressDiff_of_pos P hq0 hq1,
    stressDiffMCLM_apply, stressDiffNCLM_apply]
  fin_cases μ <;> try contradiction
  all_goals
    dsimp [linearMHom, linearNHom, linearM, linearN, Pi.single, Function.update]
    constructor <;> ring

/-- Closed-form twist-shear cross partial derivatives `∂m_3 / ∂v_ν = ∂n_ν / ∂u_3`
(`ν ∈ {0, 1}`) on `{0 < Q(u, v) < 1}`. -/
theorem jacobianMV_twist_shear_eq (P : RodMaterialConstants) {u v : Fin 3 → ℝ}
    (hq0 : 0 < strainQuadForm P u v) (hq1 : strainQuadForm P u v < 1)
    {ν : Fin 3} (hν : ν ≠ 2) :
    jacobianMV P u v 2 ν =
        P.γ * (1 - (strainQuadForm P u v) ^ (P.p / 2)) ^ (-(1 / P.p) - 1) *
          (strainQuadForm P u v) ^ (P.p / 2 - 1) *
          (P.β ^ 2 * u 2 + P.ι * (v 2 - 1)) * (P.ζ ^ 2 * v ν) ∧
      jacobianNU P u v ν 2 = jacobianMV P u v 2 ν := by
  rw [jacobianMV_eq_stressDiff_of_pos P hq0 hq1, jacobianNU_eq_stressDiff_of_pos P hq0 hq1,
    stressDiffMCLM_apply, stressDiffNCLM_apply]
  fin_cases ν <;> try contradiction
  all_goals
    dsimp [linearMHom, linearNHom, linearM, linearN, Pi.single, Function.update]
    constructor <;> ring

/-- Closed-form twist-extension cross partial derivatives `∂m_3 / ∂v_3 = ∂n_3 / ∂u_3` on
`{0 < Q(u, v) < 1}`. -/
theorem jacobianMV_twist_extension_eq (P : RodMaterialConstants) {u v : Fin 3 → ℝ}
    (hq0 : 0 < strainQuadForm P u v) (hq1 : strainQuadForm P u v < 1) :
    jacobianMV P u v 2 2 =
        P.γ * (1 - (strainQuadForm P u v) ^ (P.p / 2)) ^ (-(1 / P.p) - 1) *
          ((1 - (strainQuadForm P u v) ^ (P.p / 2)) * P.ι +
            (strainQuadForm P u v) ^ (P.p / 2 - 1) *
              (P.β ^ 2 * u 2 + P.ι * (v 2 - 1)) * (P.ι * u 2 + P.η ^ 2 * (v 2 - 1))) ∧
      jacobianNU P u v 2 2 = jacobianMV P u v 2 2 := by
  rw [jacobianMV_eq_stressDiff_of_pos P hq0 hq1, jacobianNU_eq_stressDiff_of_pos P hq0 hq1,
    stressDiffMCLM_apply, stressDiffNCLM_apply]
  dsimp [linearMHom, linearNHom, linearM, linearN, Pi.single, Function.update]
  constructor <;> ring

/-- Closed-form shear partial derivatives `∂n_μ / ∂v_ν` (`μ, ν ∈ {0, 1}`) on
`{0 < Q(u, v) < 1}`. -/
theorem jacobianNV_shear_eq (P : RodMaterialConstants) {u v : Fin 3 → ℝ}
    (hq0 : 0 < strainQuadForm P u v) (hq1 : strainQuadForm P u v < 1)
    {μ ν : Fin 3} (hμ : μ ≠ 2) (hν : ν ≠ 2) :
    jacobianNV P u v μ ν =
      P.γ * (1 - (strainQuadForm P u v) ^ (P.p / 2)) ^ (-(1 / P.p) - 1) *
        ((1 - (strainQuadForm P u v) ^ (P.p / 2)) * P.ζ ^ 2 * (if μ = ν then 1 else 0) +
          (strainQuadForm P u v) ^ (P.p / 2 - 1) * (P.ζ ^ 2 * v μ) * (P.ζ ^ 2 * v ν)) := by
  rw [jacobianNV_eq_stressDiff_of_pos P hq0 hq1, stressDiffNCLM_apply]
  fin_cases μ <;> fin_cases ν <;> try contradiction
  all_goals
    dsimp [linearNHom, linearN, Pi.single, Function.update]
    ring

/-- Closed-form shear-extension cross partial derivatives `∂n_μ / ∂v_3 = ∂n_3 / ∂v_μ`
(`μ ∈ {0, 1}`) on `{0 < Q(u, v) < 1}`. -/
theorem jacobianNV_shear_extension_eq (P : RodMaterialConstants) {u v : Fin 3 → ℝ}
    (hq0 : 0 < strainQuadForm P u v) (hq1 : strainQuadForm P u v < 1)
    {μ : Fin 3} (hμ : μ ≠ 2) :
    jacobianNV P u v μ 2 =
        P.γ * (1 - (strainQuadForm P u v) ^ (P.p / 2)) ^ (-(1 / P.p) - 1) *
          (strainQuadForm P u v) ^ (P.p / 2 - 1) * (P.ζ ^ 2 * v μ) *
          (P.ι * u 2 + P.η ^ 2 * (v 2 - 1)) ∧
      jacobianNV P u v 2 μ = jacobianNV P u v μ 2 := by
  rw [jacobianNV_eq_stressDiff_of_pos P hq0 hq1, jacobianNV_eq_stressDiff_of_pos P hq0 hq1,
    stressDiffNCLM_apply, stressDiffNCLM_apply]
  fin_cases μ <;> try contradiction
  all_goals
    dsimp [linearNHom, linearN, Pi.single, Function.update]
    constructor <;> ring

/-- Closed-form extensional partial derivative `∂n_3 / ∂v_3` on `{0 < Q(u, v) < 1}`. -/
theorem jacobianNV_extension_eq (P : RodMaterialConstants) {u v : Fin 3 → ℝ}
    (hq0 : 0 < strainQuadForm P u v) (hq1 : strainQuadForm P u v < 1) :
    jacobianNV P u v 2 2 =
      P.γ * (1 - (strainQuadForm P u v) ^ (P.p / 2)) ^ (-(1 / P.p) - 1) *
        ((1 - (strainQuadForm P u v) ^ (P.p / 2)) * P.η ^ 2 +
          (strainQuadForm P u v) ^ (P.p / 2 - 1) * (P.ι * u 2 + P.η ^ 2 * (v 2 - 1)) ^ 2) := by
  rw [jacobianNV_eq_stressDiff_of_pos P hq0 hq1, stressDiffNCLM_apply]
  dsimp [linearNHom, linearN, Pi.single, Function.update]
  ring

/-! ## Symmetry, quadratic-form identities, and positive definiteness -/

/-- The stored-energy Hessian `D²W(u, v)` is symmetric (`IsHermitian` over `ℝ`) at every
admissible strain state `Q(u, v) < 1`. -/
theorem storedEnergyHessian_isHermitian (P : RodMaterialConstants) {u v : Fin 3 → ℝ}
    (hq : strainQuadForm P u v < 1) :
    (storedEnergyHessian P u v).IsHermitian := by
  rw [storedEnergyHessian_def]
  apply Matrix.IsHermitian.fromBlocks
  · rw [Matrix.IsHermitian.ext_iff]
    intro i j
    rw [star_trivial, jacobianMU_eq_stressDiff P hq, jacobianMU_eq_stressDiff P hq,
      stressDiffMCLM_apply, stressDiffMCLM_apply]
    fin_cases i <;> fin_cases j <;>
      dsimp [linearMHom, linearM, Pi.single, Function.update] <;> ring
  · ext i j
    rw [Matrix.conjTranspose_apply, star_trivial,
      jacobianMV_eq_stressDiff P hq, jacobianNU_eq_stressDiff P hq,
      stressDiffMCLM_apply, stressDiffNCLM_apply]
    fin_cases i <;> fin_cases j <;>
      dsimp [linearMHom, linearNHom, linearM, linearN, Pi.single, Function.update] <;> ring
  · rw [Matrix.IsHermitian.ext_iff]
    intro i j
    rw [star_trivial, jacobianNV_eq_stressDiff P hq, jacobianNV_eq_stressDiff P hq,
      stressDiffNCLM_apply, stressDiffNCLM_apply]
    fin_cases i <;> fin_cases j <;>
      dsimp [linearNHom, linearN, Pi.single, Function.update] <;> ring

private theorem dotProduct_storedEnergyHessian_eq_stressDiff_of_pos (P : RodMaterialConstants)
    {u v : Fin 3 → ℝ} (hq0 : 0 < strainQuadForm P u v) (hq1 : strainQuadForm P u v < 1)
    (a b : Fin 3 → ℝ) :
    dotProduct (Sum.elim a b) (storedEnergyHessian P u v *ᵥ Sum.elim a b) =
      (∑ i : Fin 3, a i * stressDiffMCLM P u v i (a, b)) +
        (∑ i : Fin 3, b i * stressDiffNCLM P u v i (a, b)) := by
  have hM : jacobianMU P u v *ᵥ a + jacobianMV P u v *ᵥ b =
      fun i ↦ stressDiffMCLM P u v i (a, b) := by
    funext i
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct,
      jacobianMU_eq_stressDiff_of_pos P hq0 hq1, jacobianMV_eq_stressDiff_of_pos P hq0 hq1]
    exact (clm_pair_eq_sum (stressDiffMCLM P u v i) a b).symm
  have hN : jacobianNU P u v *ᵥ a + jacobianNV P u v *ᵥ b =
      fun i ↦ stressDiffNCLM P u v i (a, b) := by
    funext i
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct,
      jacobianNU_eq_stressDiff_of_pos P hq0 hq1, jacobianNV_eq_stressDiff_of_pos P hq0 hq1]
    exact (clm_pair_eq_sum (stressDiffNCLM P u v i) a b).symm
  rw [storedEnergyHessian_mulVec_elim, hM, hN]
  simp [dotProduct, Fintype.sum_sum_type]

private theorem dotProduct_storedEnergyHessian_eq_stressDiff (P : RodMaterialConstants)
    {u v : Fin 3 → ℝ} (hq : strainQuadForm P u v < 1) (a b : Fin 3 → ℝ) :
    dotProduct (Sum.elim a b) (storedEnergyHessian P u v *ᵥ Sum.elim a b) =
      (∑ i : Fin 3, a i * stressDiffMCLM P u v i (a, b)) +
        (∑ i : Fin 3, b i * stressDiffNCLM P u v i (a, b)) := by
  have hM : jacobianMU P u v *ᵥ a + jacobianMV P u v *ᵥ b =
      fun i ↦ stressDiffMCLM P u v i (a, b) := by
    funext i
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct,
      jacobianMU_eq_stressDiff P hq, jacobianMV_eq_stressDiff P hq]
    exact (clm_pair_eq_sum (stressDiffMCLM P u v i) a b).symm
  have hN : jacobianNU P u v *ᵥ a + jacobianNV P u v *ᵥ b =
      fun i ↦ stressDiffNCLM P u v i (a, b) := by
    funext i
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct,
      jacobianNU_eq_stressDiff P hq, jacobianNV_eq_stressDiff P hq]
    exact (clm_pair_eq_sum (stressDiffNCLM P u v i) a b).symm
  rw [storedEnergyHessian_mulVec_elim, hM, hN]
  simp [dotProduct, Fintype.sum_sum_type]

/-- Quadratic-form identity for `D²W(0, ![0, 0, 1])` at the unstressed reference strain: for all
`a, b : Fin 3 → ℝ`, `(a, b) · D²W(0, ![0, 0, 1]) (a, b) = γ Q(a, b + ![0, 0, 1])`. -/
theorem storedEnergyHessian_zero_unit_quadForm (P : RodMaterialConstants)
    (a b : Fin 3 → ℝ) :
    dotProduct (Sum.elim a b) (storedEnergyHessian P 0 ![0, 0, 1] *ᵥ Sum.elim a b) =
      P.γ * strainQuadForm P a (b + ![0, 0, 1]) := by
  have hq : strainQuadForm P 0 ![0, 0, 1] < 1 := by simp
  rw [dotProduct_storedEnergyHessian_eq_stressDiff P hq a b, strainQuadForm_shift_eq,
    Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [stressDiffMCLM_apply, stressDiffNCLM_apply, strainQuadForm_zero_unit,
    Real.zero_rpow (half_pos P.hp).ne', sub_zero, Real.one_rpow,
    linearM_zero_unit, linearN_zero_unit]
  dsimp [linearMHom, linearNHom]
  ring

/-- Quadratic-form identity for `D²W(u, v)` on `{0 < Q(u, v) < 1}` for arbitrary `P.γ > 0` and
`P.p > 0`. -/
theorem storedEnergyHessian_quadForm_mul_eq (P : RodMaterialConstants) {u v : Fin 3 → ℝ}
    (hq0 : 0 < strainQuadForm P u v) (hq1 : strainQuadForm P u v < 1)
    (a b : Fin 3 → ℝ) :
    (1 - (strainQuadForm P u v) ^ (P.p / 2)) ^ (1 / P.p + 1) *
        dotProduct (Sum.elim a b) (storedEnergyHessian P u v *ᵥ Sum.elim a b) =
      P.γ * ((1 - (strainQuadForm P u v) ^ (P.p / 2)) *
          strainQuadForm P a (b + ![0, 0, 1]) +
        (strainQuadForm P u v) ^ (P.p / 2 - 1) *
          (P.α ^ 2 * (a 0 * u 0 + a 1 * u 1) + P.ζ ^ 2 * (b 0 * v 0 + b 1 * v 1) +
            a 2 * (P.β ^ 2 * u 2 + P.ι * (v 2 - 1)) +
            b 2 * (P.ι * u 2 + P.η ^ 2 * (v 2 - 1))) ^ 2) := by
  set q := strainQuadForm P u v
  set A := 1 - q ^ (P.p / 2)
  have hA : 0 < A := one_sub_strainQuadForm_rpow_pos P hq1
  have hrpow_cancel : A ^ (1 / P.p + 1) * A ^ (-(1 / P.p) - 1) = 1 := by
    rw [← Real.rpow_add hA]
    have hexp : (1 / P.p + 1) + (-(1 / P.p) - 1) = 0 := by ring
    rw [hexp, Real.rpow_zero]
  rw [dotProduct_storedEnergyHessian_eq_stressDiff_of_pos P hq0 hq1 a b, strainQuadForm_shift_eq]
  have halg :
      (∑ i : Fin 3, a i * stressDiffMCLM P u v i (a, b)) +
        (∑ i : Fin 3, b i * stressDiffNCLM P u v i (a, b)) =
      P.γ * A ^ (-(1 / P.p) - 1) *
        (A * (P.α ^ 2 * (a 0 ^ 2 + a 1 ^ 2) + P.β ^ 2 * a 2 ^ 2 +
            P.ζ ^ 2 * (b 0 ^ 2 + b 1 ^ 2) + P.η ^ 2 * b 2 ^ 2 + 2 * P.ι * a 2 * b 2) +
          q ^ (P.p / 2 - 1) *
            (P.α ^ 2 * (a 0 * u 0 + a 1 * u 1) + P.ζ ^ 2 * (b 0 * v 0 + b 1 * v 1) +
              a 2 * (P.β ^ 2 * u 2 + P.ι * (v 2 - 1)) +
              b 2 * (P.ι * u 2 + P.η ^ 2 * (v 2 - 1))) ^ 2) := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [stressDiffMCLM_apply, stressDiffNCLM_apply, q, A]
    dsimp [linearMHom, linearNHom, linearM, linearN]
    ring
  rw [halg]
  linear_combination
    (P.γ * (A * (P.α ^ 2 * (a 0 ^ 2 + a 1 ^ 2) + P.β ^ 2 * a 2 ^ 2 +
        P.ζ ^ 2 * (b 0 ^ 2 + b 1 ^ 2) + P.η ^ 2 * b 2 ^ 2 + 2 * P.ι * a 2 * b 2) +
      q ^ (P.p / 2 - 1) *
        (P.α ^ 2 * (a 0 * u 0 + a 1 * u 1) + P.ζ ^ 2 * (b 0 * v 0 + b 1 * v 1) +
          a 2 * (P.β ^ 2 * u 2 + P.ι * (v 2 - 1)) +
          b 2 * (P.ι * u 2 + P.η ^ 2 * (v 2 - 1))) ^ 2)) * hrpow_cancel

/-- Specialization of `storedEnergyHessian_quadForm_mul_eq` under the nondimensional force scaling
`P.γ = 1`. -/
theorem storedEnergyHessian_quadForm_mul_eq_of_gamma_eq_one (P : RodMaterialConstants)
    (hγ : P.γ = 1) {u v : Fin 3 → ℝ}
    (hq0 : 0 < strainQuadForm P u v) (hq1 : strainQuadForm P u v < 1)
    (a b : Fin 3 → ℝ) :
    (1 - (strainQuadForm P u v) ^ (P.p / 2)) ^ (1 / P.p + 1) *
        dotProduct (Sum.elim a b) (storedEnergyHessian P u v *ᵥ Sum.elim a b) =
      (1 - (strainQuadForm P u v) ^ (P.p / 2)) * strainQuadForm P a (b + ![0, 0, 1]) +
        (strainQuadForm P u v) ^ (P.p / 2 - 1) *
          (P.α ^ 2 * (a 0 * u 0 + a 1 * u 1) + P.ζ ^ 2 * (b 0 * v 0 + b 1 * v 1) +
            a 2 * (P.β ^ 2 * u 2 + P.ι * (v 2 - 1)) +
            b 2 * (P.ι * u 2 + P.η ^ 2 * (v 2 - 1))) ^ 2 := by
  rw [storedEnergyHessian_quadForm_mul_eq P hq0 hq1 a b, hγ, one_mul]

/-- Positive definiteness of the stored-energy Hessian `D²W(u, v)` at every admissible strain
state `Q(u, v) < 1` and for every exponent `P.p > 0`. -/
theorem storedEnergyHessian_posDef (P : RodMaterialConstants) {u v : Fin 3 → ℝ}
    (hq : strainQuadForm P u v < 1) :
    (storedEnergyHessian P u v).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (storedEnergyHessian_isHermitian P hq) ?_
  intro w hw
  rw [star_trivial]
  set a : Fin 3 → ℝ := w ∘ Sum.inl
  set b : Fin 3 → ℝ := w ∘ Sum.inr
  have hw_eq : w = Sum.elim a b := (Sum.elim_comp_inl_inr w).symm
  have hQab_pos : 0 < strainQuadForm P a (b + ![0, 0, 1]) := by
    refine lt_of_le_of_ne (strainQuadForm_nonneg P a (b + ![0, 0, 1])) ?_
    intro h0
    rcases (strainQuadForm_eq_zero_iff P a (b + ![0, 0, 1])).mp h0.symm with ⟨ha0, hb0⟩
    have hb0' : b = 0 := by
      funext i
      have hi := congr_fun hb0 i
      fin_cases i <;> simpa using hi
    apply hw
    rw [hw_eq, ha0, hb0']
    ext (i | i) <;> rfl
  rw [hw_eq]
  rcases eq_or_lt_of_le (strainQuadForm_nonneg P u v) with hq0 | hq_pos
  · rcases (strainQuadForm_eq_zero_iff P u v).mp hq0.symm with ⟨rfl, rfl⟩
    rw [storedEnergyHessian_zero_unit_quadForm]
    exact mul_pos P.hγ hQab_pos
  · have hA : 0 < 1 - (strainQuadForm P u v) ^ (P.p / 2) :=
      one_sub_strainQuadForm_rpow_pos P hq
    have hApow : 0 < (1 - (strainQuadForm P u v) ^ (P.p / 2)) ^ (1 / P.p + 1) :=
      Real.rpow_pos_of_pos hA _
    have hid := storedEnergyHessian_quadForm_mul_eq P hq_pos hq a b
    have hrhs_pos : 0 <
        P.γ * ((1 - (strainQuadForm P u v) ^ (P.p / 2)) *
            strainQuadForm P a (b + ![0, 0, 1]) +
          (strainQuadForm P u v) ^ (P.p / 2 - 1) *
            (P.α ^ 2 * (a 0 * u 0 + a 1 * u 1) + P.ζ ^ 2 * (b 0 * v 0 + b 1 * v 1) +
              a 2 * (P.β ^ 2 * u 2 + P.ι * (v 2 - 1)) +
              b 2 * (P.ι * u 2 + P.η ^ 2 * (v 2 - 1))) ^ 2) := by
      refine mul_pos P.hγ (add_pos_of_pos_of_nonneg (mul_pos hA hQab_pos) ?_)
      exact mul_nonneg (Real.rpow_nonneg hq_pos.le _) (sq_nonneg _)
    exact pos_of_mul_pos_right (hid.symm ▸ hrhs_pos) hApow.le

/-- Positivity of every diagonal flexural/torsional stiffness entry `∂m_k / ∂u_k > 0` on
`{Q(u, v) < 1}`. -/
theorem jacobianMU_diag_pos (P : RodMaterialConstants) {u v : Fin 3 → ℝ}
    (hq : strainQuadForm P u v < 1) (k : Fin 3) :
    0 < jacobianMU P u v k k :=
  (storedEnergyHessian_posDef P hq).diag_pos (i := Sum.inl k)

/-- Positivity of every diagonal shear/extensional stiffness entry `∂n_k / ∂v_k > 0` on
`{Q(u, v) < 1}`. -/
theorem jacobianNV_diag_pos (P : RodMaterialConstants) {u v : Fin 3 → ℝ}
    (hq : strainQuadForm P u v < 1) (k : Fin 3) :
    0 < jacobianNV P u v k k :=
  (storedEnergyHessian_posDef P hq).diag_pos (i := Sum.inr k)

/-! ## Strict monotonicity of the strain-to-stress constitutive mapping -/

/-- Global strict monotonicity of `(stressFromStrainM, stressFromStrainN)` across the convex
admissible domain `{ (u, v) | Q(u, v) < 1 }`. -/
theorem stressFromStrain_strictMonotone (P : RodMaterialConstants)
    {u₁ v₁ u₂ v₂ : Fin 3 → ℝ}
    (hq₁ : strainQuadForm P u₁ v₁ < 1) (hq₂ : strainQuadForm P u₂ v₂ < 1)
    (hne : (u₁, v₁) ≠ (u₂, v₂)) :
    0 < dotProduct (u₂ - u₁) (stressFromStrainM P u₂ v₂ - stressFromStrainM P u₁ v₁) +
      dotProduct (v₂ - v₁) (stressFromStrainN P u₂ v₂ - stressFromStrainN P u₁ v₁) := by
  set du := u₂ - u₁
  set dv := v₂ - v₁
  set w : Fin 3 ⊕ Fin 3 → ℝ := Sum.elim du dv
  have hw_ne : w ≠ 0 := by
    intro hw0
    apply hne
    have hdu : du = 0 := by
      funext i; exact congr_fun hw0 (Sum.inl i)
    have hdv : dv = 0 := by
      funext i; exact congr_fun hw0 (Sum.inr i)
    exact Prod.ext (sub_eq_zero.mp hdu).symm (sub_eq_zero.mp hdv).symm
  let segU (t : ℝ) : Fin 3 → ℝ := (1 - t) • u₁ + t • u₂
  let segV (t : ℝ) : Fin 3 → ℝ := (1 - t) • v₁ + t • v₂
  have hseg_adm : ∀ t ∈ Set.Icc (0 : ℝ) 1, strainQuadForm P (segU t) (segV t) < 1 := by
    intro t ht
    have hmem₁ : (u₁, v₁) ∈ { p : (Fin 3 → ℝ) × (Fin 3 → ℝ) | strainQuadForm P p.1 p.2 < 1 } := hq₁
    have hmem₂ : (u₂, v₂) ∈ { p : (Fin 3 → ℝ) × (Fin 3 → ℝ) | strainQuadForm P p.1 p.2 < 1 } := hq₂
    exact convex_admissibleStrainSet P hmem₁ hmem₂ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  let φ (t : ℝ) : ℝ :=
    dotProduct du (stressFromStrainM P (segU t) (segV t)) +
      dotProduct dv (stressFromStrainN P (segU t) (segV t))
  let φ' (t : ℝ) : ℝ :=
    dotProduct w (storedEnergyHessian P (segU t) (segV t) *ᵥ w)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := by
    intro t ht
    have hpathU : HasDerivAt segU du t := by
      have hfn : segU = fun s ↦ u₁ + s • du := by
        ext s i; simp [segU, du]; ring
      rw [hfn]
      simpa using ((hasDerivAt_id t).smul_const du).const_add u₁
    have hpathV : HasDerivAt segV dv t := by
      have hfn : segV = fun s ↦ v₁ + s • dv := by
        ext s i; simp [segV, dv]; ring
      rw [hfn]
      simpa using ((hasDerivAt_id t).smul_const dv).const_add v₁
    have hMN := (hasFDerivAt_stressFromStrain P (hseg_adm t ht)).comp_hasDerivAt t
      (hpathU.prodMk hpathV)
    have hM_vec : HasDerivAt (fun s ↦ stressFromStrainM P (segU s) (segV s))
        (jacobianMU P (segU t) (segV t) *ᵥ du + jacobianMV P (segU t) (segV t) *ᵥ dv) t := by
      have := ((ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)).hasFDerivAt.comp_hasDerivAt t
        hMN)
      simpa [Function.comp_def] using this
    have hN_vec : HasDerivAt (fun s ↦ stressFromStrainN P (segU s) (segV s))
        (jacobianNU P (segU t) (segV t) *ᵥ du + jacobianNV P (segU t) (segV t) *ᵥ dv) t := by
      have := ((ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)).hasFDerivAt.comp_hasDerivAt t
        hMN)
      simpa [Function.comp_def] using this
    have hM_coord : ∀ i : Fin 3,
        HasDerivAt (fun s ↦ du i * stressFromStrainM P (segU s) (segV s) i)
          (du i * (jacobianMU P (segU t) (segV t) *ᵥ du +
            jacobianMV P (segU t) (segV t) *ᵥ dv) i) t := fun i ↦
      (hasDerivAt_pi.mp hM_vec i).const_mul (du i)
    have hN_coord : ∀ i : Fin 3,
        HasDerivAt (fun s ↦ dv i * stressFromStrainN P (segU s) (segV s) i)
          (dv i * (jacobianNU P (segU t) (segV t) *ᵥ du +
            jacobianNV P (segU t) (segV t) *ᵥ dv) i) t := fun i ↦
      (hasDerivAt_pi.mp hN_vec i).const_mul (dv i)
    have hsum := (HasDerivAt.sum (u := Finset.univ) fun i _ ↦ hM_coord i).add
      (HasDerivAt.sum (u := Finset.univ) fun i _ ↦ hN_coord i)
    have hφ_eq : φ =
        (∑ i : Fin 3, fun s ↦ du i * stressFromStrainM P (segU s) (segV s) i) +
          (∑ i : Fin 3, fun s ↦ dv i * stressFromStrainN P (segU s) (segV s) i) := by
      ext s
      simp [φ, dotProduct]
    have hφ'_eq : φ' t =
        (∑ i : Fin 3, du i * (jacobianMU P (segU t) (segV t) *ᵥ du +
          jacobianMV P (segU t) (segV t) *ᵥ dv) i) +
        (∑ i : Fin 3, dv i * (jacobianNU P (segU t) (segV t) *ᵥ du +
          jacobianNV P (segU t) (segV t) *ᵥ dv) i) := by
      dsimp only [φ', w]
      rw [storedEnergyHessian_mulVec_elim]
      simp [dotProduct, Fintype.sum_sum_type]
    rwa [hφ_eq, hφ'_eq]
  have hcont : ContinuousOn φ (Set.Icc 0 1) :=
    fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' zero_lt_one hcont
    (fun t ht ↦ hderiv t (Set.Ioo_subset_Icc_self ht))
  have hc_pos : 0 < φ' c := by
    have hpd := (storedEnergyHessian_posDef P (hseg_adm c (Set.Ioo_subset_Icc_self hc)))
    simpa [φ'] using hpd.dotProduct_mulVec_pos hw_ne
  have hdiff : φ 1 - φ 0 = φ' c := by
    rw [hslope, sub_zero, div_one]
  have hφ_sub :
      φ 1 - φ 0 =
        dotProduct du (stressFromStrainM P u₂ v₂ - stressFromStrainM P u₁ v₁) +
          dotProduct dv (stressFromStrainN P u₂ v₂ - stressFromStrainN P u₁ v₁) := by
    have hu0 : segU 0 = u₁ := by simp [segU]
    have hv0 : segV 0 = v₁ := by simp [segV]
    have hu1 : segU 1 = u₂ := by simp [segU]
    have hv1 : segV 1 = v₂ := by simp [segV]
    simp [φ, hu0, hv0, hu1, hv1, dotProduct_sub]
    ring
  linarith

/-- Coordinatewise strict monotonicity of each couple component `m_k` with respect to its
conjugate flexural/torsional strain `u_k` on `{Q(u, v) < 1}` with all other strain components
held fixed. -/
theorem stressFromStrainM_coord_strictMonoOn (P : RodMaterialConstants)
    (u v : Fin 3 → ℝ) (k : Fin 3) :
    StrictMonoOn (fun s ↦ stressFromStrainM P (Function.update u k s) v k)
      { s : ℝ | strainQuadForm P (Function.update u k s) v < 1 } := by
  intro s₁ hs₁ s₂ hs₂ hlt
  set u₁ := Function.update u k s₁
  set u₂ := Function.update u k s₂
  have hne : (u₁, v) ≠ (u₂, v) := by
    intro heq
    have : s₁ = s₂ := by
      have h1 := congr_fun (Prod.mk.inj heq).1 k
      simpa [u₁, u₂] using h1
    exact hlt.ne this
  have hmono := stressFromStrain_strictMonotone P hs₁ hs₂ hne
  have hsub : u₂ - u₁ = (s₂ - s₁) • Pi.single k 1 := by
    ext i
    by_cases hik : i = k
    · subst hik; simp [u₁, u₂]
    · simp [u₁, u₂, hik]
  rw [hsub, sub_self, zero_dotProduct, add_zero, smul_dotProduct, single_dotProduct, one_mul,
    smul_eq_mul, Pi.sub_apply] at hmono
  have hpos := pos_of_mul_pos_right hmono (sub_pos.mpr hlt).le
  exact sub_pos.mp hpos

/-- Coordinatewise strict monotonicity of each force component `n_k` with respect to its
conjugate shear/extensional strain `v_k` on `{Q(u, v) < 1}` with all other strain components
held fixed. -/
theorem stressFromStrainN_coord_strictMonoOn (P : RodMaterialConstants)
    (u v : Fin 3 → ℝ) (k : Fin 3) :
    StrictMonoOn (fun s ↦ stressFromStrainN P u (Function.update v k s) k)
      { s : ℝ | strainQuadForm P u (Function.update v k s) < 1 } := by
  intro s₁ hs₁ s₂ hs₂ hlt
  set v₁ := Function.update v k s₁
  set v₂ := Function.update v k s₂
  have hne : (u, v₁) ≠ (u, v₂) := by
    intro heq
    have : s₁ = s₂ := by
      have h2 := congr_fun (Prod.mk.inj heq).2 k
      simpa [v₁, v₂] using h2
    exact hlt.ne this
  have hmono := stressFromStrain_strictMonotone P hs₁ hs₂ hne
  have hsub : v₂ - v₁ = (s₂ - s₁) • Pi.single k 1 := by
    ext i
    by_cases hik : i = k
    · subst hik; simp [v₁, v₂]
    · simp [v₁, v₂, hik]
  rw [hsub, sub_self, zero_dotProduct, zero_add, smul_dotProduct, single_dotProduct, one_mul,
    smul_eq_mul, Pi.sub_apply] at hmono
  have hpos := pos_of_mul_pos_right hmono (sub_pos.mpr hlt).le
  exact sub_pos.mp hpos

/-- Non-vacuity witness: for every `P : RodMaterialConstants`, there exist strictly positive
admissible strain states `0 < Q(u, v) < 1` at which all hypotheses of the closed-form Hessian
identities and Proposition 3.1 hold simultaneously. -/
theorem exists_pos_admissibleStrain (P : RodMaterialConstants) :
    ∃ u v : Fin 3 → ℝ, 0 < strainQuadForm P u v ∧ strainQuadForm P u v < 1 ∧
      (storedEnergyHessian P u v).PosDef := by
  refine ⟨strainFromStressU P ![1, 0, 0] 0, strainFromStressV P ![1, 0, 0] 0, ?_, ?_, ?_⟩
  · refine lt_of_le_of_ne (strainQuadForm_nonneg P _ _) ?_
    intro h0
    rcases (strainQuadForm_eq_zero_iff P _ _).mp h0.symm with ⟨hu0, hv0⟩
    have hm := stressFromStrainM_strainFromStress P ![1, 0, 0] 0
    rw [hu0, hv0] at hm
    have hm0 := congr_fun hm 0
    simp at hm0
  · exact strainQuadForm_strainFromStress_lt_one P ![1, 0, 0] 0
  · exact storedEnergyHessian_posDef P (strainQuadForm_strainFromStress_lt_one P ![1, 0, 0] 0)

end Papers.arxiv_2205_10875
