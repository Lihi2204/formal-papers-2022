/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rupam Das, Zdzislaw E. Musielak, "General
   Null Lagrangians and Their Novel Role in Classical Dynamics", arXiv:2203.04470 (v1),
   https://arxiv.org/abs/2203.04470, DOI: https://doi.org/10.1088/1402-4896/aca2fe. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.PlanarPartial

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# One-Dimensional Time-Dependent Lagrangians and the Euler–Lagrange Operator

This module defines the core differential operators, null-Lagrangian predicates, and velocity-affine
ansätze for one-dimensional time-dependent Lagrangians `L : ℝ × ℝ × ℝ → ℝ` ordered as `(t, x, v)`:

1. **Lagrangian partial derivatives and Euler–Lagrange operator**:
   time, position, and velocity partial derivatives (`lagTimeDeriv`, `lagPosDeriv`, `lagMom`),
   the Euler–Lagrange operator `eulerLagrangeOp`, and local/global null Lagrangian predicates
   (`IsNullLagrangianOn`, `IsNullLagrangian`).
2. **Velocity-affine, generalized null, and gauge Lagrangians**:
   `affineVelLagrangian`, `genNullLagrangian`, and total-derivative `gaugeLagrangian`, together
   with `@[simp, grind =]` evaluation, congruence, linearity, Fréchet-derivative, and `ContDiffOn`
   regularity lemmas.

## Main declarations

* `lagTimeDeriv`, `lagPosDeriv`, `lagMom`, `eulerLagrangeOp`: partial derivatives of a
  time-dependent 1D Lagrangian `L : ℝ × ℝ × ℝ → ℝ` and the Euler–Lagrange operator.
* `IsNullLagrangianOn`, `IsNullLagrangian`: null Lagrangian predicates on a domain `Ω` and
  globally.
* `affineVelLagrangian`, `genNullLagrangian`, `gaugeLagrangian`: velocity-affine, generalized null,
  and total-derivative gauge Lagrangians.
* `eulerLagrangeOp_congrOn`, `isNullLagrangianOn_congrOn`, `eulerLagrangeOp_add_of_contDiffAt`,
  `isNullLagrangianOn_add`, `isNullLagrangian_add`: congruence and vector-space closure of null
  Lagrangians.
* `eulerLagrangeOp_affineVelLagrangian`, `eulerLagrangeOp_genNullLagrangian`,
  `contDiffOn_affineVelLagrangian`, `contDiffOn_genNullLagrangian`, `contDiffOn_gaugeLagrangian`:
  explicit Euler–Lagrange and regularity formulas for velocity-affine and gauge Lagrangians.

## Source correspondence

Read against `Paper_rd_zm_v20.tex` (`arXiv:2203.04470v1`,
, lines 156–287):

* Section 2.1 (lines 170–191): `lagTimeDeriv`, `lagPosDeriv`, `lagMom`, `eulerLagrangeOp`,
  `eulerLagrangeOp_const_mul`, `eulerLagrangeOp_add_of_contDiffAt`.
*  (lines 219–238): `IsNullLagrangianOn`, `IsNullLagrangian`,
  `isNullLagrangianOn_smul`, `isNullLagrangianOn_add`, `isNullLagrangian_add`.
*  and  (lines 246–268): `affineVelLagrangian`,
  `genNullLagrangian`, `gaugeLagrangian`, `eulerLagrangeOp_affineVelLagrangian`,
  `eulerLagrangeOp_genNullLagrangian`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2203_04470

/-! ### 1. Core Definitions and Evaluation API -/

section CoreDefs

/-- Partial derivative of a time-dependent 1D Lagrangian `L (t, x, v)` with respect to time `t`.
Takes the totalized fallback `0` if `s ↦ L (s, x, v)` is not differentiable at `t`. -/
noncomputable def lagTimeDeriv (L : ℝ × ℝ × ℝ → ℝ) (t x v : ℝ) : ℝ :=
  deriv (fun s ↦ L (s, x, v)) t

/-- Partial derivative of a time-dependent 1D Lagrangian `L (t, x, v)` with respect to position
`x`. Takes the totalized fallback `0` if `y ↦ L (t, y, v)` is not differentiable at `x`. -/
noncomputable def lagPosDeriv (L : ℝ × ℝ × ℝ → ℝ) (t x v : ℝ) : ℝ :=
  deriv (fun y ↦ L (t, y, v)) x

/-- Canonical momentum `p_L = ∂_v L` of a time-dependent 1D Lagrangian `L (t, x, v)`.
Takes the totalized fallback `0` if `w ↦ L (t, x, w)` is not differentiable at `v`. -/
noncomputable def lagMom (L : ℝ × ℝ × ℝ → ℝ) (t x v : ℝ) : ℝ :=
  deriv (fun w ↦ L (t, x, w)) v

/-- One-dimensional Euler–Lagrange operator evaluated on a curve `q : ℝ → ℝ` at time `t`:
`d/dt (∂_v L(t, q t, q' t)) - ∂_x L(t, q t, q' t)`. -/
noncomputable def eulerLagrangeOp (L : ℝ × ℝ × ℝ → ℝ) (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (fun s ↦ lagMom L s (q s) (deriv q s)) t - lagPosDeriv L t (q t) (deriv q t)

/-- A Lagrangian `L : ℝ × ℝ × ℝ → ℝ` is a **null Lagrangian on `Ω`** if `eulerLagrangeOp L q t`
vanishes for every `C²` curve `q` at every time `t` whose 1-jet `(t, q t, deriv q t)` lies in `Ω`.
-/
@[expose] def IsNullLagrangianOn (L : ℝ × ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ × ℝ)) : Prop :=
  ∀ (q : ℝ → ℝ) (t : ℝ), ContDiffAt ℝ 2 q t → (t, q t, deriv q t) ∈ Ω → eulerLagrangeOp L q t = 0

/-- A Lagrangian `L : ℝ × ℝ × ℝ → ℝ` is a **global null Lagrangian** if it is null on `Set.univ`.
-/
@[expose] def IsNullLagrangian (L : ℝ × ℝ × ℝ → ℝ) : Prop :=
  IsNullLagrangianOn L Set.univ

/-- Velocity-affine Lagrangian `(t, x, v) ↦ B (x, t) * v + Q (x, t)` built from planar coefficient
functions `B Q : ℝ × ℝ → ℝ` ordered as `(x, t) ↦ ...`. -/
def affineVelLagrangian (B Q : ℝ × ℝ → ℝ) : ℝ × ℝ × ℝ → ℝ :=
  fun z ↦ B (z.2.1, z.1) * z.2.2 + Q (z.2.1, z.1)

/-- Generalized null-Lagrangian ansatz `(t, x, v) ↦ B (x, t) * v + C (x, t) * x + f t` with
planar coefficient functions `B C : ℝ × ℝ → ℝ` and pure-time gauge term `f : ℝ → ℝ`. -/
def genNullLagrangian (B C : ℝ × ℝ → ℝ) (f : ℝ → ℝ) : ℝ × ℝ × ℝ → ℝ :=
  affineVelLagrangian B (fun p ↦ C p * p.1 + f p.2)

/-- Total time derivative gauge Lagrangian `(t, x, v) ↦ ∂_x Φ (x, t) * v + ∂_t Φ (x, t)` of a
planar gauge function `Φ : ℝ × ℝ → ℝ` in `(x, t)` coordinates. -/
noncomputable def gaugeLagrangian (Φ : ℝ × ℝ → ℝ) : ℝ × ℝ × ℝ → ℝ :=
  affineVelLagrangian (partialFst Φ) (partialSnd Φ)

/-- Definitional unfolding of `lagTimeDeriv`. -/
theorem lagTimeDeriv_def (L : ℝ × ℝ × ℝ → ℝ) (t x v : ℝ) :
    lagTimeDeriv L t x v = deriv (fun s ↦ L (s, x, v)) t := (rfl)

/-- Definitional unfolding of `lagPosDeriv`. -/
theorem lagPosDeriv_def (L : ℝ × ℝ × ℝ → ℝ) (t x v : ℝ) :
    lagPosDeriv L t x v = deriv (fun y ↦ L (t, y, v)) x := (rfl)

/-- Definitional unfolding of `lagMom`. -/
theorem lagMom_def (L : ℝ × ℝ × ℝ → ℝ) (t x v : ℝ) :
    lagMom L t x v = deriv (fun w ↦ L (t, x, w)) v := (rfl)

/-- Definitional unfolding of `eulerLagrangeOp`. -/
theorem eulerLagrangeOp_def (L : ℝ × ℝ × ℝ → ℝ) (q : ℝ → ℝ) (t : ℝ) :
    eulerLagrangeOp L q t =
      deriv (fun s ↦ lagMom L s (q s) (deriv q s)) t - lagPosDeriv L t (q t) (deriv q t) := (rfl)

/-- Definitional unfolding of `IsNullLagrangianOn`. -/
theorem isNullLagrangianOn_def (L : ℝ × ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ × ℝ)) :
    IsNullLagrangianOn L Ω =
      ∀ (q : ℝ → ℝ) (t : ℝ), ContDiffAt ℝ 2 q t → (t, q t, deriv q t) ∈ Ω →
        eulerLagrangeOp L q t = 0 := (rfl)

@[simp, grind =]
theorem isNullLagrangianOn_iff (L : ℝ × ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ × ℝ)) :
    IsNullLagrangianOn L Ω ↔
      ∀ (q : ℝ → ℝ) (t : ℝ), ContDiffAt ℝ 2 q t → (t, q t, deriv q t) ∈ Ω →
        eulerLagrangeOp L q t = 0 := (Iff.rfl)

/-- Definitional unfolding of `IsNullLagrangian`. -/
theorem isNullLagrangian_def (L : ℝ × ℝ × ℝ → ℝ) :
    IsNullLagrangian L = IsNullLagrangianOn L Set.univ := (rfl)

@[simp, grind =]
theorem isNullLagrangian_iff (L : ℝ × ℝ × ℝ → ℝ) :
    IsNullLagrangian L ↔
      ∀ (q : ℝ → ℝ) (t : ℝ), ContDiffAt ℝ 2 q t → eulerLagrangeOp L q t = 0 := by
  simp [isNullLagrangian_def]

/-- Definitional unfolding of `affineVelLagrangian`. -/
theorem affineVelLagrangian_def (B Q : ℝ × ℝ → ℝ) (z : ℝ × ℝ × ℝ) :
    affineVelLagrangian B Q z = B (z.2.1, z.1) * z.2.2 + Q (z.2.1, z.1) := (rfl)

@[simp, grind =]
theorem affineVelLagrangian_apply (B Q : ℝ × ℝ → ℝ) (t x v : ℝ) :
    affineVelLagrangian B Q (t, x, v) = B (x, t) * v + Q (x, t) := (rfl)

/-- Definitional unfolding of `genNullLagrangian`. -/
theorem genNullLagrangian_def (B C : ℝ × ℝ → ℝ) (f : ℝ → ℝ) :
    genNullLagrangian B C f = affineVelLagrangian B (fun p ↦ C p * p.1 + f p.2) := (rfl)

@[simp, grind =]
theorem genNullLagrangian_apply (B C : ℝ × ℝ → ℝ) (f : ℝ → ℝ) (t x v : ℝ) :
    genNullLagrangian B C f (t, x, v) = B (x, t) * v + C (x, t) * x + f t := by
  rw [genNullLagrangian_def, affineVelLagrangian_apply]; ring

/-- Definitional unfolding of `gaugeLagrangian`. -/
theorem gaugeLagrangian_def (Φ : ℝ × ℝ → ℝ) :
    gaugeLagrangian Φ = affineVelLagrangian (partialFst Φ) (partialSnd Φ) := (rfl)

@[simp, grind =]
theorem gaugeLagrangian_apply (Φ : ℝ × ℝ → ℝ) (t x v : ℝ) :
    gaugeLagrangian Φ (t, x, v) = partialFst Φ (x, t) * v + partialSnd Φ (x, t) := (rfl)

end CoreDefs

/-! ### 2. Algebraic Closure and Congruence -/

section AlgebraicAndCongr

@[simp, grind =]
theorem lagTimeDeriv_zero (t x v : ℝ) : lagTimeDeriv 0 t x v = 0 := by simp [lagTimeDeriv_def]

@[simp]
theorem lagTimeDeriv_const_fun (c t x v : ℝ) : lagTimeDeriv (fun _ ↦ c) t x v = 0 := by
  simp [lagTimeDeriv_def]

@[simp, grind =]
theorem lagPosDeriv_zero (t x v : ℝ) : lagPosDeriv 0 t x v = 0 := by simp [lagPosDeriv_def]

@[simp]
theorem lagPosDeriv_const_fun (c t x v : ℝ) : lagPosDeriv (fun _ ↦ c) t x v = 0 := by
  simp [lagPosDeriv_def]

@[simp, grind =]
theorem lagMom_zero (t x v : ℝ) : lagMom 0 t x v = 0 := by simp [lagMom_def]

@[simp]
theorem lagMom_const_fun (c t x v : ℝ) : lagMom (fun _ ↦ c) t x v = 0 := by simp [lagMom_def]

@[simp, grind =]
theorem eulerLagrangeOp_zero (q : ℝ → ℝ) (t : ℝ) : eulerLagrangeOp 0 q t = 0 := by
  simp [eulerLagrangeOp_def]

@[simp]
theorem eulerLagrangeOp_const_fun (c : ℝ) (q : ℝ → ℝ) (t : ℝ) :
    eulerLagrangeOp (fun _ ↦ c) q t = 0 := by simp [eulerLagrangeOp_def]

/-- The zero Lagrangian is null on every phase-space subset `Ω`. -/
theorem isNullLagrangianOn_zero (Ω : Set (ℝ × ℝ × ℝ)) : IsNullLagrangianOn 0 Ω := by simp

/-- The zero Lagrangian is globally null. -/
theorem isNullLagrangian_zero : IsNullLagrangian 0 := isNullLagrangianOn_zero Set.univ

/-- Monotonicity of `IsNullLagrangianOn` under domain restriction. -/
theorem IsNullLagrangianOn.mono {L : ℝ × ℝ × ℝ → ℝ} {Ω₁ Ω₂ : Set (ℝ × ℝ × ℝ)}
    (h : IsNullLagrangianOn L Ω₂) (hsub : Ω₁ ⊆ Ω₂) : IsNullLagrangianOn L Ω₁ :=
  fun q t hq hmem ↦ h q t hq (hsub hmem)

/-- A global null Lagrangian is null on every subset `Ω`. -/
theorem IsNullLagrangian.isNullLagrangianOn {L : ℝ × ℝ × ℝ → ℝ} (h : IsNullLagrangian L)
    (Ω : Set (ℝ × ℝ × ℝ)) : IsNullLagrangianOn L Ω :=
  (show IsNullLagrangianOn L Set.univ from h).mono (subset_univ Ω)

@[simp]
theorem lagTimeDeriv_const_mul (c : ℝ) (L : ℝ × ℝ × ℝ → ℝ) (t x v : ℝ) :
    lagTimeDeriv (fun z ↦ c * L z) t x v = c * lagTimeDeriv L t x v := by simp [lagTimeDeriv_def]

@[simp]
theorem lagPosDeriv_const_mul (c : ℝ) (L : ℝ × ℝ × ℝ → ℝ) (t x v : ℝ) :
    lagPosDeriv (fun z ↦ c * L z) t x v = c * lagPosDeriv L t x v := by simp [lagPosDeriv_def]

@[simp]
theorem lagMom_const_mul (c : ℝ) (L : ℝ × ℝ × ℝ → ℝ) (t x v : ℝ) :
    lagMom (fun z ↦ c * L z) t x v = c * lagMom L t x v := by simp [lagMom_def]

@[simp, grind =]
theorem lagMom_smul (c : ℝ) (L : ℝ × ℝ × ℝ → ℝ) (t x v : ℝ) :
    lagMom (c • L) t x v = c * lagMom L t x v := lagMom_const_mul c L t x v

@[simp, grind =]
theorem lagPosDeriv_smul (c : ℝ) (L : ℝ × ℝ × ℝ → ℝ) (t x v : ℝ) :
    lagPosDeriv (c • L) t x v = c * lagPosDeriv L t x v := lagPosDeriv_const_mul c L t x v

@[simp, grind =]
theorem lagTimeDeriv_neg (L : ℝ × ℝ × ℝ → ℝ) (t x v : ℝ) :
    lagTimeDeriv (-L) t x v = -lagTimeDeriv L t x v := by simp [lagTimeDeriv_def]

@[simp, grind =]
theorem lagPosDeriv_neg (L : ℝ × ℝ × ℝ → ℝ) (t x v : ℝ) :
    lagPosDeriv (-L) t x v = -lagPosDeriv L t x v := by simp [lagPosDeriv_def]

@[simp, grind =]
theorem lagMom_neg (L : ℝ × ℝ × ℝ → ℝ) (t x v : ℝ) :
    lagMom (-L) t x v = -lagMom L t x v := by simp [lagMom_def]

@[simp]
theorem eulerLagrangeOp_const_mul (c : ℝ) (L : ℝ × ℝ × ℝ → ℝ) (q : ℝ → ℝ) (t : ℝ) :
    eulerLagrangeOp (fun z ↦ c * L z) q t = c * eulerLagrangeOp L q t := by
  simp only [eulerLagrangeOp_def, lagMom_const_mul, lagPosDeriv_const_mul]
  rw [deriv_const_mul_field, mul_sub]

@[simp, grind =]
theorem eulerLagrangeOp_smul (c : ℝ) (L : ℝ × ℝ × ℝ → ℝ) (q : ℝ → ℝ) (t : ℝ) :
    eulerLagrangeOp (c • L) q t = c * eulerLagrangeOp L q t := eulerLagrangeOp_const_mul c L q t

@[simp, grind =]
theorem eulerLagrangeOp_neg (L : ℝ × ℝ × ℝ → ℝ) (q : ℝ → ℝ) (t : ℝ) :
    eulerLagrangeOp (-L) q t = -eulerLagrangeOp L q t := by
  simpa only [neg_one_smul, neg_one_mul] using eulerLagrangeOp_smul (-1) L q t

/-- Scalar multiple closure of `IsNullLagrangianOn`. -/
theorem isNullLagrangianOn_const_mul (c : ℝ) {L : ℝ × ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ × ℝ)}
    (h : IsNullLagrangianOn L Ω) : IsNullLagrangianOn (fun z ↦ c * L z) Ω := fun q t hq hmem ↦ by
  rw [eulerLagrangeOp_const_mul, h q t hq hmem, mul_zero]

/-- Scalar multiple closure of `IsNullLagrangianOn` using `•`. -/
theorem isNullLagrangianOn_smul (c : ℝ) {L : ℝ × ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ × ℝ)}
    (h : IsNullLagrangianOn L Ω) : IsNullLagrangianOn (c • L) Ω := isNullLagrangianOn_const_mul c h

/-- Scalar multiple closure of `IsNullLagrangian`. -/
theorem isNullLagrangian_smul (c : ℝ) {L : ℝ × ℝ × ℝ → ℝ} (h : IsNullLagrangian L) :
    IsNullLagrangian (c • L) := isNullLagrangianOn_smul c h

/-- Negation closure of `IsNullLagrangianOn`. -/
theorem isNullLagrangianOn_neg {L : ℝ × ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ × ℝ)}
    (h : IsNullLagrangianOn L Ω) : IsNullLagrangianOn (-L) Ω := by
  simpa only [neg_one_smul] using isNullLagrangianOn_smul (-1) h

/-- Negation closure of `IsNullLagrangian`. -/
theorem isNullLagrangian_neg {L : ℝ × ℝ × ℝ → ℝ} (h : IsNullLagrangian L) :
    IsNullLagrangian (-L) := isNullLagrangianOn_neg h

/-- Additivity of `lagTimeDeriv` under time-slice differentiability. -/
theorem lagTimeDeriv_add {L₁ L₂ : ℝ × ℝ × ℝ → ℝ} {t x v : ℝ}
    (h₁ : DifferentiableAt ℝ (fun s ↦ L₁ (s, x, v)) t)
    (h₂ : DifferentiableAt ℝ (fun s ↦ L₂ (s, x, v)) t) :
    lagTimeDeriv (L₁ + L₂) t x v = lagTimeDeriv L₁ t x v + lagTimeDeriv L₂ t x v := by
  rw [lagTimeDeriv_def, lagTimeDeriv_def, lagTimeDeriv_def]
  exact deriv_fun_add h₁ h₂

/-- Difference formula for `lagTimeDeriv` under time-slice differentiability. -/
theorem lagTimeDeriv_sub {L₁ L₂ : ℝ × ℝ × ℝ → ℝ} {t x v : ℝ}
    (h₁ : DifferentiableAt ℝ (fun s ↦ L₁ (s, x, v)) t)
    (h₂ : DifferentiableAt ℝ (fun s ↦ L₂ (s, x, v)) t) :
    lagTimeDeriv (L₁ - L₂) t x v = lagTimeDeriv L₁ t x v - lagTimeDeriv L₂ t x v := by
  rw [lagTimeDeriv_def, lagTimeDeriv_def, lagTimeDeriv_def]
  exact deriv_fun_sub h₁ h₂

/-- Additivity of `lagPosDeriv` under position-slice differentiability. -/
theorem lagPosDeriv_add {L₁ L₂ : ℝ × ℝ × ℝ → ℝ} {t x v : ℝ}
    (h₁ : DifferentiableAt ℝ (fun y ↦ L₁ (t, y, v)) x)
    (h₂ : DifferentiableAt ℝ (fun y ↦ L₂ (t, y, v)) x) :
    lagPosDeriv (L₁ + L₂) t x v = lagPosDeriv L₁ t x v + lagPosDeriv L₂ t x v := by
  rw [lagPosDeriv_def, lagPosDeriv_def, lagPosDeriv_def]
  exact deriv_fun_add h₁ h₂

/-- Difference formula for `lagPosDeriv` under position-slice differentiability. -/
theorem lagPosDeriv_sub {L₁ L₂ : ℝ × ℝ × ℝ → ℝ} {t x v : ℝ}
    (h₁ : DifferentiableAt ℝ (fun y ↦ L₁ (t, y, v)) x)
    (h₂ : DifferentiableAt ℝ (fun y ↦ L₂ (t, y, v)) x) :
    lagPosDeriv (L₁ - L₂) t x v = lagPosDeriv L₁ t x v - lagPosDeriv L₂ t x v := by
  rw [lagPosDeriv_def, lagPosDeriv_def, lagPosDeriv_def]
  exact deriv_fun_sub h₁ h₂

/-- Additivity of `lagMom` under velocity-slice differentiability. -/
theorem lagMom_add {L₁ L₂ : ℝ × ℝ × ℝ → ℝ} {t x v : ℝ}
    (h₁ : DifferentiableAt ℝ (fun w ↦ L₁ (t, x, w)) v)
    (h₂ : DifferentiableAt ℝ (fun w ↦ L₂ (t, x, w)) v) :
    lagMom (L₁ + L₂) t x v = lagMom L₁ t x v + lagMom L₂ t x v := by
  rw [lagMom_def, lagMom_def, lagMom_def]
  exact deriv_fun_add h₁ h₂

/-- Difference formula for `lagMom` under velocity-slice differentiability. -/
theorem lagMom_sub {L₁ L₂ : ℝ × ℝ × ℝ → ℝ} {t x v : ℝ}
    (h₁ : DifferentiableAt ℝ (fun w ↦ L₁ (t, x, w)) v)
    (h₂ : DifferentiableAt ℝ (fun w ↦ L₂ (t, x, w)) v) :
    lagMom (L₁ - L₂) t x v = lagMom L₁ t x v - lagMom L₂ t x v := by
  rw [lagMom_def, lagMom_def, lagMom_def]
  exact deriv_fun_sub h₁ h₂

/-- Local time-slice congruence for `lagTimeDeriv`. -/
theorem lagTimeDeriv_congr_of_eventuallyEq {L₁ L₂ : ℝ × ℝ × ℝ → ℝ} {t x v : ℝ}
    (h : (fun s ↦ L₁ (s, x, v)) =ᶠ[𝓝 t] fun s ↦ L₂ (s, x, v)) :
    lagTimeDeriv L₁ t x v = lagTimeDeriv L₂ t x v := by
  rw [lagTimeDeriv_def, lagTimeDeriv_def]; exact h.deriv_eq

/-- Local position-slice congruence for `lagPosDeriv`. -/
theorem lagPosDeriv_congr_of_eventuallyEq {L₁ L₂ : ℝ × ℝ × ℝ → ℝ} {t x v : ℝ}
    (h : (fun y ↦ L₁ (t, y, v)) =ᶠ[𝓝 x] fun y ↦ L₂ (t, y, v)) :
    lagPosDeriv L₁ t x v = lagPosDeriv L₂ t x v := by
  rw [lagPosDeriv_def, lagPosDeriv_def]; exact h.deriv_eq

/-- Local velocity-slice congruence for `lagMom`. -/
theorem lagMom_congr_of_eventuallyEq {L₁ L₂ : ℝ × ℝ × ℝ → ℝ} {t x v : ℝ}
    (h : (fun w ↦ L₁ (t, x, w)) =ᶠ[𝓝 v] fun w ↦ L₂ (t, x, w)) :
    lagMom L₁ t x v = lagMom L₂ t x v := by
  rw [lagMom_def, lagMom_def]; exact h.deriv_eq

/-- Local phase-space congruence for `lagMom`. -/
theorem lagMom_congr_of_eventuallyEq_nhds {L₁ L₂ : ℝ × ℝ × ℝ → ℝ} {t x v : ℝ}
    (h : L₁ =ᶠ[𝓝 (t, x, v)] L₂) : lagMom L₁ t x v = lagMom L₂ t x v := by
  refine lagMom_congr_of_eventuallyEq ?_
  have hcont : Continuous (fun w : ℝ ↦ (t, x, w)) :=
    continuous_const.prodMk (continuous_const.prodMk continuous_id)
  exact hcont.continuousAt.eventually h

/-- Local phase-space congruence for `lagPosDeriv`. -/
theorem lagPosDeriv_congr_of_eventuallyEq_nhds {L₁ L₂ : ℝ × ℝ × ℝ → ℝ} {t x v : ℝ}
    (h : L₁ =ᶠ[𝓝 (t, x, v)] L₂) : lagPosDeriv L₁ t x v = lagPosDeriv L₂ t x v := by
  refine lagPosDeriv_congr_of_eventuallyEq ?_
  have hcont : Continuous (fun y : ℝ ↦ (t, y, v)) :=
    continuous_const.prodMk (continuous_id.prodMk continuous_const)
  exact hcont.continuousAt.eventually h

/-- Local trajectory congruence for `eulerLagrangeOp`. -/
theorem eulerLagrangeOp_congr_curve_of_eventuallyEq {L : ℝ × ℝ × ℝ → ℝ} {q₁ q₂ : ℝ → ℝ} {t : ℝ}
    (h : q₁ =ᶠ[𝓝 t] q₂) : eulerLagrangeOp L q₁ t = eulerLagrangeOp L q₂ t := by
  have hq : q₁ t = q₂ t := h.eq_of_nhds
  have hq' : deriv q₁ =ᶠ[𝓝 t] deriv q₂ := h.eventuallyEq_nhds.mono fun _ hs ↦ hs.deriv_eq
  have hmom : (fun s ↦ lagMom L s (q₁ s) (deriv q₁ s)) =ᶠ[𝓝 t]
      fun s ↦ lagMom L s (q₂ s) (deriv q₂ s) := by
    filter_upwards [h, hq'] with s hs hs'
    rw [hs, hs']
  rw [eulerLagrangeOp_def, eulerLagrangeOp_def, hmom.deriv_eq, hq, hq'.eq_of_nhds]

/-- Local phase-space congruence for `eulerLagrangeOp` along a curve `q` with continuous value and
derivative at `t`. -/
theorem eulerLagrangeOp_congr_of_eventuallyEq {L₁ L₂ : ℝ × ℝ × ℝ → ℝ} {q : ℝ → ℝ} {t : ℝ}
    (h : L₁ =ᶠ[𝓝 (t, q t, deriv q t)] L₂) (hq : ContinuousAt q t)
    (hq' : ContinuousAt (deriv q) t) :
    eulerLagrangeOp L₁ q t = eulerLagrangeOp L₂ q t := by
  rw [eulerLagrangeOp_def, eulerLagrangeOp_def]
  have hpos : lagPosDeriv L₁ t (q t) (deriv q t) = lagPosDeriv L₂ t (q t) (deriv q t) :=
    lagPosDeriv_congr_of_eventuallyEq_nhds h
  have hjet : ContinuousAt (fun s ↦ (s, q s, deriv q s)) t :=
    continuousAt_id.prodMk (hq.prodMk hq')
  have hmom_ev : (fun s ↦ lagMom L₁ s (q s) (deriv q s)) =ᶠ[𝓝 t]
      fun s ↦ lagMom L₂ s (q s) (deriv q s) := by
    filter_upwards [hjet.eventually h.eventuallyEq_nhds] with s hs
    exact lagMom_congr_of_eventuallyEq_nhds hs
  rw [hmom_ev.deriv_eq, hpos]

/-- Congruence of `eulerLagrangeOp` on an open phase-space set `Ω`. -/
theorem eulerLagrangeOp_congrOn {Ω : Set (ℝ × ℝ × ℝ)} (hΩ : IsOpen Ω)
    {L₁ L₂ : ℝ × ℝ × ℝ → ℝ} (h : EqOn L₁ L₂ Ω) {q : ℝ → ℝ} {t : ℝ}
    (hmem : (t, q t, deriv q t) ∈ Ω) (hq : ContinuousAt q t)
    (hq' : ContinuousAt (deriv q) t) :
    eulerLagrangeOp L₁ q t = eulerLagrangeOp L₂ q t :=
  eulerLagrangeOp_congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hΩ.mem_nhds hmem) h) hq hq'

/-- Congruence of `IsNullLagrangianOn` on an open phase-space set `Ω`. -/
theorem isNullLagrangianOn_congrOn {Ω : Set (ℝ × ℝ × ℝ)} (hΩ : IsOpen Ω)
    {L₁ L₂ : ℝ × ℝ × ℝ → ℝ} (h : EqOn L₁ L₂ Ω) :
    IsNullLagrangianOn L₁ Ω ↔ IsNullLagrangianOn L₂ Ω := by
  have himp : ∀ A B : ℝ × ℝ × ℝ → ℝ, EqOn A B Ω → IsNullLagrangianOn A Ω →
      IsNullLagrangianOn B Ω := fun A B hAB hA q t hq hmem ↦ by
    rw [isNullLagrangianOn_iff] at hA
    rw [← eulerLagrangeOp_congrOn hΩ hAB hmem hq.continuousAt
      (hq.derivWithin (m := 1) le_rfl).continuousAt]
    exact hA q t hq hmem
  exact ⟨himp L₁ L₂ h, himp L₂ L₁ h.symm⟩

/-- Additivity of `eulerLagrangeOp` under differentiability of the momentum and position terms. -/
theorem eulerLagrangeOp_add {L₁ L₂ : ℝ × ℝ × ℝ → ℝ} {q : ℝ → ℝ} {t : ℝ}
    (hMom₁ : DifferentiableAt ℝ (fun s ↦ lagMom L₁ s (q s) (deriv q s)) t)
    (hMom₂ : DifferentiableAt ℝ (fun s ↦ lagMom L₂ s (q s) (deriv q s)) t)
    (hEv₁ : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (fun w ↦ L₁ (s, q s, w)) (deriv q s))
    (hEv₂ : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (fun w ↦ L₂ (s, q s, w)) (deriv q s))
    (hPos₁ : DifferentiableAt ℝ (fun y ↦ L₁ (t, y, deriv q t)) (q t))
    (hPos₂ : DifferentiableAt ℝ (fun y ↦ L₂ (t, y, deriv q t)) (q t)) :
    eulerLagrangeOp (L₁ + L₂) q t = eulerLagrangeOp L₁ q t + eulerLagrangeOp L₂ q t := by
  have hev : (fun s ↦ lagMom (L₁ + L₂) s (q s) (deriv q s)) =ᶠ[𝓝 t]
      fun s ↦ lagMom L₁ s (q s) (deriv q s) + lagMom L₂ s (q s) (deriv q s) := by
    filter_upwards [hEv₁, hEv₂] with s hs₁ hs₂
    exact lagMom_add hs₁ hs₂
  rw [eulerLagrangeOp_def, hev.deriv_eq, deriv_fun_add hMom₁ hMom₂, lagPosDeriv_add hPos₁ hPos₂]
  rw [eulerLagrangeOp_def, eulerLagrangeOp_def]
  ring

/-- Difference formula for `eulerLagrangeOp` under differentiability of momentum and position
terms. -/
theorem eulerLagrangeOp_sub {L₁ L₂ : ℝ × ℝ × ℝ → ℝ} {q : ℝ → ℝ} {t : ℝ}
    (hMom₁ : DifferentiableAt ℝ (fun s ↦ lagMom L₁ s (q s) (deriv q s)) t)
    (hMom₂ : DifferentiableAt ℝ (fun s ↦ lagMom L₂ s (q s) (deriv q s)) t)
    (hEv₁ : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (fun w ↦ L₁ (s, q s, w)) (deriv q s))
    (hEv₂ : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (fun w ↦ L₂ (s, q s, w)) (deriv q s))
    (hPos₁ : DifferentiableAt ℝ (fun y ↦ L₁ (t, y, deriv q t)) (q t))
    (hPos₂ : DifferentiableAt ℝ (fun y ↦ L₂ (t, y, deriv q t)) (q t)) :
    eulerLagrangeOp (L₁ - L₂) q t = eulerLagrangeOp L₁ q t - eulerLagrangeOp L₂ q t := by
  have hev : (fun s ↦ lagMom (L₁ - L₂) s (q s) (deriv q s)) =ᶠ[𝓝 t]
      fun s ↦ lagMom L₁ s (q s) (deriv q s) - lagMom L₂ s (q s) (deriv q s) := by
    filter_upwards [hEv₁, hEv₂] with s hs₁ hs₂; exact lagMom_sub hs₁ hs₂
  rw [eulerLagrangeOp_def, hev.deriv_eq, deriv_fun_sub hMom₁ hMom₂, lagPosDeriv_sub hPos₁ hPos₂]
  rw [eulerLagrangeOp_def, eulerLagrangeOp_def]; ring

end AlgebraicAndCongr

/-! ### 3. Fréchet Derivatives and `ContDiff` Regularity -/

section FrechetAndRegularity

/-- A Fréchet derivative of `L : ℝ × ℝ × ℝ → ℝ` at `(t, x, v)` induces the time-slice derivative
`F (1, 0, 0)`. -/
theorem hasDerivAt_lagTimeDeriv_of_hasFDerivAt {L : ℝ × ℝ × ℝ → ℝ} {F : ℝ × ℝ × ℝ →L[ℝ] ℝ}
    {t x v : ℝ} (hL : HasFDerivAt L F (t, x, v)) :
    HasDerivAt (fun s ↦ L (s, x, v)) (F (1, 0, 0)) t :=
  hL.comp_hasDerivAt t ((hasDerivAt_id t).prodMk ((hasDerivAt_const t x).prodMk
    (hasDerivAt_const t v)))

/-- A Fréchet derivative `F` of `L` at `(t, x, v)` computes `lagTimeDeriv L t x v = F (1, 0, 0)`.
-/
theorem lagTimeDeriv_eq_of_hasFDerivAt {L : ℝ × ℝ × ℝ → ℝ} {F : ℝ × ℝ × ℝ →L[ℝ] ℝ}
    {t x v : ℝ} (hL : HasFDerivAt L F (t, x, v)) :
    lagTimeDeriv L t x v = F (1, 0, 0) := by
  rw [lagTimeDeriv_def]
  exact (hasDerivAt_lagTimeDeriv_of_hasFDerivAt hL).deriv

/-- A Fréchet derivative of `L : ℝ × ℝ × ℝ → ℝ` at `(t, x, v)` induces the position-slice
derivative `F (0, 1, 0)`. -/
theorem hasDerivAt_lagPosDeriv_of_hasFDerivAt {L : ℝ × ℝ × ℝ → ℝ} {F : ℝ × ℝ × ℝ →L[ℝ] ℝ}
    {t x v : ℝ} (hL : HasFDerivAt L F (t, x, v)) :
    HasDerivAt (fun y ↦ L (t, y, v)) (F (0, 1, 0)) x :=
  hL.comp_hasDerivAt x ((hasDerivAt_const x t).prodMk ((hasDerivAt_id x).prodMk
    (hasDerivAt_const x v)))

/-- A Fréchet derivative `F` of `L` at `(t, x, v)` computes `lagPosDeriv L t x v = F (0, 1, 0)`.
-/
theorem lagPosDeriv_eq_of_hasFDerivAt {L : ℝ × ℝ × ℝ → ℝ} {F : ℝ × ℝ × ℝ →L[ℝ] ℝ}
    {t x v : ℝ} (hL : HasFDerivAt L F (t, x, v)) :
    lagPosDeriv L t x v = F (0, 1, 0) := by
  rw [lagPosDeriv_def]
  exact (hasDerivAt_lagPosDeriv_of_hasFDerivAt hL).deriv

/-- A Fréchet derivative of `L : ℝ × ℝ × ℝ → ℝ` at `(t, x, v)` induces the velocity-slice
derivative `F (0, 0, 1)`. -/
theorem hasDerivAt_lagMom_of_hasFDerivAt {L : ℝ × ℝ × ℝ → ℝ} {F : ℝ × ℝ × ℝ →L[ℝ] ℝ}
    {t x v : ℝ} (hL : HasFDerivAt L F (t, x, v)) :
    HasDerivAt (fun w ↦ L (t, x, w)) (F (0, 0, 1)) v :=
  hL.comp_hasDerivAt v ((hasDerivAt_const v t).prodMk ((hasDerivAt_const v x).prodMk
    (hasDerivAt_id v)))

/-- A Fréchet derivative `F` of `L` at `(t, x, v)` computes `lagMom L t x v = F (0, 0, 1)`. -/
theorem lagMom_eq_of_hasFDerivAt {L : ℝ × ℝ × ℝ → ℝ} {F : ℝ × ℝ × ℝ →L[ℝ] ℝ}
    {t x v : ℝ} (hL : HasFDerivAt L F (t, x, v)) :
    lagMom L t x v = F (0, 0, 1) := by
  rw [lagMom_def]
  exact (hasDerivAt_lagMom_of_hasFDerivAt hL).deriv

/-- Computes `eulerLagrangeOp L q t` directly from a `HasDerivAt` certificate for the momentum
along `q`. -/
theorem eulerLagrangeOp_eq_of_hasDerivAt {L : ℝ × ℝ × ℝ → ℝ} {q : ℝ → ℝ} {t m' : ℝ}
    (hm : HasDerivAt (fun s ↦ lagMom L s (q s) (deriv q s)) m' t) :
    eulerLagrangeOp L q t = m' - lagPosDeriv L t (q t) (deriv q t) := by
  rw [eulerLagrangeOp_def, hm.deriv]

/-- Vanishing of `eulerLagrangeOp L q t` when the momentum along `q` has derivative equal to the
position derivative `lagPosDeriv L t (q t) (deriv q t)`. -/
theorem eulerLagrangeOp_eq_zero_of_hasDerivAt {L : ℝ × ℝ × ℝ → ℝ} {q : ℝ → ℝ} {t : ℝ}
    (hm : HasDerivAt (fun s ↦ lagMom L s (q s) (deriv q s))
      (lagPosDeriv L t (q t) (deriv q t)) t) :
    eulerLagrangeOp L q t = 0 := by
  rw [eulerLagrangeOp_eq_of_hasDerivAt hm, sub_self]

/-- Regularity of `lagTimeDeriv L` on phase space at a `C^(n + 1)` point `z`. -/
theorem contDiffAt_lagTimeDeriv {n : WithTop ℕ∞} {L : ℝ × ℝ × ℝ → ℝ} {z : ℝ × ℝ × ℝ}
    (hL : ContDiffAt ℝ (n + 1) L z) :
    ContDiffAt ℝ n (fun p : ℝ × ℝ × ℝ ↦ lagTimeDeriv L p.1 p.2.1 p.2.2) z := by
  have h1 : (1 : WithTop ℕ∞) ≤ n + 1 := le_add_of_nonneg_left zero_le
  have hev : (fun p : ℝ × ℝ × ℝ ↦ fderiv ℝ L p (1, 0, 0)) =ᶠ[𝓝 z]
      fun p : ℝ × ℝ × ℝ ↦ lagTimeDeriv L p.1 p.2.1 p.2.2 := by
    filter_upwards [(hL.of_le h1).eventually (by simp)] with p hp
    exact (lagTimeDeriv_eq_of_hasFDerivAt (hp.differentiableAt one_ne_zero).hasFDerivAt).symm
  exact ((hL.fderiv_right le_rfl).clm_apply contDiffAt_const).congr_of_eventuallyEq hev.symm

/-- Regularity of `lagPosDeriv L` on phase space at a `C^(n + 1)` point `z`. -/
theorem contDiffAt_lagPosDeriv {n : WithTop ℕ∞} {L : ℝ × ℝ × ℝ → ℝ} {z : ℝ × ℝ × ℝ}
    (hL : ContDiffAt ℝ (n + 1) L z) :
    ContDiffAt ℝ n (fun p : ℝ × ℝ × ℝ ↦ lagPosDeriv L p.1 p.2.1 p.2.2) z := by
  have h1 : (1 : WithTop ℕ∞) ≤ n + 1 := le_add_of_nonneg_left zero_le
  have hev : (fun p : ℝ × ℝ × ℝ ↦ fderiv ℝ L p (0, 1, 0)) =ᶠ[𝓝 z]
      fun p : ℝ × ℝ × ℝ ↦ lagPosDeriv L p.1 p.2.1 p.2.2 := by
    filter_upwards [(hL.of_le h1).eventually (by simp)] with p hp
    exact (lagPosDeriv_eq_of_hasFDerivAt (hp.differentiableAt one_ne_zero).hasFDerivAt).symm
  exact ((hL.fderiv_right le_rfl).clm_apply contDiffAt_const).congr_of_eventuallyEq hev.symm

/-- Regularity of `lagMom L` on phase space at a `C^(n + 1)` point `z`. -/
theorem contDiffAt_lagMom {n : WithTop ℕ∞} {L : ℝ × ℝ × ℝ → ℝ} {z : ℝ × ℝ × ℝ}
    (hL : ContDiffAt ℝ (n + 1) L z) :
    ContDiffAt ℝ n (fun p : ℝ × ℝ × ℝ ↦ lagMom L p.1 p.2.1 p.2.2) z := by
  have h1 : (1 : WithTop ℕ∞) ≤ n + 1 := le_add_of_nonneg_left zero_le
  have hev : (fun p : ℝ × ℝ × ℝ ↦ fderiv ℝ L p (0, 0, 1)) =ᶠ[𝓝 z]
      fun p : ℝ × ℝ × ℝ ↦ lagMom L p.1 p.2.1 p.2.2 := by
    filter_upwards [(hL.of_le h1).eventually (by simp)] with p hp
    exact (lagMom_eq_of_hasFDerivAt (hp.differentiableAt one_ne_zero).hasFDerivAt).symm
  exact ((hL.fderiv_right le_rfl).clm_apply contDiffAt_const).congr_of_eventuallyEq hev.symm

/-- On an open set `Ω`, if `L` is `C^(n + 1)`, then `lagTimeDeriv L` is `C^n` on `Ω`. -/
theorem contDiffOn_lagTimeDeriv {n : WithTop ℕ∞} {Ω : Set (ℝ × ℝ × ℝ)} (hΩ : IsOpen Ω)
    {L : ℝ × ℝ × ℝ → ℝ} (hL : ContDiffOn ℝ (n + 1) L Ω) :
    ContDiffOn ℝ n (fun p : ℝ × ℝ × ℝ ↦ lagTimeDeriv L p.1 p.2.1 p.2.2) Ω :=
  fun _ hz ↦ (contDiffAt_lagTimeDeriv (hL.contDiffAt (hΩ.mem_nhds hz))).contDiffWithinAt

/-- On an open set `Ω`, if `L` is `C^(n + 1)`, then `lagPosDeriv L` is `C^n` on `Ω`. -/
theorem contDiffOn_lagPosDeriv {n : WithTop ℕ∞} {Ω : Set (ℝ × ℝ × ℝ)} (hΩ : IsOpen Ω)
    {L : ℝ × ℝ × ℝ → ℝ} (hL : ContDiffOn ℝ (n + 1) L Ω) :
    ContDiffOn ℝ n (fun p : ℝ × ℝ × ℝ ↦ lagPosDeriv L p.1 p.2.1 p.2.2) Ω :=
  fun _ hz ↦ (contDiffAt_lagPosDeriv (hL.contDiffAt (hΩ.mem_nhds hz))).contDiffWithinAt

/-- On an open set `Ω`, if `L` is `C^(n + 1)`, then `lagMom L` is `C^n` on `Ω`. -/
theorem contDiffOn_lagMom {n : WithTop ℕ∞} {Ω : Set (ℝ × ℝ × ℝ)} (hΩ : IsOpen Ω)
    {L : ℝ × ℝ × ℝ → ℝ} (hL : ContDiffOn ℝ (n + 1) L Ω) :
    ContDiffOn ℝ n (fun p : ℝ × ℝ × ℝ ↦ lagMom L p.1 p.2.1 p.2.2) Ω :=
  fun _ hz ↦ (contDiffAt_lagMom (hL.contDiffAt (hΩ.mem_nhds hz))).contDiffWithinAt

/-- Along a `C²` curve `q` at `t` where `L` is `C²`, the momentum `s ↦ lagMom L s (q s) (deriv q s)`
is `C¹` at `t`. -/
theorem contDiffAt_lagMom_along_curve {L : ℝ × ℝ × ℝ → ℝ} {q : ℝ → ℝ} {t : ℝ}
    (hq : ContDiffAt ℝ 2 q t) (hL : ContDiffAt ℝ 2 L (t, q t, deriv q t)) :
    ContDiffAt ℝ 1 (fun s ↦ lagMom L s (q s) (deriv q s)) t := by
  have hjet : ContDiffAt ℝ 1 (fun s ↦ (s, q s, deriv q s)) t :=
    contDiffAt_id.prodMk ((hq.of_le one_le_two).prodMk (hq.derivWithin le_rfl))
  exact (contDiffAt_lagMom (n := 1) hL).comp t hjet

/-- Additivity of `eulerLagrangeOp` at a `C²` point along a `C²` trajectory. -/
theorem eulerLagrangeOp_add_of_contDiffAt {L₁ L₂ : ℝ × ℝ × ℝ → ℝ} {q : ℝ → ℝ} {t : ℝ}
    (hq : ContDiffAt ℝ 2 q t)
    (hL₁ : ContDiffAt ℝ 2 L₁ (t, q t, deriv q t))
    (hL₂ : ContDiffAt ℝ 2 L₂ (t, q t, deriv q t)) :
    eulerLagrangeOp (L₁ + L₂) q t = eulerLagrangeOp L₁ q t + eulerLagrangeOp L₂ q t := by
  have hjet : ContinuousAt (fun s ↦ (s, q s, deriv q s)) t :=
    continuousAt_id.prodMk (hq.continuousAt.prodMk (hq.derivWithin (m := 1) le_rfl).continuousAt)
  have hEv : ∀ L : ℝ × ℝ × ℝ → ℝ, ContDiffAt ℝ 2 L (t, q t, deriv q t) →
      ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (fun w ↦ L (s, q s, w)) (deriv q s) := by
    intro L hL
    have hev : ∀ᶠ z in 𝓝 (t, q t, deriv q t), ContDiffAt ℝ 1 L z :=
      (hL.of_le one_le_two).eventually (by simp)
    filter_upwards [hjet.eventually hev] with s hs
    exact (hasDerivAt_lagMom_of_hasFDerivAt
      (hs.differentiableAt one_ne_zero).hasFDerivAt).differentiableAt
  exact eulerLagrangeOp_add
    ((contDiffAt_lagMom_along_curve hq hL₁).differentiableAt one_ne_zero)
    ((contDiffAt_lagMom_along_curve hq hL₂).differentiableAt one_ne_zero)
    (hEv L₁ hL₁) (hEv L₂ hL₂)
    ((hasDerivAt_lagPosDeriv_of_hasFDerivAt
      (hL₁.differentiableAt two_ne_zero).hasFDerivAt).differentiableAt)
    ((hasDerivAt_lagPosDeriv_of_hasFDerivAt
      (hL₂.differentiableAt two_ne_zero).hasFDerivAt).differentiableAt)

/-- Additivity of `IsNullLagrangianOn` for `C²` Lagrangians on `Ω`. -/
theorem isNullLagrangianOn_add {L₁ L₂ : ℝ × ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ × ℝ)}
    (hL₁ : ∀ z ∈ Ω, ContDiffAt ℝ 2 L₁ z) (hL₂ : ∀ z ∈ Ω, ContDiffAt ℝ 2 L₂ z)
    (h₁ : IsNullLagrangianOn L₁ Ω) (h₂ : IsNullLagrangianOn L₂ Ω) :
    IsNullLagrangianOn (L₁ + L₂) Ω := by
  rw [isNullLagrangianOn_iff] at h₁ h₂ ⊢
  intro q t hq hmem
  rw [eulerLagrangeOp_add_of_contDiffAt hq (hL₁ _ hmem) (hL₂ _ hmem),
    h₁ q t hq hmem, h₂ q t hq hmem, add_zero]

/-- Additivity of `IsNullLagrangianOn` for `ContDiffOn ℝ 2` Lagrangians on an open domain `Ω`. -/
theorem isNullLagrangianOn_add_of_contDiffOn {L₁ L₂ : ℝ × ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hL₁ : ContDiffOn ℝ 2 L₁ Ω) (hL₂ : ContDiffOn ℝ 2 L₂ Ω)
    (h₁ : IsNullLagrangianOn L₁ Ω) (h₂ : IsNullLagrangianOn L₂ Ω) :
    IsNullLagrangianOn (L₁ + L₂) Ω :=
  isNullLagrangianOn_add (fun _ hz ↦ hL₁.contDiffAt (hΩ.mem_nhds hz))
    (fun _ hz ↦ hL₂.contDiffAt (hΩ.mem_nhds hz)) h₁ h₂

/-- Additivity of `IsNullLagrangian` for `C²` Lagrangians on `ℝ × ℝ × ℝ`. -/
theorem isNullLagrangian_add {L₁ L₂ : ℝ × ℝ × ℝ → ℝ}
    (hL₁ : ContDiff ℝ 2 L₁) (hL₂ : ContDiff ℝ 2 L₂)
    (h₁ : IsNullLagrangian L₁) (h₂ : IsNullLagrangian L₂) :
    IsNullLagrangian (L₁ + L₂) :=
  isNullLagrangianOn_add (fun _ _ ↦ hL₁.contDiffAt) (fun _ _ ↦ hL₂.contDiffAt) h₁ h₂

/-- Difference closure of `IsNullLagrangianOn` for `C²` Lagrangians on `Ω`. -/
theorem isNullLagrangianOn_sub {L₁ L₂ : ℝ × ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ × ℝ)}
    (hL₁ : ∀ z ∈ Ω, ContDiffAt ℝ 2 L₁ z) (hL₂ : ∀ z ∈ Ω, ContDiffAt ℝ 2 L₂ z)
    (h₁ : IsNullLagrangianOn L₁ Ω) (h₂ : IsNullLagrangianOn L₂ Ω) :
    IsNullLagrangianOn (L₁ - L₂) Ω := by
  rw [sub_eq_add_neg]
  exact isNullLagrangianOn_add hL₁ (fun z hz ↦ (hL₂ z hz).neg) h₁ (isNullLagrangianOn_neg h₂)

/-- Difference closure of `IsNullLagrangian` for `C²` Lagrangians on `ℝ × ℝ × ℝ`. -/
theorem isNullLagrangian_sub {L₁ L₂ : ℝ × ℝ × ℝ → ℝ}
    (hL₁ : ContDiff ℝ 2 L₁) (hL₂ : ContDiff ℝ 2 L₂)
    (h₁ : IsNullLagrangian L₁) (h₂ : IsNullLagrangian L₂) :
    IsNullLagrangian (L₁ - L₂) :=
  isNullLagrangianOn_sub (fun _ _ ↦ hL₁.contDiffAt) (fun _ _ ↦ hL₂.contDiffAt) h₁ h₂

end FrechetAndRegularity

/-! ### 4. Velocity-Affine and Gauge Lagrangian Calculus API -/

section AffineAndGaugeAPI

@[simp, grind =]
theorem lagMom_affineVelLagrangian (B Q : ℝ × ℝ → ℝ) (t x v : ℝ) :
    lagMom (affineVelLagrangian B Q) t x v = B (x, t) := by
  rw [lagMom_def]
  have hd : HasDerivAt (fun w ↦ affineVelLagrangian B Q (t, x, w)) (B (x, t)) v := by
    simp only [affineVelLagrangian_apply]
    simpa using ((hasDerivAt_id v).const_mul (B (x, t))).fun_add (hasDerivAt_const v (Q (x, t)))
  exact hd.deriv

@[simp, grind =]
theorem lagMom_genNullLagrangian (B C : ℝ × ℝ → ℝ) (f : ℝ → ℝ) (t x v : ℝ) :
    lagMom (genNullLagrangian B C f) t x v = B (x, t) := by
  rw [genNullLagrangian_def]
  exact lagMom_affineVelLagrangian B (fun p ↦ C p * p.1 + f p.2) t x v

@[simp, grind =]
theorem lagMom_gaugeLagrangian (Φ : ℝ × ℝ → ℝ) (t x v : ℝ) :
    lagMom (gaugeLagrangian Φ) t x v = partialFst Φ (x, t) := by
  rw [gaugeLagrangian_def]
  exact lagMom_affineVelLagrangian (partialFst Φ) (partialSnd Φ) t x v

/-- Position derivative of `affineVelLagrangian B Q` when `B` and `Q` are differentiable in the
first coordinate at `(x, t)`. -/
theorem lagPosDeriv_affineVelLagrangian {B Q : ℝ × ℝ → ℝ} {t x v : ℝ}
    (hB : DifferentiableAt ℝ (fun y ↦ B (y, t)) x)
    (hQ : DifferentiableAt ℝ (fun y ↦ Q (y, t)) x) :
    lagPosDeriv (affineVelLagrangian B Q) t x v =
      partialFst B (x, t) * v + partialFst Q (x, t) := by
  rw [lagPosDeriv_def, partialFst_def, partialFst_def]
  have hd : HasDerivAt (fun y ↦ affineVelLagrangian B Q (t, y, v))
      (deriv (fun y ↦ B (y, t)) x * v + deriv (fun y ↦ Q (y, t)) x) x := by
    simp only [affineVelLagrangian_apply]
    exact (hB.hasDerivAt.mul_const v).fun_add hQ.hasDerivAt
  exact hd.deriv

/-- Time derivative of `affineVelLagrangian B Q` when `B` and `Q` are differentiable in the second
coordinate at `(x, t)`. -/
theorem lagTimeDeriv_affineVelLagrangian {B Q : ℝ × ℝ → ℝ} {t x v : ℝ}
    (hB : DifferentiableAt ℝ (fun s ↦ B (x, s)) t)
    (hQ : DifferentiableAt ℝ (fun s ↦ Q (x, s)) t) :
    lagTimeDeriv (affineVelLagrangian B Q) t x v =
      partialSnd B (x, t) * v + partialSnd Q (x, t) := by
  rw [lagTimeDeriv_def, partialSnd_def, partialSnd_def]
  have hd : HasDerivAt (fun s ↦ affineVelLagrangian B Q (s, x, v))
      (deriv (fun s ↦ B (x, s)) t * v + deriv (fun s ↦ Q (x, s)) t) t := by
    simp only [affineVelLagrangian_apply]
    exact (hB.hasDerivAt.mul_const v).fun_add hQ.hasDerivAt
  exact hd.deriv

/-- Position derivative of `genNullLagrangian B C f` when `B` and `C` are differentiable in the
first coordinate at `(x, t)`. -/
theorem lagPosDeriv_genNullLagrangian {B C : ℝ × ℝ → ℝ} {f : ℝ → ℝ} {t x v : ℝ}
    (hB : DifferentiableAt ℝ (fun y ↦ B (y, t)) x)
    (hC : DifferentiableAt ℝ (fun y ↦ C (y, t)) x) :
    lagPosDeriv (genNullLagrangian B C f) t x v =
      partialFst B (x, t) * v + partialFst C (x, t) * x + C (x, t) := by
  have hQ : DifferentiableAt ℝ (fun y ↦ C (y, t) * y + f t) x :=
    (hC.mul differentiableAt_id).add (differentiableAt_const (f t))
  have hpos := lagPosDeriv_affineVelLagrangian (B := B) (Q := fun p ↦ C p * p.1 + f p.2)
    (v := v) hB hQ
  have hQf : partialFst (fun p ↦ C p * p.1 + f p.2) (x, t) =
      partialFst C (x, t) * x + C (x, t) := by
    rw [partialFst_def, partialFst_def]
    have hd : HasDerivAt (fun y ↦ C (y, t) * y + f t)
        (deriv (fun y ↦ C (y, t)) x * x + C (x, t)) x := by
      simpa using (hC.hasDerivAt.fun_mul (hasDerivAt_id x)).fun_add (hasDerivAt_const x (f t))
    exact hd.deriv
  rw [genNullLagrangian_def, hpos, hQf]
  ring

/-- Position derivative of `gaugeLagrangian Φ` on an open set `U` where `Φ` is `C²`. -/
theorem lagPosDeriv_gaugeLagrangian {U : Set (ℝ × ℝ)} (hU : IsOpen U) {Φ : ℝ × ℝ → ℝ}
    (hΦ : ContDiffOn ℝ 2 Φ U) {t x v : ℝ} (hmem : (x, t) ∈ U) :
    lagPosDeriv (gaugeLagrangian Φ) t x v =
      partialFst (partialFst Φ) (x, t) * v + partialFst (partialSnd Φ) (x, t) := by
  rw [gaugeLagrangian_def]
  have h1 : ContDiffOn ℝ 1 (partialFst Φ) U := hΦ.partialFst hU
  have h2 : ContDiffOn ℝ 1 (partialSnd Φ) U := hΦ.partialSnd hU
  exact lagPosDeriv_affineVelLagrangian
    (h1.differentiableAt_fst hU le_rfl hmem)
    (h2.differentiableAt_fst hU le_rfl hmem)

/-- Euler–Lagrange operator on `affineVelLagrangian B Q`: for `C¹` coefficients `B, Q` on an open
set `U` containing `(q t, t)` and `q` differentiable at `t`,
`eulerLagrangeOp (affineVelLagrangian B Q) q t = partialSnd B (q t, t) - partialFst Q (q t, t)`. -/
theorem eulerLagrangeOp_affineVelLagrangian {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {B Q : ℝ × ℝ → ℝ} (hB : ContDiffOn ℝ 1 B U) (hQ : ContDiffOn ℝ 1 Q U)
    {q : ℝ → ℝ} {t : ℝ} (hq : DifferentiableAt ℝ q t) (hmem : (q t, t) ∈ U) :
    eulerLagrangeOp (affineVelLagrangian B Q) q t =
      partialSnd B (q t, t) - partialFst Q (q t, t) := by
  have hm : HasDerivAt (fun s ↦ lagMom (affineVelLagrangian B Q) s (q s) (deriv q s))
      (deriv q t * partialFst B (q t, t) + partialSnd B (q t, t)) t := by
    simp only [lagMom_affineVelLagrangian]
    simpa [smul_eq_mul] using
      hasDerivAt_comp_curve hU hB hmem hq.hasDerivAt (hasDerivAt_id t)
  rw [eulerLagrangeOp_eq_of_hasDerivAt hm, lagPosDeriv_affineVelLagrangian
    (hB.differentiableAt_fst hU le_rfl hmem) (hQ.differentiableAt_fst hU le_rfl hmem)]
  ring

/-- Euler–Lagrange operator on `genNullLagrangian B C f`: the pure-time term `f` drops out and
`eulerLagrangeOp (genNullLagrangian B C f) q t =
partialSnd B (q t, t) - (partialFst C (q t, t) * q t + C (q t, t))`. -/
theorem eulerLagrangeOp_genNullLagrangian {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {B C : ℝ × ℝ → ℝ} (f : ℝ → ℝ) (hB : ContDiffOn ℝ 1 B U) (hC : ContDiffOn ℝ 1 C U)
    {q : ℝ → ℝ} {t : ℝ} (hq : DifferentiableAt ℝ q t) (hmem : (q t, t) ∈ U) :
    eulerLagrangeOp (genNullLagrangian B C f) q t =
      partialSnd B (q t, t) - (partialFst C (q t, t) * q t + C (q t, t)) := by
  have hm : HasDerivAt (fun s ↦ lagMom (genNullLagrangian B C f) s (q s) (deriv q s))
      (deriv q t * partialFst B (q t, t) + partialSnd B (q t, t)) t := by
    simp only [lagMom_genNullLagrangian]
    simpa [smul_eq_mul] using
      hasDerivAt_comp_curve hU hB hmem hq.hasDerivAt (hasDerivAt_id t)
  rw [eulerLagrangeOp_eq_of_hasDerivAt hm, lagPosDeriv_genNullLagrangian
    (hB.differentiableAt_fst hU le_rfl hmem) (hC.differentiableAt_fst hU le_rfl hmem)]
  ring

/-- Regularity of `affineVelLagrangian B Q` on `{z | (z.2.1, z.1) ∈ U}` when `B, Q` are `C^n`
on `U`. -/
theorem contDiffOn_affineVelLagrangian {n : WithTop ℕ∞} {U : Set (ℝ × ℝ)}
    {B Q : ℝ × ℝ → ℝ} (hB : ContDiffOn ℝ n B U) (hQ : ContDiffOn ℝ n Q U) :
    ContDiffOn ℝ n (affineVelLagrangian B Q) {z | (z.2.1, z.1) ∈ U} := by
  have heq : affineVelLagrangian B Q =
      fun z : ℝ × ℝ × ℝ ↦ B (z.2.1, z.1) * z.2.2 + Q (z.2.1, z.1) :=
    funext (affineVelLagrangian_def B Q)
  rw [heq]
  have hmap : ContDiff ℝ n (fun z : ℝ × ℝ × ℝ ↦ (z.2.1, z.1)) :=
    (contDiff_fst.comp contDiff_snd).prodMk contDiff_fst
  have hmaps : MapsTo (fun z : ℝ × ℝ × ℝ ↦ (z.2.1, z.1)) {z | (z.2.1, z.1) ∈ U} U :=
    fun _ hz ↦ hz
  exact ((hB.comp hmap.contDiffOn hmaps).mul (contDiff_snd.comp contDiff_snd).contDiffOn).add
    (hQ.comp hmap.contDiffOn hmaps)

/-- Regularity of `genNullLagrangian B C f` on `{z | (z.2.1, z.1) ∈ U}` when `B, C` are `C^n` on
`U` and `f` is `C^n` on `Prod.snd '' U`. -/
theorem contDiffOn_genNullLagrangian {n : WithTop ℕ∞} {U : Set (ℝ × ℝ)}
    {B C : ℝ × ℝ → ℝ} {f : ℝ → ℝ} (hB : ContDiffOn ℝ n B U) (hC : ContDiffOn ℝ n C U)
    (hf : ContDiffOn ℝ n f (Prod.snd '' U)) :
    ContDiffOn ℝ n (genNullLagrangian B C f) {z | (z.2.1, z.1) ∈ U} := by
  rw [genNullLagrangian_def]
  refine contDiffOn_affineVelLagrangian hB ?_
  have hf' : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ f p.2) U :=
    hf.comp contDiff_snd.contDiffOn (fun p hp ↦ ⟨p, hp, rfl⟩)
  exact (hC.mul contDiff_fst.contDiffOn).add hf'

/-- Regularity of `gaugeLagrangian Φ` on `{z | (z.2.1, z.1) ∈ U}` when `Φ` is `C^(n + 1)` on an
open set `U`. -/
theorem contDiffOn_gaugeLagrangian {n : WithTop ℕ∞} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiffOn ℝ (n + 1) Φ U) :
    ContDiffOn ℝ n (gaugeLagrangian Φ) {z | (z.2.1, z.1) ∈ U} := by
  rw [gaugeLagrangian_def]
  exact contDiffOn_affineVelLagrangian (hΦ.partialFst hU) (hΦ.partialSnd hU)

end AffineAndGaugeAPI

end Papers.arxiv_2203_04470

end
