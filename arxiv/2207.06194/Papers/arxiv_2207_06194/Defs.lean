module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nunzio Dimola, Alessandro Coclite, Giuseppe
   Fanizza, Tiziano Politi, "Bond-based peridynamics, a survey prospecting nonlocal theories of
   fluid-dynamics", arXiv:2207.06194, https://arxiv.org/abs/2207.06194. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
  Authors: Nunzio Dimola, Alessandro Coclite, Giuseppe Fanizza, Tiziano Politi
  Title: "Bond-based peridynamics, a survey prospecting nonlocal theories of fluid-dynamics"
  Source: arXiv:2207.06194 (v2), https://arxiv.org/abs/2207.06194
  Copyright © 2022 Nunzio Dimola, Alessandro Coclite, Giuseppe Fanizza, Tiziano Politi
  License: Creative Commons Attribution 4.0 International (CC BY 4.0)
    https://creativecommons.org/licenses/by/4.0/
    https://creativecommons.org/licenses/by/4.0/legalcode
  Disclaimer of warranties: provided without warranties (CC BY 4.0, Section 5).
  Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
  Non-endorsement: nothing herein implies endorsement by the original authors or licensor.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Foundational Definitions and Constitutive Kernels for Bond-Based Peridynamics

This module formalizes the foundational kinematic quantities, nonlocal integral force operators,
Lagrangian Cauchy evolution problem, mechanical energy functionals, physical symmetry and
hyperelasticity predicates, linearization operators, and constitutive pairwise force kernels and
micro-elastic potentials surveyed for bond-based peridynamics on Euclidean space
`EuclideanSpace ℝ (Fin n)`.

## Main declarations

* Kinematics and bond-stretch measures:
  `Papers.arxiv_2207_06194.deformedPos`, `Papers.arxiv_2207_06194.motion`,
  `Papers.arxiv_2207_06194.relDisplacementStrain`, `Papers.arxiv_2207_06194.bondStretch`,
  `Papers.arxiv_2207_06194.fiberStretchRatio`, `Papers.arxiv_2207_06194.deformedBondDir`.
* Nonlocal force operator, Cauchy problem, and mechanical energy:
  `Papers.arxiv_2207_06194.peridynamicForceOp`, `Papers.arxiv_2207_06194.totalForceDensity`,
  `Papers.arxiv_2207_06194.IsClassicalPeridynamicSolution`,
  `Papers.arxiv_2207_06194.kineticEnergy`, `Papers.arxiv_2207_06194.elasticPotentialEnergy`,
  `Papers.arxiv_2207_06194.peridynamicEnergy`,
  `Papers.arxiv_2207_06194.ennrealPotentialEnergy`.
* Physical kernel predicates and linearization:
  `Papers.arxiv_2207_06194.IsActioReactio`,
  `Papers.arxiv_2207_06194.IsCollinearWithDeformedBond`,
  `Papers.arxiv_2207_06194.crossProduct3`,
  `Papers.arxiv_2207_06194.IsAngularMomentumConserving3D`,
  `Papers.arxiv_2207_06194.IsHyperelasticWith`,
  `Papers.arxiv_2207_06194.IsHyperelasticKernel`,
  `Papers.arxiv_2207_06194.IsIsotropicKernel`, `Papers.arxiv_2207_06194.rankOneSymm`,
  `Papers.arxiv_2207_06194.microModulusTensor`, `Papers.arxiv_2207_06194.linearizedKernel`.
* Constitutive potentials, pairwise force kernels, and micro-modulus profiles:
  `Papers.arxiv_2207_06194.antiPlaneShearPotential`,
  `Papers.arxiv_2207_06194.antiPlaneShearKernel`,
  `Papers.arxiv_2207_06194.antiPlaneUnbrokenKernel`,
  `Papers.arxiv_2207_06194.quarticBondPotential`, `Papers.arxiv_2207_06194.quarticBondKernel`,
  `Papers.arxiv_2207_06194.pmbDamage`, `Papers.arxiv_2207_06194.pmbMicroModulusConst`,
  `Papers.arxiv_2207_06194.pmbUnbrokenPotential`, `Papers.arxiv_2207_06194.pmbKernel`,
  `Papers.arxiv_2207_06194.cylindricalModulus`, `Papers.arxiv_2207_06194.triangularModulus`,
  `Papers.arxiv_2207_06194.normalModulus`, `Papers.arxiv_2207_06194.quarticModulus`,
  `Papers.arxiv_2207_06194.blatzKoKernel`,
  `Papers.arxiv_2207_06194.vanDerWaalsNanofiberKernel`,
  `Papers.arxiv_2207_06194.constructiveRodPotential`,
  `Papers.arxiv_2207_06194.constructiveRodKernel`,
  `Papers.arxiv_2207_06194.oddPowerPotential1D`, `Papers.arxiv_2207_06194.oddPowerKernel1D`,
  `Papers.arxiv_2207_06194.singularPowerPotential`,
  `Papers.arxiv_2207_06194.singularPowerKernel`.

## Source correspondence

* `sec:foundation` — Lagrangian kinematics (`deformedPos`, `motion`, `relDisplacementStrain`),
  nonlocal operator (`peridynamicForceOp`, `totalForceDensity`), Cauchy problem (`evolution`:
  `IsClassicalPeridynamicSolution`), linear momentum balance (`linbal`: `IsActioReactio`),
  angular momentum balance (`mombal`: `crossProduct3`, `IsAngularMomentumConserving3D`,
  `IsCollinearWithDeformedBond`), hyperelasticity and isotropy (`rotor`, `hyperel`, `hypermod`:
  `IsHyperelasticWith`, `IsHyperelasticKernel`, `IsIsotropicKernel`), and linearization
  (`rankOneSymm`, `microModulusTensor`, `linearizedKernel`).
* `sec:PD models` and `table:list` — anti-plane shear (`mod1`: `antiPlaneShearPotential`,
  `antiPlaneShearKernel`, `antiPlaneUnbrokenKernel`), quartic bond model (`pot2`, `mod2`:
  `quarticBondPotential`, `quarticBondKernel`), prototype micro-elastic brittle model and
  micro-modulus profiles (`mod3`, `brittle`: `bondStretch`, `deformedBondDir`, `pmbDamage`,
  `pmbMicroModulusConst`, `pmbUnbrokenPotential`, `pmbKernel`, `cylindricalModulus`,
  `triangularModulus`, `normalModulus`, `quarticModulus`), Blatz–Ko and van der Waals nanostructure
  kernels (`nanoplane`, `nanofibre`: `blatzKoKernel`, `vanDerWaalsNanofiberKernel`), constructive
  rod model (`mod4`: `constructiveRodPotential`, `constructiveRodKernel`), 1D convolution power
  model (`mod5`: `oddPowerPotential1D`, `oddPowerKernel1D`), and singular power-law model (`pot6`,
  `mod6`: `singularPowerPotential`, `singularPowerKernel`).
* `subsec:non-loc` and `subsec:non-pen` — deformed-to-undeformed fiber stretch ratio
  (`fiberStretchRatio`) and mechanical and extended-real potential energy functionals
  (`kineticEnergy`, `elasticPotentialEnergy`, `peridynamicEnergy`, `ennrealPotentialEnergy`).

## Formalization notes

None.
-/

public section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2207_06194

/-! ### 1. Kinematics and Bond-Stretch Measures -/

/-- Deformed spatial position $y(x) = x + u(x)$ associated to a reference point $x$ under a
displacement field $u$. -/
def deformedPos {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  x + u x

theorem deformedPos_def {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    deformedPos u x = x + u x := by rfl

@[simp, grind =]
theorem deformedPos_zero {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    deformedPos 0 x = x := by
  simp [deformedPos]

/-- Relative deformed position $y(x') - y(x) = (x' - x) + (u(x') - u(x))$ between two material
points. -/
theorem deformedPos_sub_deformedPos {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x x' : EuclideanSpace ℝ (Fin n)) :
    deformedPos u x' - deformedPos u x = (x' - x) + (u x' - u x) := by
  rw [deformedPos_def, deformedPos_def]
  exact add_sub_add_comm x' (u x') x (u x)

/-- Time-dependent motion map $\chi(x, t) = x + u(x, t)$ sending a reference point $x$ and time $t$
to its deformed position. -/
def motion {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  x + u x t

theorem motion_def {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    motion u x t = x + u x t := by rfl

/-- At any fixed time $t$, `motion u x t` agrees with `deformedPos (fun y ↦ u y t) x`. -/
theorem motion_eq_deformedPos {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    motion u x t = deformedPos (fun y ↦ u y t) x := by rfl

@[simp, grind =]
theorem motion_zero {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    motion 0 x t = x := by
  simp [motion]

/-- Relative deformed vector $\chi(x', t) - \chi(x, t) = (x' - x) + (u(x', t) - u(x, t))$ at
time $t$. -/
theorem motion_sub_motion {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (x x' : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    motion u x' t - motion u x t = (x' - x) + (u x' t - u x t) := by
  rw [motion_def, motion_def]
  exact add_sub_add_comm x' (u x' t) x (u x t)

/-- Relative displacement strain $\|u(x') - u(x)\| / \|x' - x\|$ of the bond $(x, x')$. -/
noncomputable def relDisplacementStrain {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x x' : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖u x' - u x‖ / ‖x' - x‖

theorem relDisplacementStrain_def {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x x' : EuclideanSpace ℝ (Fin n)) :
    relDisplacementStrain u x x' = ‖u x' - u x‖ / ‖x' - x‖ := by rfl

/-- Zero displacement field yields zero relative displacement strain on distinct points
$x \neq x'$. -/
theorem relDisplacementStrain_zero {n : ℕ} {x x' : EuclideanSpace ℝ (Fin n)} (h : x ≠ x') :
    relDisplacementStrain 0 x x' = 0 := by
  have hnorm : ‖x' - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h.symm)
  exact (mul_eq_zero.mp (by rw [relDisplacementStrain_def,
    div_mul_cancel₀ _ hnorm]; simp)).resolve_right
    hnorm

/-- Symmetry of the relative displacement strain under swapping the bond endpoints. -/
theorem relDisplacementStrain_comm {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x x' : EuclideanSpace ℝ (Fin n)) :
    relDisplacementStrain u x x' = relDisplacementStrain u x' x := by
  simp only [relDisplacementStrain, norm_sub_rev]

/-- Nonnegativity of the relative displacement strain. -/
theorem relDisplacementStrain_nonneg {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x x' : EuclideanSpace ℝ (Fin n)) :
    0 ≤ relDisplacementStrain u x x' := by
  rw [relDisplacementStrain_def]
  exact div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Nonlocal finite bond stretch $s(\xi, \eta) = (\|\xi + \eta\| - \|\xi\|) / \|\xi\|$ for reference
bond vector $\xi$ and relative displacement $\eta$. -/
noncomputable def bondStretch {n : ℕ} (ξ η : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (‖ξ + η‖ - ‖ξ‖) / ‖ξ‖

theorem bondStretch_def {n : ℕ} (ξ η : EuclideanSpace ℝ (Fin n)) :
    bondStretch ξ η = (‖ξ + η‖ - ‖ξ‖) / ‖ξ‖ := by rfl

/-- For any nonzero reference bond $\xi \neq 0$, the bond stretch at $\eta = 0$ vanishes. -/
theorem bondStretch_zero_right {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    bondStretch ξ 0 = 0 := by
  have hnorm : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
  exact (mul_eq_zero.mp (by rw [bondStretch_def, div_mul_cancel₀ _ hnorm, add_zero,
    sub_self])).resolve_right hnorm

@[simp, grind =]
theorem bondStretch_neg_neg {n : ℕ} (ξ η : EuclideanSpace ℝ (Fin n)) :
    bondStretch (-ξ) (-η) = bondStretch ξ η := by
  rw [bondStretch_def, bondStretch_def, show -ξ + -η = -(ξ + η) from (neg_add ξ η).symm,
    norm_neg, norm_neg]

/-- Orthogonal invariance of the finite bond stretch. -/
@[simp, grind =]
theorem bondStretch_linearIsometryEquiv {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (ξ η : EuclideanSpace ℝ (Fin n)) :
    bondStretch (Q ξ) (Q η) = bondStretch ξ η := by
  simp [bondStretch, ← map_add]

/-- Deformed-to-undeformed fiber length ratio $\|\xi + \eta\| / \|\xi\|$. -/
noncomputable def fiberStretchRatio {n : ℕ} (ξ η : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖ξ + η‖ / ‖ξ‖

theorem fiberStretchRatio_def {n : ℕ} (ξ η : EuclideanSpace ℝ (Fin n)) :
    fiberStretchRatio ξ η = ‖ξ + η‖ / ‖ξ‖ := by rfl

/-- For any nonzero reference bond $\xi \neq 0$, the undeformed fiber stretch ratio at $\eta = 0$
equals $1$. -/
theorem fiberStretchRatio_zero_right {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    fiberStretchRatio ξ 0 = 1 := by
  simp [fiberStretchRatio, norm_ne_zero_iff.mpr hξ]

@[simp, grind =]
theorem fiberStretchRatio_neg_neg {n : ℕ} (ξ η : EuclideanSpace ℝ (Fin n)) :
    fiberStretchRatio (-ξ) (-η) = fiberStretchRatio ξ η := by
  rw [fiberStretchRatio_def, fiberStretchRatio_def,
    show -ξ + -η = -(ξ + η) from (neg_add ξ η).symm, norm_neg, norm_neg]

/-- Nonnegativity of the deformed-to-undeformed fiber stretch ratio. -/
theorem fiberStretchRatio_nonneg {n : ℕ} (ξ η : EuclideanSpace ℝ (Fin n)) :
    0 ≤ fiberStretchRatio ξ η := by
  rw [fiberStretchRatio_def]
  exact div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- For a nonzero reference bond $\xi \neq 0$, the bond stretch equals the fiber stretch ratio
minus $1$. -/
theorem bondStretch_eq_fiberStretchRatio_sub_one {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ξ ≠ 0) (η : EuclideanSpace ℝ (Fin n)) :
    bondStretch ξ η = fiberStretchRatio ξ η - 1 := by
  rw [bondStretch_def, fiberStretchRatio_def, sub_div, div_self (norm_ne_zero_iff.mpr hξ)]

/-- Unit direction vector $\mathbf{n}(\xi, \eta) = \|\xi + \eta\|^{-1} (\xi + \eta)$ along the
deformed bond $\xi + \eta$. -/
noncomputable def deformedBondDir {n : ℕ}
    (ξ η : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (‖ξ + η‖)⁻¹ • (ξ + η)

theorem deformedBondDir_def {n : ℕ} (ξ η : EuclideanSpace ℝ (Fin n)) :
    deformedBondDir ξ η = (‖ξ + η‖)⁻¹ • (ξ + η) := by rfl

/-- When the deformed bond vector $\xi + \eta$ is nonzero, `deformedBondDir ξ η` has unit Euclidean
norm. -/
@[simp, grind =]
theorem norm_deformedBondDir {n : ℕ} {ξ η : EuclideanSpace ℝ (Fin n)} (h : ξ + η ≠ 0) :
    ‖deformedBondDir ξ η‖ = 1 := by
  rw [deformedBondDir_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)

/-- Scaling `deformedBondDir ξ η` by the deformed bond length $\|\xi + \eta\|$ recovers $\xi + \eta$
for every pair $(\xi, \eta)$ (including when $\xi + \eta = 0$). -/
@[simp, grind =]
theorem norm_smul_deformedBondDir {n : ℕ} (ξ η : EuclideanSpace ℝ (Fin n)) :
    ‖ξ + η‖ • deformedBondDir ξ η = ξ + η := by
  by_cases h : ξ + η = 0
  · simp [deformedBondDir, h]
  · rw [deformedBondDir_def, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h), one_smul]

@[simp, grind =]
theorem deformedBondDir_neg_neg {n : ℕ} (ξ η : EuclideanSpace ℝ (Fin n)) :
    deformedBondDir (-ξ) (-η) = -deformedBondDir ξ η := by
  rw [deformedBondDir_def, deformedBondDir_def, show -ξ + -η = -(ξ + η) from (neg_add ξ η).symm,
    norm_neg, smul_neg]

/-- Equivariance of `deformedBondDir` under orthogonal transformations. -/
@[simp, grind =]
theorem map_deformedBondDir {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (ξ η : EuclideanSpace ℝ (Fin n)) :
    deformedBondDir (Q ξ) (Q η) = Q (deformedBondDir ξ η) := by
  rw [deformedBondDir_def, deformedBondDir_def, ← map_add, Q.norm_map, map_smul]

/-! ### 2. Nonlocal Force Operator, Cauchy Problem, and Mechanical Energy -/

/-- Bond-based peridynamic internal force density operator
$(\mathbf{K} u)(x) = \int_{\Omega_0 \cap \overline{B}_\delta(x)} f(x' - x, u(x') - u(x))\,dx'$. -/
noncomputable def peridynamicForceOp {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω₀ : Set (EuclideanSpace ℝ (Fin n))) (δ : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ∫ x' in Ω₀ ∩ Metric.closedBall x δ, f (x' - x) (u x' - u x)

theorem peridynamicForceOp_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω₀ : Set (EuclideanSpace ℝ (Fin n))) (δ : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    peridynamicForceOp f Ω₀ δ u x =
      ∫ x' in Ω₀ ∩ Metric.closedBall x δ, f (x' - x) (u x' - u x) := by rfl

@[simp, grind =]
theorem peridynamicForceOp_zero_kernel {n : ℕ}
    (Ω₀ : Set (EuclideanSpace ℝ (Fin n))) (δ : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    peridynamicForceOp 0 Ω₀ δ u x = 0 := by
  simp [peridynamicForceOp]

@[simp, grind =]
theorem peridynamicForceOp_empty {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (δ : ℝ) (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    peridynamicForceOp f ∅ δ u x = 0 := by
  simp [peridynamicForceOp]

/-- Invariance of `peridynamicForceOp` under spatially uniform rigid translations of the
displacement field. -/
theorem peridynamicForceOp_add_const {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω₀ : Set (EuclideanSpace ℝ (Fin n))) (δ : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c x : EuclideanSpace ℝ (Fin n)) :
    peridynamicForceOp f Ω₀ δ (fun y ↦ u y + c) x = peridynamicForceOp f Ω₀ δ u x := by
  simp only [peridynamicForceOp, add_sub_add_right_eq_sub]

/-- Total per-unit-volume force density $\mathbf{F}(x, t) = (\mathbf{K} u(\cdot, t))(x) + b(x, t)$
combining nonlocal internal bond forces and external body force density $b$. -/
noncomputable def totalForceDensity {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω₀ : Set (EuclideanSpace ℝ (Fin n))) (δ : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  peridynamicForceOp f Ω₀ δ (fun y ↦ u y t) x + b x t

theorem totalForceDensity_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω₀ : Set (EuclideanSpace ℝ (Fin n))) (δ : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    totalForceDensity f Ω₀ δ u b x t =
      peridynamicForceOp f Ω₀ δ (fun y ↦ u y t) x + b x t := by rfl

@[simp, grind =]
theorem totalForceDensity_zero_bodyForce {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω₀ : Set (EuclideanSpace ℝ (Fin n))) (δ : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    totalForceDensity f Ω₀ δ u 0 x t = peridynamicForceOp f Ω₀ δ (fun y ↦ u y t) x := by
  simp [totalForceDensity]

/-- Classical pointwise solution predicate for the Lagrangian bond-based peridynamic Cauchy problem
$\rho u_{tt}(x, t) = (\mathbf{K} u(\cdot, t))(x) + b(x, t)$ on $\Omega_0 \times (0, \infty)$ with
initial displacement $u_0$ and initial velocity $v_0$ at $t = 0$. -/
def IsClassicalPeridynamicSolution {n : ℕ} (ρ δ : ℝ)
    (Ω₀ : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (u₀ v₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ x ∈ Ω₀, ∀ t ≥ 0, DifferentiableAt ℝ (u x) t) ∧
    (∀ x ∈ Ω₀, ∀ t > 0, DifferentiableAt ℝ (deriv (u x)) t) ∧
    (∀ x ∈ Ω₀, ∀ t > 0, ρ • deriv (deriv (u x)) t = totalForceDensity f Ω₀ δ u b x t) ∧
    (∀ x ∈ Ω₀, u x 0 = u₀ x) ∧
    (∀ x ∈ Ω₀, deriv (u x) 0 = v₀ x)

theorem isClassicalPeridynamicSolution_iff {n : ℕ} (ρ δ : ℝ)
    (Ω₀ : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (u₀ v₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)) :
    IsClassicalPeridynamicSolution ρ δ Ω₀ f b u₀ v₀ u ↔
      (∀ x ∈ Ω₀, ∀ t ≥ 0, DifferentiableAt ℝ (u x) t) ∧
        (∀ x ∈ Ω₀, ∀ t > 0, DifferentiableAt ℝ (deriv (u x)) t) ∧
        (∀ x ∈ Ω₀, ∀ t > 0, ρ • deriv (deriv (u x)) t = totalForceDensity f Ω₀ δ u b x t) ∧
        (∀ x ∈ Ω₀, u x 0 = u₀ x) ∧
        (∀ x ∈ Ω₀, deriv (u x) 0 = v₀ x) := by rfl

/-- Time differentiability of the displacement `u x` at $t \ge 0$ for a classical peridynamic
solution. -/
theorem IsClassicalPeridynamicSolution.differentiableAt_disp {n : ℕ} {ρ δ : ℝ}
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {b : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {u₀ v₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hu : IsClassicalPeridynamicSolution ρ δ Ω₀ f b u₀ v₀ u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω₀) {t : ℝ} (ht : t ≥ 0) :
    DifferentiableAt ℝ (u x) t := by
  exact hu.1 x hx t ht

/-- Time differentiability of the velocity `deriv (u x)` at $t > 0$ for a classical peridynamic
solution. -/
theorem IsClassicalPeridynamicSolution.differentiableAt_vel {n : ℕ} {ρ δ : ℝ}
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {b : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {u₀ v₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hu : IsClassicalPeridynamicSolution ρ δ Ω₀ f b u₀ v₀ u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω₀) {t : ℝ} (ht : t > 0) :
    DifferentiableAt ℝ (deriv (u x)) t := by
  exact hu.2.1 x hx t ht

/-- Pointwise balance of linear momentum $\rho u_{tt}(x, t) = \mathbf{F}(x, t)$ at $x \in \Omega_0$
and $t > 0$ for a classical peridynamic solution. -/
theorem IsClassicalPeridynamicSolution.evolution_eq {n : ℕ} {ρ δ : ℝ}
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {b : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {u₀ v₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hu : IsClassicalPeridynamicSolution ρ δ Ω₀ f b u₀ v₀ u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω₀) {t : ℝ} (ht : t > 0) :
    ρ • deriv (deriv (u x)) t = totalForceDensity f Ω₀ δ u b x t := by
  exact hu.2.2.1 x hx t ht

/-- Initial displacement condition $u(x, 0) = u_0(x)$ at $x \in \Omega_0$ for a classical
peridynamic solution. -/
theorem IsClassicalPeridynamicSolution.init_disp {n : ℕ} {ρ δ : ℝ}
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {b : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {u₀ v₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hu : IsClassicalPeridynamicSolution ρ δ Ω₀ f b u₀ v₀ u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω₀) :
    u x 0 = u₀ x := by
  exact hu.2.2.2.1 x hx

/-- Initial velocity condition $\partial_t u(x, 0) = v_0(x)$ at $x \in \Omega_0$ for a classical
peridynamic solution. -/
theorem IsClassicalPeridynamicSolution.init_vel {n : ℕ} {ρ δ : ℝ}
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {b : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {u₀ v₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hu : IsClassicalPeridynamicSolution ρ δ Ω₀ f b u₀ v₀ u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω₀) :
    deriv (u x) 0 = v₀ x := by
  exact hu.2.2.2.2 x hx

/-- Kinetic energy $\frac{\rho}{2} \int_{\Omega_0} \|\partial_t u(x, t)\|^2\,dx$ of a peridynamic
body of constant mass density $\rho$. -/
noncomputable def kineticEnergy {n : ℕ} (ρ : ℝ)
    (Ω₀ : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  (ρ / 2) * ∫ x in Ω₀, ‖deriv (u x) t‖ ^ 2

theorem kineticEnergy_def {n : ℕ} (ρ : ℝ)
    (Ω₀ : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    kineticEnergy ρ Ω₀ u t = (ρ / 2) * ∫ x in Ω₀, ‖deriv (u x) t‖ ^ 2 := by rfl

@[simp, grind =]
theorem kineticEnergy_zero_density {n : ℕ}
    (Ω₀ : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    kineticEnergy 0 Ω₀ u t = 0 := by
  simp [kineticEnergy]

@[simp, grind =]
theorem kineticEnergy_empty {n : ℕ} (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    kineticEnergy ρ ∅ u t = 0 := by
  simp [kineticEnergy]

/-- Nonnegativity of `kineticEnergy` for nonnegative mass density $\rho \ge 0$. -/
theorem kineticEnergy_nonneg {n : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (Ω₀ : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    0 ≤ kineticEnergy ρ Ω₀ u t := by
  rw [kineticEnergy_def]
  exact mul_nonneg (div_nonneg hρ zero_le_two) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Nonlocal elastic potential energy
$\frac{1}{2} \int_{\Omega_0} \int_{\Omega_0 \cap \overline{B}_\delta(x)}
  \Phi(x' - x, u(x') - u(x))\,dx'\,dx$. -/
noncomputable def elasticPotentialEnergy {n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω₀ : Set (EuclideanSpace ℝ (Fin n))) (δ : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2) * ∫ x in Ω₀, ∫ x' in Ω₀ ∩ Metric.closedBall x δ, Φ (x' - x) (u x' - u x)

theorem elasticPotentialEnergy_def {n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω₀ : Set (EuclideanSpace ℝ (Fin n))) (δ : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    elasticPotentialEnergy Φ Ω₀ δ u =
      (1 / 2) * ∫ x in Ω₀, ∫ x' in Ω₀ ∩ Metric.closedBall x δ, Φ (x' - x) (u x' - u x) := by rfl

@[simp, grind =]
theorem elasticPotentialEnergy_zero_potential {n : ℕ}
    (Ω₀ : Set (EuclideanSpace ℝ (Fin n))) (δ : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    elasticPotentialEnergy 0 Ω₀ δ u = 0 := by
  simp [elasticPotentialEnergy]

@[simp, grind =]
theorem elasticPotentialEnergy_empty {n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (δ : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    elasticPotentialEnergy Φ ∅ δ u = 0 := by
  simp [elasticPotentialEnergy]

/-- Total mechanical energy $E[u](t) = K[u](t) + U[u(\cdot, t)]$ of a hyperelastic peridynamic
body. -/
noncomputable def peridynamicEnergy {n : ℕ} (ρ : ℝ)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω₀ : Set (EuclideanSpace ℝ (Fin n))) (δ : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  kineticEnergy ρ Ω₀ u t + elasticPotentialEnergy Φ Ω₀ δ (fun x ↦ u x t)

theorem peridynamicEnergy_def {n : ℕ} (ρ : ℝ)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω₀ : Set (EuclideanSpace ℝ (Fin n))) (δ : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    peridynamicEnergy ρ Φ Ω₀ δ u t =
      kineticEnergy ρ Ω₀ u t + elasticPotentialEnergy Φ Ω₀ δ (fun x ↦ u x t) := by rfl

@[simp, grind =]
theorem peridynamicEnergy_empty {n : ℕ} (ρ : ℝ)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (δ : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    peridynamicEnergy ρ Φ ∅ δ u t = 0 := by
  simp [peridynamicEnergy]

/-- Extended-nonnegative-real double Lebesgue integral
$\int_{\Omega_0}^- \int_{\Omega_0 \cap \overline{B}_\delta(x)}^-
  \Phi(x' - x, u(x') - u(x))\,dx'\,dx \in [0, \infty]$
capturing singular potential energy blow-up to $\top$ without Bochner integral totalization. -/
noncomputable def ennrealPotentialEnergy {n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (Ω₀ : Set (EuclideanSpace ℝ (Fin n))) (δ : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ∫⁻ x in Ω₀, ∫⁻ x' in Ω₀ ∩ Metric.closedBall x δ, Φ (x' - x) (u x' - u x)

theorem ennrealPotentialEnergy_def {n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (Ω₀ : Set (EuclideanSpace ℝ (Fin n))) (δ : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    ennrealPotentialEnergy Φ Ω₀ δ u =
      ∫⁻ x in Ω₀, ∫⁻ x' in Ω₀ ∩ Metric.closedBall x δ, Φ (x' - x) (u x' - u x) := by rfl

@[simp, grind =]
theorem ennrealPotentialEnergy_zero_potential {n : ℕ}
    (Ω₀ : Set (EuclideanSpace ℝ (Fin n))) (δ : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    ennrealPotentialEnergy 0 Ω₀ δ u = 0 := by
  simp [ennrealPotentialEnergy]

@[simp, grind =]
theorem ennrealPotentialEnergy_empty {n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (δ : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    ennrealPotentialEnergy Φ ∅ δ u = 0 := by
  simp [ennrealPotentialEnergy]

/-! ### 3. Physical Kernel Predicates and Linearization -/

/-- Newton's third law (*actio et reactio*) for a pairwise bond force kernel:
$f(-\xi, -\eta) = -f(\xi, \eta)$ for all $\xi, \eta$. -/
def IsActioReactio {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    Prop :=
  ∀ ξ η, f (-ξ) (-η) = -f ξ η

theorem isActioReactio_iff {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsActioReactio f ↔ ∀ ξ η, f (-ξ) (-η) = -f ξ η := by rfl

@[simp]
theorem isActioReactio_zero {n : ℕ} :
    IsActioReactio
      (0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) := by
  intro _ _
  simp

/-- Any kernel satisfying `IsActioReactio` vanishes at $(\xi, \eta) = (0, 0)$. -/
theorem IsActioReactio.apply_zero_zero {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : IsActioReactio f) : f 0 0 = 0 := by
  have h := hf 0 0
  simp only [neg_zero] at h
  ext i
  have hi := congr_arg (fun w : EuclideanSpace ℝ (Fin n) ↦ w i) h
  simp only [PiLp.neg_apply] at hi
  exact CharZero.eq_neg_self_iff.mp hi

/-- Collinearity of the pairwise bond force with the deformed bond vector $\xi + \eta$:
there exists a scalar response $\varphi(\xi, \eta)$ such that
$f(\xi, \eta) = \varphi(\xi, \eta) (\xi + \eta)$ for all $\xi, \eta$. -/
def IsCollinearWithDeformedBond {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    Prop :=
  ∃ φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ,
    ∀ ξ η, f ξ η = φ ξ η • (ξ + η)

theorem isCollinearWithDeformedBond_iff {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsCollinearWithDeformedBond f ↔
      ∃ φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ,
        ∀ ξ η, f ξ η = φ ξ η • (ξ + η) := by rfl

@[simp]
theorem isCollinearWithDeformedBond_zero {n : ℕ} :
    IsCollinearWithDeformedBond
      (0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) := by
  exact ⟨0, fun _ _ ↦ by simp⟩

/-- Any kernel collinear with the deformed bond vanishes when the deformed bond collapses
($\eta = -\xi$). -/
theorem IsCollinearWithDeformedBond.apply_neg_self {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : IsCollinearWithDeformedBond f) (ξ : EuclideanSpace ℝ (Fin n)) :
    f ξ (-ξ) = 0 := by
  rcases hf with ⟨φ, hφ⟩
  simp [hφ ξ (-ξ)]

/-- Three-dimensional Euclidean cross product $u \times v$ on `EuclideanSpace ℝ (Fin 3)`,
transporting `crossProduct` across `WithLp.equiv 2 (Fin 3 → ℝ)`. -/
def crossProduct3 (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    (crossProduct (WithLp.equiv 2 (Fin 3 → ℝ) u) (WithLp.equiv 2 (Fin 3 → ℝ) v))

theorem crossProduct3_def (u v : EuclideanSpace ℝ (Fin 3)) :
    crossProduct3 u v =
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        (crossProduct (WithLp.equiv 2 (Fin 3 → ℝ) u) (WithLp.equiv 2 (Fin 3 → ℝ) v)) := by rfl

@[simp, grind =]
theorem crossProduct3_apply_zero (u v : EuclideanSpace ℝ (Fin 3)) :
    crossProduct3 u v 0 = u 1 * v 2 - u 2 * v 1 := by rfl

@[simp, grind =]
theorem crossProduct3_apply_one (u v : EuclideanSpace ℝ (Fin 3)) :
    crossProduct3 u v 1 = u 2 * v 0 - u 0 * v 2 := by rfl

@[simp, grind =]
theorem crossProduct3_apply_two (u v : EuclideanSpace ℝ (Fin 3)) :
    crossProduct3 u v 2 = u 0 * v 1 - u 1 * v 0 := by rfl

@[simp, grind =]
theorem crossProduct3_self (u : EuclideanSpace ℝ (Fin 3)) :
    crossProduct3 u u = 0 := by
  ext i
  fin_cases i <;> simp [mul_comm]

@[simp, grind =]
theorem crossProduct3_zero_left (v : EuclideanSpace ℝ (Fin 3)) :
    crossProduct3 0 v = 0 := by
  ext i
  fin_cases i <;> simp

@[simp, grind =]
theorem crossProduct3_zero_right (u : EuclideanSpace ℝ (Fin 3)) :
    crossProduct3 u 0 = 0 := by
  ext i
  fin_cases i <;> simp

/-- Antisymmetry $u \times v = -(v \times u)$ of the 3D Euclidean cross product. -/
theorem crossProduct3_anticomm (u v : EuclideanSpace ℝ (Fin 3)) :
    crossProduct3 u v = -crossProduct3 v u := by
  ext i
  fin_cases i <;> simp [crossProduct3, cross_apply] <;> ring

/-- Left additivity of `crossProduct3`. -/
theorem crossProduct3_add_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 3)) :
    crossProduct3 (u₁ + u₂) v = crossProduct3 u₁ v + crossProduct3 u₂ v := by
  ext i
  fin_cases i <;> simp [crossProduct3]

/-- Right additivity of `crossProduct3`. -/
theorem crossProduct3_add_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    crossProduct3 u (v₁ + v₂) = crossProduct3 u v₁ + crossProduct3 u v₂ := by
  ext i
  fin_cases i <;> simp [crossProduct3]

@[simp, grind =]
theorem crossProduct3_smul_left (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    crossProduct3 (c • u) v = c • crossProduct3 u v := by
  ext i
  fin_cases i <;> simp [crossProduct3]

@[simp, grind =]
theorem crossProduct3_smul_right (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    crossProduct3 u (c • v) = c • crossProduct3 u v := by
  ext i
  fin_cases i <;> simp [crossProduct3]

@[simp, grind =]
theorem crossProduct3_neg_left (u v : EuclideanSpace ℝ (Fin 3)) :
    crossProduct3 (-u) v = -crossProduct3 u v := by
  simpa using crossProduct3_smul_left (-1) u v

@[simp, grind =]
theorem crossProduct3_neg_right (u v : EuclideanSpace ℝ (Fin 3)) :
    crossProduct3 u (-v) = -crossProduct3 u v := by
  simpa using crossProduct3_smul_right (-1) u v

@[simp, grind =]
theorem inner_crossProduct3_left (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, crossProduct3 u v⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, crossProduct3_apply_zero, crossProduct3_apply_one,
    crossProduct3_apply_two]
  ring

@[simp, grind =]
theorem inner_crossProduct3_right (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪v, crossProduct3 u v⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, crossProduct3_apply_zero, crossProduct3_apply_one,
    crossProduct3_apply_two]
  ring

/-- Lagrange's identity $\|u \times v\|^2 = \|u\|^2 \|v\|^2 - \langle u, v \rangle^2$ on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem norm_crossProduct3_sq (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖crossProduct3 u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
    crossProduct3_apply_zero, crossProduct3_apply_one, crossProduct3_apply_two]
  ring

/-- Local angular momentum conservation condition $(\xi + \eta) \times f(\xi, \eta) = 0$ for 3D
pairwise bond force kernels. -/
def IsAngularMomentumConserving3D
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    Prop :=
  ∀ ξ η, crossProduct3 (ξ + η) (f ξ η) = 0

theorem isAngularMomentumConserving3D_iff
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    IsAngularMomentumConserving3D f ↔ ∀ ξ η, crossProduct3 (ξ + η) (f ξ η) = 0 := by rfl

@[simp]
theorem isAngularMomentumConserving3D_zero :
    IsAngularMomentumConserving3D 0 := by
  intro _ _
  simp [crossProduct3_zero_right]

/-- Hyperelasticity of a pairwise bond force kernel $f$ with respect to a scalar micro-potential
$\Phi$: for every reference bond $\xi$ and relative displacement $\eta$,
$f(\xi, \eta) = \nabla_\eta \Phi(\xi, \eta)$. -/
def IsHyperelasticWith {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ ξ η, HasGradientAt (Φ ξ) (f ξ η) η

theorem isHyperelasticWith_iff {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsHyperelasticWith f Φ ↔ ∀ ξ η, HasGradientAt (Φ ξ) (f ξ η) η := by rfl

/-- Existence of a scalar micro-potential $\Phi$ making a pairwise bond force kernel $f$
hyperelastic. -/
def IsHyperelasticKernel {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    Prop :=
  ∃ Φ, IsHyperelasticWith f Φ

theorem isHyperelasticKernel_iff {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsHyperelasticKernel f ↔ ∃ Φ, IsHyperelasticWith f Φ := by rfl

/-- Any pairwise force kernel hyperelastic with respect to a given potential $\Phi$ satisfies
`IsHyperelasticKernel`. -/
theorem IsHyperelasticWith.isHyperelasticKernel {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsHyperelasticWith f Φ) : IsHyperelasticKernel f := by
  exact ⟨Φ, h⟩

/-- Isotropy (orthogonal equivariance) of a pairwise bond force kernel:
$f(Q\xi, Q\eta) = Q f(\xi, \eta)$ for every linear isometry equivalence $Q$ of
`EuclideanSpace ℝ (Fin n)`. -/
def IsIsotropicKernel {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    Prop :=
  ∀ (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (ξ η : EuclideanSpace ℝ (Fin n)), f (Q ξ) (Q η) = Q (f ξ η)

theorem isIsotropicKernel_iff {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsIsotropicKernel f ↔
      ∀ (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
        (ξ η : EuclideanSpace ℝ (Fin n)), f (Q ξ) (Q η) = Q (f ξ η) := by rfl

@[simp]
theorem isIsotropicKernel_zero {n : ℕ} :
    IsIsotropicKernel
      (0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) := by
  intro _ _ _
  simp

/-- Symmetric rank-one continuous linear operator $\xi \otimes \xi$ sending $\eta$ to
$\langle \xi, \eta \rangle \xi$. -/
noncomputable def rankOneSymm {n : ℕ}
    (ξ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) ξ).smulRight ξ

theorem rankOneSymm_def {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) :
    rankOneSymm ξ =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) ξ).smulRight ξ := by rfl

@[simp, grind =]
theorem rankOneSymm_apply {n : ℕ} (ξ η : EuclideanSpace ℝ (Fin n)) :
    rankOneSymm ξ η = ⟪ξ, η⟫_ℝ • ξ := by rfl

@[simp, grind =]
theorem rankOneSymm_zero {n : ℕ} :
    rankOneSymm (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  ext η i
  simp [rankOneSymm_apply]

@[simp, grind =]
theorem rankOneSymm_neg {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) :
    rankOneSymm (-ξ) = rankOneSymm ξ := by
  ext η i
  simp [rankOneSymm_apply]

/-- Inner product identity $\langle (\xi \otimes \xi) u, v \rangle =
\langle \xi, u \rangle \langle \xi, v \rangle$, witnessing symmetry of `rankOneSymm ξ`. -/
theorem inner_rankOneSymm_left {n : ℕ} (ξ u v : EuclideanSpace ℝ (Fin n)) :
    ⟪rankOneSymm ξ u, v⟫_ℝ = ⟪ξ, u⟫_ℝ * ⟪ξ, v⟫_ℝ := by
  rw [rankOneSymm_apply, real_inner_smul_left]

/-- Second-order micro-modulus tensor $\mathbf{C}(\xi) = D_\eta f(\xi, 0)$ obtained by
differentiating the pairwise force kernel with respect to relative displacement at $\eta = 0$. -/
noncomputable def microModulusTensor {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  fderiv ℝ (f ξ) 0

theorem microModulusTensor_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    microModulusTensor f ξ = fderiv ℝ (f ξ) 0 := by rfl

theorem microModulusTensor_apply {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ξ η : EuclideanSpace ℝ (Fin n)) :
    microModulusTensor f ξ η = fderiv ℝ (f ξ) 0 η := by rfl

@[simp, grind =]
theorem microModulusTensor_zero {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) :
    microModulusTensor 0 ξ = 0 := by
  simp [microModulusTensor]

/-- First-order linearized bond force kernel $f_{\mathrm{lin}}(\xi, \eta) = f(\xi, 0) +
\mathbf{C}(\xi)\eta$ around $\eta = 0$. -/
noncomputable def linearizedKernel {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ξ η : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  f ξ 0 + microModulusTensor f ξ η

theorem linearizedKernel_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ξ η : EuclideanSpace ℝ (Fin n)) :
    linearizedKernel f ξ η = f ξ 0 + microModulusTensor f ξ η := by rfl

@[simp, grind =]
theorem linearizedKernel_zero_right {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    linearizedKernel f ξ 0 = f ξ 0 := by
  simp [linearizedKernel]

@[simp, grind =]
theorem linearizedKernel_zero_kernel {n : ℕ} (ξ η : EuclideanSpace ℝ (Fin n)) :
    linearizedKernel 0 ξ η = 0 := by
  simp [linearizedKernel]

/-! ### 4. Constitutive Kernels, Potentials, and Micro-Modulus Profiles -/

/-- Elastic micro-potential $\Phi(\xi, \eta) = \frac{c}{2}(\|\xi + \eta\| - \|\xi\|)^2$ of the
unbroken anti-plane shear bond model. -/
noncomputable def antiPlaneShearPotential {n : ℕ} (c : ℝ)
    (ξ η : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (c / 2) * (‖ξ + η‖ - ‖ξ‖) ^ 2

theorem antiPlaneShearPotential_def {n : ℕ} (c : ℝ) (ξ η : EuclideanSpace ℝ (Fin n)) :
    antiPlaneShearPotential c ξ η = (c / 2) * (‖ξ + η‖ - ‖ξ‖) ^ 2 := by rfl

@[simp, grind =]
theorem antiPlaneShearPotential_zero_right {n : ℕ} (c : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    antiPlaneShearPotential c ξ 0 = 0 := by
  simp [antiPlaneShearPotential]

@[simp, grind =]
theorem antiPlaneShearPotential_neg_neg {n : ℕ} (c : ℝ) (ξ η : EuclideanSpace ℝ (Fin n)) :
    antiPlaneShearPotential c (-ξ) (-η) = antiPlaneShearPotential c ξ η := by
  rw [antiPlaneShearPotential_def, antiPlaneShearPotential_def,
    show -ξ + -η = -(ξ + η) from (neg_add ξ η).symm, norm_neg, norm_neg]

/-- Anti-plane shear pairwise force kernel with bond-extension threshold $u_*$ and horizon cutoff
$\delta$. -/
noncomputable def antiPlaneShearKernel {n : ℕ} (c uStar δ : ℝ)
    (ξ η : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  if ‖ξ + η‖ - ‖ξ‖ ≤ uStar ∧ ‖ξ‖ ≤ δ then
    c • ((‖ξ + η‖ - ‖ξ‖) • deformedBondDir ξ η)
  else 0

theorem antiPlaneShearKernel_def {n : ℕ} (c uStar δ : ℝ)
    (ξ η : EuclideanSpace ℝ (Fin n)) :
    antiPlaneShearKernel c uStar δ ξ η =
      if ‖ξ + η‖ - ‖ξ‖ ≤ uStar ∧ ‖ξ‖ ≤ δ then
        c • ((‖ξ + η‖ - ‖ξ‖) • deformedBondDir ξ η)
      else 0 := by rfl

/-- Unbroken anti-plane shear pairwise force kernel $c (\|\xi + \eta\| - \|\xi\|) \mathbf{n}$. -/
noncomputable def antiPlaneUnbrokenKernel {n : ℕ} (c : ℝ)
    (ξ η : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (c * (‖ξ + η‖ - ‖ξ‖)) • deformedBondDir ξ η

theorem antiPlaneUnbrokenKernel_def {n : ℕ} (c : ℝ)
    (ξ η : EuclideanSpace ℝ (Fin n)) :
    antiPlaneUnbrokenKernel c ξ η = (c * (‖ξ + η‖ - ‖ξ‖)) • deformedBondDir ξ η := by rfl

@[simp, grind =]
theorem antiPlaneUnbrokenKernel_zero_right {n : ℕ} (c : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    antiPlaneUnbrokenKernel c ξ 0 = 0 := by
  simp [antiPlaneUnbrokenKernel]

@[simp, grind =]
theorem antiPlaneUnbrokenKernel_neg_neg {n : ℕ} (c : ℝ) (ξ η : EuclideanSpace ℝ (Fin n)) :
    antiPlaneUnbrokenKernel c (-ξ) (-η) = -antiPlaneUnbrokenKernel c ξ η := by
  rw [antiPlaneUnbrokenKernel_def, antiPlaneUnbrokenKernel_def, deformedBondDir_neg_neg,
    show -ξ + -η = -(ξ + η) from (neg_add ξ η).symm, norm_neg, norm_neg, smul_neg]

/-- Below the fracture extension threshold $u_*$ and inside the horizon $\delta$,
`antiPlaneShearKernel` agrees with `antiPlaneUnbrokenKernel`. -/
theorem antiPlaneShearKernel_of_le {n : ℕ} (c uStar δ : ℝ)
    {ξ η : EuclideanSpace ℝ (Fin n)} (hu : ‖ξ + η‖ - ‖ξ‖ ≤ uStar) (hδ : ‖ξ‖ ≤ δ) :
    antiPlaneShearKernel c uStar δ ξ η = antiPlaneUnbrokenKernel c ξ η := by
  rw [antiPlaneShearKernel_def, antiPlaneUnbrokenKernel_def]
  simp only [hu, hδ, and_self, ↓reduceIte, mul_smul]

/-- Above the threshold $u_*$ or outside the horizon $\delta$, `antiPlaneShearKernel` vanishes. -/
theorem antiPlaneShearKernel_of_not_le {n : ℕ} (c uStar δ : ℝ)
    {ξ η : EuclideanSpace ℝ (Fin n)} (h : ¬ (‖ξ + η‖ - ‖ξ‖ ≤ uStar ∧ ‖ξ‖ ≤ δ)) :
    antiPlaneShearKernel c uStar δ ξ η = 0 := by
  rw [antiPlaneShearKernel_def]
  split_ifs
  rfl

/-- Isotropic quartic micro-potential $\Phi(\xi, \eta) = \alpha(\|\xi\|)(\|\xi + \eta\|^2 -
\|\xi\|^2)^2$. -/
noncomputable def quarticBondPotential {n : ℕ} (α : ℝ → ℝ)
    (ξ η : EuclideanSpace ℝ (Fin n)) : ℝ :=
  α ‖ξ‖ * (‖ξ + η‖ ^ 2 - ‖ξ‖ ^ 2) ^ 2

theorem quarticBondPotential_def {n : ℕ} (α : ℝ → ℝ) (ξ η : EuclideanSpace ℝ (Fin n)) :
    quarticBondPotential α ξ η = α ‖ξ‖ * (‖ξ + η‖ ^ 2 - ‖ξ‖ ^ 2) ^ 2 := by rfl

@[simp, grind =]
theorem quarticBondPotential_zero_right {n : ℕ} (α : ℝ → ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    quarticBondPotential α ξ 0 = 0 := by
  simp [quarticBondPotential]

@[simp, grind =]
theorem quarticBondPotential_neg_neg {n : ℕ} (α : ℝ → ℝ) (ξ η : EuclideanSpace ℝ (Fin n)) :
    quarticBondPotential α (-ξ) (-η) = quarticBondPotential α ξ η := by
  rw [quarticBondPotential_def, quarticBondPotential_def,
    show -ξ + -η = -(ξ + η) from (neg_add ξ η).symm, norm_neg, norm_neg]

/-- Cubic pairwise force kernel $f(\xi, \eta) = a(\|\xi\|)(\|\xi + \eta\|^2 - \|\xi\|^2)(\xi +
\eta)$ associated with the quartic bond potential. -/
noncomputable def quarticBondKernel {n : ℕ} (a : ℝ → ℝ)
    (ξ η : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (a ‖ξ‖ * (‖ξ + η‖ ^ 2 - ‖ξ‖ ^ 2)) • (ξ + η)

theorem quarticBondKernel_def {n : ℕ} (a : ℝ → ℝ) (ξ η : EuclideanSpace ℝ (Fin n)) :
    quarticBondKernel a ξ η = (a ‖ξ‖ * (‖ξ + η‖ ^ 2 - ‖ξ‖ ^ 2)) • (ξ + η) := by rfl

@[simp, grind =]
theorem quarticBondKernel_zero_right {n : ℕ} (a : ℝ → ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    quarticBondKernel a ξ 0 = 0 := by
  simp [quarticBondKernel]

@[simp, grind =]
theorem quarticBondKernel_neg_neg {n : ℕ} (a : ℝ → ℝ) (ξ η : EuclideanSpace ℝ (Fin n)) :
    quarticBondKernel a (-ξ) (-η) = -quarticBondKernel a ξ η := by
  rw [quarticBondKernel_def, quarticBondKernel_def,
    show -ξ + -η = -(ξ + η) from (neg_add ξ η).symm, norm_neg, norm_neg, smul_neg]

/-- History-dependent bond-breaking damage indicator $\mu(s_{\mathrm{hist}}, s_0, t) \in \{0, 1\}$,
equal to $1$ if the bond stretch history stays strictly below the critical stretch $s_0$ on
$[0, t]$ and $0$ once $s_0$ has been reached or exceeded. -/
noncomputable def pmbDamage (sHist : ℝ → ℝ) (s₀ t : ℝ) : ℝ := by
  classical
  exact if ∀ t' ∈ Set.Icc 0 t, sHist t' < s₀ then 1 else 0

theorem pmbDamage_def (sHist : ℝ → ℝ) (s₀ t : ℝ)
    [Decidable (∀ t' ∈ Set.Icc 0 t, sHist t' < s₀)] :
    pmbDamage sHist s₀ t = if ∀ t' ∈ Set.Icc 0 t, sHist t' < s₀ then 1 else 0 := by
  unfold pmbDamage
  congr

/-- When the bond stretch stays strictly below $s_0$ throughout $[0, t]$, the bond remains intact
(`pmbDamage = 1`). -/
theorem pmbDamage_of_forall_lt {sHist : ℝ → ℝ} {s₀ t : ℝ}
    (h : ∀ t' ∈ Set.Icc 0 t, sHist t' < s₀) :
    pmbDamage sHist s₀ t = 1 := by
  classical
  rw [pmbDamage_def]
  split_ifs
  rfl

/-- Once the bond stretch reaches or exceeds $s_0$ at some time $t' \in [0, t]$, the bond is broken
(`pmbDamage = 0`). -/
theorem pmbDamage_of_exists_ge {sHist : ℝ → ℝ} {s₀ t : ℝ}
    (h : ∃ t' ∈ Set.Icc 0 t, s₀ ≤ sHist t') :
    pmbDamage sHist s₀ t = 0 := by
  classical
  rw [pmbDamage_def]
  split_ifs with h'
  · rcases h with ⟨t', ht', hs⟩
    exact absurd (h' t' ht') (not_lt_of_ge hs)
  · rfl

/-- Irreversibility of bond breakage: if `pmbDamage sHist s₀ t₁ = 0` and $t_1 \le t_2$, then
`pmbDamage sHist s₀ t₂ = 0`. -/
theorem pmbDamage_eq_zero_of_le {sHist : ℝ → ℝ} {s₀ t₁ t₂ : ℝ}
    (h0 : pmbDamage sHist s₀ t₁ = 0) (hle : t₁ ≤ t₂) :
    pmbDamage sHist s₀ t₂ = 0 := by
  classical
  rw [pmbDamage_def] at h0 ⊢
  split_ifs at h0 with h1
  · exact absurd h0 one_ne_zero
  · split_ifs with h2
    · exact absurd (fun t' ht' ↦ h2 t' ⟨ht'.1, ht'.2.trans hle⟩) h1
    · rfl

/-- Three-dimensional prototype micro-elastic brittle (PMB) micro-modulus constant
$c = 18 k / (\pi \delta^4)$ calibrated to bulk modulus $k$ and horizon radius $\delta$. -/
noncomputable def pmbMicroModulusConst (k δ : ℝ) : ℝ :=
  18 * k / (Real.pi * δ ^ 4)

theorem pmbMicroModulusConst_def (k δ : ℝ) :
    pmbMicroModulusConst k δ = 18 * k / (Real.pi * δ ^ 4) := by rfl

/-- Zero bulk modulus yields zero PMB micro-modulus constant for $\delta > 0$. -/
theorem pmbMicroModulusConst_zero_left {δ : ℝ} (hδ : 0 < δ) :
    pmbMicroModulusConst 0 δ = 0 := by
  have hden : Real.pi * δ ^ 4 ≠ 0 := (mul_pos Real.pi_pos (pow_pos hδ 4)).ne'
  exact (mul_eq_zero.mp (by rw [pmbMicroModulusConst_def, div_mul_cancel₀ _ hden,
    mul_zero])).resolve_right hden

/-- Positivity of `pmbMicroModulusConst k δ` for positive bulk modulus $k > 0$ and horizon radius
$\delta > 0$. -/
theorem pmbMicroModulusConst_pos {k δ : ℝ} (hk : 0 < k) (hδ : 0 < δ) :
    0 < pmbMicroModulusConst k δ := by
  rw [pmbMicroModulusConst_def]
  exact div_pos (mul_pos (by norm_num) hk) (mul_pos Real.pi_pos (pow_pos hδ 4))

/-- Unbroken prototype micro-elastic brittle (PMB) bond potential
$\Phi(\xi, \eta) = c(\xi, \delta) \frac{(\|\xi + \eta\| - \|\xi\|)^2}{2 \|\xi\|}$. -/
noncomputable def pmbUnbrokenPotential {n : ℕ}
    (c : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (δ : ℝ)
    (ξ η : EuclideanSpace ℝ (Fin n)) : ℝ :=
  c ξ δ * ((‖ξ + η‖ - ‖ξ‖) ^ 2 / (2 * ‖ξ‖))

theorem pmbUnbrokenPotential_def {n : ℕ}
    (c : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (δ : ℝ)
    (ξ η : EuclideanSpace ℝ (Fin n)) :
    pmbUnbrokenPotential c δ ξ η = c ξ δ * ((‖ξ + η‖ - ‖ξ‖) ^ 2 / (2 * ‖ξ‖)) := by rfl

/-- For any nonzero reference bond $\xi \neq 0$, `pmbUnbrokenPotential c δ ξ 0 = 0`. -/
theorem pmbUnbrokenPotential_zero_right {n : ℕ}
    (c : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (δ : ℝ)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    pmbUnbrokenPotential c δ ξ 0 = 0 := by
  have hden : 2 * ‖ξ‖ ≠ 0 := mul_ne_zero two_ne_zero (norm_ne_zero_iff.mpr hξ)
  rw [pmbUnbrokenPotential_def]
  exact mul_eq_zero_of_right _ ((mul_eq_zero.mp (by rw [div_mul_cancel₀ _ hden, add_zero, sub_self,
    zero_pow two_ne_zero])).resolve_right hden)

/-- Generalized prototype micro-elastic brittle (PMB) pairwise force kernel
$f(\xi, \eta) = c(\xi, \delta) s(\xi, \eta) \mu \mathbf{n}(\xi, \eta)$. -/
noncomputable def pmbKernel {n : ℕ}
    (c : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (δ : ℝ) (μ : ℝ)
    (ξ η : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (c ξ δ * bondStretch ξ η * μ) • deformedBondDir ξ η

theorem pmbKernel_def {n : ℕ}
    (c : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (δ : ℝ) (μ : ℝ)
    (ξ η : EuclideanSpace ℝ (Fin n)) :
    pmbKernel c δ μ ξ η = (c ξ δ * bondStretch ξ η * μ) • deformedBondDir ξ η := by rfl

/-- For any nonzero reference bond $\xi \neq 0$, `pmbKernel c δ μ ξ 0 = 0`. -/
theorem pmbKernel_zero_right {n : ℕ}
    (c : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (δ μ : ℝ)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    pmbKernel c δ μ ξ 0 = 0 := by
  rw [pmbKernel_def, bondStretch_zero_right hξ, mul_zero, zero_mul, zero_smul]

@[simp, grind =]
theorem pmbKernel_zero_damage {n : ℕ}
    (c : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (δ : ℝ) (ξ η : EuclideanSpace ℝ (Fin n)) :
    pmbKernel c δ 0 ξ η = 0 := by
  simp [pmbKernel]

/-- Cylindrical (step-indicator) micro-modulus shape function $\mathbf{1}_{\{\|\xi\| \le \delta\}}$.
-/
noncomputable def cylindricalModulus {n : ℕ} (δ : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if ‖ξ‖ ≤ δ then 1 else 0

theorem cylindricalModulus_def {n : ℕ} (δ : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    cylindricalModulus δ ξ = if ‖ξ‖ ≤ δ then 1 else 0 := by rfl

/-- Inside the horizon $\|\xi\| \le \delta$, `cylindricalModulus δ ξ` equals $1$. -/
theorem cylindricalModulus_of_le {n : ℕ} {δ : ℝ} {ξ : EuclideanSpace ℝ (Fin n)} (h : ‖ξ‖ ≤ δ) :
    cylindricalModulus δ ξ = 1 := by
  simp [cylindricalModulus, h]

/-- Outside the horizon $\|\xi\| > \delta$, `cylindricalModulus δ ξ` vanishes. -/
theorem cylindricalModulus_of_gt {n : ℕ} {δ : ℝ} {ξ : EuclideanSpace ℝ (Fin n)} (h : δ < ‖ξ‖) :
    cylindricalModulus δ ξ = 0 := by
  simp [cylindricalModulus, not_le_of_gt h]

@[simp, grind =]
theorem cylindricalModulus_neg {n : ℕ} (δ : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    cylindricalModulus δ (-ξ) = cylindricalModulus δ ξ := by
  simp [cylindricalModulus]

/-- Triangular (conical) micro-modulus shape function $(1 - \|\xi\| / \delta)
\mathbf{1}_{\{\|\xi\| \le \delta\}}$. -/
noncomputable def triangularModulus {n : ℕ} (δ : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if ‖ξ‖ ≤ δ then 1 - ‖ξ‖ / δ else 0

theorem triangularModulus_def {n : ℕ} (δ : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    triangularModulus δ ξ = if ‖ξ‖ ≤ δ then 1 - ‖ξ‖ / δ else 0 := by rfl

/-- Inside the horizon $\|\xi\| \le \delta$, `triangularModulus δ ξ` equals
$1 - \|\xi\| / \delta$. -/
theorem triangularModulus_of_le {n : ℕ} {δ : ℝ} {ξ : EuclideanSpace ℝ (Fin n)} (h : ‖ξ‖ ≤ δ) :
    triangularModulus δ ξ = 1 - ‖ξ‖ / δ := by
  simp [triangularModulus, h]

/-- Outside the horizon $\|\xi\| > \delta$, `triangularModulus δ ξ` vanishes. -/
theorem triangularModulus_of_gt {n : ℕ} {δ : ℝ} {ξ : EuclideanSpace ℝ (Fin n)} (h : δ < ‖ξ‖) :
    triangularModulus δ ξ = 0 := by
  simp [triangularModulus, not_le_of_gt h]

@[simp, grind =]
theorem triangularModulus_neg {n : ℕ} (δ : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    triangularModulus δ (-ξ) = triangularModulus δ ξ := by
  simp [triangularModulus]

/-- Normal (Gaussian) micro-modulus shape function $\exp(-(\|\xi\| / \delta)^2)
\mathbf{1}_{\{\|\xi\| \le \delta\}}$. -/
noncomputable def normalModulus {n : ℕ} (δ : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if ‖ξ‖ ≤ δ then Real.exp (-(‖ξ‖ / δ) ^ 2) else 0

theorem normalModulus_def {n : ℕ} (δ : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    normalModulus δ ξ = if ‖ξ‖ ≤ δ then Real.exp (-(‖ξ‖ / δ) ^ 2) else 0 := by rfl

/-- Inside the horizon $\|\xi\| \le \delta$, `normalModulus δ ξ` equals
$\exp(-(\|\xi\| / \delta)^2)$. -/
theorem normalModulus_of_le {n : ℕ} {δ : ℝ} {ξ : EuclideanSpace ℝ (Fin n)} (h : ‖ξ‖ ≤ δ) :
    normalModulus δ ξ = Real.exp (-(‖ξ‖ / δ) ^ 2) := by
  simp [normalModulus, h]

/-- Outside the horizon $\|\xi\| > \delta$, `normalModulus δ ξ` vanishes. -/
theorem normalModulus_of_gt {n : ℕ} {δ : ℝ} {ξ : EuclideanSpace ℝ (Fin n)} (h : δ < ‖ξ‖) :
    normalModulus δ ξ = 0 := by
  simp [normalModulus, not_le_of_gt h]

@[simp, grind =]
theorem normalModulus_neg {n : ℕ} (δ : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    normalModulus δ (-ξ) = normalModulus δ ξ := by
  simp [normalModulus]

/-- Quartic polynomial micro-modulus shape function $(1 - (\|\xi\| / \delta)^2)^2
\mathbf{1}_{\{\|\xi\| \le \delta\}}$. -/
noncomputable def quarticModulus {n : ℕ} (δ : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if ‖ξ‖ ≤ δ then (1 - (‖ξ‖ / δ) ^ 2) ^ 2 else 0

theorem quarticModulus_def {n : ℕ} (δ : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    quarticModulus δ ξ = if ‖ξ‖ ≤ δ then (1 - (‖ξ‖ / δ) ^ 2) ^ 2 else 0 := by rfl

/-- Inside the horizon $\|\xi\| \le \delta$, `quarticModulus δ ξ` equals
$(1 - (\|\xi\| / \delta)^2)^2$. -/
theorem quarticModulus_of_le {n : ℕ} {δ : ℝ} {ξ : EuclideanSpace ℝ (Fin n)} (h : ‖ξ‖ ≤ δ) :
    quarticModulus δ ξ = (1 - (‖ξ‖ / δ) ^ 2) ^ 2 := by
  simp [quarticModulus, h]

/-- Outside the horizon $\|\xi\| > \delta$, `quarticModulus δ ξ` vanishes. -/
theorem quarticModulus_of_gt {n : ℕ} {δ : ℝ} {ξ : EuclideanSpace ℝ (Fin n)} (h : δ < ‖ξ‖) :
    quarticModulus δ ξ = 0 := by
  simp [quarticModulus, not_le_of_gt h]

@[simp, grind =]
theorem quarticModulus_neg {n : ℕ} (δ : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    quarticModulus δ (-ξ) = quarticModulus δ ξ := by
  simp [quarticModulus]

/-- Blatz–Ko rubbery membrane pairwise force kernel
$f(\xi, \eta) = \frac{2c}{\|\xi\|}\left(\frac{\|\xi + \eta\|}{\|\xi\|} -
\left(\frac{\|\xi + \eta\|}{\|\xi\|}\right)^{-3}\right) g(\|\xi\|) \mu \mathbf{n}(\xi, \eta)$. -/
noncomputable def blatzKoKernel {n : ℕ} (c : ℝ) (g : ℝ → ℝ) (μ : ℝ)
    (ξ η : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ((2 * c / ‖ξ‖) * (‖ξ + η‖ / ‖ξ‖ - (‖ξ + η‖ / ‖ξ‖) ^ (-3 : ℤ)) * g ‖ξ‖ * μ) •
    deformedBondDir ξ η

theorem blatzKoKernel_def {n : ℕ} (c : ℝ) (g : ℝ → ℝ) (μ : ℝ)
    (ξ η : EuclideanSpace ℝ (Fin n)) :
    blatzKoKernel c g μ ξ η =
      ((2 * c / ‖ξ‖) * (‖ξ + η‖ / ‖ξ‖ - (‖ξ + η‖ / ‖ξ‖) ^ (-3 : ℤ)) * g ‖ξ‖ * μ) •
        deformedBondDir ξ η := by rfl

/-- For any nonzero reference bond $\xi \neq 0$, `blatzKoKernel c g μ ξ 0 = 0`. -/
theorem blatzKoKernel_zero_right {n : ℕ} (c : ℝ) (g : ℝ → ℝ) (μ : ℝ)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    blatzKoKernel c g μ ξ 0 = 0 := by
  have h1 : ‖ξ‖ / ‖ξ‖ = 1 := div_self (norm_ne_zero_iff.mpr hξ)
  simp [blatzKoKernel, h1]

@[simp, grind =]
theorem blatzKoKernel_neg_neg {n : ℕ} (c : ℝ) (g : ℝ → ℝ) (μ : ℝ)
    (ξ η : EuclideanSpace ℝ (Fin n)) :
    blatzKoKernel c g μ (-ξ) (-η) = -blatzKoKernel c g μ ξ η := by
  rw [blatzKoKernel_def, blatzKoKernel_def, deformedBondDir_neg_neg,
    show -ξ + -η = -(ξ + η) from (neg_add ξ η).symm, norm_neg, norm_neg, smul_neg]

/-- Nanofiber pairwise force kernel combining Blatz–Ko elastic bond response with Lennard-Jones
(12-6 force-derivative 13-7) van der Waals long-range interactions. -/
noncomputable def vanDerWaalsNanofiberKernel {n : ℕ} (c α β δ : ℝ) (g : ℝ → ℝ) (μ : ℝ)
    (ξ η : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (((2 * c / ‖ξ‖) * (‖ξ + η‖ / ‖ξ‖ - (‖ξ + η‖ / ‖ξ‖) ^ (-3 : ℤ)) * g ‖ξ‖ * μ -
    (12 * α / δ) * (δ / ‖ξ + η‖) ^ 13 +
    (6 * β / δ) * (δ / ‖ξ + η‖) ^ 7)) • deformedBondDir ξ η

theorem vanDerWaalsNanofiberKernel_def {n : ℕ} (c α β δ : ℝ) (g : ℝ → ℝ) (μ : ℝ)
    (ξ η : EuclideanSpace ℝ (Fin n)) :
    vanDerWaalsNanofiberKernel c α β δ g μ ξ η =
      (((2 * c / ‖ξ‖) * (‖ξ + η‖ / ‖ξ‖ - (‖ξ + η‖ / ‖ξ‖) ^ (-3 : ℤ)) * g ‖ξ‖ * μ -
        (12 * α / δ) * (δ / ‖ξ + η‖) ^ 13 +
        (6 * β / δ) * (δ / ‖ξ + η‖) ^ 7)) • deformedBondDir ξ η := by rfl

/-- When the van der Waals interaction parameters vanish ($\alpha = \beta = 0$),
`vanDerWaalsNanofiberKernel` reduces to `blatzKoKernel`. -/
@[simp, grind =]
theorem vanDerWaalsNanofiberKernel_zero_vdW {n : ℕ} (c δ : ℝ) (g : ℝ → ℝ) (μ : ℝ)
    (ξ η : EuclideanSpace ℝ (Fin n)) :
    vanDerWaalsNanofiberKernel c 0 0 δ g μ ξ η = blatzKoKernel c g μ ξ η := by
  simp [vanDerWaalsNanofiberKernel, blatzKoKernel]

@[simp, grind =]
theorem vanDerWaalsNanofiberKernel_neg_neg {n : ℕ} (c α β δ : ℝ) (g : ℝ → ℝ) (μ : ℝ)
    (ξ η : EuclideanSpace ℝ (Fin n)) :
    vanDerWaalsNanofiberKernel c α β δ g μ (-ξ) (-η) =
      -vanDerWaalsNanofiberKernel c α β δ g μ ξ η := by
  rw [vanDerWaalsNanofiberKernel_def, vanDerWaalsNanofiberKernel_def, deformedBondDir_neg_neg,
    show -ξ + -η = -(ξ + η) from (neg_add ξ η).symm, norm_neg, norm_neg, smul_neg]

/-- Constructive elastic-rod micro-potential
$\Phi(\xi, \eta) = c(\xi, \delta) \frac{(\|\xi + \eta\| - \|\xi\|)^2}{2 \|\xi\|^2}$. -/
noncomputable def constructiveRodPotential {n : ℕ}
    (c : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (δ : ℝ)
    (ξ η : EuclideanSpace ℝ (Fin n)) : ℝ :=
  c ξ δ * ((‖ξ + η‖ - ‖ξ‖) ^ 2 / (2 * ‖ξ‖ ^ 2))

theorem constructiveRodPotential_def {n : ℕ}
    (c : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (δ : ℝ)
    (ξ η : EuclideanSpace ℝ (Fin n)) :
    constructiveRodPotential c δ ξ η = c ξ δ * ((‖ξ + η‖ - ‖ξ‖) ^ 2 / (2 * ‖ξ‖ ^ 2)) := by rfl

/-- For any nonzero reference bond $\xi \neq 0$, `constructiveRodPotential c δ ξ 0 = 0`. -/
theorem constructiveRodPotential_zero_right {n : ℕ}
    (c : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (δ : ℝ)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    constructiveRodPotential c δ ξ 0 = 0 := by
  have hden : 2 * ‖ξ‖ ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ))
  rw [constructiveRodPotential_def]
  exact mul_eq_zero_of_right _ ((mul_eq_zero.mp (by rw [div_mul_cancel₀ _ hden, add_zero, sub_self,
    zero_pow two_ne_zero])).resolve_right hden)

/-- Constructive elastic-rod pairwise force kernel
$f(\xi, \eta) = c(\xi, \delta) \frac{\|\xi + \eta\| - \|\xi\|}{\|\xi\|^2} \mathbf{n}(\xi, \eta)$. -/
noncomputable def constructiveRodKernel {n : ℕ}
    (c : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (δ : ℝ)
    (ξ η : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (c ξ δ * ((‖ξ + η‖ - ‖ξ‖) / ‖ξ‖ ^ 2)) • deformedBondDir ξ η

theorem constructiveRodKernel_def {n : ℕ}
    (c : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (δ : ℝ)
    (ξ η : EuclideanSpace ℝ (Fin n)) :
    constructiveRodKernel c δ ξ η =
      (c ξ δ * ((‖ξ + η‖ - ‖ξ‖) / ‖ξ‖ ^ 2)) • deformedBondDir ξ η := by rfl

/-- For any nonzero reference bond $\xi \neq 0$, `constructiveRodKernel c δ ξ 0 = 0`. -/
theorem constructiveRodKernel_zero_right {n : ℕ}
    (c : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (δ : ℝ)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    constructiveRodKernel c δ ξ 0 = 0 := by
  have hden : ‖ξ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ)
  rw [constructiveRodKernel_def,
    show (‖ξ + 0‖ - ‖ξ‖) / ‖ξ‖ ^ 2 = 0 from
      (mul_eq_zero.mp (by rw [div_mul_cancel₀ _ hden, add_zero, sub_self])).resolve_right hden,
    mul_zero, zero_smul]

/-- One-dimensional convolution power-law micro-potential
$\Phi(\xi, \eta) = \frac{C(\xi)}{r + 1} (\xi + \eta)^{r + 1}$. -/
noncomputable def oddPowerPotential1D (C : ℝ → ℝ) (r : ℕ) (ξ η : ℝ) : ℝ :=
  (C ξ / (r + 1 : ℝ)) * (ξ + η) ^ (r + 1)

theorem oddPowerPotential1D_def (C : ℝ → ℝ) (r : ℕ) (ξ η : ℝ) :
    oddPowerPotential1D C r ξ η = (C ξ / (r + 1 : ℝ)) * (ξ + η) ^ (r + 1) := by rfl

@[simp, grind =]
theorem oddPowerPotential1D_neg_self (C : ℝ → ℝ) (r : ℕ) (ξ : ℝ) :
    oddPowerPotential1D C r ξ (-ξ) = 0 := by
  simp [oddPowerPotential1D]

/-- One-dimensional convolution power-law pairwise force kernel
$f(\xi, \eta) = C(\xi) (\xi + \eta)^r$. -/
def oddPowerKernel1D (C : ℝ → ℝ) (r : ℕ) (ξ η : ℝ) : ℝ :=
  C ξ * (ξ + η) ^ r

theorem oddPowerKernel1D_def (C : ℝ → ℝ) (r : ℕ) (ξ η : ℝ) :
    oddPowerKernel1D C r ξ η = C ξ * (ξ + η) ^ r := by rfl

@[simp, grind =]
theorem oddPowerKernel1D_neg_self (C : ℝ → ℝ) {r : ℕ} (hr : r ≠ 0) (ξ : ℝ) :
    oddPowerKernel1D C r ξ (-ξ) = 0 := by
  simp [oddPowerKernel1D, zero_pow hr]

/-- Derivative of `oddPowerPotential1D C r ξ` with respect to relative displacement $\eta$ equals
`oddPowerKernel1D C r ξ η`. -/
theorem hasDerivAt_oddPowerPotential1D (C : ℝ → ℝ) (r : ℕ) (ξ η : ℝ) :
    HasDerivAt (oddPowerPotential1D C r ξ) (oddPowerKernel1D C r ξ η) η := by
  unfold oddPowerPotential1D oddPowerKernel1D
  have h1 : HasDerivAt (fun y : ℝ ↦ ξ + y) 1 η := (hasDerivAt_id η).const_add ξ
  have h2 : HasDerivAt (fun y : ℝ ↦ (ξ + y) ^ (r + 1))
      (((r + 1 : ℕ) : ℝ) * (ξ + η) ^ r * 1) η := h1.pow (r + 1)
  refine (h2.const_mul (C ξ / (r + 1 : ℝ))).congr_deriv ?_
  have hr : (r : ℝ) + 1 ≠ 0 := by positivity
  rw [Nat.cast_add, Nat.cast_one, mul_one, ← mul_assoc, div_mul_cancel₀ _ hr]

/-- Nonlinear singular power-law elastic potential
$\Phi(\xi, \eta) = \kappa \frac{\|\xi + \eta\|^p}{\|\xi\|^{n + \alpha p}} + \Psi(\xi, \eta)$ on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def singularPowerPotential {n : ℕ} (κ p α : ℝ)
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ η : EuclideanSpace ℝ (Fin n)) : ℝ :=
  κ * (‖ξ + η‖ ^ p / ‖ξ‖ ^ ((n : ℝ) + α * p)) + Ψ ξ η

theorem singularPowerPotential_def {n : ℕ} (κ p α : ℝ)
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ η : EuclideanSpace ℝ (Fin n)) :
    singularPowerPotential κ p α Ψ ξ η =
      κ * (‖ξ + η‖ ^ p / ‖ξ‖ ^ ((n : ℝ) + α * p)) + Ψ ξ η := by rfl

@[simp, grind =]
theorem singularPowerPotential_zero_kappa {n : ℕ} (p α : ℝ)
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ η : EuclideanSpace ℝ (Fin n)) :
    singularPowerPotential 0 p α Ψ ξ η = Ψ ξ η := by
  simp [singularPowerPotential]

/-- Nonlinear singular power-law pairwise force kernel
$f(\xi, \eta) = \kappa p \frac{\|\xi + \eta\|^{p - 2}}{\|\xi\|^{n + \alpha p}} (\xi + \eta) +
\psi(\xi, \eta)$ on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def singularPowerKernel {n : ℕ} (κ p α : ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ξ η : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (κ * p * (‖ξ + η‖ ^ (p - 2) / ‖ξ‖ ^ ((n : ℝ) + α * p))) • (ξ + η) + ψ ξ η

theorem singularPowerKernel_def {n : ℕ} (κ p α : ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ξ η : EuclideanSpace ℝ (Fin n)) :
    singularPowerKernel κ p α ψ ξ η =
      (κ * p * (‖ξ + η‖ ^ (p - 2) / ‖ξ‖ ^ ((n : ℝ) + α * p))) • (ξ + η) + ψ ξ η := by rfl

@[simp, grind =]
theorem singularPowerKernel_zero_kappa {n : ℕ} (p α : ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ξ η : EuclideanSpace ℝ (Fin n)) :
    singularPowerKernel 0 p α ψ ξ η = ψ ξ η := by
  simp [singularPowerKernel]

/-- Antisymmetry (*actio et reactio*) of `singularPowerKernel` whenever the perturbation force
$\psi$ satisfies `IsActioReactio`. -/
theorem isActioReactio_singularPowerKernel {n : ℕ} (κ p α : ℝ)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hψ : IsActioReactio ψ) :
    IsActioReactio (singularPowerKernel κ p α ψ) := by
  intro ξ η
  rw [singularPowerKernel_def, singularPowerKernel_def,
    show -ξ + -η = -(ξ + η) from (neg_add ξ η).symm, norm_neg, norm_neg, smul_neg,
    hψ ξ η, neg_add]

end Papers.arxiv_2207_06194

end
