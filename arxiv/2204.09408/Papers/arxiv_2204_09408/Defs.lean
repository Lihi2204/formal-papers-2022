module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. I. Korzyuk, J. V. Rudzko, "Curvilinear
   parallelogram identity and mean-value property for a semilinear hyperbolic equation of
   second-order", arXiv:2204.09408, https://arxiv.org/abs/2204.09408, DOI:
   https://doi.org/10.32523/2077-9879-2024-15-2-61-74. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import TauCeti.Analysis.Calculus.FDeriv.Prod
public import TauCeti.Analysis.Calculus.SecondDerivative
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Core Definitions for Curvilinear Characteristic Parallelograms

This module defines partial derivatives on `ℝ × ℝ`, the second-order semilinear hyperbolic
operator `A u`, characteristic functions, the curvilinear characteristic parallelogram `Π` and its
vertices, and the transformed kernels `β`, `K`, and `K̃` from `arXiv:2204.09408`.

## Main declarations

* `partialX₁`, `partialX₂`, `partialX₁X₁`, `partialX₁X₂`, `partialX₂X₁`, `partialX₂X₂`
  (with API lemmas `partialX₁_def`, `partialX₂_def`, `partialX₁X₁_def`, `partialX₁X₂_def`,
  `partialX₂X₁_def`, `partialX₂X₂_def`, `partialX₁_apply`, `partialX₂_apply`, `partialX₁X₁_apply`,
  `partialX₁X₂_apply`, `partialX₂X₁_apply`, `partialX₂X₂_apply`, `partialX₁_congr_nhds`,
  `partialX₂_congr_nhds`): first- and second-order partial derivatives on `ℝ × ℝ` via `fderiv ℝ`.
* `hyperbolicOp`, `IsHyperbolicOn`, `IsSemilinearSolution`: the second-order operator `A`,
  strict hyperbolicity `b² - ac > 0`, and Eq. (2.1).
* `IsCharacteristicOn`, `jacobianDet2`, `IsCharDiffeoOn`: characteristic equation (2.3),
  2D Jacobian determinant, and `C²` invertible characteristic coordinate transformations.
* `charParallelogram`, `IsCharVertex`, `AreOppositeVertices`: Definitions 1, 2, and 3.
* `betaCoeff`, `kernelK`, `kernelKTilde`: the transformed coefficients `β`, `K`, and `K̃`.

## Source correspondence

* `char_pal_gen.tex`:
  - Section 2: `hyperbolicOp`, `IsHyperbolicOn`,
    `IsSemilinearSolution`, `IsCharacteristicOn`, `jacobianDet2`.
  - Section 3 (Definitions 1–3, lines 216–222): `IsCharDiffeoOn`, `charParallelogram`,
    `IsCharVertex`, `AreOppositeVertices`, `betaCoeff`, `kernelK`, `kernelKTilde`.

## Formalization Notes

None in the definitions themselves; Section 3 prose repeats `y₁` for `y₂` in coordinate-change
descriptions and omits vertex label `D` before its coordinate tuple in Theorems 1 and 2.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_09408

open Set Filter Topology

/-! ### Partial derivatives on `ℝ × ℝ` -/

section PartialDerivatives

/-- First-order partial derivative `∂_{x₁} u(x)` of a scalar function `u : ℝ × ℝ → ℝ`. -/
def partialX₁ (u : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  fderiv ℝ u x (1, 0)

/-- First-order partial derivative `∂_{x₂} u(x)` of a scalar function `u : ℝ × ℝ → ℝ`. -/
def partialX₂ (u : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  fderiv ℝ u x (0, 1)

/-- Second-order partial derivative `∂_{x₁}² u(x)`. -/
def partialX₁X₁ (u : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  fderiv ℝ (fun q ↦ fderiv ℝ u q (1, 0)) x (1, 0)

/-- Mixed second-order partial derivative `∂_{x₁} ∂_{x₂} u(x)`. -/
def partialX₁X₂ (u : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  fderiv ℝ (fun q ↦ fderiv ℝ u q (0, 1)) x (1, 0)

/-- Mixed second-order partial derivative `∂_{x₂} ∂_{x₁} u(x)`. -/
def partialX₂X₁ (u : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  fderiv ℝ (fun q ↦ fderiv ℝ u q (1, 0)) x (0, 1)

/-- Second-order partial derivative `∂_{x₂}² u(x)`. -/
def partialX₂X₂ (u : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  fderiv ℝ (fun q ↦ fderiv ℝ u q (0, 1)) x (0, 1)

theorem partialX₁_def (u : ℝ × ℝ → ℝ) :
    partialX₁ u = fun x ↦ fderiv ℝ u x (1, 0) := by rfl

theorem partialX₂_def (u : ℝ × ℝ → ℝ) :
    partialX₂ u = fun x ↦ fderiv ℝ u x (0, 1) := by rfl

theorem partialX₁X₁_def (u : ℝ × ℝ → ℝ) :
    partialX₁X₁ u = fun x ↦ fderiv ℝ (fun q ↦ fderiv ℝ u q (1, 0)) x (1, 0) := by rfl

theorem partialX₁X₂_def (u : ℝ × ℝ → ℝ) :
    partialX₁X₂ u = fun x ↦ fderiv ℝ (fun q ↦ fderiv ℝ u q (0, 1)) x (1, 0) := by rfl

theorem partialX₂X₁_def (u : ℝ × ℝ → ℝ) :
    partialX₂X₁ u = fun x ↦ fderiv ℝ (fun q ↦ fderiv ℝ u q (1, 0)) x (0, 1) := by rfl

theorem partialX₂X₂_def (u : ℝ × ℝ → ℝ) :
    partialX₂X₂ u = fun x ↦ fderiv ℝ (fun q ↦ fderiv ℝ u q (0, 1)) x (0, 1) := by rfl

theorem partialX₁_apply (u : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    partialX₁ u x = fderiv ℝ u x (1, 0) := by rfl

theorem partialX₂_apply (u : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    partialX₂ u x = fderiv ℝ u x (0, 1) := by rfl

theorem partialX₁X₁_apply (u : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    partialX₁X₁ u x = fderiv ℝ (partialX₁ u) x (1, 0) := by rfl

theorem partialX₁X₂_apply (u : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    partialX₁X₂ u x = fderiv ℝ (partialX₂ u) x (1, 0) := by rfl

theorem partialX₂X₁_apply (u : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    partialX₂X₁ u x = fderiv ℝ (partialX₁ u) x (0, 1) := by rfl

theorem partialX₂X₂_apply (u : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    partialX₂X₂ u x = fderiv ℝ (partialX₂ u) x (0, 1) := by rfl

@[simp]
theorem partialX₁_const (c : ℝ) (x : ℝ × ℝ) :
    partialX₁ (fun _ ↦ c) x = 0 := by rw [partialX₁_apply]; simp

@[simp]
theorem partialX₂_const (c : ℝ) (x : ℝ × ℝ) :
    partialX₂ (fun _ ↦ c) x = 0 := by rw [partialX₂_apply]; simp

@[simp]
theorem partialX₁_fst (x : ℝ × ℝ) : partialX₁ Prod.fst x = 1 := by
  rw [partialX₁_apply, (hasFDerivAt_fst (𝕜 := ℝ) (p := x)).fderiv]
  simp

@[simp]
theorem partialX₂_fst (x : ℝ × ℝ) : partialX₂ Prod.fst x = 0 := by
  rw [partialX₂_apply, (hasFDerivAt_fst (𝕜 := ℝ) (p := x)).fderiv]
  simp

@[simp]
theorem partialX₁_snd (x : ℝ × ℝ) : partialX₁ Prod.snd x = 0 := by
  rw [partialX₁_apply, (hasFDerivAt_snd (𝕜 := ℝ) (p := x)).fderiv]
  simp

@[simp]
theorem partialX₂_snd (x : ℝ × ℝ) : partialX₂ Prod.snd x = 1 := by
  rw [partialX₂_apply, (hasFDerivAt_snd (𝕜 := ℝ) (p := x)).fderiv]
  simp

/-- Schwarz symmetry: `∂_{x₁} ∂_{x₂} u(x) = ∂_{x₂} ∂_{x₁} u(x)` when `u` is `C²` at `x`. -/
theorem partialX₁X₂_eq_partialX₂X₁ {u : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hu : ContDiffAt ℝ 2 u x) :
    partialX₁X₂ u x = partialX₂X₁ u x := by
  rw [partialX₁X₂_apply, partialX₂X₁_apply, partialX₁_def, partialX₂_def]
  exact TauCeti.fderiv_fderiv_apply_comm hu (by simp) (0, 1) (1, 0)

/-- A `C¹` partial derivative in `x₁` coincides with the 1D derivative `deriv (fun t ↦ u (t, x.2))`.
-/
theorem partialX₁_eq_deriv {u : ℝ × ℝ → ℝ} {x : ℝ × ℝ} (hu : DifferentiableAt ℝ u x) :
    partialX₁ u x = deriv (fun t ↦ u (t, x.2)) x.1 := by
  rw [partialX₁_apply]
  exact TauCeti.fderiv_apply_mk_one_zero hu

/-- A `C¹` partial derivative in `x₂` coincides with the 1D derivative `deriv (fun s ↦ u (x.1, s))`.
-/
theorem partialX₂_eq_deriv {u : ℝ × ℝ → ℝ} {x : ℝ × ℝ} (hu : DifferentiableAt ℝ u x) :
    partialX₂ u x = deriv (fun s ↦ u (x.1, s)) x.2 := by
  rw [partialX₂_apply]
  exact (TauCeti.hasDerivAt_slice_right (u := u) (a := x.1) (t := x.2) hu).deriv.symm

/-- A differentiable function on `ℝ × ℝ` has `HasDerivAt` along its `x₁`-slice with derivative
`partialX₁ u x`. -/
theorem hasDerivAt_slice_x₁ {u : ℝ × ℝ → ℝ} {x : ℝ × ℝ} (hu : DifferentiableAt ℝ u x) :
    HasDerivAt (fun t ↦ u (t, x.2)) (partialX₁ u x) x.1 := by
  rw [partialX₁_apply]
  exact TauCeti.hasDerivAt_slice_left (u := u) (s := x.1) (b := x.2) hu

/-- A differentiable function on `ℝ × ℝ` has `HasDerivAt` along its `x₂`-slice with derivative
`partialX₂ u x`. -/
theorem hasDerivAt_slice_x₂ {u : ℝ × ℝ → ℝ} {x : ℝ × ℝ} (hu : DifferentiableAt ℝ u x) :
    HasDerivAt (fun s ↦ u (x.1, s)) (partialX₂ u x) x.2 := by
  rw [partialX₂_apply]
  exact TauCeti.hasDerivAt_slice_right (u := u) (a := x.1) (t := x.2) hu

/-- Local congruence for `partialX₁`. -/
theorem partialX₁_congr_nhds {u v : ℝ × ℝ → ℝ} {x : ℝ × ℝ} (h : u =ᶠ[𝓝 x] v) :
    partialX₁ u x = partialX₁ v x := by
  simp only [partialX₁_apply, h.fderiv_eq]

/-- Local congruence for `partialX₂`. -/
theorem partialX₂_congr_nhds {u v : ℝ × ℝ → ℝ} {x : ℝ × ℝ} (h : u =ᶠ[𝓝 x] v) :
    partialX₂ u x = partialX₂ v x := by
  simp only [partialX₂_apply, h.fderiv_eq]

/-- Local congruence for `partialX₁X₁`, `partialX₁X₂`, `partialX₂X₁`, `partialX₂X₂`. -/
theorem partialX₁X₁_congr_nhds {u v : ℝ × ℝ → ℝ} {x : ℝ × ℝ} (h : u =ᶠ[𝓝 x] v) :
    partialX₁X₁ u x = partialX₁X₁ v x := by
  have h' : partialX₁ u =ᶠ[𝓝 x] partialX₁ v :=
    h.eventuallyEq_nhds.mono fun _ hy ↦ partialX₁_congr_nhds hy
  simp only [partialX₁X₁_apply, h'.fderiv_eq]

theorem partialX₁X₂_congr_nhds {u v : ℝ × ℝ → ℝ} {x : ℝ × ℝ} (h : u =ᶠ[𝓝 x] v) :
    partialX₁X₂ u x = partialX₁X₂ v x := by
  have h' : partialX₂ u =ᶠ[𝓝 x] partialX₂ v :=
    h.eventuallyEq_nhds.mono fun _ hy ↦ partialX₂_congr_nhds hy
  simp only [partialX₁X₂_apply, h'.fderiv_eq]

theorem partialX₂X₂_congr_nhds {u v : ℝ × ℝ → ℝ} {x : ℝ × ℝ} (h : u =ᶠ[𝓝 x] v) :
    partialX₂X₂ u x = partialX₂X₂ v x := by
  have h' : partialX₂ u =ᶠ[𝓝 x] partialX₂ v :=
    h.eventuallyEq_nhds.mono fun _ hy ↦ partialX₂_congr_nhds hy
  simp only [partialX₂X₂_apply, h'.fderiv_eq]

/-- Additivity of `partialX₁`. -/
theorem partialX₁_add {u v : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    partialX₁ (fun y ↦ u y + v y) x = partialX₁ u x + partialX₁ v x := by
  simp only [partialX₁_apply]
  change fderiv ℝ (u + v) x (1, 0) = _
  rw [fderiv_add hu hv, add_apply]

/-- Additivity of `partialX₂`. -/
theorem partialX₂_add {u v : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    partialX₂ (fun y ↦ u y + v y) x = partialX₂ u x + partialX₂ v x := by
  simp only [partialX₂_apply]
  change fderiv ℝ (u + v) x (0, 1) = _
  rw [fderiv_add hu hv, add_apply]

/-- Scalar multiplication rule for `partialX₁`. -/
theorem partialX₁_const_mul (c : ℝ) (u : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    partialX₁ (fun y ↦ c * u y) x = c * partialX₁ u x := by
  simp only [partialX₁_apply]
  change fderiv ℝ (c • u) x (1, 0) = _
  rw [fderiv_const_smul_field, Pi.smul_apply, smul_apply, smul_eq_mul]

/-- Scalar multiplication rule for `partialX₂`. -/
theorem partialX₂_const_mul (c : ℝ) (u : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    partialX₂ (fun y ↦ c * u y) x = c * partialX₂ u x := by
  simp only [partialX₂_apply]
  change fderiv ℝ (c • u) x (0, 1) = _
  rw [fderiv_const_smul_field, Pi.smul_apply, smul_apply, smul_eq_mul]

/-- Subtraction rule for `partialX₁`. -/
theorem partialX₁_sub {u v : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    partialX₁ (fun y ↦ u y - v y) x = partialX₁ u x - partialX₁ v x := by
  simp only [partialX₁_apply]
  change fderiv ℝ (u - v) x (1, 0) = _
  rw [fderiv_sub hu hv, sub_apply]

/-- Subtraction rule for `partialX₂`. -/
theorem partialX₂_sub {u v : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    partialX₂ (fun y ↦ u y - v y) x = partialX₂ u x - partialX₂ v x := by
  simp only [partialX₂_apply]
  change fderiv ℝ (u - v) x (0, 1) = _
  rw [fderiv_sub hu hv, sub_apply]

/-- Negation rule for `partialX₁`. -/
theorem partialX₁_neg (u : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    partialX₁ (fun y ↦ -u y) x = -partialX₁ u x := by
  simp only [partialX₁_apply]
  change fderiv ℝ (-u) x (1, 0) = _
  rw [fderiv_neg, neg_apply]

/-- Negation rule for `partialX₂`. -/
theorem partialX₂_neg (u : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    partialX₂ (fun y ↦ -u y) x = -partialX₂ u x := by
  simp only [partialX₂_apply]
  change fderiv ℝ (-u) x (0, 1) = _
  rw [fderiv_neg, neg_apply]

/-- Product rule for `partialX₁`. -/
theorem partialX₁_mul {u v : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    partialX₁ (fun y ↦ u y * v y) x = partialX₁ u x * v x + u x * partialX₁ v x := by
  simp only [partialX₁_apply]
  rw [fderiv_fun_mul hu hv, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- Product rule for `partialX₂`. -/
theorem partialX₂_mul {u v : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    partialX₂ (fun y ↦ u y * v y) x = partialX₂ u x * v x + u x * partialX₂ v x := by
  simp only [partialX₂_apply]
  rw [fderiv_fun_mul hu hv, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- First-order chain rule in `x₁` for `u ∘ Φ : ℝ × ℝ → ℝ`. -/
theorem partialX₁_comp {u : ℝ × ℝ → ℝ} {Φ : ℝ × ℝ → ℝ × ℝ} {x : ℝ × ℝ}
    (hu : DifferentiableAt ℝ u (Φ x)) (hΦ : DifferentiableAt ℝ Φ x) :
    partialX₁ (u ∘ Φ) x =
      partialX₁ u (Φ x) * partialX₁ (fun y ↦ (Φ y).1) x +
        partialX₂ u (Φ x) * partialX₁ (fun y ↦ (Φ y).2) x := by
  have hcomp := (hu.hasFDerivAt.comp x hΦ.hasFDerivAt).fderiv
  have h1 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := Φ x)).comp x hΦ.hasFDerivAt).fderiv
  have h2 := ((hasFDerivAt_snd (𝕜 := ℝ) (p := Φ x)).comp x hΦ.hasFDerivAt).fderiv
  change fderiv ℝ (u ∘ Φ) x (1, 0) = _
  rw [hcomp, ContinuousLinearMap.comp_apply]
  change fderiv ℝ (fun y ↦ (Φ y).1) x = ContinuousLinearMap.fst ℝ ℝ ℝ ∘L fderiv ℝ Φ x at h1
  change fderiv ℝ (fun y ↦ (Φ y).2) x = ContinuousLinearMap.snd ℝ ℝ ℝ ∘L fderiv ℝ Φ x at h2
  have hsplit : fderiv ℝ Φ x (1, 0) =
      (fderiv ℝ (fun y ↦ (Φ y).1) x (1, 0)) • ((1 : ℝ), (0 : ℝ)) +
        (fderiv ℝ (fun y ↦ (Φ y).2) x (1, 0)) • ((0 : ℝ), (1 : ℝ)) := by
    rw [h1, h2]
    ext <;> simp
  rw [hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  simp only [partialX₁_apply, partialX₂_apply]
  ring

/-- First-order chain rule in `x₂` for `u ∘ Φ : ℝ × ℝ → ℝ`. -/
theorem partialX₂_comp {u : ℝ × ℝ → ℝ} {Φ : ℝ × ℝ → ℝ × ℝ} {x : ℝ × ℝ}
    (hu : DifferentiableAt ℝ u (Φ x)) (hΦ : DifferentiableAt ℝ Φ x) :
    partialX₂ (u ∘ Φ) x =
      partialX₁ u (Φ x) * partialX₂ (fun y ↦ (Φ y).1) x +
        partialX₂ u (Φ x) * partialX₂ (fun y ↦ (Φ y).2) x := by
  have hcomp := (hu.hasFDerivAt.comp x hΦ.hasFDerivAt).fderiv
  have h1 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := Φ x)).comp x hΦ.hasFDerivAt).fderiv
  have h2 := ((hasFDerivAt_snd (𝕜 := ℝ) (p := Φ x)).comp x hΦ.hasFDerivAt).fderiv
  change fderiv ℝ (u ∘ Φ) x (0, 1) = _
  rw [hcomp, ContinuousLinearMap.comp_apply]
  change fderiv ℝ (fun y ↦ (Φ y).1) x = ContinuousLinearMap.fst ℝ ℝ ℝ ∘L fderiv ℝ Φ x at h1
  change fderiv ℝ (fun y ↦ (Φ y).2) x = ContinuousLinearMap.snd ℝ ℝ ℝ ∘L fderiv ℝ Φ x at h2
  have hsplit : fderiv ℝ Φ x (0, 1) =
      (fderiv ℝ (fun y ↦ (Φ y).1) x (0, 1)) • ((1 : ℝ), (0 : ℝ)) +
        (fderiv ℝ (fun y ↦ (Φ y).2) x (0, 1)) • ((0 : ℝ), (1 : ℝ)) := by
    rw [h1, h2]
    ext <;> simp
  rw [hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  simp only [partialX₁_apply, partialX₂_apply]
  ring

/-- On an open set `Ω`, `partialX₁ u` is `C¹` whenever `u` is `C²`. -/
theorem contDiffOn_partialX₁ {u : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω) :
    ContDiffOn ℝ 1 (partialX₁ u) Ω := by
  have hfd := hu.fderiv_of_isOpen hΩ (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  exact hfd.clm_apply contDiffOn_const

/-- On an open set `Ω`, `partialX₂ u` is `C¹` whenever `u` is `C²`. -/
theorem contDiffOn_partialX₂ {u : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω) :
    ContDiffOn ℝ 1 (partialX₂ u) Ω := by
  have hfd := hu.fderiv_of_isOpen hΩ (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  exact hfd.clm_apply contDiffOn_const

/-- On an open set `Ω`, `partialX₁ u` is continuous whenever `u` is `C¹`. -/
theorem continuousOn_partialX₁ {u : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 1 u Ω) :
    ContinuousOn (partialX₁ u) Ω :=
  (hu.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const

/-- On an open set `Ω`, `partialX₂ u` is continuous whenever `u` is `C¹`. -/
theorem continuousOn_partialX₂ {u : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 1 u Ω) :
    ContinuousOn (partialX₂ u) Ω :=
  (hu.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const

/-- On an open set `Ω`, `partialX₁X₁ u` is continuous whenever `u` is `C²`. -/
theorem continuousOn_partialX₁X₁ {u : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω) :
    ContinuousOn (partialX₁X₁ u) Ω :=
  continuousOn_partialX₁ hΩ (contDiffOn_partialX₁ hΩ hu)

/-- On an open set `Ω`, `partialX₁X₂ u` is continuous whenever `u` is `C²`. -/
theorem continuousOn_partialX₁X₂ {u : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω) :
    ContinuousOn (partialX₁X₂ u) Ω :=
  continuousOn_partialX₁ hΩ (contDiffOn_partialX₂ hΩ hu)

/-- On an open set `Ω`, `partialX₂X₂ u` is continuous whenever `u` is `C²`. -/
theorem continuousOn_partialX₂X₂ {u : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω) :
    ContinuousOn (partialX₂X₂ u) Ω :=
  continuousOn_partialX₂ hΩ (contDiffOn_partialX₂ hΩ hu)

end PartialDerivatives

/-! ### Semilinear hyperbolic operator and characteristics -/

section HyperbolicOperator

/-- Second-order linear differential operator
`A u(x₁, x₂) = a(x) ∂_{x₁}² u(x) + 2 b(x) ∂_{x₁} ∂_{x₂} u(x) + c(x) ∂_{x₂}² u(x)`. -/
def hyperbolicOp (a b c u : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  a x * partialX₁X₁ u x + 2 * b x * partialX₁X₂ u x + c x * partialX₂X₂ u x

theorem hyperbolicOp_def (a b c u : ℝ × ℝ → ℝ) :
    hyperbolicOp a b c u =
      fun x ↦ a x * partialX₁X₁ u x + 2 * b x * partialX₁X₂ u x + c x * partialX₂X₂ u x := by rfl

@[simp]
theorem hyperbolicOp_apply (a b c u : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    hyperbolicOp a b c u x =
      a x * partialX₁X₁ u x + 2 * b x * partialX₁X₂ u x + c x * partialX₂X₂ u x := by rfl

/-- Local congruence for `hyperbolicOp` on neighborhoods. -/
theorem hyperbolicOp_congr_nhds (a b c : ℝ × ℝ → ℝ) {u v : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (h : u =ᶠ[𝓝 x] v) :
    hyperbolicOp a b c u x = hyperbolicOp a b c v x := by
  simp only [hyperbolicOp_apply, partialX₁X₁_congr_nhds h, partialX₁X₂_congr_nhds h,
    partialX₂X₂_congr_nhds h]

/-- Hyperbolicity condition `b²(x) - a(x) c(x) > 0` on `Ω`. -/
def IsHyperbolicOn (a b c : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ x ∈ Ω, 0 < (b x) ^ 2 - a x * c x

@[simp]
theorem isHyperbolicOn_iff (a b c : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ)) :
    IsHyperbolicOn a b c Ω ↔ ∀ x ∈ Ω, 0 < (b x) ^ 2 - a x * c x := by rfl

/-- Equation (2.1): `A u(x) = f(x, u(x), ∂_{x₁} u(x), ∂_{x₂} u(x))` on `Ω`. -/
def IsSemilinearSolution (a b c : ℝ × ℝ → ℝ) (f : (ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ)
    (u : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ x ∈ Ω, hyperbolicOp a b c u x = f (x, (u x, partialX₁ u x, partialX₂ u x))

@[simp]
theorem isSemilinearSolution_iff (a b c : ℝ × ℝ → ℝ) (f : (ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ)
    (u : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ)) :
    IsSemilinearSolution a b c f u Ω ↔
      ∀ x ∈ Ω, hyperbolicOp a b c u x = f (x, (u x, partialX₁ u x, partialX₂ u x)) := by rfl

/-- Characteristic equation (2.3):
`a(x)(∂_{x₁} γ(x))² + 2 b(x) ∂_{x₁} γ(x) ∂_{x₂} γ(x) + c(x)(∂_{x₂} γ(x))² = 0` on `Ω`. -/
def IsCharacteristicOn (a b c γ : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ x ∈ Ω, a x * (partialX₁ γ x) ^ 2 +
    2 * b x * partialX₁ γ x * partialX₂ γ x + c x * (partialX₂ γ x) ^ 2 = 0

@[simp]
theorem isCharacteristicOn_iff (a b c γ : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ)) :
    IsCharacteristicOn a b c γ Ω ↔
      ∀ x ∈ Ω, a x * (partialX₁ γ x) ^ 2 +
        2 * b x * partialX₁ γ x * partialX₂ γ x + c x * (partialX₂ γ x) ^ 2 = 0 := by rfl

/-- Jacobian determinant `∂(γ₁, γ₂)/∂(x₁, x₂)` at `x`. -/
def jacobianDet2 (γ₁ γ₂ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  partialX₁ γ₁ x * partialX₂ γ₂ x - partialX₂ γ₁ x * partialX₁ γ₂ x

theorem jacobianDet2_def (γ₁ γ₂ : ℝ × ℝ → ℝ) :
    jacobianDet2 γ₁ γ₂ =
      fun x ↦ partialX₁ γ₁ x * partialX₂ γ₂ x - partialX₂ γ₁ x * partialX₁ γ₂ x := by rfl

@[simp]
theorem jacobianDet2_apply (γ₁ γ₂ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    jacobianDet2 γ₁ γ₂ x =
      partialX₁ γ₁ x * partialX₂ γ₂ x - partialX₂ γ₁ x * partialX₁ γ₂ x := by rfl

end HyperbolicOperator

/-! ### Invertible characteristic transformations and parallelograms -/

section ParallelogramDefs

/-- `IsCharDiffeoOn γ₁ γ₂ γInv Ω Ω'` holds when `x ↦ (γ₁ x, γ₂ x)` is a `C²` diffeomorphism
from the open set `Ω` onto the open set `Ω'` with `C²` inverse `γInv`. -/
def IsCharDiffeoOn (γ₁ γ₂ : ℝ × ℝ → ℝ) (γInv : ℝ × ℝ → ℝ × ℝ)
    (Ω Ω' : Set (ℝ × ℝ)) : Prop :=
  IsOpen Ω ∧ IsOpen Ω' ∧
    ContDiffOn ℝ 2 (fun x ↦ (γ₁ x, γ₂ x)) Ω ∧
    ContDiffOn ℝ 2 γInv Ω' ∧
    MapsTo (fun x ↦ (γ₁ x, γ₂ x)) Ω Ω' ∧
    MapsTo γInv Ω' Ω ∧
    LeftInvOn γInv (fun x ↦ (γ₁ x, γ₂ x)) Ω ∧
    RightInvOn γInv (fun x ↦ (γ₁ x, γ₂ x)) Ω'

theorem isCharDiffeoOn_iff (γ₁ γ₂ : ℝ × ℝ → ℝ) (γInv : ℝ × ℝ → ℝ × ℝ)
    (Ω Ω' : Set (ℝ × ℝ)) :
    IsCharDiffeoOn γ₁ γ₂ γInv Ω Ω' ↔
      IsOpen Ω ∧ IsOpen Ω' ∧
        ContDiffOn ℝ 2 (fun x ↦ (γ₁ x, γ₂ x)) Ω ∧
        ContDiffOn ℝ 2 γInv Ω' ∧
        MapsTo (fun x ↦ (γ₁ x, γ₂ x)) Ω Ω' ∧
        MapsTo γInv Ω' Ω ∧
        LeftInvOn γInv (fun x ↦ (γ₁ x, γ₂ x)) Ω ∧
        RightInvOn γInv (fun x ↦ (γ₁ x, γ₂ x)) Ω' := by rfl

namespace IsCharDiffeoOn

variable {γ₁ γ₂ : ℝ × ℝ → ℝ} {γInv : ℝ × ℝ → ℝ × ℝ} {Ω Ω' : Set (ℝ × ℝ)}

theorem isOpen_dom (h : IsCharDiffeoOn γ₁ γ₂ γInv Ω Ω') : IsOpen Ω :=
  (isCharDiffeoOn_iff ..).mp h |>.1

theorem isOpen_codom (h : IsCharDiffeoOn γ₁ γ₂ γInv Ω Ω') : IsOpen Ω' :=
  (isCharDiffeoOn_iff ..).mp h |>.2.1

theorem contDiffOn_fwd (h : IsCharDiffeoOn γ₁ γ₂ γInv Ω Ω') :
    ContDiffOn ℝ 2 (fun x ↦ (γ₁ x, γ₂ x)) Ω :=
  (isCharDiffeoOn_iff ..).mp h |>.2.2.1

theorem contDiffOn_inv (h : IsCharDiffeoOn γ₁ γ₂ γInv Ω Ω') : ContDiffOn ℝ 2 γInv Ω' :=
  (isCharDiffeoOn_iff ..).mp h |>.2.2.2.1

theorem mapsTo_fwd (h : IsCharDiffeoOn γ₁ γ₂ γInv Ω Ω') :
    MapsTo (fun x ↦ (γ₁ x, γ₂ x)) Ω Ω' :=
  (isCharDiffeoOn_iff ..).mp h |>.2.2.2.2.1

theorem mapsTo_inv (h : IsCharDiffeoOn γ₁ γ₂ γInv Ω Ω') : MapsTo γInv Ω' Ω :=
  (isCharDiffeoOn_iff ..).mp h |>.2.2.2.2.2.1

theorem leftInvOn (h : IsCharDiffeoOn γ₁ γ₂ γInv Ω Ω') :
    LeftInvOn γInv (fun x ↦ (γ₁ x, γ₂ x)) Ω :=
  (isCharDiffeoOn_iff ..).mp h |>.2.2.2.2.2.2.1

theorem rightInvOn (h : IsCharDiffeoOn γ₁ γ₂ γInv Ω Ω') :
    RightInvOn γInv (fun x ↦ (γ₁ x, γ₂ x)) Ω' :=
  (isCharDiffeoOn_iff ..).mp h |>.2.2.2.2.2.2.2

theorem contDiffOn_γ₁ (h : IsCharDiffeoOn γ₁ γ₂ γInv Ω Ω') : ContDiffOn ℝ 2 γ₁ Ω :=
  contDiffOn_fst.comp h.contDiffOn_fwd (fun _ _ ↦ mem_univ _)

theorem contDiffOn_γ₂ (h : IsCharDiffeoOn γ₁ γ₂ γInv Ω Ω') : ContDiffOn ℝ 2 γ₂ Ω :=
  contDiffOn_snd.comp h.contDiffOn_fwd (fun _ _ ↦ mem_univ _)

theorem contDiffOn_γ₁Inv (h : IsCharDiffeoOn γ₁ γ₂ γInv Ω Ω') :
    ContDiffOn ℝ 2 (fun z ↦ (γInv z).1) Ω' :=
  contDiffOn_fst.comp h.contDiffOn_inv (fun _ _ ↦ mem_univ _)

theorem contDiffOn_γ₂Inv (h : IsCharDiffeoOn γ₁ γ₂ γInv Ω Ω') :
    ContDiffOn ℝ 2 (fun z ↦ (γInv z).2) Ω' :=
  contDiffOn_snd.comp h.contDiffOn_inv (fun _ _ ↦ mem_univ _)

theorem left_inv (h : IsCharDiffeoOn γ₁ γ₂ γInv Ω Ω') {x : ℝ × ℝ} (hx : x ∈ Ω) :
    γInv (γ₁ x, γ₂ x) = x :=
  h.leftInvOn hx

theorem right_inv (h : IsCharDiffeoOn γ₁ γ₂ γInv Ω Ω') {z : ℝ × ℝ} (hz : z ∈ Ω') :
    (γ₁ (γInv z), γ₂ (γInv z)) = z :=
  h.rightInvOn hz

theorem differentiableAt_fwd (h : IsCharDiffeoOn γ₁ γ₂ γInv Ω Ω') {x : ℝ × ℝ} (hx : x ∈ Ω) :
    DifferentiableAt ℝ (fun y ↦ (γ₁ y, γ₂ y)) x :=
  (h.contDiffOn_fwd.contDiffAt (h.isOpen_dom.mem_nhds hx)).differentiableAt (by norm_num)

theorem differentiableAt_inv (h : IsCharDiffeoOn γ₁ γ₂ γInv Ω Ω') {z : ℝ × ℝ} (hz : z ∈ Ω') :
    DifferentiableAt ℝ γInv z :=
  (h.contDiffOn_inv.contDiffAt (h.isOpen_codom.mem_nhds hz)).differentiableAt (by norm_num)

theorem contDiffAt_fwd (h : IsCharDiffeoOn γ₁ γ₂ γInv Ω Ω') {x : ℝ × ℝ} (hx : x ∈ Ω) :
    ContDiffAt ℝ 2 (fun y ↦ (γ₁ y, γ₂ y)) x :=
  h.contDiffOn_fwd.contDiffAt (h.isOpen_dom.mem_nhds hx)

theorem contDiffAt_inv (h : IsCharDiffeoOn γ₁ γ₂ γInv Ω Ω') {z : ℝ × ℝ} (hz : z ∈ Ω') :
    ContDiffAt ℝ 2 γInv z :=
  h.contDiffOn_inv.contDiffAt (h.isOpen_codom.mem_nhds hz)

end IsCharDiffeoOn

/-- Definition 1: Curvilinear characteristic parallelogram
`Π = {x | γ₁(x) ∈ [l₁, l₂] ∧ γ₂(x) ∈ [r₁, r₂]}`. -/
def charParallelogram (γ₁ γ₂ : ℝ × ℝ → ℝ) (l₁ l₂ r₁ r₂ : ℝ) : Set (ℝ × ℝ) :=
  {x | γ₁ x ∈ Icc l₁ l₂ ∧ γ₂ x ∈ Icc r₁ r₂}

@[simp]
theorem mem_charParallelogram_iff (γ₁ γ₂ : ℝ × ℝ → ℝ) (l₁ l₂ r₁ r₂ : ℝ) (x : ℝ × ℝ) :
    x ∈ charParallelogram γ₁ γ₂ l₁ l₂ r₁ r₂ ↔ γ₁ x ∈ Icc l₁ l₂ ∧ γ₂ x ∈ Icc r₁ r₂ := by
  rfl

/-- Definition 2: Vertices of `Π` are points `x` satisfying `γ₁(x) = l_i` and `γ₂(x) = r_j` for
`i, j ∈ {1, 2}`. -/
def IsCharVertex (γ₁ γ₂ : ℝ × ℝ → ℝ) (l₁ l₂ r₁ r₂ : ℝ) (x : ℝ × ℝ) : Prop :=
  (γ₁ x = l₁ ∨ γ₁ x = l₂) ∧ (γ₂ x = r₁ ∨ γ₂ x = r₂)

@[simp]
theorem isCharVertex_iff (γ₁ γ₂ : ℝ × ℝ → ℝ) (l₁ l₂ r₁ r₂ : ℝ) (x : ℝ × ℝ) :
    IsCharVertex γ₁ γ₂ l₁ l₂ r₁ r₂ x ↔ (γ₁ x = l₁ ∨ γ₁ x = l₂) ∧ (γ₂ x = r₁ ∨ γ₂ x = r₂) := by
  rfl

/-- Definition 3: Opposite vertices of `Π` are vertices `x₁`, `x₂` with `γ₁(x₁) ≠ γ₁(x₂)` and
`γ₂(x₁) ≠ γ₂(x₂)`. -/
def AreOppositeVertices (γ₁ γ₂ : ℝ × ℝ → ℝ) (l₁ l₂ r₁ r₂ : ℝ)
    (x₁ x₂ : ℝ × ℝ) : Prop :=
  IsCharVertex γ₁ γ₂ l₁ l₂ r₁ r₂ x₁ ∧
    IsCharVertex γ₁ γ₂ l₁ l₂ r₁ r₂ x₂ ∧
    γ₁ x₁ ≠ γ₁ x₂ ∧ γ₂ x₁ ≠ γ₂ x₂

@[simp]
theorem areOppositeVertices_iff (γ₁ γ₂ : ℝ × ℝ → ℝ) (l₁ l₂ r₁ r₂ : ℝ)
    (x₁ x₂ : ℝ × ℝ) :
    AreOppositeVertices γ₁ γ₂ l₁ l₂ r₁ r₂ x₁ x₂ ↔
      IsCharVertex γ₁ γ₂ l₁ l₂ r₁ r₂ x₁ ∧
        IsCharVertex γ₁ γ₂ l₁ l₂ r₁ r₂ x₂ ∧
        γ₁ x₁ ≠ γ₁ x₂ ∧ γ₂ x₁ ≠ γ₂ x₂ := by
  rfl

/-- Coefficient `β(x)` of `∂_{y₁} ∂_{y₂} v` in the characteristic coordinate system:
`β = 2 (a ∂_{x₁} γ₁ ∂_{x₁} γ₂ + b (∂_{x₂} γ₂ ∂_{x₁} γ₁ + ∂_{x₂} γ₁ ∂_{x₁} γ₂) +`
`c ∂_{x₂} γ₁ ∂_{x₂} γ₂)`. -/
def betaCoeff (a b c γ₁ γ₂ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  2 * (a x * partialX₁ γ₁ x * partialX₁ γ₂ x +
    b x * (partialX₂ γ₂ x * partialX₁ γ₁ x + partialX₂ γ₁ x * partialX₁ γ₂ x) +
    c x * partialX₂ γ₁ x * partialX₂ γ₂ x)

theorem betaCoeff_def (a b c γ₁ γ₂ : ℝ × ℝ → ℝ) :
    betaCoeff a b c γ₁ γ₂ = fun x ↦
      2 * (a x * partialX₁ γ₁ x * partialX₁ γ₂ x +
        b x * (partialX₂ γ₂ x * partialX₁ γ₁ x + partialX₂ γ₁ x * partialX₁ γ₂ x) +
        c x * partialX₂ γ₁ x * partialX₂ γ₂ x) := by rfl

@[simp]
theorem betaCoeff_apply (a b c γ₁ γ₂ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    betaCoeff a b c γ₁ γ₂ x =
      2 * (a x * partialX₁ γ₁ x * partialX₁ γ₂ x +
        b x * (partialX₂ γ₂ x * partialX₁ γ₁ x + partialX₂ γ₁ x * partialX₁ γ₂ x) +
        c x * partialX₂ γ₁ x * partialX₂ γ₂ x) := by rfl

/-- Transformed right-hand side `K(z, p, q, r)` in Section 3 (line 218). -/
def kernelK (a b c : ℝ × ℝ → ℝ) (f : (ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ)
    (γ₁ γ₂ : ℝ × ℝ → ℝ) (γInv : ℝ × ℝ → ℝ × ℝ)
    (z : ℝ × ℝ) (p q r : ℝ) : ℝ :=
  f (γInv z, (p, q, r)) -
    hyperbolicOp a b c γ₁ (γInv z) *
      (q * partialX₁ (fun w ↦ (γInv w).1) z + r * partialX₁ (fun w ↦ (γInv w).2) z) -
    hyperbolicOp a b c γ₂ (γInv z) *
      (q * partialX₂ (fun w ↦ (γInv w).1) z + r * partialX₂ (fun w ↦ (γInv w).2) z)

theorem kernelK_def (a b c : ℝ × ℝ → ℝ) (f : (ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ)
    (γ₁ γ₂ : ℝ × ℝ → ℝ) (γInv : ℝ × ℝ → ℝ × ℝ) :
    kernelK a b c f γ₁ γ₂ γInv = fun z p q r ↦
      f (γInv z, (p, q, r)) -
        hyperbolicOp a b c γ₁ (γInv z) *
          (q * partialX₁ (fun w ↦ (γInv w).1) z + r * partialX₁ (fun w ↦ (γInv w).2) z) -
        hyperbolicOp a b c γ₂ (γInv z) *
          (q * partialX₂ (fun w ↦ (γInv w).1) z + r * partialX₂ (fun w ↦ (γInv w).2) z) := by
  rfl

@[simp]
theorem kernelK_apply (a b c : ℝ × ℝ → ℝ) (f : (ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ)
    (γ₁ γ₂ : ℝ × ℝ → ℝ) (γInv : ℝ × ℝ → ℝ × ℝ)
    (z : ℝ × ℝ) (p q r : ℝ) :
    kernelK a b c f γ₁ γ₂ γInv z p q r =
      f (γInv z, (p, q, r)) -
        hyperbolicOp a b c γ₁ (γInv z) *
          (q * partialX₁ (fun w ↦ (γInv w).1) z + r * partialX₁ (fun w ↦ (γInv w).2) z) -
        hyperbolicOp a b c γ₂ (γInv z) *
          (q * partialX₂ (fun w ↦ (γInv w).1) z + r * partialX₂ (fun w ↦ (γInv w).2) z) := by
  rfl

/-- Normalized transformed kernel `K̃(z, p, q, r) = β(γ⁻¹(z))⁻¹ K(z, p, q, r)`
in Section 3 (line 221). -/
def kernelKTilde (a b c : ℝ × ℝ → ℝ) (f : (ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ)
    (γ₁ γ₂ : ℝ × ℝ → ℝ) (γInv : ℝ × ℝ → ℝ × ℝ)
    (z : ℝ × ℝ) (p q r : ℝ) : ℝ :=
  (betaCoeff a b c γ₁ γ₂ (γInv z))⁻¹ * kernelK a b c f γ₁ γ₂ γInv z p q r

theorem kernelKTilde_def (a b c : ℝ × ℝ → ℝ) (f : (ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ)
    (γ₁ γ₂ : ℝ × ℝ → ℝ) (γInv : ℝ × ℝ → ℝ × ℝ) :
    kernelKTilde a b c f γ₁ γ₂ γInv = fun z p q r ↦
      (betaCoeff a b c γ₁ γ₂ (γInv z))⁻¹ * kernelK a b c f γ₁ γ₂ γInv z p q r := by rfl

@[simp]
theorem kernelKTilde_apply (a b c : ℝ × ℝ → ℝ) (f : (ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ)
    (γ₁ γ₂ : ℝ × ℝ → ℝ) (γInv : ℝ × ℝ → ℝ × ℝ)
    (z : ℝ × ℝ) (p q r : ℝ) :
    kernelKTilde a b c f γ₁ γ₂ γInv z p q r =
      (betaCoeff a b c γ₁ γ₂ (γInv z))⁻¹ * kernelK a b c f γ₁ γ₂ γInv z p q r := by rfl

end ParallelogramDefs

end Papers.arxiv_2204_09408

end
