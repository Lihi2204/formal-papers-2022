module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serena Dipierro, Aram Karakhanyan, Enrico
   Valdinoci, "Classification of global solutions of a free boundary problem in the plane",
   arXiv:2203.11663, https://arxiv.org/abs/2203.11663, DOI: https://doi.org/10.4171/ifb/494.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Planar Polar Laplacian and Homogeneous PDE-to-ODE Reduction

Planar coordinates, rotations/reflections, the polar Euclidean Laplacian on
`EuclideanSpace ℝ (Fin 2)`, `C^2` regularity equivalence on open polar cones for positively
homogeneous functions, and Section 3 Lemma 3.1 of Dipierro–Karakhanyan–Valdinoci,
*Classification of global solutions of a free boundary problem in the plane* (`arXiv:2203.11663`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations (in `namespace Papers.arxiv_2203_11663`)

* Coordinates, cones, isometries: `vec2`, `polarPoint`, `polarCone`, `polarSector`,
  `isOpen_polarCone`, `isConnected_polarSector`, `rot2D`, `refl2D`, `laplacian_comp_rot2D`,
  `laplacian_comp_refl2D`.
* Polar Laplacian & regularity: `laplacianWithin_eq_laplacian_of_mem_open`,
  `polar_laplacian_formula`, `contDiffOn_polarCone_iff_of_homogeneous`,
  `contDiffOn_angular_iff`, `contDiffOn_polarCone_iff_angular`.
* Section 3 Lemma 3.1 (, Eq. ):
  `laplacian_polarPoint_homogeneous`, `polar_laplacian_sub_rhs_eq`, `lemma_3_1_forward`,
  `lemma_3_1_backward`, `lemma_3_1_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_11663

open Filter InnerProductSpace Laplacian Set
open scoped ContDiff Real Topology

/-! ### Planar Coordinates, Polar Cones, Rotations, and Reflections -/

/-- Construct a vector in `EuclideanSpace ℝ (Fin 2)` from its two Cartesian coordinates. -/
noncomputable def vec2 (x₁ x₂ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x₁, x₂]
/-- Definitional unfolding of `vec2`. -/
theorem vec2_def (x₁ x₂ : ℝ) :
    vec2 x₁ x₂ = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x₁, x₂] := by rfl
/-- Zeroth Cartesian coordinate of `vec2 x₁ x₂`. -/
@[simp] theorem vec2_apply_zero (x₁ x₂ : ℝ) : vec2 x₁ x₂ 0 = x₁ := by rfl
/-- First Cartesian coordinate of `vec2 x₁ x₂`. -/
@[simp] theorem vec2_apply_one (x₁ x₂ : ℝ) : vec2 x₁ x₂ 1 = x₂ := by rfl
/-- Eta expansion of any vector in `EuclideanSpace ℝ (Fin 2)` via `vec2`. -/
@[simp] theorem vec2_eta (x : EuclideanSpace ℝ (Fin 2)) : vec2 (x 0) (x 1) = x := by
  ext i; fin_cases i <;> simp

/-- Extensionality for vectors in `EuclideanSpace ℝ (Fin 2)`. -/
theorem vec2_ext {x y : EuclideanSpace ℝ (Fin 2)} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i <;> assumption

/-- Zero vector in `vec2` coordinates. -/
@[simp] theorem vec2_zero : vec2 0 0 = 0 := vec2_ext (by simp) (by simp)
/-- Addition in `vec2` coordinates. -/
@[simp] theorem vec2_add (x₁ x₂ y₁ y₂ : ℝ) :
    vec2 x₁ x₂ + vec2 y₁ y₂ = vec2 (x₁ + y₁) (x₂ + y₂) := vec2_ext (by simp) (by simp)
/-- Scalar multiplication in `vec2` coordinates. -/
@[simp] theorem vec2_smul (c x₁ x₂ : ℝ) :
    c • vec2 x₁ x₂ = vec2 (c * x₁) (c * x₂) := vec2_ext (by simp) (by simp)
/-- Negation in `vec2` coordinates. -/
@[simp] theorem vec2_neg (x₁ x₂ : ℝ) : -vec2 x₁ x₂ = vec2 (-x₁) (-x₂) :=
  vec2_ext (by simp) (by simp)
/-- Subtraction in `vec2` coordinates. -/
@[simp] theorem vec2_sub (x₁ x₂ y₁ y₂ : ℝ) :
    vec2 x₁ x₂ - vec2 y₁ y₂ = vec2 (x₁ - y₁) (x₂ - y₂) := vec2_ext (by simp) (by simp)
/-- Injectivity of `vec2`. -/
@[simp] theorem vec2_inj {x₁ x₂ y₁ y₂ : ℝ} :
    vec2 x₁ x₂ = vec2 y₁ y₂ ↔ x₁ = y₁ ∧ x₂ = y₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg (fun v ↦ v 0) h, by simpa using congrArg (fun v ↦ v 1) h⟩,
   fun ⟨h1, h2⟩ ↦ by subst h1 h2; rfl⟩
/-- Squared Euclidean norm of `vec2 x₁ x₂`. -/
@[simp] theorem norm_vec2_sq (x₁ x₂ : ℝ) : ‖vec2 x₁ x₂‖ ^ 2 = x₁ ^ 2 + x₂ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, vec2_apply_zero, vec2_apply_one]
/-- Euclidean inner product in `vec2` coordinates. -/
@[simp] theorem inner_vec2 (x₁ x₂ y₁ y₂ : ℝ) :
    ⟪vec2 x₁ x₂, vec2 y₁ y₂⟫_ℝ = x₁ * y₁ + x₂ * y₂ := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- Smoothness of `(x₁, x₂) ↦ vec2 x₁ x₂` to arbitrary order. -/
theorem contDiff_vec2 {m : WithTop ℕ∞} : ContDiff ℝ m (fun p : ℝ × ℝ ↦ vec2 p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ vec2 p.1 p.2) =
      fun p : ℝ × ℝ ↦ p.1 • vec2 1 0 + p.2 • vec2 0 1 :=
    funext fun _ ↦ vec2_ext (by simp) (by simp)
  rw [heq]; exact (contDiff_fst.smul contDiff_const).add (contDiff_snd.smul contDiff_const)

/-- Continuity of `(x₁, x₂) ↦ vec2 x₁ x₂`. -/
theorem continuous_vec2 : Continuous (fun p : ℝ × ℝ ↦ vec2 p.1 p.2) :=
  (contDiff_vec2 (m := 0)).continuous

/-- Planar point `(r cos θ, r sin θ)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def polarPoint (r θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (r * Real.cos θ) (r * Real.sin θ)
/-- Definitional unfolding of `polarPoint`. -/
theorem polarPoint_def (r θ : ℝ) :
    polarPoint r θ = vec2 (r * Real.cos θ) (r * Real.sin θ) := by rfl
/-- Zeroth coordinate of `polarPoint r θ`. -/
@[simp] theorem polarPoint_apply_zero (r θ : ℝ) : polarPoint r θ 0 = r * Real.cos θ := by rfl
/-- First coordinate of `polarPoint r θ`. -/
@[simp] theorem polarPoint_apply_one (r θ : ℝ) : polarPoint r θ 1 = r * Real.sin θ := by rfl
/-- At radius `0`, `polarPoint 0 θ = 0`. -/
@[simp] theorem polarPoint_zero_radius (θ : ℝ) : polarPoint 0 θ = 0 :=
  vec2_ext (by simp) (by simp)
/-- `2π`-periodicity of `polarPoint r θ` in the angle `θ`. -/
@[simp] theorem polarPoint_add_two_pi (r θ : ℝ) :
    polarPoint r (θ + 2 * π) = polarPoint r θ :=
  vec2_ext (by simp [Real.cos_add_two_pi]) (by simp [Real.sin_add_two_pi])
/-- Squared Euclidean norm `‖polarPoint r θ‖ ^ 2 = r ^ 2`. -/
@[simp] theorem norm_polarPoint_sq (r θ : ℝ) : ‖polarPoint r θ‖ ^ 2 = r ^ 2 := by
  rw [polarPoint_def, norm_vec2_sq]
  linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
/-- Euclidean norm `‖polarPoint r θ‖ = r` for `r ≥ 0`. -/
@[simp] theorem norm_polarPoint {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖polarPoint r θ‖ = r := by
  nlinarith [norm_polarPoint_sq r θ, norm_nonneg (polarPoint r θ)]

/-- Polar representation of an arbitrary planar point `x`. -/
theorem exists_polarPoint (x : EuclideanSpace ℝ (Fin 2)) : ∃ θ : ℝ, polarPoint ‖x‖ θ = x := by
  by_cases hx : x = 0
  · exact ⟨0, by subst hx; simp⟩
  · let z : ℂ := ⟨x 0, x 1⟩
    have hnz : ‖z‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg z) (norm_nonneg x)).mp <| by
      rw [Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two]; ring
    have hz0 : z ≠ 0 := fun h0 ↦ hx (norm_eq_zero.mp (by rw [← hnz, h0, norm_zero]))
    have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    exact ⟨z.arg, vec2_ext
      (by simp only [polarPoint_apply_zero, Complex.cos_arg hz0, hnz]; field_simp [hxn]; rfl)
      (by simp only [polarPoint_apply_one, Complex.sin_arg, hnz]; field_simp [hxn]; rfl)⟩

/-- Smoothness of `(r, θ) ↦ polarPoint r θ` to arbitrary order. -/
theorem contDiff_polarPoint {m : WithTop ℕ∞} :
    ContDiff ℝ m (fun p : ℝ × ℝ ↦ polarPoint p.1 p.2) :=
  contDiff_vec2.comp ((contDiff_fst.mul (Real.contDiff_cos.comp contDiff_snd)).prodMk
    (contDiff_fst.mul (Real.contDiff_sin.comp contDiff_snd)))

/-- Continuity of `(r, θ) ↦ polarPoint r θ`. -/
theorem continuous_polarPoint : Continuous (fun p : ℝ × ℝ ↦ polarPoint p.1 p.2) :=
  (contDiff_polarPoint (m := 0)).continuous

/-- Open or general angular cone `{polarPoint r θ | r > 0, θ ∈ S}` in `ℝ²`. -/
def polarCone (S : Set ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∃ r > 0, ∃ θ ∈ S, x = polarPoint r θ}
/-- Definitional unfolding of `polarCone`. -/
theorem polarCone_def (S : Set ℝ) :
    polarCone S = {x | ∃ r > 0, ∃ θ ∈ S, x = polarPoint r θ} := by rfl
/-- Membership characterization for `polarCone S`. -/
@[simp] theorem mem_polarCone {S : Set ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ polarCone S ↔ ∃ r > 0, ∃ θ ∈ S, x = polarPoint r θ := Iff.rfl
/-- Points `polarPoint r θ` with `r > 0` and `θ ∈ S` belong to `polarCone S`. -/
theorem polarPoint_mem_polarCone {S : Set ℝ} {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ S) :
    polarPoint r θ ∈ polarCone S := ⟨r, hr, θ, hθ, rfl⟩

/-- Polar sector `{polarPoint r θ | r > 0, θ ∈ (θ₀, θ₁)}` in `ℝ²`. -/
def polarSector (θ₀ θ₁ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := polarCone (Ioo θ₀ θ₁)
/-- Definitional unfolding of `polarSector`. -/
theorem polarSector_def (θ₀ θ₁ : ℝ) : polarSector θ₀ θ₁ = polarCone (Ioo θ₀ θ₁) := by rfl
/-- Membership characterization for `polarSector θ₀ θ₁`. -/
@[simp] theorem mem_polarSector {θ₀ θ₁ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ polarSector θ₀ θ₁ ↔ ∃ r > 0, ∃ θ ∈ Ioo θ₀ θ₁, x = polarPoint r θ := Iff.rfl

private noncomputable def rot2DLin (α : ℝ) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := vec2 (Real.cos α * x 0 - Real.sin α * x 1)
    (Real.sin α * x 0 + Real.cos α * x 1)
  map_add' x y := vec2_ext (by simp; ring) (by simp; ring)
  map_smul' c x := vec2_ext (by simp; ring) (by simp; ring)

private lemma rot2DLin_comp_neg (α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rot2DLin (-α) (rot2DLin α x) = x := by
  refine vec2_ext ?_ ?_ <;>
    simp only [rot2DLin, LinearMap.coe_mk, AddHom.coe_mk, vec2_apply_zero, vec2_apply_one,
      Real.cos_neg, Real.sin_neg]
  · linear_combination x 0 * Real.cos_sq_add_sin_sq α
  · linear_combination x 1 * Real.cos_sq_add_sin_sq α

/-- Planar rotation by angle `α` as a linear isometry equivalence of
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def rot2D (α : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toLinearEquiv :=
    { rot2DLin α with
      invFun := rot2DLin (-α)
      left_inv := rot2DLin_comp_neg α
      right_inv := fun x ↦ by simpa [neg_neg] using rot2DLin_comp_neg (-α) x }
  norm_map' x := by
    change ‖rot2DLin α x‖ = ‖x‖
    have hsq : ‖rot2DLin α x‖ ^ 2 = ‖x‖ ^ 2 := by
      simp only [rot2DLin, LinearMap.coe_mk, AddHom.coe_mk, norm_vec2_sq]
      rw [← vec2_eta x, norm_vec2_sq]; simp only [vec2_apply_zero, vec2_apply_one]
      linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.cos_sq_add_sin_sq α
    nlinarith [norm_nonneg (rot2DLin α x), norm_nonneg x]

/-- Coordinate formula for `rot2D α`. -/
theorem rot2D_apply (α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rot2D α x = vec2 (Real.cos α * x 0 - Real.sin α * x 1)
      (Real.sin α * x 0 + Real.cos α * x 1) := by rfl
/-- Zeroth coordinate of `rot2D α x`. -/
@[simp] theorem rot2D_apply_zero (α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rot2D α x 0 = Real.cos α * x 0 - Real.sin α * x 1 := by rfl
/-- First coordinate of `rot2D α x`. -/
@[simp] theorem rot2D_apply_one (α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rot2D α x 1 = Real.sin α * x 0 + Real.cos α * x 1 := by rfl
/-- Action of `rot2D α` on polar coordinates:
`rot2D α (polarPoint r θ) = polarPoint r (θ + α)`. -/
@[simp] theorem rot2D_polarPoint (α r θ : ℝ) :
    rot2D α (polarPoint r θ) = polarPoint r (θ + α) := by
  refine vec2_ext ?_ ?_ <;>
    simp only [rot2D_apply_zero, rot2D_apply_one, polarPoint_apply_zero, polarPoint_apply_one,
      Real.cos_add, Real.sin_add] <;> ring
/-- Rotation by `0` is the identity isometry. -/
@[simp] theorem rot2D_zero :
    rot2D 0 = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)) := by
  ext x i; fin_cases i <;> simp
/-- Composition law `rot2D α (rot2D β x) = rot2D (α + β) x`. -/
@[simp] theorem rot2D_add (α β : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rot2D α (rot2D β x) = rot2D (α + β) x := by
  refine vec2_ext ?_ ?_ <;>
    simp only [rot2D_apply_zero, rot2D_apply_one, Real.cos_add, Real.sin_add] <;> ring
/-- Inverse of `rot2D α` is `rot2D (-α)`. -/
@[simp] theorem rot2D_symm (α : ℝ) : (rot2D α).symm = rot2D (-α) :=
  LinearIsometryEquiv.ext fun x ↦
    (rot2D α).symm_apply_eq.mpr (by rw [rot2D_add, add_neg_cancel, rot2D_zero]; rfl)

/-- Reflection across the horizontal axis `(x₀, x₁) ↦ (x₀, -x₁)`. -/
noncomputable def refl2D : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toLinearEquiv :=
    { toFun := fun x ↦ vec2 (x 0) (-x 1)
      map_add' := fun x y ↦ vec2_ext (by simp) (by simp; ring)
      map_smul' := fun c x ↦ vec2_ext (by simp) (by simp)
      invFun := fun x ↦ vec2 (x 0) (-x 1)
      left_inv := fun x ↦ vec2_ext (by simp) (by simp)
      right_inv := fun x ↦ vec2_ext (by simp) (by simp) }
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    change ‖vec2 (x 0) (-x 1)‖ ^ 2 = ‖x‖ ^ 2
    rw [norm_vec2_sq, ← vec2_eta x, norm_vec2_sq]; simp

/-- Coordinate formula for `refl2D`. -/
theorem refl2D_apply (x : EuclideanSpace ℝ (Fin 2)) :
    refl2D x = vec2 (x 0) (-x 1) := by rfl
/-- Zeroth coordinate of `refl2D x`. -/
@[simp] theorem refl2D_apply_zero (x : EuclideanSpace ℝ (Fin 2)) : refl2D x 0 = x 0 := by rfl
/-- First coordinate of `refl2D x`. -/
@[simp] theorem refl2D_apply_one (x : EuclideanSpace ℝ (Fin 2)) : refl2D x 1 = -x 1 := by rfl
/-- Action of `refl2D` on polar coordinates: `refl2D (polarPoint r θ) = polarPoint r (-θ)`. -/
@[simp] theorem refl2D_polarPoint (r θ : ℝ) : refl2D (polarPoint r θ) = polarPoint r (-θ) :=
  vec2_ext (by simp) (by simp)
/-- Involution property `refl2D (refl2D x) = x`. -/
@[simp] theorem refl2D_refl2D (x : EuclideanSpace ℝ (Fin 2)) : refl2D (refl2D x) = x :=
  vec2_ext (by simp) (by simp)
/-- Self-inverse property `refl2D.symm = refl2D`. -/
@[simp] theorem refl2D_symm : refl2D.symm = refl2D :=
  LinearIsometryEquiv.ext fun x ↦ refl2D.symm_apply_eq.mpr (refl2D_refl2D x).symm

/-- Rotation invariance of the planar Laplacian. -/
theorem laplacian_comp_rot2D (α : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    Δ (u ∘ rot2D α) = (Δ u) ∘ rot2D α :=
  TauCeti.laplacian_comp_linearIsometryEquiv_right (rot2D α) u

/-- Reflection invariance of the planar Laplacian. -/
theorem laplacian_comp_refl2D (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    Δ (u ∘ refl2D) = (Δ u) ∘ refl2D :=
  TauCeti.laplacian_comp_linearIsometryEquiv_right refl2D u

private noncomputable def prodToVec2 : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := vec2 p.1 p.2
  map_add' p q := vec2_ext (by simp) (by simp)
  map_smul' c p := vec2_ext (by simp) (by simp)
  invFun x := (x 0, x 1)
  left_inv p := by ext <;> simp
  right_inv x := vec2_eta x
  continuous_toFun := continuous_vec2
  continuous_invFun := (EuclideanSpace.proj (0 : Fin 2)).continuous.prodMk
    (EuclideanSpace.proj (1 : Fin 2)).continuous

/-- Openness of `polarCone S` whenever `S : Set ℝ` is open. -/
theorem isOpen_polarCone {S : Set ℝ} (hS : IsOpen S) : IsOpen (polarCone S) := by
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨r, hr, θ, hθ, rfl⟩
  let V : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ (Ioo (-π) π ∩ (fun φ ↦ φ + θ) ⁻¹' S)
  have hV_open : IsOpen V :=
    isOpen_Ioi.prod (isOpen_Ioo.inter (hS.preimage (continuous_id.add continuous_const)))
  let F : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun y ↦ prodToVec2.symm (rot2D (-θ) y)
  refine ⟨F ⁻¹' (polarCoord.source ∩ polarCoord ⁻¹' V), fun y hy ↦ ?_,
    (polarCoord.continuousOn_toFun.isOpen_inter_preimage polarCoord.open_source hV_open).preimage
      (prodToVec2.symm.continuous.comp (rot2D (-θ)).continuous), ?_⟩
  · rcases hy with ⟨hy_src, hr', _, hφ_S⟩
    have hrot : rot2D (-θ) y = polarPoint (polarCoord (F y)).1 (polarCoord (F y)).2 := by
      calc rot2D (-θ) y = prodToVec2 (F y) := (prodToVec2.apply_symm_apply _).symm
        _ = prodToVec2 (polarCoord.symm (polarCoord (F y))) := by
            rw [polarCoord.left_inv hy_src]
        _ = polarPoint (polarCoord (F y)).1 (polarCoord (F y)).2 := by rfl
    exact ⟨(polarCoord (F y)).1, hr', (polarCoord (F y)).2 + θ, hφ_S,
      by rw [← rot2D_polarPoint, ← hrot]; simp⟩
  · have hFx : F (polarPoint r θ) = (r, 0) := by
      dsimp only [F]; rw [rot2D_polarPoint, add_neg_cancel]
      exact Prod.ext (by change polarPoint r 0 0 = r; simp)
        (by change polarPoint r 0 1 = 0; simp)
    have harg0 : Complex.arg (Complex.equivRealProd.symm (r, 0)) = 0 := by
      simpa [Complex.equivRealProd_symm_apply] using Complex.arg_ofReal_of_nonneg hr.le
    refine ⟨by rw [hFx]; left; exact hr, ?_⟩
    rw [Set.mem_preimage, hFx, polarCoord_apply, harg0]
    exact ⟨by simpa [Real.sqrt_sq hr.le] using hr,
      ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩, by simpa using hθ⟩

/-- Openness of `polarSector θ₀ θ₁`. -/
theorem isOpen_polarSector (θ₀ θ₁ : ℝ) : IsOpen (polarSector θ₀ θ₁) :=
  isOpen_polarCone isOpen_Ioo

/-- Connectedness of `polarSector θ₀ θ₁` for `θ₀ < θ₁`. -/
theorem isConnected_polarSector {θ₀ θ₁ : ℝ} (h : θ₀ < θ₁) :
    IsConnected (polarSector θ₀ θ₁) := by
  have himg : (fun p : ℝ × ℝ ↦ polarPoint p.1 p.2) '' (Ioi (0 : ℝ) ×ˢ Ioo θ₀ θ₁) =
      polarSector θ₀ θ₁ := by ext x; simp [polarSector_def, polarCone_def, eq_comm]
  rw [← himg]
  exact ((convex_Ioi (0 : ℝ)).isConnected nonempty_Ioi).prod
    ((convex_Ioo θ₀ θ₁).isConnected (nonempty_Ioo.mpr h))
    |>.image _ continuous_polarPoint.continuousOn

/-! ### Open-Domain Laplacian and Polar Laplacian Formula -/

/-- On an open set `U`, `(Δ[U] u) x = Δ u x` at every `x ∈ U`. -/
theorem laplacianWithin_eq_laplacian_of_mem_open
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} (hU : IsOpen U) {u : E → F} {x : E} (hx : x ∈ U) :
    (Δ[U] u) x = Δ u x := by
  simp [laplacianWithin, Laplacian.laplacian, tensorIteratedFDerivWithinTwo,
    tensorIteratedFDerivTwo, bilinearIteratedFDerivWithinTwo, bilinearIteratedFDerivTwo,
    fderivWithin_fderivWithin_eq_of_mem_nhds (hU.mem_nhds hx)]

private lemma hasDerivAt_polarPoint_zero_angle (r : ℝ) :
    HasDerivAt (fun ρ ↦ polarPoint ρ 0) (EuclideanSpace.basisFun (Fin 2) ℝ 0) r := by
  have heq : (fun ρ ↦ polarPoint ρ 0) = fun ρ ↦ ρ • EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
    ext ρ i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  rw [heq]; simpa using (hasDerivAt_id' r).smul_const (EuclideanSpace.basisFun (Fin 2) ℝ 0)

private lemma hasDerivAt_polarPoint_angle (r θ : ℝ) :
    HasDerivAt (fun φ ↦ polarPoint r φ)
      ((-r * Real.sin θ) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        (r * Real.cos θ) • EuclideanSpace.basisFun (Fin 2) ℝ 1) θ := by
  have heq : (fun φ ↦ polarPoint r φ) =
      fun φ ↦ (r * Real.cos φ) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        (r * Real.sin φ) • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext φ i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  rw [heq]
  refine (((Real.hasDerivAt_cos θ).const_mul r).smul_const _).fun_add
    (((Real.hasDerivAt_sin θ).const_mul r).smul_const _)
    |>.congr_deriv ?_
  ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]

private lemma hasDerivAt_comp_polarPoint_angle {f : EuclideanSpace ℝ (Fin 2) → ℝ} {r θ : ℝ}
    (hf : DifferentiableAt ℝ f (polarPoint r θ)) :
    HasDerivAt (fun φ ↦ f (polarPoint r φ))
      ((-r * Real.sin θ) * fderiv ℝ f (polarPoint r θ) (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
        (r * Real.cos θ) * fderiv ℝ f (polarPoint r θ) (EuclideanSpace.basisFun (Fin 2) ℝ 1))
      θ := by
  refine (hf.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_polarPoint_angle r θ)).congr_deriv ?_
  simp only [map_add, map_smul, smul_eq_mul]

private lemma polar_laplacian_formula_zero {v : EuclideanSpace ℝ (Fin 2) → ℝ} {r : ℝ}
    (hv : ContDiffAt ℝ 2 v (polarPoint r 0)) :
    r ^ 2 * Δ v (polarPoint r 0) =
      r ^ 2 * deriv (fun ρ ↦ deriv (fun ρ' ↦ v (polarPoint ρ' 0)) ρ) r +
        r * deriv (fun ρ ↦ v (polarPoint ρ 0)) r +
        deriv (fun φ ↦ deriv (fun φ' ↦ v (polarPoint r φ')) φ) 0 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hv_diff := hv.differentiableAt (by norm_num)
  have hDv_diff := (hv.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hΔ : Δ v (polarPoint r 0) =
      fderiv ℝ (fderiv ℝ v) (polarPoint r 0) (b 0) (b 0) +
        fderiv ℝ (fderiv ℝ v) (polarPoint r 0) (b 1) (b 1) := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis v b]; dsimp only
    rw [Fin.sum_univ_two, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]; rfl
  have hr1 : deriv (fun ρ ↦ v (polarPoint ρ 0)) r = fderiv ℝ v (polarPoint r 0) (b 0) :=
    (hv_diff.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_polarPoint_zero_angle r)).deriv
  have hr_ev : (fun ρ ↦ deriv (fun ρ' ↦ v (polarPoint ρ' 0)) ρ) =ᶠ[𝓝 r]
      fun ρ ↦ fderiv ℝ v (polarPoint ρ 0) (b 0) := by
    filter_upwards [(hasDerivAt_polarPoint_zero_angle r).continuousAt.eventually
      ((hv.eventually (by norm_num)).mono fun _ hx ↦ hx.differentiableAt (by norm_num))] with ρ hρ
    exact (hρ.hasFDerivAt.comp_hasDerivAt ρ (hasDerivAt_polarPoint_zero_angle ρ)).deriv
  have hDw_diff (w) := (hDv_diff.hasFDerivAt.clm_apply
    (differentiableAt_const w).hasFDerivAt).differentiableAt
  have hDw_fderiv (w) : fderiv ℝ (fun y ↦ fderiv ℝ v y w) (polarPoint r 0) w =
      fderiv ℝ (fderiv ℝ v) (polarPoint r 0) w w := by
    rw [fderiv_clm_apply hDv_diff (differentiableAt_const _)]; simp
  have hD0_pol : HasDerivAt (fun ρ ↦ fderiv ℝ v (polarPoint ρ 0) (b 0))
      (fderiv ℝ (fun y ↦ fderiv ℝ v y (b 0)) (polarPoint r 0) (b 0)) r := by
    simpa [b, Function.comp_def] using
      (hDw_diff (b 0)).hasFDerivAt.comp_hasDerivAt r (hasDerivAt_polarPoint_zero_angle r)
  have hr2 : deriv (fun ρ ↦ deriv (fun ρ' ↦ v (polarPoint ρ' 0)) ρ) r =
      fderiv ℝ (fderiv ℝ v) (polarPoint r 0) (b 0) (b 0) := by
    rw [hr_ev.deriv_eq, hD0_pol.deriv, hDw_fderiv (b 0)]
  have hθ_ev : (fun φ ↦ deriv (fun φ' ↦ v (polarPoint r φ')) φ) =ᶠ[𝓝 0]
      fun φ ↦ (-r * Real.sin φ) * fderiv ℝ v (polarPoint r φ) (b 0) +
        (r * Real.cos φ) * fderiv ℝ v (polarPoint r φ) (b 1) := by
    filter_upwards [(hasDerivAt_polarPoint_angle r 0).continuousAt.eventually
      ((hv.eventually (by norm_num)).mono fun _ hx ↦ hx.differentiableAt (by norm_num))] with φ hφ
    exact (hasDerivAt_comp_polarPoint_angle hφ).deriv
  have hd_sin : HasDerivAt (fun φ ↦ -r * Real.sin φ) (-r) 0 := by
    simpa using (Real.hasDerivAt_sin 0).const_mul (-r)
  have hd_cos : HasDerivAt (fun φ ↦ r * Real.cos φ) 0 0 := by
    simpa using (Real.hasDerivAt_cos 0).const_mul r
  have hθ2 : deriv (fun φ ↦ deriv (fun φ' ↦ v (polarPoint r φ')) φ) 0 =
      -r * fderiv ℝ v (polarPoint r 0) (b 0) +
        r ^ 2 * fderiv ℝ (fderiv ℝ v) (polarPoint r 0) (b 1) (b 1) := by
    have hd_all := (hd_sin.fun_mul (hasDerivAt_comp_polarPoint_angle (hDw_diff (b 0)))).fun_add
      (hd_cos.fun_mul (hasDerivAt_comp_polarPoint_angle (hDw_diff (b 1))))
    rw [hθ_ev.deriv_eq, hd_all.deriv]
    simp only [Real.sin_zero, Real.cos_zero, mul_zero, zero_mul, add_zero]
    rw [show EuclideanSpace.basisFun (Fin 2) ℝ 1 = b 1 from rfl, hDw_fderiv (b 1)]; ring
  rw [hΔ, hr1, hr2, hθ2]; ring

private lemma deriv_comp_add_const_apply (f : ℝ → ℝ) (θ φ : ℝ) :
    deriv (fun s ↦ f (s + θ)) φ = deriv f (φ + θ) := by
  simpa using (deriv_comp_add_const f θ φ)

/-- **Polar Laplacian formula**: for any function `u` that is `C^2` at `polarPoint r θ`,
`r^2 Δu(polarPoint r θ) = r^2 ∂_r^2 u + r ∂_r u + ∂_θ^2 u`. -/
theorem polar_laplacian_formula {u : EuclideanSpace ℝ (Fin 2) → ℝ} {r θ : ℝ}
    (hu : ContDiffAt ℝ 2 u (polarPoint r θ)) :
    r ^ 2 * Δ u (polarPoint r θ) =
      r ^ 2 * deriv (fun ρ ↦ deriv (fun ρ' ↦ u (polarPoint ρ' θ)) ρ) r +
        r * deriv (fun ρ ↦ u (polarPoint ρ θ)) r +
        deriv (fun φ ↦ deriv (fun φ' ↦ u (polarPoint r φ')) φ) θ := by
  let v : EuclideanSpace ℝ (Fin 2) → ℝ := u ∘ rot2D θ
  have hu' : ContDiffAt ℝ 2 u (rot2D θ (polarPoint r 0)) := by
    simpa [rot2D_polarPoint] using hu
  have hv_cd : ContDiffAt ℝ 2 v (polarPoint r 0) :=
    hu'.comp (polarPoint r 0)
      (rot2D θ).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt
  have h0 := polar_laplacian_formula_zero hv_cd
  have hΔv : Δ v (polarPoint r 0) = Δ u (polarPoint r θ) := by
    simpa [v, Function.comp_apply, rot2D_polarPoint] using
      congrFun (laplacian_comp_rot2D θ u) (polarPoint r 0)
  have hr_eq : (fun ρ ↦ v (polarPoint ρ 0)) = fun ρ ↦ u (polarPoint ρ θ) := by
    ext ρ; simp [v, rot2D_polarPoint]
  have hθ_eq : deriv (fun φ ↦ deriv (fun φ' ↦ v (polarPoint r φ')) φ) 0 =
      deriv (fun φ ↦ deriv (fun φ' ↦ u (polarPoint r φ')) φ) θ := by
    rw [show (fun φ ↦ v (polarPoint r φ)) = fun φ ↦ u (polarPoint r (φ + θ)) from
      funext fun φ ↦ by simp [v, rot2D_polarPoint]]
    simp_rw [deriv_comp_add_const_apply (fun φ' ↦ u (polarPoint r φ')) θ]
    simpa using deriv_comp_add_const_apply
      (fun φ ↦ deriv (fun φ' ↦ u (polarPoint r φ')) φ) θ 0
  rw [hΔv, hr_eq, hθ_eq] at h0; exact h0

private lemma contDiffOn_of_homogeneous_forward {a : ℝ} {S : Set ℝ} (hS : IsOpen S)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} {g : ℝ → ℝ}
    (hu : ∀ r > 0, ∀ θ ∈ S, u (polarPoint r θ) = r ^ a * g θ)
    (hucd : ContDiffOn ℝ 2 u (polarCone S)) : ContDiffOn ℝ 2 g S := by
  rw [hS.contDiffOn_iff]; intro θ hθ
  have hu_at := hucd.contDiffAt ((isOpen_polarCone hS).mem_nhds
    (polarPoint_mem_polarCone zero_lt_one hθ))
  have hpol_at : ContDiffAt ℝ 2 (fun φ ↦ polarPoint 1 φ) θ :=
    (contDiff_polarPoint.comp (contDiff_const.prodMk contDiff_id)).contDiffAt
  refine (hu_at.comp θ hpol_at).congr_of_eventuallyEq ?_
  filter_upwards [hS.mem_nhds hθ] with φ hφ
  dsimp only [Function.comp_def]; rw [hu 1 zero_lt_one φ hφ, Real.one_rpow, one_mul]

private lemma contDiffOn_of_homogeneous_backward {a : ℝ} {S : Set ℝ} (hS : IsOpen S)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} {g : ℝ → ℝ}
    (hu : ∀ r > 0, ∀ θ ∈ S, u (polarPoint r θ) = r ^ a * g θ)
    (hg_cd : ContDiffOn ℝ 2 g S) : ContDiffOn ℝ 2 u (polarCone S) := by
  rw [(isOpen_polarCone hS).contDiffOn_iff]
  rintro x ⟨r₀, hr₀, θ₀, hθ₀, rfl⟩
  let w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y ↦ rot2D (-θ₀) y
  let rMap : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ Real.sqrt (w y 0 ^ 2 + w y 1 ^ 2)
  let θMap : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ θ₀ + Real.arctan (w y 1 / w y 0)
  have hw_cd : ContDiff ℝ 2 w :=
    (rot2D (-θ₀)).toContinuousLinearEquiv.toContinuousLinearMap.contDiff
  have hw0_cd : ContDiff ℝ 2 fun y ↦ w y 0 := by
    simpa [Function.comp_def] using (EuclideanSpace.proj (0 : Fin 2)).contDiff.comp hw_cd
  have hw1_cd : ContDiff ℝ 2 fun y ↦ w y 1 := by
    simpa [Function.comp_def] using (EuclideanSpace.proj (1 : Fin 2)).contDiff.comp hw_cd
  have hx_w0 : w (polarPoint r₀ θ₀) 0 = r₀ := by simp [w, rot2D_polarPoint]
  have hx_w1 : w (polarPoint r₀ θ₀) 1 = 0 := by simp [w, rot2D_polarPoint]
  have hx_r : rMap (polarPoint r₀ θ₀) = r₀ := by simp [rMap, hx_w0, hx_w1, Real.sqrt_sq hr₀.le]
  have hx_θ : θMap (polarPoint r₀ θ₀) = θ₀ := by simp [θMap, hx_w1]
  have hθ_contOn : ContinuousOn θMap {y | 0 < w y 0} :=
    continuousOn_const.add (Real.continuous_arctan.continuousOn.comp
      (hw1_cd.continuous.continuousOn.div hw0_cd.continuous.continuousOn fun _ hy ↦ hy.ne')
      (mapsTo_univ _ _))
  have hU_open : IsOpen ({y | 0 < w y 0} ∩ θMap ⁻¹' S) :=
    hθ_contOn.isOpen_inter_preimage (isOpen_lt continuous_const hw0_cd.continuous) hS
  have hx_U : polarPoint r₀ θ₀ ∈ {y | 0 < w y 0} ∩ θMap ⁻¹' S :=
    ⟨by simpa [hx_w0] using hr₀, by simpa [hx_θ] using hθ₀⟩
  have hU_eq : u =ᶠ[𝓝 (polarPoint r₀ θ₀)] fun y ↦ rMap y ^ a * g (θMap y) := by
    filter_upwards [hU_open.mem_nhds hx_U] with y ⟨hy0, hyS⟩
    have hy0' : 0 < w y 0 := hy0
    have hr_pos : 0 < rMap y := Real.sqrt_pos.mpr (by positivity)
    have hsqrt_1 : Real.sqrt (1 + (w y 1 / w y 0) ^ 2) = rMap y / w y 0 := by
      rw [show 1 + (w y 1 / w y 0) ^ 2 = (w y 0 ^ 2 + w y 1 ^ 2) / w y 0 ^ 2 by
        field_simp [hy0'.ne'], Real.sqrt_div (by positivity), Real.sqrt_sq hy0'.le]
    have hsub : polarPoint (rMap y) (Real.arctan (w y 1 / w y 0)) = w y := by
      refine vec2_ext ?_ ?_
      · simp only [polarPoint_apply_zero, Real.cos_arctan, hsqrt_1]
        field_simp [hy0'.ne', hr_pos.ne']
      · simp only [polarPoint_apply_one, Real.sin_arctan, hsqrt_1]
        field_simp [hy0'.ne', hr_pos.ne']
    have hpol_y : polarPoint (rMap y) (θMap y) = y := by
      rw [show θMap y = Real.arctan (w y 1 / w y 0) + θ₀ from add_comm _ _, ← rot2D_polarPoint,
        hsub]; simp [w]
    rw [← hpol_y, hu (rMap y) hr_pos (θMap y) hyS, hpol_y]
  have hrMap_cd : ContDiffAt ℝ 2 rMap (polarPoint r₀ θ₀) :=
    ((hw0_cd.pow 2).add (hw1_cd.pow 2)).contDiffAt.sqrt (by rw [hx_w0, hx_w1]; positivity)
  have hθMap_cd : ContDiffAt ℝ 2 θMap (polarPoint r₀ θ₀) :=
    contDiffAt_const.add (Real.contDiff_arctan.contDiffAt.comp _
      (hw1_cd.contDiffAt.div hw0_cd.contDiffAt (by rw [hx_w0]; exact hr₀.ne')))
  have hrpow_cd : ContDiffAt ℝ 2 (fun y ↦ rMap y ^ a) (polarPoint r₀ θ₀) :=
    (Real.contDiffAt_rpow_const_of_ne (by rw [hx_r]; exact hr₀.ne')).comp _ hrMap_cd
  exact (hrpow_cd.mul ((hx_θ ▸ hg_cd.contDiffAt (hS.mem_nhds hθ₀)).comp
    (polarPoint r₀ θ₀) hθMap_cd)).congr_of_eventuallyEq hU_eq

/-- For a positively homogeneous function `u (polarPoint r θ) = r ^ a * g θ` on an open angular
set `S`, `u` is `C^2` on `polarCone S` iff `g` is `C^2` on `S`. -/
theorem contDiffOn_polarCone_iff_of_homogeneous {a : ℝ} {S : Set ℝ} (hS : IsOpen S)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} {g : ℝ → ℝ}
    (hu : ∀ r > 0, ∀ θ ∈ S, u (polarPoint r θ) = r ^ a * g θ) :
    ContDiffOn ℝ 2 u (polarCone S) ↔ ContDiffOn ℝ 2 g S :=
  ⟨contDiffOn_of_homogeneous_forward hS hu, contDiffOn_of_homogeneous_backward hS hu⟩

/-- Equivalence of `C^2` regularity between `g` and `y = (a / √2) g^{1 / a}` on an open set `S`
where `g > 0` and `a > 0`. -/
theorem contDiffOn_angular_iff {a : ℝ} (ha : 0 < a) {S : Set ℝ} (hS : IsOpen S)
    {g y : ℝ → ℝ} (hg : ∀ θ ∈ S, 0 < g θ)
    (hy : ∀ θ ∈ S, y θ = (a / Real.sqrt 2) * g θ ^ (1 / a)) :
    ContDiffOn ℝ 2 g S ↔ ContDiffOn ℝ 2 y S := by
  refine ⟨fun hgcd ↦ ?_, fun hycd ↦ ?_⟩
  · rw [hS.contDiffOn_iff]; intro θ hθ
    have hcd : ContDiffAt ℝ 2 (fun φ ↦ (a / Real.sqrt 2) * g φ ^ (1 / a)) θ :=
      contDiffAt_const.mul ((Real.contDiffAt_rpow_const_of_ne (hg θ hθ).ne').comp θ
        (hgcd.contDiffAt (hS.mem_nhds hθ)))
    exact hcd.congr_of_eventuallyEq (Filter.eventually_of_mem (hS.mem_nhds hθ) hy)
  · rw [hS.contDiffOn_iff]; intro θ hθ
    have hg_eq : g =ᶠ[𝓝 θ] fun φ ↦ (Real.sqrt 2 / a * y φ) ^ a := by
      filter_upwards [hS.mem_nhds hθ] with φ hφ
      rw [hy φ hφ, show Real.sqrt 2 / a * ((a / Real.sqrt 2) * g φ ^ (1 / a)) =
        g φ ^ (1 / a) by field_simp [ha.ne'], ← Real.rpow_mul (hg φ hφ).le,
        one_div_mul_cancel ha.ne', Real.rpow_one]
    have hbase_ne : Real.sqrt 2 / a * y θ ≠ 0 := by rw [hy θ hθ]; have := hg θ hθ; positivity
    have hcd : ContDiffAt ℝ 2 (fun φ ↦ (Real.sqrt 2 / a * y φ) ^ a) θ := by
      simpa [Function.comp_def] using (Real.contDiffAt_rpow_const_of_ne hbase_ne).comp θ
        (contDiffAt_const.mul (hycd.contDiffAt (hS.mem_nhds hθ)))
    exact hcd.congr_of_eventuallyEq hg_eq

/-- For `a > 0`, open `S`, `u (polarPoint r θ) = r ^ a * g θ`, and `g > 0` on `S`, `u` is `C^2` on
`polarCone S` iff `θ ↦ (a / √2) g(θ)^{1 / a}` is `C^2` on `S`. -/
theorem contDiffOn_polarCone_iff_angular {a : ℝ} (ha : 0 < a) {S : Set ℝ} (hS : IsOpen S)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} {g : ℝ → ℝ}
    (hu : ∀ r > 0, ∀ θ ∈ S, u (polarPoint r θ) = r ^ a * g θ)
    (hg : ∀ θ ∈ S, 0 < g θ) :
    ContDiffOn ℝ 2 u (polarCone S) ↔
      ContDiffOn ℝ 2 (fun θ ↦ (a / Real.sqrt 2) * g θ ^ (1 / a)) S :=
  (contDiffOn_polarCone_iff_of_homogeneous hS hu).trans
    (contDiffOn_angular_iff ha hS hg fun _ _ ↦ rfl)

/-! ### Section 3: Lemma 3.1 -/

private lemma sqrt_two_rpow (a : ℝ) : Real.sqrt 2 ^ a = (2 : ℝ) ^ (a / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two, one_div, mul_comm, div_eq_mul_inv]

private lemma g_eq_of_y {a : ℝ} (ha : 0 < a) {g0 y0 : ℝ} (hg0 : 0 < g0)
    (hy0 : y0 = (a / Real.sqrt 2) * g0 ^ (1 / a)) :
    g0 = ((2 : ℝ) ^ (a / 2) / a ^ a) * y0 ^ a := by
  have hy_pos : 0 < y0 := hy0 ▸ mul_pos (by positivity) (Real.rpow_pos_of_pos hg0 _)
  have h1 : Real.sqrt 2 / a * y0 = g0 ^ (1 / a) := by rw [hy0]; field_simp [ha.ne']
  have h2 : g0 = (Real.sqrt 2 / a * y0) ^ a := by
    rw [h1, ← Real.rpow_mul hg0.le, one_div_mul_cancel ha.ne', Real.rpow_one]
  rw [h2, Real.mul_rpow (by positivity) hy_pos.le, Real.div_rpow (Real.sqrt_nonneg 2) ha.le,
    sqrt_two_rpow]

private lemma y_pos_of_g_pos {a : ℝ} (ha : 0 < a) {g y : ℝ → ℝ} {S : Set ℝ}
    (hg : ∀ θ ∈ S, 0 < g θ) (hy : ∀ θ ∈ S, y θ = (a / Real.sqrt 2) * g θ ^ (1 / a))
    {θ : ℝ} (hθ : θ ∈ S) : 0 < y θ := by
  rw [hy θ hθ]; exact mul_pos (by positivity) (Real.rpow_pos_of_pos (hg θ hθ) _)

/-- Polar Laplacian of a `C^2` homogeneous function `u(r, θ) = r ^ a * g θ` in terms of
`y(θ) = (a / √2) g(θ)^{1 / a}` (Section 3, Lemma 3.1 proof). -/
theorem laplacian_polarPoint_homogeneous {a : ℝ} (ha : 0 < a) {S : Set ℝ} (hS : IsOpen S)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} {g y : ℝ → ℝ}
    (hu : ∀ r > 0, ∀ θ ∈ S, u (polarPoint r θ) = r ^ a * g θ)
    (hg_pos : ∀ θ ∈ S, 0 < g θ)
    (hy : ∀ θ ∈ S, y θ = (a / Real.sqrt 2) * g θ ^ (1 / a))
    (hg_cd : ContDiffOn ℝ 2 g S) {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ S) :
    Δ u (polarPoint r θ) =
      (2 : ℝ) ^ (a / 2) * a ^ (1 - a) * r ^ (a - 2) * y θ ^ (a - 2) *
        (a * y θ ^ 2 + (a - 1) * deriv y θ ^ 2 + y θ * deriv (deriv y) θ) := by
  have hu_cd := (contDiffOn_polarCone_iff_of_homogeneous hS hu).mpr hg_cd
  have hy_cd := (contDiffOn_angular_iff ha hS hg_pos hy).mp hg_cd
  have hpol := polar_laplacian_formula
    (hu_cd.contDiffAt ((isOpen_polarCone hS).mem_nhds (polarPoint_mem_polarCone hr hθ)))
  have h_dr : deriv (fun ρ ↦ u (polarPoint ρ θ)) r = a * r ^ (a - 1) * g θ := by
    have hr_ev : (fun ρ ↦ u (polarPoint ρ θ)) =ᶠ[𝓝 r] fun ρ ↦ ρ ^ a * g θ :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hr) fun ρ hρ ↦ hu ρ hρ θ hθ
    rw [hr_ev.deriv_eq, ((Real.hasDerivAt_rpow_const (Or.inl hr.ne')).mul_const (g θ)).deriv]
  have hdr1 : (fun ρ ↦ deriv (fun ρ' ↦ u (polarPoint ρ' θ)) ρ) =ᶠ[𝓝 r]
      fun ρ ↦ a * ρ ^ (a - 1) * g θ := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with ρ hρ
    have hr_ev : (fun ρ' ↦ u (polarPoint ρ' θ)) =ᶠ[𝓝 ρ] fun ρ' ↦ ρ' ^ a * g θ :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hρ) fun ρ' hρ' ↦ hu ρ' hρ' θ hθ
    rw [hr_ev.deriv_eq, ((Real.hasDerivAt_rpow_const (Or.inl hρ.ne')).mul_const (g θ)).deriv]
  have h_drr : deriv (fun ρ ↦ deriv (fun ρ' ↦ u (polarPoint ρ' θ)) ρ) r =
      a * (a - 1) * r ^ (a - 2) * g θ := by
    rw [hdr1.deriv_eq]; simpa [show a - 1 - 1 = a - 2 by ring, mul_assoc] using
      (((Real.hasDerivAt_rpow_const (p := a - 1) (Or.inl hr.ne')).const_mul a).mul_const
        (g θ)).deriv
  let C : ℝ := r ^ a * ((2 : ℝ) ^ (a / 2) / a ^ a)
  have hdθ_ev : (fun φ ↦ deriv (fun φ' ↦ u (polarPoint r φ')) φ) =ᶠ[𝓝 θ]
      fun φ ↦ C * a * (y φ ^ (a - 1) * deriv y φ) := by
    filter_upwards [hS.mem_nhds hθ] with φ hφ
    have hev : (fun φ' ↦ u (polarPoint r φ')) =ᶠ[𝓝 φ] fun φ' ↦ C * y φ' ^ a :=
      Filter.eventually_of_mem (hS.mem_nhds hφ) fun φ' hφ' ↦ by
        dsimp only; rw [hu r hr φ' hφ', g_eq_of_y ha (hg_pos φ' hφ') (hy φ' hφ')]; ring
    have hyφ_diff := (hy_cd.contDiffAt (hS.mem_nhds hφ)).differentiableAt (by norm_num)
    have hd := ((Real.hasDerivAt_rpow_const (p := a)
      (Or.inl (y_pos_of_g_pos ha hg_pos hy hφ).ne')).comp φ hyφ_diff.hasDerivAt).const_mul C
    dsimp only [Function.comp_def] at hd
    rw [hev.deriv_eq, hd.deriv]; ring
  have h_dθθ : deriv (fun φ ↦ deriv (fun φ' ↦ u (polarPoint r φ')) φ) θ =
      C * a * ((a - 1) * y θ ^ (a - 2) * deriv y θ ^ 2 + y θ ^ (a - 1) * deriv (deriv y) θ) := by
    rw [hdθ_ev.deriv_eq]
    have hy_at := hy_cd.contDiffAt (hS.mem_nhds hθ)
    have hdy_diff := ((hy_cd.deriv_of_isOpen hS (m := 1) (by norm_num)).contDiffAt
      (hS.mem_nhds hθ)).differentiableAt one_ne_zero
    have hpow := (Real.hasDerivAt_rpow_const (p := a - 1)
      (Or.inl (y_pos_of_g_pos ha hg_pos hy hθ).ne')).comp θ
      (hy_at.differentiableAt (by norm_num)).hasDerivAt
    have hd := (hpow.fun_mul hdy_diff.hasDerivAt).const_mul (C * a)
    dsimp only [Function.comp_def] at hd
    refine hd.deriv.trans ?_; rw [show a - 1 - 1 = a - 2 by ring]; ring
  have hpow_sub (x : ℝ) (hx : 0 < x) :
      x ^ a = x ^ 2 * x ^ (a - 2) ∧ x ^ (a - 1) = x ^ (a - 2) * x :=
    ⟨by rw [← Real.rpow_two x, ← Real.rpow_add hx]; congr 1; ring,
     by conv_rhs => rhs; rw [← Real.rpow_one x]
        rw [← Real.rpow_add hx]; congr 1; ring⟩
  have ha_split : a ^ (1 - a) = a / a ^ a := by rw [Real.rpow_sub ha, Real.rpow_one]
  rw [h_drr, h_dr, h_dθθ, g_eq_of_y ha (hg_pos θ hθ) (hy θ hθ)] at hpol
  refine mul_left_cancel₀ (by positivity) (hpol.trans ?_)
  have hy_pos : 0 < y θ := y_pos_of_g_pos ha hg_pos hy hθ
  dsimp only [C]; rw [(hpow_sub r hr).1, (hpow_sub r hr).2, (hpow_sub (y θ) hy_pos).1,
    (hpow_sub (y θ) hy_pos).2, ha_split]; ring

/-- Exact algebraic/polar decomposition of `Δ u - γ u^{γ - 1}` for a `C^2` homogeneous function
`u(r, θ) = r ^ a * g θ` (Section 3, Eq. ). -/
theorem polar_laplacian_sub_rhs_eq {a γ : ℝ} (ha : 0 < a) {S : Set ℝ} (hS : IsOpen S)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} {g y : ℝ → ℝ}
    (hu : ∀ r > 0, ∀ θ ∈ S, u (polarPoint r θ) = r ^ a * g θ)
    (hg_pos : ∀ θ ∈ S, 0 < g θ)
    (hy : ∀ θ ∈ S, y θ = (a / Real.sqrt 2) * g θ ^ (1 / a))
    (hg_cd : ContDiffOn ℝ 2 g S) {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ S) :
    Δ u (polarPoint r θ) - γ * u (polarPoint r θ) ^ (γ - 1) =
      r ^ (a - 2) *
        ((2 : ℝ) ^ (a / 2) * a ^ (1 - a) * y θ ^ (a - 2) *
          (a * y θ ^ 2 + (a - 1) * deriv y θ ^ 2 + y θ * deriv (deriv y) θ) -
         (2 : ℝ) ^ (a * (γ - 1) / 2) * γ / a ^ (a * (γ - 1)) *
           r ^ (a * (γ - 2) + 2) * y θ ^ (a * (γ - 1))) := by
  rw [laplacian_polarPoint_homogeneous ha hS hu hg_pos hy hg_cd hr hθ, hu r hr θ hθ]
  have hy_pos : 0 < y θ := y_pos_of_g_pos ha hg_pos hy hθ
  have hg_eq : g θ = (Real.sqrt 2 / a * y θ) ^ a := by
    have h1 : Real.sqrt 2 / a * y θ = g θ ^ (1 / a) := by rw [hy θ hθ]; field_simp [ha.ne']
    rw [h1, ← Real.rpow_mul (hg_pos θ hθ).le, one_div_mul_cancel ha.ne', Real.rpow_one]
  have hrpow_u : (r ^ a * g θ) ^ (γ - 1) =
      r ^ (a - 2) * r ^ (a * (γ - 2) + 2) *
        ((2 : ℝ) ^ (a * (γ - 1) / 2) / a ^ (a * (γ - 1)) * y θ ^ (a * (γ - 1))) := by
    rw [Real.mul_rpow (Real.rpow_pos_of_pos hr a).le (hg_pos θ hθ).le,
      ← Real.rpow_mul hr.le, hg_eq, ← Real.rpow_mul (by positivity),
      Real.mul_rpow (by positivity) hy_pos.le, Real.div_rpow (Real.sqrt_nonneg 2) ha.le,
      sqrt_two_rpow, show r ^ (a * (γ - 1)) = r ^ (a - 2) * r ^ (a * (γ - 2) + 2) by
        rw [← Real.rpow_add hr]; congr 1; ring]
  rw [hrpow_u]; ring

private lemma rpow_eq_const_imp_exp_zero {δ c : ℝ} (hc : ∀ r > 0, r ^ δ = c) : δ = 0 := by
  have h1 := hc 1 zero_lt_one; rw [Real.one_rpow] at h1
  have h2_eq : (2 : ℝ) ^ δ = 1 := (hc 2 zero_lt_two).trans h1.symm
  rw [Real.rpow_def_of_pos zero_lt_two, Real.exp_eq_one_iff] at h2_eq
  exact (mul_eq_zero.mp h2_eq).resolve_left (Real.log_pos one_lt_two).ne'

private lemma coeff_eq_of_exp_eq {a γ y0 : ℝ} (ha : 0 < a) (hδ : a * (γ - 2) + 2 = 0) :
    (2 : ℝ) ^ (a * (γ - 1) / 2) * γ / a ^ (a * (γ - 1)) * y0 ^ (a * (γ - 1)) =
      (2 : ℝ) ^ (a / 2) * a ^ (1 - a) * y0 ^ (a - 2) * (a - 1) := by
  have hγ_expr : γ = 2 * (a - 1) / a := (eq_div_iff ha.ne').mpr (by linarith)
  have hexp_y : a * (γ - 1) = a - 2 := by linarith
  have h2s : (2 : ℝ) ^ (a / 2) = (2 : ℝ) ^ ((a - 2) / 2) * 2 := by
    conv_rhs => rhs; rw [← Real.rpow_one 2]
    rw [← Real.rpow_add zero_lt_two]; congr 1; ring
  have has : a ^ (1 - a) = a⁻¹ / a ^ (a - 2) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_sub ha]; congr 1; ring
  rw [show a * (γ - 1) / 2 = (a - 2) / 2 by linarith, hexp_y, hγ_expr, h2s, has]; ring

/-- Forward direction of Section 3 Lemma 3.1: if a `C^2` positively
homogeneous function `u(r, θ) = r^a g(θ)` solves `Δ u = γ u^{γ - 1}` on `polarCone S` for a
nonempty open set `S`, then `γ < 2`, `a = 2 / (2 - γ)`, and `y = (a / √2) g^{1/a}` solves the
autonomous second-order ODE on `S`. -/
theorem lemma_3_1_forward {a γ : ℝ} (ha : 0 < a) (hγ : γ ≠ 0) {S : Set ℝ} (hS : IsOpen S)
    (hSne : S.Nonempty) {u : EuclideanSpace ℝ (Fin 2) → ℝ} {g y : ℝ → ℝ}
    (hu : ∀ r > 0, ∀ θ ∈ S, u (polarPoint r θ) = r ^ a * g θ)
    (hg_pos : ∀ θ ∈ S, 0 < g θ)
    (hy : ∀ θ ∈ S, y θ = (a / Real.sqrt 2) * g θ ^ (1 / a))
    (hg_cd : ContDiffOn ℝ 2 g S)
    (hpde : ∀ x ∈ polarCone S, Δ u x = γ * u x ^ (γ - 1)) :
    γ < 2 ∧ a = 2 / (2 - γ) ∧
      ∀ θ ∈ S, y θ ^ 2 + y θ * deriv (deriv y) θ +
        (a - 1) * (y θ ^ 2 + deriv y θ ^ 2 - 1) = 0 := by
  obtain ⟨θ₀, hθ₀⟩ := hSne
  have hy0_pos : 0 < y θ₀ := y_pos_of_g_pos ha hg_pos hy hθ₀
  let C₁ : ℝ := (2 : ℝ) ^ (a / 2) * a ^ (1 - a) * y θ₀ ^ (a - 2) *
    (a * y θ₀ ^ 2 + (a - 1) * deriv y θ₀ ^ 2 + y θ₀ * deriv (deriv y) θ₀)
  let C₂ : ℝ := (2 : ℝ) ^ (a * (γ - 1) / 2) * γ / a ^ (a * (γ - 1)) * y θ₀ ^ (a * (γ - 1))
  have hC₂_ne : C₂ ≠ 0 :=
    mul_ne_zero (div_ne_zero (mul_ne_zero (by positivity) hγ) (by positivity)) (by positivity)
  have hδ : a * (γ - 2) + 2 = 0 := rpow_eq_const_imp_exp_zero (c := C₁ / C₂) fun r hr ↦ by
    have h0 := sub_eq_zero.mpr (hpde (polarPoint r θ₀) (polarPoint_mem_polarCone hr hθ₀))
    rw [polar_laplacian_sub_rhs_eq ha hS hu hg_pos hy hg_cd hr hθ₀] at h0
    have h1 := (mul_eq_zero.mp h0).resolve_left (Real.rpow_pos_of_pos hr _).ne'
    refine (eq_div_iff hC₂_ne).mpr ?_; dsimp only [C₁, C₂]; linear_combination -h1
  have h2mγ : 0 < 2 - γ := pos_of_mul_pos_right (show 0 < a * (2 - γ) by linarith) ha.le
  refine ⟨sub_pos.mp h2mγ, (eq_div_iff h2mγ.ne').mpr (by linarith), fun θ hθ ↦ ?_⟩
  have h0 := sub_eq_zero.mpr (hpde (polarPoint 1 θ) (polarPoint_mem_polarCone zero_lt_one hθ))
  rw [polar_laplacian_sub_rhs_eq ha hS hu hg_pos hy hg_cd zero_lt_one hθ, hδ,
    Real.one_rpow, Real.rpow_zero, one_mul, mul_one, coeff_eq_of_exp_eq ha hδ] at h0
  have hmul : ((2 : ℝ) ^ (a / 2) * a ^ (1 - a) * y θ ^ (a - 2)) *
      (a * y θ ^ 2 + (a - 1) * deriv y θ ^ 2 + y θ * deriv (deriv y) θ - (a - 1)) = 0 := by
    linear_combination h0
  have hode0 := (mul_eq_zero.mp hmul).resolve_left
    (by have := y_pos_of_g_pos ha hg_pos hy hθ; positivity)
  linear_combination hode0

/-- Backward direction of Section 3 Lemma 3.1: if `γ < 2`, `a = 2 / (2 - γ)`,
and `y = (a / √2) g^{1/a}` solves the autonomous ODE on an open set `S`, then
`u(r, θ) = r^a g(θ)` solves `Δ u = γ u^{γ - 1}` on `polarCone S`. -/
theorem lemma_3_1_backward {a γ : ℝ} (ha : 0 < a) {S : Set ℝ} (hS : IsOpen S)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} {g y : ℝ → ℝ}
    (hu : ∀ r > 0, ∀ θ ∈ S, u (polarPoint r θ) = r ^ a * g θ)
    (hg_pos : ∀ θ ∈ S, 0 < g θ)
    (hy : ∀ θ ∈ S, y θ = (a / Real.sqrt 2) * g θ ^ (1 / a))
    (hg_cd : ContDiffOn ℝ 2 g S)
    (hγ2 : γ < 2) (ha_eq : a = 2 / (2 - γ))
    (hode : ∀ θ ∈ S, y θ ^ 2 + y θ * deriv (deriv y) θ +
      (a - 1) * (y θ ^ 2 + deriv y θ ^ 2 - 1) = 0) :
    ∀ x ∈ polarCone S, Δ u x = γ * u x ^ (γ - 1) := by
  rintro x ⟨r, hr, θ, hθ, rfl⟩
  have hδ : a * (γ - 2) + 2 = 0 := by
    have : a * (2 - γ) = 2 := (eq_div_iff (sub_pos.mpr hγ2).ne').mp ha_eq; linarith
  refine sub_eq_zero.mp ?_
  rw [polar_laplacian_sub_rhs_eq ha hS hu hg_pos hy hg_cd hr hθ, hδ, Real.rpow_zero, mul_one,
    coeff_eq_of_exp_eq ha hδ]
  linear_combination r ^ (a - 2) * ((2 : ℝ) ^ (a / 2) * a ^ (1 - a) * y θ ^ (a - 2)) * hode θ hθ

/-- Equivalence form of Section 3 Lemma 3.1. -/
theorem lemma_3_1_iff {a γ : ℝ} (ha : 0 < a) (hγ : γ ≠ 0) {S : Set ℝ} (hS : IsOpen S)
    (hSne : S.Nonempty) {u : EuclideanSpace ℝ (Fin 2) → ℝ} {g y : ℝ → ℝ}
    (hu : ∀ r > 0, ∀ θ ∈ S, u (polarPoint r θ) = r ^ a * g θ)
    (hg_pos : ∀ θ ∈ S, 0 < g θ)
    (hy : ∀ θ ∈ S, y θ = (a / Real.sqrt 2) * g θ ^ (1 / a))
    (hg_cd : ContDiffOn ℝ 2 g S) :
    (∀ x ∈ polarCone S, Δ u x = γ * u x ^ (γ - 1)) ↔
      γ < 2 ∧ a = 2 / (2 - γ) ∧
        ∀ θ ∈ S, y θ ^ 2 + y θ * deriv (deriv y) θ +
          (a - 1) * (y θ ^ 2 + deriv y θ ^ 2 - 1) = 0 :=
  ⟨lemma_3_1_forward ha hγ hS hSne hu hg_pos hy hg_cd,
   fun ⟨hγ2, ha_eq, hode⟩ ↦ lemma_3_1_backward ha hS hu hg_pos hy hg_cd hγ2 ha_eq hode⟩

end Papers.arxiv_2203_11663
