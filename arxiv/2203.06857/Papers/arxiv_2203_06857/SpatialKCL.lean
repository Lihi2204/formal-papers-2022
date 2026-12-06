module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. R. Arun, Phoolan Prasad, "System of
   kinematical conservation laws (KCL) a review article", arXiv:2203.06857,
   https://arxiv.org/abs/2203.06857. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Three-Dimensional Kinematical Conservation Laws, Ray Theory, and Periodic Shock Fronts

Formalizes Sections 8–9 of K. R. Arun and Phoolan Prasad, *System of Kinematical Conservation Laws
(KCL): A Review Article* (`arXiv:2203.06857v1`), under standard Lean axioms on
`EuclideanSpace ℝ (Fin 3)`.

## Main declarations

- **3-D Euclidean and cross-product interface**: `vec3`, `vec3Equiv`, `cross3`, `norm_sq_cross3`,
  `spatialRayUnitNormal`, `norm_spatialRayUnitNormal`.
- **3-D eikonal equation and characteristic ray ODEs (Section 8, Eqs. (8.1)–(8.3))**:
  `spatialZeroLevelSet`, `spatialLevelSetSpeed`, `spatialLevelSetNormal`,
  `SatisfiesSpatialEikonalOn`, `spatialTangentialGrad`, `spatialEikonal_mem_zeroLevelSet_along_ray`,
  `spatialEikonal_hasDerivAt_grad_along_ray`, `spatialEikonal_hasDerivAt_normal_along_ray`.
- **3-D ray coordinates, 3-D KCL, and geometrical solenoidal constraint (Eqs. (8.4)–(8.9))**:
  `IsSpatialRayCoordMapOn`, `fderiv_spatialRayCoordMap_apply`, `SatisfiesKCL3DOn`,
  `SatisfiesKCL3DIntegralOn`, `satisfiesKCL3DIntegralOn_iff_kcl3D`,
  `SatisfiesGeometricalSolenoidalOn`, `kcl3D_deriv_t_geometricalSolenoidal_eq_zero`,
  `kcl3D_geometricalSolenoidal_of_init`, `spatialRayCoord_kcl3D_and_solenoidal`,
  `kcl3D_and_solenoidal_iff_exists_spatialRayCoordMap`, `spatialKCL_eikonal_and_ray_of_injOn`,
  `expandingSphereRayMap`.

## Source correspondence

- `KCL_review_article.tex` (`arXiv:2203.06857v1`), Section 8:
  - Eqs. (8.1)–(8.3): `spatialLevelSetNormal`, `SatisfiesSpatialEikonalOn`,
    `spatialTangentialGrad`, `spatialEikonal_hasDerivAt_normal_along_ray`.
  - Eq. (8.4): `spatialRayUnitNormal`, `IsSpatialRayCoordMapOn`.
  - Eqs. (8.5)–(8.7): `SatisfiesKCL3DIntegralOn`, `SatisfiesKCL3DOn`,
    `satisfiesKCL3DIntegralOn_iff_kcl3D`.
  - Theorem 8.1 (`3-D KCL and ray equations are equivalent`):
    `spatialRayCoord_kcl3D_and_solenoidal`, `kcl3D_and_solenoidal_iff_exists_spatialRayCoordMap`,
    `spatialKCL_eikonal_and_ray_of_injOn`.
  - Eqs. (8.8)–(8.9) and time-invariance of the geometrical solenoidal constraint:
    `fderiv_spatialRayCoordMap_apply`, `SatisfiesGeometricalSolenoidalOn`,
    `kcl3D_deriv_t_geometricalSolenoidal_eq_zero`, `kcl3D_geometricalSolenoidal_of_init`.

## Formalization Notes

- Equations (8.5) and (8.6) reverse the boundary flux difference
  $m(\xi_{i,\ell})\mathbf{n}(\xi_{i,\ell}) - m(\xi_{i,r})\mathbf{n}(\xi_{i,r})$ relative to the
  differential conservation laws `(g₁ u)_t - (m n)_{ξ₁} = 0` and `(g₂ v)_t - (m n)_{ξ₂} = 0`
  in Equation (8.7), and print $\mathbf{u}_1, \mathbf{u}_2$ for the unit tangent
  vectors $\mathbf{u}, \mathbf{v}$. Repaired in `SatisfiesKCL3DIntegralOn` and
  `satisfiesKCL3DIntegralOn_iff_kcl3D`, with smooth expanding-sphere counterexample
  `kcl3D_printed_eq_8_5_8_6_sign_counterexample`.
- Theorem 8.1 (`kcl3D_and_solenoidal_iff_exists_spatialRayCoordMap`,
  `kcl3D_geometricalSolenoidal_of_init`, `spatialKCL_eikonal_and_ray_of_injOn`) makes explicit the
  standard regularity ($C^1$/$C^2$ on open/convex $\mathcal{D}_r$), metric positivity
  ($g_1 > 0, g_2 > 0, m > 0$), one-to-one mapping (`InjOn X Dr`), and geometrical solenoidal
  constraint hypotheses (preserved for all $t$ from its $t = 0$ initial condition).
-/

public section

noncomputable section

namespace Papers.arxiv_2203_06857

open Filter MeasureTheory Metric Set
open Real (cos sin)
open scoped ContDiff Gradient Interval RealInnerProductSpace Topology

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "R3" => ℝ × ℝ × ℝ

/-! ### Three-Dimensional Euclidean and Cross-Product Interface -/

/-- Three-dimensional Euclidean vector $(x, y, z) \in \mathbb{R}^3$ in
`EuclideanSpace ℝ (Fin 3)`. -/
@[expose]
def vec3 (x y z : ℝ) : E3 := WithLp.toLp 2 ![x, y, z]

theorem vec3_def (x y z : ℝ) : vec3 x y z = WithLp.toLp 2 ![x, y, z] := rfl

@[simp, grind =] theorem vec3_apply_zero (x y z : ℝ) : vec3 x y z 0 = x := rfl
@[simp, grind =] theorem vec3_apply_one (x y z : ℝ) : vec3 x y z 1 = y := rfl
@[simp, grind =] theorem vec3_apply_two (x y z : ℝ) : vec3 x y z 2 = z := rfl

@[simp] theorem vec3_eta (v : E3) : vec3 (v 0) (v 1) (v 2) = v := by
  ext i; fin_cases i <;> rfl

@[simp, grind =] theorem vec3_ext_iff {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ} :
    vec3 a₁ b₁ c₁ = vec3 a₂ b₂ c₂ ↔ a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ :=
  ⟨fun h ↦ ⟨congrArg (· 0) h, congrArg (· 1) h, congrArg (· 2) h⟩,
    fun ⟨hx, hy, hz⟩ ↦ hx ▸ hy ▸ hz ▸ rfl⟩

@[simp, grind =] theorem vec3_zero : vec3 0 0 0 = 0 := by ext i; fin_cases i <;> rfl

@[simp, grind =] theorem vec3_add (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    vec3 a₁ b₁ c₁ + vec3 a₂ b₂ c₂ = vec3 (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) := by
  ext i; fin_cases i <;> rfl

@[simp, grind =] theorem vec3_sub (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    vec3 a₁ b₁ c₁ - vec3 a₂ b₂ c₂ = vec3 (a₁ - a₂) (b₁ - b₂) (c₁ - c₂) := by
  ext i; fin_cases i <;> rfl

@[simp, grind =] theorem vec3_neg (x y z : ℝ) : -vec3 x y z = vec3 (-x) (-y) (-z) := by
  ext i; fin_cases i <;> rfl

@[simp, grind =] theorem vec3_smul (c x y z : ℝ) :
    c • vec3 x y z = vec3 (c * x) (c * y) (c * z) := by
  ext i; fin_cases i <;> rfl

@[simp, grind =] theorem inner_vec3 (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    ⟪vec3 a₁ b₁ c₁, vec3 a₂ b₂ c₂⟫ = a₁ * a₂ + b₁ * b₂ + c₁ * c₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm, add_assoc]

private lemma inner_vec3_eq_coord (u v : E3) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  conv_lhs => rw [← vec3_eta u, ← vec3_eta v]
  exact inner_vec3 (u 0) (u 1) (u 2) (v 0) (v 1) (v 2)

@[simp, grind =] theorem norm_sq_vec3 (x y z : ℝ) : ‖vec3 x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_vec3]; ring

/-- Continuous linear equivalence between `ℝ × ℝ × ℝ` and `EuclideanSpace ℝ (Fin 3)`. -/
@[expose]
def vec3Equiv : R3 ≃L[ℝ] E3 := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun p ↦ vec3 p.1 p.2.1 p.2.2
    invFun := fun v ↦ (v 0, v 1, v 2)
    left_inv := fun _ ↦ rfl
    map_add' := fun p q ↦ (vec3_add p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2).symm
    right_inv := vec3_eta
    map_smul' := fun c p ↦ (vec3_smul c p.1 p.2.1 p.2.2).symm }

@[simp, grind =] theorem vec3Equiv_apply (p : R3) : vec3Equiv p = vec3 p.1 p.2.1 p.2.2 := rfl
@[simp, grind =] theorem vec3Equiv_symm_apply (v : E3) : vec3Equiv.symm v = (v 0, v 1, v 2) := rfl

private lemma hasDerivAt_vec3_coord {γ : ℝ → E3} {v : E3} {t : ℝ}
    (hγ : HasDerivAt γ v t) (i : Fin 3) : HasDerivAt (fun s ↦ γ s i) (v i) t := by
  have hproj : HasFDerivAt (fun w : E3 ↦ w i)
      (PiLp.proj (2 : ENNReal) (fun _ : Fin 3 ↦ ℝ) i : E3 →L[ℝ] ℝ) (γ t) :=
    (PiLp.proj (2 : ENNReal) (fun _ : Fin 3 ↦ ℝ) i : E3 →L[ℝ] ℝ).hasFDerivAt
  simpa [Function.comp_def] using hproj.comp_hasDerivAt t hγ

/-- Componentwise one-variable derivative rule for curves into `EuclideanSpace ℝ (Fin 3)`. -/
theorem hasDerivAt_vec3 {f g h : ℝ → ℝ} {f' g' h' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) (hh : HasDerivAt h h' t) :
    HasDerivAt (fun s ↦ vec3 (f s) (g s) (h s)) (vec3 f' g' h') t :=
  (vec3Equiv : R3 →L[ℝ] E3).hasFDerivAt.comp_hasDerivAt t (hf.prodMk (hg.prodMk hh))

@[simp, grind =] theorem hasDerivAt_vec3_iff {γ : ℝ → E3} {x' y' z' t : ℝ} :
    HasDerivAt γ (vec3 x' y' z') t ↔
      HasDerivAt (fun s ↦ γ s 0) x' t ∧
        HasDerivAt (fun s ↦ γ s 1) y' t ∧
        HasDerivAt (fun s ↦ γ s 2) z' t :=
  ⟨fun h ↦ ⟨hasDerivAt_vec3_coord h 0, hasDerivAt_vec3_coord h 1, hasDerivAt_vec3_coord h 2⟩,
    fun ⟨h0, h1, h2⟩ ↦ by simpa [vec3_eta] using hasDerivAt_vec3 h0 h1 h2⟩

/-- Three-dimensional Euclidean cross product $\mathbf{u} \times \mathbf{v}$ on
`EuclideanSpace ℝ (Fin 3)`. -/
@[expose]
def cross3 (u v : E3) : E3 :=
  vec3 (u 1 * v 2 - u 2 * v 1) (u 2 * v 0 - u 0 * v 2) (u 0 * v 1 - u 1 * v 0)

theorem cross3_def (u v : E3) :
    cross3 u v = vec3 (u 1 * v 2 - u 2 * v 1) (u 2 * v 0 - u 0 * v 2) (u 0 * v 1 - u 1 * v 0) :=
  rfl

@[simp, grind =] theorem cross3_apply_zero (u v : E3) :
    cross3 u v 0 = u 1 * v 2 - u 2 * v 1 := rfl
@[simp, grind =] theorem cross3_apply_one (u v : E3) :
    cross3 u v 1 = u 2 * v 0 - u 0 * v 2 := rfl
@[simp, grind =] theorem cross3_apply_two (u v : E3) :
    cross3 u v 2 = u 0 * v 1 - u 1 * v 0 := rfl

/-- Identification of `cross3` with Mathlib's `crossProduct` on `Fin 3 → ℝ`. -/
theorem cross3_eq_crossProduct (u v : E3) :
    cross3 u v = WithLp.toLp 2 (crossProduct (WithLp.ofLp u) (WithLp.ofLp v)) := by
  ext i; fin_cases i <;> simp [cross3, crossProduct]

@[simp, grind =] theorem inner_cross3_left (u v : E3) : ⟪cross3 u v, u⟫ = 0 := by
  rw [inner_vec3_eq_coord]; simp only [cross3_apply_zero, cross3_apply_one, cross3_apply_two]; ring

@[simp, grind =] theorem inner_cross3_right (u v : E3) : ⟪cross3 u v, v⟫ = 0 := by
  rw [inner_vec3_eq_coord]; simp only [cross3_apply_zero, cross3_apply_one, cross3_apply_two]; ring

@[simp, grind =] theorem cross3_self (u : E3) : cross3 u u = 0 := by
  ext i; fin_cases i <;> simp [cross3] <;> ring

/-- Lagrange's identity $\|\mathbf{u} \times \mathbf{v}\|^2 =
\|\mathbf{u}\|^2 \|\mathbf{v}\|^2 - \langle \mathbf{u}, \mathbf{v} \rangle^2$. -/
theorem norm_sq_cross3 (u v : E3) :
    ‖cross3 u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
  rw [cross3, norm_sq_vec3, ← real_inner_self_eq_norm_sq u, ← real_inner_self_eq_norm_sq v,
    inner_vec3_eq_coord u u, inner_vec3_eq_coord v v, inner_vec3_eq_coord u v]
  ring

/-- Unit normal $\mathbf{n} = (\mathbf{u} \times \mathbf{v}) / \|\mathbf{u} \times \mathbf{v}\|$
(Equation (8.4) of `arXiv:2203.06857v1`). -/
@[expose]
def spatialRayUnitNormal (u v : E3) : E3 := (‖cross3 u v‖)⁻¹ • cross3 u v

theorem spatialRayUnitNormal_def (u v : E3) :
    spatialRayUnitNormal u v = (‖cross3 u v‖)⁻¹ • cross3 u v := rfl

/-- Wherever $\mathbf{u} \times \mathbf{v} \neq 0$, `spatialRayUnitNormal u v` has norm $1$. -/
@[simp] theorem norm_spatialRayUnitNormal {u v : E3} (h : cross3 u v ≠ 0) :
    ‖spatialRayUnitNormal u v‖ = 1 := by
  rw [spatialRayUnitNormal, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

@[simp, grind =] theorem inner_spatialRayUnitNormal_left (u v : E3) :
    ⟪spatialRayUnitNormal u v, u⟫ = 0 := by
  rw [spatialRayUnitNormal, real_inner_smul_left, inner_cross3_left, mul_zero]

@[simp, grind =] theorem inner_spatialRayUnitNormal_right (u v : E3) :
    ⟪spatialRayUnitNormal u v, v⟫ = 0 := by
  rw [spatialRayUnitNormal, real_inner_smul_left, inner_cross3_right, mul_zero]

private lemma hasDerivAt_slice_xi1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : R3 → F} {p : R3} (hG : DifferentiableAt ℝ G p) :
    HasDerivAt (fun s ↦ G (s, p.2.1, p.2.2)) (fderiv ℝ G p (1, 0, 0)) p.1 :=
  hG.hasFDerivAt.comp_hasDerivAt p.1
    ((hasDerivAt_id' p.1).prodMk ((hasDerivAt_const p.1 p.2.1).prodMk (hasDerivAt_const p.1 p.2.2)))

private lemma hasDerivAt_slice_xi2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : R3 → F} {p : R3} (hG : DifferentiableAt ℝ G p) :
    HasDerivAt (fun s ↦ G (p.1, s, p.2.2)) (fderiv ℝ G p (0, 1, 0)) p.2.1 :=
  hG.hasFDerivAt.comp_hasDerivAt p.2.1
    ((hasDerivAt_const p.2.1 p.1).prodMk
      ((hasDerivAt_id' p.2.1).prodMk (hasDerivAt_const p.2.1 p.2.2)))

private lemma hasDerivAt_slice_time {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : R3 → F} {p : R3} (hG : DifferentiableAt ℝ G p) :
    HasDerivAt (fun s ↦ G (p.1, p.2.1, s)) (fderiv ℝ G p (0, 0, 1)) p.2.2 :=
  hG.hasFDerivAt.comp_hasDerivAt p.2.2
    ((hasDerivAt_const p.2.2 p.1).prodMk
      ((hasDerivAt_const p.2.2 p.2.1).prodMk (hasDerivAt_id' p.2.2)))

private lemma diffAt_xi1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : R3 → F} {Dr : Set R3} (hDr : IsOpen Dr) (hG : ContDiffOn ℝ 1 G Dr)
    {p : R3} (hp : p ∈ Dr) : DifferentiableAt ℝ (fun s ↦ G (s, p.2.1, p.2.2)) p.1 :=
  (hasDerivAt_slice_xi1
    ((hG.contDiffAt (hDr.mem_nhds hp)).differentiableAt one_ne_zero)).differentiableAt

private lemma diffAt_xi2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : R3 → F} {Dr : Set R3} (hDr : IsOpen Dr) (hG : ContDiffOn ℝ 1 G Dr)
    {p : R3} (hp : p ∈ Dr) : DifferentiableAt ℝ (fun s ↦ G (p.1, s, p.2.2)) p.2.1 :=
  (hasDerivAt_slice_xi2
    ((hG.contDiffAt (hDr.mem_nhds hp)).differentiableAt one_ne_zero)).differentiableAt

private lemma diffAt_time {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : R3 → F} {Dr : Set R3} (hDr : IsOpen Dr) (hG : ContDiffOn ℝ 1 G Dr)
    {p : R3} (hp : p ∈ Dr) : DifferentiableAt ℝ (fun s ↦ G (p.1, p.2.1, s)) p.2.2 :=
  (hasDerivAt_slice_time
    ((hG.contDiffAt (hDr.mem_nhds hp)).differentiableAt one_ne_zero)).differentiableAt

/-! ### Section 8: Three-Dimensional Eikonal Equation and Characteristic Ray ODEs -/

/-- Zero level-set surface $\Omega_t = \{x \in \mathbb{R}^3 \mid \varphi(x, t) = 0\}$ at time
$t$. -/
@[expose]
def spatialZeroLevelSet (φ : E3 → ℝ → ℝ) (t : ℝ) : Set E3 := {x | φ x t = 0}

theorem spatialZeroLevelSet_def (φ t) : spatialZeroLevelSet φ t = {x | φ x t = 0} := rfl

@[simp, grind =] theorem mem_spatialZeroLevelSet_iff {φ t x} :
    x ∈ spatialZeroLevelSet φ t ↔ φ x t = 0 := Iff.rfl

/-- Normal propagation speed $m = -\varphi_t / \|\nabla\varphi\|$ of a level-set function
$\varphi : \mathbb{R}^3 \to \mathbb{R} \to \mathbb{R}$. -/
@[expose]
def spatialLevelSetSpeed (φ : E3 → ℝ → ℝ) (x : E3) (t : ℝ) : ℝ :=
  -deriv (fun s ↦ φ x s) t / ‖∇ (fun y ↦ φ y t) x‖

theorem spatialLevelSetSpeed_def (φ x t) :
    spatialLevelSetSpeed φ x t = -deriv (fun s ↦ φ x s) t / ‖∇ (fun y ↦ φ y t) x‖ := rfl

/-- Unit normal vector $\mathbf{n} = \nabla\varphi / \|\nabla\varphi\|$ to $\varphi(\cdot, t)$
in $\mathbb{R}^3$ (Equation (8.1) of `arXiv:2203.06857v1`). -/
@[expose]
def spatialLevelSetNormal (φ : E3 → ℝ → ℝ) (x : E3) (t : ℝ) : E3 :=
  (‖∇ (fun y ↦ φ y t) x‖)⁻¹ • ∇ (fun y ↦ φ y t) x

theorem spatialLevelSetNormal_def (φ x t) :
    spatialLevelSetNormal φ x t = (‖∇ (fun y ↦ φ y t) x‖)⁻¹ • ∇ (fun y ↦ φ y t) x := rfl

/-- Wherever $\nabla\varphi(x, t) \neq 0$, `spatialLevelSetNormal φ x t` has norm $1$
(Equation (8.1)). -/
@[simp] theorem norm_spatialLevelSetNormal {φ : E3 → ℝ → ℝ} {x : E3} {t : ℝ}
    (hgrad : ∇ (fun y ↦ φ y t) x ≠ 0) : ‖spatialLevelSetNormal φ x t‖ = 1 := by
  rw [spatialLevelSetNormal, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hgrad)]

/-- Three-dimensional eikonal equation $\varphi_t + m \|\nabla\varphi\| = 0$ on $U \times I_t$. -/
@[expose]
def SatisfiesSpatialEikonalOn (U : Set E3) (It : Set ℝ) (φ m : E3 → ℝ → ℝ) : Prop :=
  ∀ x ∈ U, ∀ t ∈ It, deriv (fun s ↦ φ x s) t + m x t * ‖∇ (fun y ↦ φ y t) x‖ = 0

theorem satisfiesSpatialEikonalOn_def (U It φ m) :
    SatisfiesSpatialEikonalOn U It φ m ↔
      ∀ x ∈ U, ∀ t ∈ It, deriv (fun s ↦ φ x s) t + m x t * ‖∇ (fun y ↦ φ y t) x‖ = 0 := Iff.rfl

/-- Surface tangential gradient operator $\mathbf{L} f = (\nabla - \mathbf{n}\langle\mathbf{n},
\nabla\rangle) f = \nabla f - \langle \mathbf{n}, \nabla f\rangle \mathbf{n}$
(Equation (8.3) of `arXiv:2203.06857v1`). -/
@[expose]
def spatialTangentialGrad (n : E3) (f : E3 → ℝ) (x : E3) : E3 :=
  ∇ f x - ⟪n, ∇ f x⟫ • n

theorem spatialTangentialGrad_def (n f x) :
    spatialTangentialGrad n f x = ∇ f x - ⟪n, ∇ f x⟫ • n := rfl

/-- For any unit vector $\mathbf{n}$, $\mathbf{L} f(x)$ is orthogonal to $\mathbf{n}$. -/
@[simp] theorem inner_spatialTangentialGrad_of_unit {n : E3} (hn : ‖n‖ = 1) (f : E3 → ℝ) (x : E3) :
    ⟪n, spatialTangentialGrad n f x⟫ = 0 := by
  rw [spatialTangentialGrad, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hn]
  ring

private lemma hasDerivAt_uncurry_spatial_along_curve {F : E3 → ℝ → ℝ} {X : ℝ → E3} {v : E3} {t : ℝ}
    (hF : DifferentiableAt ℝ (Function.uncurry F) (X t, t)) (hX : HasDerivAt X v t) :
    HasDerivAt (fun s ↦ F (X s) s)
      (deriv (fun s ↦ F (X t) s) t + ⟪v, ∇ (fun y ↦ F y t) (X t)⟫) t := by
  have htime : HasDerivAt (fun s ↦ F (X t) s) (fderiv ℝ (Function.uncurry F) (X t, t) (0, 1)) t :=
    hF.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t (X t)).prodMk (hasDerivAt_id' t))
  have hspace : HasFDerivAt (fun y ↦ F y t)
      ((fderiv ℝ (Function.uncurry F) (X t, t)).comp (ContinuousLinearMap.inl ℝ E3 ℝ)) (X t) :=
    HasFDerivAt.comp (g := Function.uncurry F) (X t) hF.hasFDerivAt
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) (X t) t)
  have hcomp : HasDerivAt (fun s ↦ F (X s) s)
      (fderiv ℝ (Function.uncurry F) (X t, t) (v, 1)) t :=
    HasFDerivAt.comp_hasDerivAt (l := Function.uncurry F) (f := fun s ↦ (X s, s)) t
      hF.hasFDerivAt (hX.prodMk (hasDerivAt_id' t))
  refine hcomp.congr_deriv ?_
  have hsplit : (v, (1 : ℝ)) = (0, 1) + (v, 0) := by simp
  rw [hsplit, ContinuousLinearMap.map_add, ← htime.deriv]
  congr 1
  have hv : fderiv ℝ (Function.uncurry F) (X t, t) (v, 0) =
      fderiv ℝ (fun y ↦ F y t) (X t) v := by
    rw [hspace.fderiv]; rfl
  rw [hv, real_inner_comm, inner_gradient_left (𝕜 := ℝ)]

/-- Along any 3-D characteristic ray $\dot{\mathbf{x}} = m \mathbf{n}$ (Eq. (8.2)),
$s \mapsto \varphi(\mathbf{x}(s), s)$ has zero time derivative. -/
theorem spatialEikonal_hasDerivAt_zero_along_ray {U : Set E3} {It : Set ℝ} {φ m : E3 → ℝ → ℝ}
    {X : ℝ → E3} {t : ℝ} (heik : SatisfiesSpatialEikonalOn U It φ m) (hxU : X t ∈ U) (ht : t ∈ It)
    (hφ : DifferentiableAt ℝ (Function.uncurry φ) (X t, t))
    (hX : HasDerivAt X (m (X t) t • spatialLevelSetNormal φ (X t) t) t) :
    HasDerivAt (fun s ↦ φ (X s) s) 0 t := by
  refine (hasDerivAt_uncurry_spatial_along_curve hφ hX).congr_deriv ?_
  set G := ∇ (fun y ↦ φ y t) (X t)
  have hinner : ⟪m (X t) t • spatialLevelSetNormal φ (X t) t, G⟫ = m (X t) t * ‖G‖ := by
    rw [spatialLevelSetNormal, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    change m (X t) t * (‖G‖⁻¹ * ‖G‖ ^ 2) = m (X t) t * ‖G‖
    by_cases hG : ‖G‖ = 0 <;> [simp [hG]; skip]
    field_simp [hG]
  rw [hinner]; exact heik (X t) hxU t ht

/-- On convex $I_t$, a 3-D characteristic ray starting on $\Omega_{t_0}$ remains on $\Omega_t$. -/
theorem spatialEikonal_mem_zeroLevelSet_along_ray {U : Set E3} {It : Set ℝ} (hIt : Convex ℝ It)
    {φ m : E3 → ℝ → ℝ} {X : ℝ → E3} {t₀ : ℝ} (heik : SatisfiesSpatialEikonalOn U It φ m)
    (ht₀ : t₀ ∈ It) (hx₀ : X t₀ ∈ spatialZeroLevelSet φ t₀) (hxU : ∀ t ∈ It, X t ∈ U)
    (hφ : ∀ t ∈ It, DifferentiableAt ℝ (Function.uncurry φ) (X t, t))
    (hX : ∀ t ∈ It, HasDerivAt X (m (X t) t • spatialLevelSetNormal φ (X t) t) t) :
    ∀ t ∈ It, X t ∈ spatialZeroLevelSet φ t := by
  intro t ht
  have hle := hIt.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s ↦ φ (X s) s)
    (f' := fun _ ↦ (0 : ℝ)) (C := 0) (fun s hs ↦
      (spatialEikonal_hasDerivAt_zero_along_ray heik (hxU s hs) hs (hφ s hs)
        (hX s hs)).hasDerivWithinAt)
    (fun _ _ ↦ by simp) ht₀ ht
  simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  rw [mem_spatialZeroLevelSet_iff, hle]; exact hx₀

private lemma hasFDerivAt_norm_of_ne_zero {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f : E → H} {f' : E →L[ℝ] H} {x : E}
    (hf : HasFDerivAt f f' x) (h0 : f x ≠ 0) : HasFDerivAt (fun y ↦ ‖f y‖)
    (‖f x‖⁻¹ • (innerSL ℝ (f x)).comp f') x := by
  have h1 := hf.norm_sq.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr h0))
  have heq : (fun y ↦ √(‖f y‖ ^ 2)) = fun y ↦ ‖f y‖ := funext fun y ↦ Real.sqrt_sq (norm_nonneg _)
  rw [heq, Real.sqrt_sq (norm_nonneg (f x))] at h1; refine h1.congr_fderiv ?_
  ext v; simp only [smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]; ring

private lemma hasDerivAt_unitNormalize {G : ℝ → E3} {G' : E3} {t : ℝ} (hG : HasDerivAt G G' t)
    (h0 : G t ≠ 0) : HasDerivAt (fun s ↦ (‖G s‖)⁻¹ • G s)
    ((‖G t‖)⁻¹ • G' - ((‖G t‖ ^ 3)⁻¹ * ⟪G t, G'⟫) • G t) t := by
  have hnorm : HasDerivAt (fun s ↦ ‖G s‖) (‖G t‖⁻¹ * ⟪G t, G'⟫) t := by
    simpa using (hasFDerivAt_norm_of_ne_zero hG.hasFDerivAt h0).hasDerivAt
  have hnz : ‖G t‖ ≠ 0 := norm_ne_zero_iff.mpr h0; refine ((hnorm.inv hnz).smul hG).congr_deriv ?_
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, Pi.inv_apply, smul_eq_mul]
  field_simp [hnz]; ring

/-- **3-D Eikonal Spatial-Gradient Characteristic Equation**: for a $C^2$ solution $\varphi$ of
$\varphi_t + m \|\nabla\varphi\| = 0$ on open $U \times I_t$ with $C^1$ speed $m$ and
$\nabla\varphi(X(t), t) \neq 0$, along a characteristic ray $\dot{X}(t) = m \mathbf{n}$ (Eq. (8.2)),
$\frac{d}{dt}\nabla\varphi(X(t), t) = -\|\nabla\varphi(X(t), t)\|\nabla m(X(t), t)$. -/
theorem spatialEikonal_hasDerivAt_grad_along_ray {U : Set E3} {It : Set ℝ}
    (hU : IsOpen U) (hIt : IsOpen It) {φ m : E3 → ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 (Function.uncurry φ) (U ×ˢ It))
    (hm : ContDiffOn ℝ 1 (Function.uncurry m) (U ×ˢ It))
    (heik : SatisfiesSpatialEikonalOn U It φ m)
    {X : ℝ → E3} {t : ℝ} (hxU : X t ∈ U) (ht : t ∈ It)
    (hgrad : ∇ (fun y ↦ φ y t) (X t) ≠ 0)
    (hX : HasDerivAt X (m (X t) t • spatialLevelSetNormal φ (X t) t) t) :
    HasDerivAt (fun s ↦ ∇ (fun y ↦ φ y s) (X s))
      (-‖∇ (fun y ↦ φ y t) (X t)‖ • ∇ (fun y ↦ m y t) (X t)) t := by
  set Φ : E3 × ℝ → ℝ := Function.uncurry φ
  set inlE := ContinuousLinearMap.inl ℝ E3 ℝ
  set dualSymm : StrongDual ℝ E3 →L[ℝ] E3 :=
    (InnerProductSpace.toDual ℝ E3).symm.toLinearIsometry.toContinuousLinearMap
  have hopen : IsOpen (U ×ˢ It) := hU.prod hIt
  have hmem : (X t, t) ∈ U ×ˢ It := ⟨hxU, ht⟩
  have hΦ2 : ContDiffAt ℝ 2 Φ (X t, t) := hφ.contDiffAt (hopen.mem_nhds hmem)
  have hm_d : DifferentiableAt ℝ (fun y ↦ m y t) (X t) :=
    (HasFDerivAt.comp (g := Function.uncurry m) (X t)
      ((hm.contDiffAt (hopen.mem_nhds hmem)).differentiableAt one_ne_zero).hasFDerivAt
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) (X t) t)).differentiableAt
  set G : E3 × ℝ → E3 := fun p ↦ ∇ (fun y ↦ φ y p.2) p.1
  have hG_eq : ∀ᶠ p in 𝓝 (X t, t), G p = dualSymm ((fderiv ℝ Φ p).comp inlE) := by
    filter_upwards [hopen.mem_nhds hmem] with p hp
    have hpΦ := (hφ.contDiffAt (hopen.mem_nhds hp)).differentiableAt (by norm_num)
    have hsp : HasFDerivAt (fun y ↦ φ y p.2) ((fderiv ℝ Φ p).comp inlE) p.1 :=
      HasFDerivAt.comp (g := Φ) p.1 hpΦ.hasFDerivAt (hasFDerivAt_prodMk_left (𝕜 := ℝ) p.1 p.2)
    simp only [G, gradient, hsp.fderiv, dualSymm]; rfl
  set preInl : (E3 × ℝ →L[ℝ] ℝ) →L[ℝ] (E3 →L[ℝ] ℝ) := ContinuousLinearMap.precomp ℝ inlE
  have hDG : HasFDerivAt G
      (dualSymm.comp (preInl.comp (fderiv ℝ (fderiv ℝ Φ) (X t, t)))) (X t, t) :=
    (dualSymm.hasFDerivAt.comp _
      (preInl.hasFDerivAt.comp _ (hΦ2.hasFDerivAt_fderiv le_rfl))).congr_of_eventuallyEq hG_eq
  set vX := m (X t) t • spatialLevelSetNormal φ (X t) t
  refine (HasFDerivAt.comp_hasDerivAt (l := G) (f := fun s ↦ (X s, s)) t hDG
    (hX.prodMk (hasDerivAt_id' t))).congr_deriv ?_
  have hdual : ∀ (L : E3 × ℝ →L[ℝ] ℝ) (u : E3), ⟪dualSymm (preInl L), u⟫ = L (u, 0) := fun L u ↦ by
    change ⟪(InnerProductSpace.toDual ℝ E3).symm (L.comp inlE), u⟫ = _
    rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), LinearIsometryEquiv.apply_symm_apply]; rfl
  apply ext_inner_right ℝ; intro w
  have hsymm : fderiv ℝ (fderiv ℝ Φ) (X t, t) (vX, 1) (w, 0) =
      fderiv ℝ (fderiv ℝ Φ) (X t, t) (w, 0) (vX, 0) +
        fderiv ℝ (fderiv ℝ Φ) (X t, t) (w, 0) (0, 1) := by
    rw [(hΦ2.isSymmSndFDerivAt (by simp)).eq (vX, 1) (w, 0)]
    have hsplit : (vX, (1 : ℝ)) = (vX, 0) + (0, 1) := by simp
    rw [hsplit, ContinuousLinearMap.map_add]
  have htime_eq : ∀ᶠ y in 𝓝 (X t), deriv (fun s ↦ φ y s) t = fderiv ℝ Φ (y, t) (0, 1) := by
    filter_upwards [hU.mem_nhds hxU] with y hy
    exact (((hφ.contDiffAt (hopen.mem_nhds ⟨hy, ht⟩)).differentiableAt (by
      norm_num)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t y).prodMk (hasDerivAt_id' t))).deriv
  have htime_fderiv : HasFDerivAt (fun y ↦ deriv (fun s ↦ φ y s) t)
      (((fderiv ℝ (fderiv ℝ Φ) (X t, t)).flip (0, 1)).comp inlE) (X t) :=
    (HasFDerivAt.comp (g := fun p ↦ fderiv ℝ Φ p (0, 1)) (X t)
      (hΦ2.hasFDerivAt_fderiv_apply le_rfl (0, 1))
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) (X t) t)).congr_of_eventuallyEq htime_eq
  have hG_slice : HasFDerivAt (fun y ↦ G (y, t))
      ((dualSymm.comp (preInl.comp (fderiv ℝ (fderiv ℝ Φ) (X t, t)))).comp inlE) (X t) :=
    HasFDerivAt.comp (g := G) (X t) hDG (hasFDerivAt_prodMk_left (𝕜 := ℝ) (X t) t)
  have hprod := htime_fderiv.add (hm_d.hasFDerivAt.mul (hasFDerivAt_norm_of_ne_zero hG_slice hgrad))
  have heik_zero : (fun y ↦ deriv (fun s ↦ φ y s) t + m y t * ‖G (y, t)‖) =ᶠ[𝓝 (X t)]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [hU.mem_nhds hxU] with y hy using heik y hy t ht
  have hzero_w := congrArg (fun L : E3 →L[ℝ] ℝ ↦ L w)
    (hprod.unique ((hasFDerivAt_const (0 : ℝ) (X t)).congr_of_eventuallyEq heik_zero))
  have hvX_term : m (X t) t *
      (‖G (X t, t)‖⁻¹ * fderiv ℝ (fderiv ℝ Φ) (X t, t) (w, 0) (G (X t, t), 0)) =
      fderiv ℝ (fderiv ℝ Φ) (X t, t) (w, 0) (vX, 0) := by
    rw [show (vX, (0 : ℝ)) = (m (X t) t * ‖G (X t, t)‖⁻¹) • (G (X t, t), (0 : ℝ)) by
      simp [vX, spatialLevelSetNormal, G, smul_smul], ContinuousLinearMap.map_smul, smul_eq_mul,
      mul_assoc]
  have hinlw : inlE w = (w, 0) := rfl
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, smul_apply,
    zero_apply, innerSL_apply_apply, smul_eq_mul, hinlw] at hzero_w
  rw [real_inner_comm _ (G (X t, t)), hdual, hvX_term] at hzero_w
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hdual, hsymm]
  change _ = ⟪-‖G (X t, t)‖ • ∇ (fun y ↦ m y t) (X t), w⟫
  rw [real_inner_smul_left, inner_gradient_left (𝕜 := ℝ)]; linarith

/-- **3-D Ray Normal Evolution Equation (Eq. (8.3) of `arXiv:2203.06857v1`)**:
along a 3-D characteristic ray $\frac{d\mathbf{x}}{dt} = m \mathbf{n}$ (Eq. (8.2)) of a $C^2$
eikonal wavefront $\varphi_t + m \|\nabla\varphi\| = 0$ ($\nabla\varphi \neq 0$), the unit normal
$\mathbf{n} = \nabla\varphi / \|\nabla\varphi\|$ satisfies
$\frac{d\mathbf{n}}{dt} = -\mathbf{L} m =
-(\nabla - \mathbf{n}\langle\mathbf{n}, \nabla\rangle) m$. -/
theorem spatialEikonal_hasDerivAt_normal_along_ray {U : Set E3} {It : Set ℝ}
    (hU : IsOpen U) (hIt : IsOpen It) {φ m : E3 → ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 (Function.uncurry φ) (U ×ˢ It))
    (hm : ContDiffOn ℝ 1 (Function.uncurry m) (U ×ˢ It))
    (heik : SatisfiesSpatialEikonalOn U It φ m)
    {X : ℝ → E3} {t : ℝ} (hxU : X t ∈ U) (ht : t ∈ It)
    (hgrad : ∇ (fun y ↦ φ y t) (X t) ≠ 0)
    (hX : HasDerivAt X (m (X t) t • spatialLevelSetNormal φ (X t) t) t) :
    HasDerivAt (fun s ↦ spatialLevelSetNormal φ (X s) s)
      (-spatialTangentialGrad (spatialLevelSetNormal φ (X t) t) (fun y ↦ m y t) (X t)) t := by
  have hdG := spatialEikonal_hasDerivAt_grad_along_ray hU hIt hφ hm heik hxU ht hgrad hX
  have hnorm := hasDerivAt_unitNormalize hdG hgrad
  refine hnorm.congr_deriv ?_
  set G := ∇ (fun y ↦ φ y t) (X t)
  set gm := ∇ (fun y ↦ m y t) (X t)
  have hnz : ‖G‖ ≠ 0 := norm_ne_zero_iff.mpr hgrad
  rw [spatialTangentialGrad, spatialLevelSetNormal, real_inner_smul_right,
    real_inner_smul_left]
  have h1 : ‖G‖⁻¹ • (-‖G‖ • gm) = -gm := by
    rw [smul_smul, mul_neg, inv_mul_cancel₀ hnz, neg_one_smul]
  rw [h1, sub_eq_add_neg, neg_sub, sub_eq_add_neg, add_comm (-gm)]
  congr 1
  rw [smul_smul]
  field_simp [hnz]
  rw [neg_smul, neg_neg]

/-! ### Section 8: Three-Dimensional KCL, Solenoidal Constraint, and Ray Equivalence -/

/-- Three-dimensional ray-coordinate map $\mathbf{x} : \mathcal{D}_r \to \mathbb{R}^3$ on
$(\xi_1, \xi_2, t) \in \mathcal{D}_r$ with $\mathbf{x}_{\xi_1} = g_1 \mathbf{u}$,
$\mathbf{x}_{\xi_2} = g_2 \mathbf{v}$, $\mathbf{x}_t = m \mathbf{n}$, unit tangent vectors
$\mathbf{u}, \mathbf{v}$, and unit normal $\mathbf{n} = (\mathbf{u} \times \mathbf{v}) /
\|\mathbf{u} \times \mathbf{v}\|$ (Equation (8.4) of `arXiv:2203.06857v1`). -/
@[expose]
def IsSpatialRayCoordMapOn (Dr : Set R3) (X : R3 → E3)
    (g₁ g₂ m : R3 → ℝ) (u v n : R3 → E3) : Prop :=
  ∀ p ∈ Dr,
    HasDerivAt (fun s ↦ X (s, p.2.1, p.2.2)) (g₁ p • u p) p.1 ∧
      HasDerivAt (fun s ↦ X (p.1, s, p.2.2)) (g₂ p • v p) p.2.1 ∧
      HasDerivAt (fun s ↦ X (p.1, p.2.1, s)) (m p • n p) p.2.2 ∧
      ‖u p‖ = 1 ∧ ‖v p‖ = 1 ∧ cross3 (u p) (v p) ≠ 0 ∧
      n p = spatialRayUnitNormal (u p) (v p)

theorem isSpatialRayCoordMapOn_def (Dr X g₁ g₂ m u v n) :
    IsSpatialRayCoordMapOn Dr X g₁ g₂ m u v n ↔
      ∀ p ∈ Dr,
        HasDerivAt (fun s ↦ X (s, p.2.1, p.2.2)) (g₁ p • u p) p.1 ∧
          HasDerivAt (fun s ↦ X (p.1, s, p.2.2)) (g₂ p • v p) p.2.1 ∧
          HasDerivAt (fun s ↦ X (p.1, p.2.1, s)) (m p • n p) p.2.2 ∧
          ‖u p‖ = 1 ∧ ‖v p‖ = 1 ∧ cross3 (u p) (v p) ≠ 0 ∧
          n p = spatialRayUnitNormal (u p) (v p) := Iff.rfl

/-- Total differential displacement formula (Equation (8.8) of `arXiv:2203.06857v1`):
$d\mathbf{x}(p)(d\xi_1, d\xi_2, dt) = d\xi_1 (g_1 \mathbf{u}) + d\xi_2 (g_2 \mathbf{v}) +
dt (m \mathbf{n})$. -/
theorem fderiv_spatialRayCoordMap_apply {Dr : Set R3} {X : R3 → E3}
    {g₁ g₂ m : R3 → ℝ} {u v n : R3 → E3}
    (hray : IsSpatialRayCoordMapOn Dr X g₁ g₂ m u v n) {p : R3} (hp : p ∈ Dr)
    (hdiff : DifferentiableAt ℝ X p) (w : R3) :
    fderiv ℝ X p w =
      w.1 • (g₁ p • u p) + w.2.1 • (g₂ p • v p) + w.2.2 • (m p • n p) := by
  obtain ⟨h1, h2, h3, _⟩ := hray p hp
  have hd1 := (hasDerivAt_slice_xi1 hdiff).unique h1
  have hd2 := (hasDerivAt_slice_xi2 hdiff).unique h2
  have hd3 := (hasDerivAt_slice_time hdiff).unique h3
  have hw : w = w.1 • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
      w.2.1 • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) + w.2.2 • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [hw]
  rw [ContinuousLinearMap.map_add, ContinuousLinearMap.map_add,
    ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul,
    hd1, hd2, hd3]

/-- Symbolic three-dimensional system of kinematical conservation laws (Equation (8.7) of
`arXiv:2203.06857v1`):
$(g_1 \mathbf{u})_t - (m \mathbf{n})_{\xi_1} = 0$ and
$(g_2 \mathbf{v})_t - (m \mathbf{n})_{\xi_2} = 0$. -/
@[expose]
def SatisfiesKCL3DOn (Dr : Set R3) (g₁ g₂ m : R3 → ℝ) (u v n : R3 → E3) : Prop :=
  ∀ p ∈ Dr,
    deriv (fun s ↦ g₁ (p.1, p.2.1, s) • u (p.1, p.2.1, s)) p.2.2 -
        deriv (fun s ↦ m (s, p.2.1, p.2.2) • n (s, p.2.1, p.2.2)) p.1 = 0 ∧
      deriv (fun s ↦ g₂ (p.1, p.2.1, s) • v (p.1, p.2.1, s)) p.2.2 -
        deriv (fun s ↦ m (p.1, s, p.2.2) • n (p.1, s, p.2.2)) p.2.1 = 0

theorem satisfiesKCL3DOn_def (Dr g₁ g₂ m u v n) :
    SatisfiesKCL3DOn Dr g₁ g₂ m u v n ↔
      ∀ p ∈ Dr,
        deriv (fun s ↦ g₁ (p.1, p.2.1, s) • u (p.1, p.2.1, s)) p.2.2 -
            deriv (fun s ↦ m (s, p.2.1, p.2.2) • n (s, p.2.1, p.2.2)) p.1 = 0 ∧
          deriv (fun s ↦ g₂ (p.1, p.2.1, s) • v (p.1, p.2.1, s)) p.2.2 -
            deriv (fun s ↦ m (p.1, s, p.2.2) • n (p.1, s, p.2.2)) p.2.1 = 0 := Iff.rfl

/-- Integral 3-D KCL on $I_{\xi_1} \times I_{\xi_2} \times I_t$, repairing the boundary flux sign in
Equations (8.5)–(8.6) of `arXiv:2203.06857v1` to match Equation (8.7):
$\frac{d}{dt}\int_{\xi_{1,\ell}}^{\xi_{1,r}} g_1\mathbf{u}\,d\xi_1 =
(m\mathbf{n})(\xi_{1,r}, \xi_2, t) - (m\mathbf{n})(\xi_{1,\ell}, \xi_2, t)$ and
$\frac{d}{dt}\int_{\xi_{2,\ell}}^{\xi_{2,r}} g_2\mathbf{v}\,d\xi_2 =
(m\mathbf{n})(\xi_1, \xi_{2,r}, t) - (m\mathbf{n})(\xi_1, \xi_{2,\ell}, t)$. -/
@[expose]
def SatisfiesKCL3DIntegralOn (I₁ I₂ It : Set ℝ) (g₁ g₂ m : R3 → ℝ) (u v n : R3 → E3) : Prop :=
  (∀ ξ₁ℓ ∈ I₁, ∀ ξ₁r ∈ I₁, uIcc ξ₁ℓ ξ₁r ⊆ I₁ → ∀ ξ₂ ∈ I₂, ∀ t ∈ It,
    IntervalIntegrable (fun s ↦ g₁ (s, ξ₂, t) • u (s, ξ₂, t)) volume ξ₁ℓ ξ₁r ∧
      HasDerivAt (fun τ ↦ ∫ s in ξ₁ℓ..ξ₁r, g₁ (s, ξ₂, τ) • u (s, ξ₂, τ))
        (m (ξ₁r, ξ₂, t) • n (ξ₁r, ξ₂, t) - m (ξ₁ℓ, ξ₂, t) • n (ξ₁ℓ, ξ₂, t)) t) ∧
  (∀ ξ₂ℓ ∈ I₂, ∀ ξ₂r ∈ I₂, uIcc ξ₂ℓ ξ₂r ⊆ I₂ → ∀ ξ₁ ∈ I₁, ∀ t ∈ It,
    IntervalIntegrable (fun s ↦ g₂ (ξ₁, s, t) • v (ξ₁, s, t)) volume ξ₂ℓ ξ₂r ∧
      HasDerivAt (fun τ ↦ ∫ s in ξ₂ℓ..ξ₂r, g₂ (ξ₁, s, τ) • v (ξ₁, s, τ))
        (m (ξ₁, ξ₂r, t) • n (ξ₁, ξ₂r, t) - m (ξ₁, ξ₂ℓ, t) • n (ξ₁, ξ₂ℓ, t)) t)

theorem satisfiesKCL3DIntegralOn_def (I₁ I₂ It g₁ g₂ m u v n) :
    SatisfiesKCL3DIntegralOn I₁ I₂ It g₁ g₂ m u v n ↔
      (∀ ξ₁ℓ ∈ I₁, ∀ ξ₁r ∈ I₁, uIcc ξ₁ℓ ξ₁r ⊆ I₁ → ∀ ξ₂ ∈ I₂, ∀ t ∈ It,
        IntervalIntegrable (fun s ↦ g₁ (s, ξ₂, t) • u (s, ξ₂, t)) volume ξ₁ℓ ξ₁r ∧
          HasDerivAt (fun τ ↦ ∫ s in ξ₁ℓ..ξ₁r, g₁ (s, ξ₂, τ) • u (s, ξ₂, τ))
            (m (ξ₁r, ξ₂, t) • n (ξ₁r, ξ₂, t) - m (ξ₁ℓ, ξ₂, t) • n (ξ₁ℓ, ξ₂, t)) t) ∧
      (∀ ξ₂ℓ ∈ I₂, ∀ ξ₂r ∈ I₂, uIcc ξ₂ℓ ξ₂r ⊆ I₂ → ∀ ξ₁ ∈ I₁, ∀ t ∈ It,
        IntervalIntegrable (fun s ↦ g₂ (ξ₁, s, t) • v (ξ₁, s, t)) volume ξ₂ℓ ξ₂r ∧
          HasDerivAt (fun τ ↦ ∫ s in ξ₂ℓ..ξ₂r, g₂ (ξ₁, s, τ) • v (ξ₁, s, τ))
            (m (ξ₁, ξ₂r, t) • n (ξ₁, ξ₂r, t) - m (ξ₁, ξ₂ℓ, t) • n (ξ₁, ξ₂ℓ, t)) t) := Iff.rfl

private lemma integral_balance_1d_iff_pde {Iξ It : Set ℝ} (hIξ : IsOpen Iξ) (hIt : IsOpen It)
    {H V : ℝ × ℝ → E3} (hcH : ContDiffOn ℝ 1 H (Iξ ×ˢ It)) (hcV : ContDiffOn ℝ 1 V (Iξ ×ˢ It)) :
    (∀ ξℓ ∈ Iξ, ∀ ξr ∈ Iξ, uIcc ξℓ ξr ⊆ Iξ → ∀ t ∈ It,
      IntervalIntegrable (fun ξ ↦ H (ξ, t)) volume ξℓ ξr ∧
        HasDerivAt (fun τ ↦ ∫ ξ in ξℓ..ξr, H (ξ, τ)) (V (ξr, t) - V (ξℓ, t)) t) ↔
      (∀ ξ ∈ Iξ, ∀ t ∈ It,
        deriv (fun τ ↦ H (ξ, τ)) t - deriv (fun η ↦ V (η, t)) ξ = 0) := by
  have hopen : IsOpen (Iξ ×ˢ It) := hIξ.prod hIt
  let G : ℝ × ℝ → E3 := fun q ↦ H (q.2, q.1)
  have hcG : ContDiffOn ℝ 1 G (It ×ˢ Iξ) :=
    hcH.comp (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).contDiff.contDiffOn fun q hq ↦ ⟨hq.2, hq.1⟩
  have hG_deriv : ∀ ξ ∈ Iξ, ∀ t ∈ It, fderiv ℝ G (t, ξ) (1, 0) = deriv (fun τ ↦ H (ξ, τ)) t := by
    intro ξ hξ t ht
    have hdG := (hcG.contDiffAt (x := (t, ξ))
      ((hIt.prod hIξ).mem_nhds ⟨ht, hξ⟩)).differentiableAt one_ne_zero
    exact (hdG.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t ξ))).deriv.symm
  have hV_deriv : ∀ ξ ∈ Iξ, ∀ t ∈ It, HasDerivAt (fun η ↦ V (η, t))
      (deriv (fun η ↦ V (η, t)) ξ) ξ := by
    intro ξ hξ t ht
    have hdV := (hcV.contDiffAt (x := (ξ, t))
      (hopen.mem_nhds ⟨hξ, ht⟩)).differentiableAt one_ne_zero
    exact (hdV.hasFDerivAt.comp_hasDerivAt ξ
      ((hasDerivAt_id' ξ).prodMk (hasDerivAt_const ξ t))).deriv ▸
        (hdV.hasFDerivAt.comp_hasDerivAt ξ ((hasDerivAt_id' ξ).prodMk (hasDerivAt_const ξ t)))
  constructor
  · intro hint ξ₀ hξ₀ t₀ ht₀
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hIξ ξ₀ hξ₀
    have hsub_ball : ∀ ξ ∈ ball ξ₀ δ, uIcc ξ₀ ξ ⊆ Iξ := fun ξ hξ ↦
      ((convex_ball ξ₀ δ).ordConnected.uIcc_subset (mem_ball_self hδ) hξ).trans hball
    have heq_int : (fun ξ ↦ ∫ η in ξ₀..ξ, fderiv ℝ G (t₀, η) (1, 0)) =ᶠ[𝓝 ξ₀]
        fun ξ ↦ V (ξ, t₀) - V (ξ₀, t₀) := by
      filter_upwards [ball_mem_nhds ξ₀ hδ] with ξ hξ
      exact (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn (hIt.prod hIξ) hcG (x₀ := t₀)
        (a := ξ₀) (b := ξ) fun q hq ↦ ⟨hq.1 ▸ ht₀, hsub_ball ξ hξ hq.2⟩).2.unique
        (hint ξ₀ hξ₀ ξ (hball hξ) (hsub_ball ξ hξ) t₀ ht₀).2
    have hcont_G' : ContinuousOn (fun η ↦ fderiv ℝ G (t₀, η) (1, 0)) Iξ :=
      ((hcG.continuousOn_fderiv_of_isOpen (hIt.prod hIξ) le_rfl).clm_apply continuousOn_const).comp
        (continuous_const.prodMk continuous_id).continuousOn fun η hη ↦ ⟨ht₀, hη⟩
    have hftc := (intervalIntegral.integral_hasStrictDerivAt_right
      ((hcont_G'.mono (hsub_ball ξ₀ (mem_ball_self hδ))).intervalIntegrable)
      (hcont_G'.stronglyMeasurableAtFilter hIξ ξ₀ hξ₀)
      (hcont_G'.continuousAt (hIξ.mem_nhds hξ₀))).hasDerivAt
    rw [← hG_deriv ξ₀ hξ₀ t₀ ht₀]
    exact sub_eq_zero.mpr ((hftc.congr_of_eventuallyEq heq_int.symm).unique
      ((hV_deriv ξ₀ hξ₀ t₀ ht₀).sub_const (V (ξ₀, t₀))))
  · intro hpde ξℓ _ ξr _ hsub t ht
    have hIntH : IntervalIntegrable (fun ξ ↦ H (ξ, t)) volume ξℓ ξr :=
      (hcH.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun ξ hξ ↦ ⟨hsub hξ, ht⟩).intervalIntegrable
    have hparam := TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn (hIt.prod hIξ) hcG (x₀ := t)
      (a := ξℓ) (b := ξr) fun q hq ↦ ⟨hq.1 ▸ ht, hsub hq.2⟩
    refine ⟨hIntH, hparam.2.congr_deriv ?_⟩
    have hcongr : EqOn (fun ξ ↦ fderiv ℝ G (t, ξ) (1, 0)) (fun ξ ↦ deriv (fun η ↦ V (η, t)) ξ)
        (uIcc ξℓ ξr) := fun ξ hξ ↦
      (hG_deriv ξ (hsub hξ) t ht).trans (sub_eq_zero.mp (hpde ξ (hsub hξ) t ht))
    rw [intervalIntegral.integral_congr hcongr]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun ξ hξ ↦ hV_deriv ξ (hsub hξ) t ht)
      (hparam.1.congr fun ξ hξ ↦ hcongr (uIoc_subset_uIcc hξ))

/-- Equivalence of `SatisfiesKCL3DIntegralOn` and `SatisfiesKCL3DOn` for $C^1$ fields on open
boxes $I_{\xi_1} \times I_{\xi_2} \times I_t$. -/
theorem satisfiesKCL3DIntegralOn_iff_kcl3D {I₁ I₂ It : Set ℝ}
    (hI₁ : IsOpen I₁) (hI₂ : IsOpen I₂) (hIt : IsOpen It)
    {g₁ g₂ m : R3 → ℝ} {u v n : R3 → E3}
    (hF₁ : ContDiffOn ℝ 1 (fun p ↦ g₁ p • u p) (I₁ ×ˢ (I₂ ×ˢ It)))
    (hF₂ : ContDiffOn ℝ 1 (fun p ↦ g₂ p • v p) (I₁ ×ˢ (I₂ ×ˢ It)))
    (hMn : ContDiffOn ℝ 1 (fun p ↦ m p • n p) (I₁ ×ˢ (I₂ ×ˢ It))) :
    SatisfiesKCL3DIntegralOn I₁ I₂ It g₁ g₂ m u v n ↔
      SatisfiesKCL3DOn (I₁ ×ˢ (I₂ ×ˢ It)) g₁ g₂ m u v n := by
  constructor
  · rintro ⟨hint1, hint2⟩ ⟨ξ₁, ξ₂, t⟩ ⟨hξ₁, hξ₂, ht⟩
    have hcH1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ g₁ (q.1, ξ₂, q.2) • u (q.1, ξ₂, q.2)) (I₁ ×ˢ It) :=
      hF₁.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)).contDiffOn
        fun q hq ↦ ⟨hq.1, hξ₂, hq.2⟩
    have hcV1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ m (q.1, ξ₂, q.2) • n (q.1, ξ₂, q.2)) (I₁ ×ˢ It) :=
      hMn.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)).contDiffOn
        fun q hq ↦ ⟨hq.1, hξ₂, hq.2⟩
    have hcH2 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ g₂ (ξ₁, q.1, q.2) • v (ξ₁, q.1, q.2)) (I₂ ×ˢ It) :=
      hF₂.comp (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd)).contDiffOn
        fun q hq ↦ ⟨hξ₁, hq.1, hq.2⟩
    have hcV2 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ m (ξ₁, q.1, q.2) • n (ξ₁, q.1, q.2)) (I₂ ×ˢ It) :=
      hMn.comp (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd)).contDiffOn
        fun q hq ↦ ⟨hξ₁, hq.1, hq.2⟩
    exact ⟨(integral_balance_1d_iff_pde hI₁ hIt hcH1 hcV1).mp
        (fun ξℓ hℓ ξr hr hsub τ hτ ↦ hint1 ξℓ hℓ ξr hr hsub ξ₂ hξ₂ τ hτ) ξ₁ hξ₁ t ht,
      (integral_balance_1d_iff_pde hI₂ hIt hcH2 hcV2).mp
        (fun ξℓ hℓ ξr hr hsub τ hτ ↦ hint2 ξℓ hℓ ξr hr hsub ξ₁ hξ₁ τ hτ) ξ₂ hξ₂ t ht⟩
  · intro hkcl
    refine ⟨fun ξ₁ℓ hℓ ξ₁r hr hsub ξ₂ hξ₂ t ht ↦ ?_, fun ξ₂ℓ hℓ ξ₂r hr hsub ξ₁ hξ₁ t ht ↦ ?_⟩
    · have hcH1 : ContDiffOn ℝ 1
          (fun q : ℝ × ℝ ↦ g₁ (q.1, ξ₂, q.2) • u (q.1, ξ₂, q.2)) (I₁ ×ˢ It) :=
        hF₁.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)).contDiffOn
          fun q hq ↦ ⟨hq.1, hξ₂, hq.2⟩
      have hcV1 : ContDiffOn ℝ 1
          (fun q : ℝ × ℝ ↦ m (q.1, ξ₂, q.2) • n (q.1, ξ₂, q.2)) (I₁ ×ˢ It) :=
        hMn.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)).contDiffOn
          fun q hq ↦ ⟨hq.1, hξ₂, hq.2⟩
      exact (integral_balance_1d_iff_pde hI₁ hIt hcH1 hcV1).mpr
        (fun ξ₁ hξ₁ τ hτ ↦ (hkcl (ξ₁, ξ₂, τ) ⟨hξ₁, hξ₂, hτ⟩).1) ξ₁ℓ hℓ ξ₁r hr hsub t ht
    · have hcH2 : ContDiffOn ℝ 1
          (fun q : ℝ × ℝ ↦ g₂ (ξ₁, q.1, q.2) • v (ξ₁, q.1, q.2)) (I₂ ×ˢ It) :=
        hF₂.comp (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd)).contDiffOn
          fun q hq ↦ ⟨hξ₁, hq.1, hq.2⟩
      have hcV2 : ContDiffOn ℝ 1
          (fun q : ℝ × ℝ ↦ m (ξ₁, q.1, q.2) • n (ξ₁, q.1, q.2)) (I₂ ×ˢ It) :=
        hMn.comp (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd)).contDiffOn
          fun q hq ↦ ⟨hξ₁, hq.1, hq.2⟩
      exact (integral_balance_1d_iff_pde hI₂ hIt hcH2 hcV2).mpr
        (fun ξ₂ hξ₂ τ hτ ↦ (hkcl (ξ₁, ξ₂, τ) ⟨hξ₁, hξ₂, hτ⟩).2) ξ₂ℓ hℓ ξ₂r hr hsub t ht

/-- Geometrical solenoidal constraint (Equation (8.9) of `arXiv:2203.06857v1`):
$(g_2 \mathbf{v})_{\xi_1} - (g_1 \mathbf{u})_{\xi_2} = 0$. -/
@[expose]
def SatisfiesGeometricalSolenoidalOn (Dr : Set R3) (g₁ g₂ : R3 → ℝ) (u v : R3 → E3) : Prop :=
  ∀ p ∈ Dr,
    deriv (fun s ↦ g₂ (s, p.2.1, p.2.2) • v (s, p.2.1, p.2.2)) p.1 -
      deriv (fun s ↦ g₁ (p.1, s, p.2.2) • u (p.1, s, p.2.2)) p.2.1 = 0

theorem satisfiesGeometricalSolenoidalOn_def (Dr g₁ g₂ u v) :
    SatisfiesGeometricalSolenoidalOn Dr g₁ g₂ u v ↔
      ∀ p ∈ Dr,
        deriv (fun s ↦ g₂ (s, p.2.1, p.2.2) • v (s, p.2.1, p.2.2)) p.1 -
          deriv (fun s ↦ g₁ (p.1, s, p.2.2) • u (p.1, s, p.2.2)) p.2.1 = 0 := Iff.rfl

/-- **Time-Invariance of the Geometrical Solenoidal Constraint** (Section 8, Eq. (8.9)):
for $C^2$ fields satisfying the 3-D KCL (Eq. (8.7)) on an open domain $\mathcal{D}_r$,
$\partial_t \bigl((g_2 \mathbf{v})_{\xi_1} - (g_1 \mathbf{u})_{\xi_2}\bigr) = 0$. -/
theorem kcl3D_deriv_t_geometricalSolenoidal_eq_zero {Dr : Set R3} (hDr : IsOpen Dr)
    {g₁ g₂ m : R3 → ℝ} {u v n : R3 → E3}
    (hF₁ : ContDiffOn ℝ 2 (fun p ↦ g₁ p • u p) Dr)
    (hF₂ : ContDiffOn ℝ 2 (fun p ↦ g₂ p • v p) Dr)
    (hMn : ContDiffOn ℝ 2 (fun p ↦ m p • n p) Dr)
    (hkcl : SatisfiesKCL3DOn Dr g₁ g₂ m u v n) {p : R3} (hp : p ∈ Dr) :
    deriv (fun τ ↦
      deriv (fun s ↦ g₂ (s, p.2.1, τ) • v (s, p.2.1, τ)) p.1 -
        deriv (fun s ↦ g₁ (p.1, s, τ) • u (p.1, s, τ)) p.2.1) p.2.2 = 0 := by
  let F₁ : R3 → E3 := fun q ↦ g₁ q • u q
  let F₂ : R3 → E3 := fun q ↦ g₂ q • v q
  let Mn : R3 → E3 := fun q ↦ m q • n q
  have hF₁_at : ContDiffAt ℝ 2 F₁ p := hF₁.contDiffAt (hDr.mem_nhds hp)
  have hF₂_at : ContDiffAt ℝ 2 F₂ p := hF₂.contDiffAt (hDr.mem_nhds hp)
  have hMn_at : ContDiffAt ℝ 2 Mn p := hMn.contDiffAt (hDr.mem_nhds hp)
  have hev_F₂_ξ₁ : (fun q ↦ fderiv ℝ F₂ q (1, 0, 0)) =ᶠ[𝓝 p]
      fun q ↦ deriv (fun s ↦ F₂ (s, q.2.1, q.2.2)) q.1 := by
    filter_upwards [hDr.mem_nhds hp] with q hq
    exact (hasDerivAt_slice_xi1
      ((hF₂.contDiffAt (hDr.mem_nhds hq)).differentiableAt (by norm_num))).deriv.symm
  have hev_F₁_ξ₂ : (fun q ↦ fderiv ℝ F₁ q (0, 1, 0)) =ᶠ[𝓝 p]
      fun q ↦ deriv (fun s ↦ F₁ (q.1, s, q.2.2)) q.2.1 := by
    filter_upwards [hDr.mem_nhds hp] with q hq
    exact (hasDerivAt_slice_xi2
      ((hF₁.contDiffAt (hDr.mem_nhds hq)).differentiableAt (by norm_num))).deriv.symm
  have hev_F₂_t : (fun q ↦ fderiv ℝ F₂ q (0, 0, 1)) =ᶠ[𝓝 p]
      fun q ↦ fderiv ℝ Mn q (0, 1, 0) := by
    filter_upwards [hDr.mem_nhds hp] with q hq
    have hq_d1 := (hasDerivAt_slice_time
      ((hF₂.contDiffAt (hDr.mem_nhds hq)).differentiableAt (by norm_num))).deriv
    have hq_d2 := (hasDerivAt_slice_xi2
      ((hMn.contDiffAt (hDr.mem_nhds hq)).differentiableAt (by norm_num))).deriv
    exact hq_d1.symm.trans ((sub_eq_zero.mp (hkcl q hq).2).trans hq_d2)
  have hev_F₁_t : (fun q ↦ fderiv ℝ F₁ q (0, 0, 1)) =ᶠ[𝓝 p]
      fun q ↦ fderiv ℝ Mn q (1, 0, 0) := by
    filter_upwards [hDr.mem_nhds hp] with q hq
    have hq_d1 := (hasDerivAt_slice_time
      ((hF₁.contDiffAt (hDr.mem_nhds hq)).differentiableAt (by norm_num))).deriv
    have hq_d2 := (hasDerivAt_slice_xi1
      ((hMn.contDiffAt (hDr.mem_nhds hq)).differentiableAt (by norm_num))).deriv
    exact hq_d1.symm.trans ((sub_eq_zero.mp (hkcl q hq).1).trans hq_d2)
  have hd_F₂_ξ₁_at : DifferentiableAt ℝ (fun q ↦ fderiv ℝ F₂ q (1, 0, 0)) p :=
    (hF₂_at.hasFDerivAt_fderiv_apply le_rfl (1, 0, 0)).differentiableAt
  have hd_F₁_ξ₂_at : DifferentiableAt ℝ (fun q ↦ fderiv ℝ F₁ q (0, 1, 0)) p :=
    (hF₁_at.hasFDerivAt_fderiv_apply le_rfl (0, 1, 0)).differentiableAt
  have hd1 : HasDerivAt (fun τ ↦ deriv (fun s ↦ F₂ (s, p.2.1, τ)) p.1)
      (fderiv ℝ (fun q ↦ fderiv ℝ F₂ q (1, 0, 0)) p (0, 0, 1)) p.2.2 := by
    have hslice := hasDerivAt_slice_time hd_F₂_ξ₁_at
    refine hslice.congr_of_eventuallyEq ?_
    have hcont : ContinuousAt (fun τ : ℝ ↦ (p.1, p.2.1, τ)) p.2.2 := by fun_prop
    filter_upwards [hcont.preimage_mem_nhds hev_F₂_ξ₁] with τ hτ
    exact hτ.symm
  have hd2 : HasDerivAt (fun τ ↦ deriv (fun s ↦ F₁ (p.1, s, τ)) p.2.1)
      (fderiv ℝ (fun q ↦ fderiv ℝ F₁ q (0, 1, 0)) p (0, 0, 1)) p.2.2 := by
    have hslice := hasDerivAt_slice_time hd_F₁_ξ₂_at
    refine hslice.congr_of_eventuallyEq ?_
    have hcont : ContinuousAt (fun τ : ℝ ↦ (p.1, p.2.1, τ)) p.2.2 := by fun_prop
    filter_upwards [hcont.preimage_mem_nhds hev_F₁_ξ₂] with τ hτ
    exact hτ.symm
  change deriv ((fun τ ↦ deriv (fun s ↦ F₂ (s, p.2.1, τ)) p.1) -
    (fun τ ↦ deriv (fun s ↦ F₁ (p.1, s, τ)) p.2.1)) p.2.2 = 0
  rw [(hd1.sub hd2).deriv,
    TauCeti.fderiv_fderiv_apply_comm hF₂_at (by norm_num) (1, 0, 0) (0, 0, 1),
    TauCeti.fderiv_fderiv_apply_comm hF₁_at (by norm_num) (0, 1, 0) (0, 0, 1),
    hev_F₂_t.fderiv_eq, hev_F₁_t.fderiv_eq,
    TauCeti.fderiv_fderiv_apply_comm hMn_at (by norm_num) (0, 1, 0) (1, 0, 0), sub_self]

/-- If the geometrical solenoidal constraint (Eq. (8.9)) holds on $\Omega_0$ ($t = 0$), then
under the 3-D KCL it holds automatically for all $t \in I_t$ on any open box
$I_{\xi_1} \times I_{\xi_2} \times I_t$ with convex $I_t$ containing $0$. -/
theorem kcl3D_geometricalSolenoidal_of_init {I₁ I₂ It : Set ℝ}
    (hI₁ : IsOpen I₁) (hI₂ : IsOpen I₂) (hIt : IsOpen It)
    (hIt_conv : Convex ℝ It) (h0 : (0 : ℝ) ∈ It)
    {g₁ g₂ m : R3 → ℝ} {u v n : R3 → E3}
    (hF₁ : ContDiffOn ℝ 2 (fun p ↦ g₁ p • u p) (I₁ ×ˢ (I₂ ×ˢ It)))
    (hF₂ : ContDiffOn ℝ 2 (fun p ↦ g₂ p • v p) (I₁ ×ˢ (I₂ ×ˢ It)))
    (hMn : ContDiffOn ℝ 2 (fun p ↦ m p • n p) (I₁ ×ˢ (I₂ ×ˢ It)))
    (hkcl : SatisfiesKCL3DOn (I₁ ×ˢ (I₂ ×ˢ It)) g₁ g₂ m u v n)
    (hinit : ∀ ξ₁ ∈ I₁, ∀ ξ₂ ∈ I₂,
      deriv (fun s ↦ g₂ (s, ξ₂, 0) • v (s, ξ₂, 0)) ξ₁ -
        deriv (fun s ↦ g₁ (ξ₁, s, 0) • u (ξ₁, s, 0)) ξ₂ = 0) :
    SatisfiesGeometricalSolenoidalOn (I₁ ×ˢ (I₂ ×ˢ It)) g₁ g₂ u v := by
  have hopen : IsOpen (I₁ ×ˢ (I₂ ×ˢ It)) := hI₁.prod (hI₂.prod hIt)
  rintro ⟨ξ₁, ξ₂, t⟩ ⟨hξ₁, hξ₂, ht⟩
  let q : ℝ → E3 := fun τ ↦
    deriv (fun s ↦ g₂ (s, ξ₂, τ) • v (s, ξ₂, τ)) ξ₁ -
      deriv (fun s ↦ g₁ (ξ₁, s, τ) • u (ξ₁, s, τ)) ξ₂
  have hq_diff : ∀ τ ∈ It, DifferentiableAt ℝ q τ := by
    intro τ hτ
    have hp : (ξ₁, ξ₂, τ) ∈ I₁ ×ˢ (I₂ ×ˢ It) := ⟨hξ₁, hξ₂, hτ⟩
    have hF₂_at := hF₂.contDiffAt (x := (ξ₁, ξ₂, τ)) (hopen.mem_nhds hp)
    have hF₁_at := hF₁.contDiffAt (x := (ξ₁, ξ₂, τ)) (hopen.mem_nhds hp)
    have hd1 : DifferentiableAt ℝ (fun p ↦ fderiv ℝ (fun r ↦ g₂ r • v r) p (1, 0, 0))
        (ξ₁, ξ₂, τ) :=
      (hF₂_at.hasFDerivAt_fderiv_apply le_rfl (1, 0, 0)).differentiableAt
    have hd2 : DifferentiableAt ℝ (fun p ↦ fderiv ℝ (fun r ↦ g₁ r • u r) p (0, 1, 0))
        (ξ₁, ξ₂, τ) :=
      (hF₁_at.hasFDerivAt_fderiv_apply le_rfl (0, 1, 0)).differentiableAt
    have hev1 : (fun p ↦ fderiv ℝ (fun r ↦ g₂ r • v r) p (1, 0, 0)) =ᶠ[𝓝 (ξ₁, ξ₂, τ)]
        fun p ↦ deriv (fun s ↦ g₂ (s, p.2.1, p.2.2) • v (s, p.2.1, p.2.2)) p.1 := by
      filter_upwards [hopen.mem_nhds hp] with p hp'
      exact (hasDerivAt_slice_xi1
        ((hF₂.contDiffAt (hopen.mem_nhds hp')).differentiableAt (by norm_num))).deriv.symm
    have hev2 : (fun p ↦ fderiv ℝ (fun r ↦ g₁ r • u r) p (0, 1, 0)) =ᶠ[𝓝 (ξ₁, ξ₂, τ)]
        fun p ↦ deriv (fun s ↦ g₁ (p.1, s, p.2.2) • u (p.1, s, p.2.2)) p.2.1 := by
      filter_upwards [hopen.mem_nhds hp] with p hp'
      exact (hasDerivAt_slice_xi2
        ((hF₁.contDiffAt (hopen.mem_nhds hp')).differentiableAt (by norm_num))).deriv.symm
    have hcont : ContinuousAt (fun s : ℝ ↦ (ξ₁, ξ₂, s)) τ := by fun_prop
    have h1 := (hasDerivAt_slice_time hd1).differentiableAt.congr_of_eventuallyEq
      (hcont.preimage_mem_nhds hev1.symm)
    have h2 := (hasDerivAt_slice_time hd2).differentiableAt.congr_of_eventuallyEq
      (hcont.preimage_mem_nhds hev2.symm)
    exact h1.sub h2
  have hq_zero : ∀ τ ∈ It, HasDerivWithinAt q 0 It τ := fun τ hτ ↦ by
    have hdz := kcl3D_deriv_t_geometricalSolenoidal_eq_zero hopen hF₁ hF₂ hMn hkcl
      (p := (ξ₁, ξ₂, τ)) ⟨hξ₁, hξ₂, hτ⟩
    exact (hdz ▸ (hq_diff τ hτ).hasDerivAt).hasDerivWithinAt
  have hle := hIt_conv.norm_image_sub_le_of_norm_hasDerivWithin_le (f := q) (f' := fun _ ↦ 0)
    (C := 0) hq_zero (fun _ _ ↦ by simp) h0 ht
  simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  exact hle.trans (hinit ξ₁ hξ₁ ξ₂ hξ₂)

/-- **Forward Direction of 3-D Ray / KCL Equivalence**: any $C^2$ 3-D ray-coordinate map on
open $\mathcal{D}_r$ satisfies both the 3-D KCL system (Eq. (8.7)) and the geometrical
solenoidal constraint (Eq. (8.9)). -/
theorem spatialRayCoord_kcl3D_and_solenoidal {Dr : Set R3} (hDr : IsOpen Dr)
    {X : R3 → E3} {g₁ g₂ m : R3 → ℝ} {u v n : R3 → E3}
    (hX : ContDiffOn ℝ 2 X Dr)
    (hF₁ : ContDiffOn ℝ 1 (fun p ↦ g₁ p • u p) Dr)
    (hF₂ : ContDiffOn ℝ 1 (fun p ↦ g₂ p • v p) Dr)
    (hMn : ContDiffOn ℝ 1 (fun p ↦ m p • n p) Dr)
    (hray : IsSpatialRayCoordMapOn Dr X g₁ g₂ m u v n) :
    SatisfiesKCL3DOn Dr g₁ g₂ m u v n ∧ SatisfiesGeometricalSolenoidalOn Dr g₁ g₂ u v := by
  have hev1 : ∀ p ∈ Dr, (fun q ↦ fderiv ℝ X q (1, 0, 0)) =ᶠ[𝓝 p] fun q ↦ g₁ q • u q := by
    intro p hp
    filter_upwards [hDr.mem_nhds hp] with q hq
    simpa using fderiv_spatialRayCoordMap_apply hray hq
      ((hX.contDiffAt (hDr.mem_nhds hq)).differentiableAt (by norm_num)) (1, 0, 0)
  have hev2 : ∀ p ∈ Dr, (fun q ↦ fderiv ℝ X q (0, 1, 0)) =ᶠ[𝓝 p] fun q ↦ g₂ q • v q := by
    intro p hp
    filter_upwards [hDr.mem_nhds hp] with q hq
    simpa using fderiv_spatialRayCoordMap_apply hray hq
      ((hX.contDiffAt (hDr.mem_nhds hq)).differentiableAt (by norm_num)) (0, 1, 0)
  have hev3 : ∀ p ∈ Dr, (fun q ↦ fderiv ℝ X q (0, 0, 1)) =ᶠ[𝓝 p] fun q ↦ m q • n q := by
    intro p hp
    filter_upwards [hDr.mem_nhds hp] with q hq
    simpa using fderiv_spatialRayCoordMap_apply hray hq
      ((hX.contDiffAt (hDr.mem_nhds hq)).differentiableAt (by norm_num)) (0, 0, 1)
  refine ⟨fun p hp ↦ ⟨?_, ?_⟩, fun p hp ↦ ?_⟩
  · have hcomm := TauCeti.fderiv_fderiv_apply_comm (hX.contDiffAt (hDr.mem_nhds hp)) (by simp)
      (1, 0, 0) (0, 0, 1)
    rw [(hev1 p hp).fderiv_eq, (hev3 p hp).fderiv_eq] at hcomm
    have hdF₁ := ((hF₁.contDiffAt (hDr.mem_nhds hp)).differentiableAt one_ne_zero)
    have hdMn := ((hMn.contDiffAt (hDr.mem_nhds hp)).differentiableAt one_ne_zero)
    exact sub_eq_zero.mpr ((hasDerivAt_slice_time hdF₁).deriv.trans
      (hcomm.trans (hasDerivAt_slice_xi1 hdMn).deriv.symm))
  · have hcomm := TauCeti.fderiv_fderiv_apply_comm (hX.contDiffAt (hDr.mem_nhds hp)) (by simp)
      (0, 1, 0) (0, 0, 1)
    rw [(hev2 p hp).fderiv_eq, (hev3 p hp).fderiv_eq] at hcomm
    have hdF₂ := ((hF₂.contDiffAt (hDr.mem_nhds hp)).differentiableAt one_ne_zero)
    have hdMn := ((hMn.contDiffAt (hDr.mem_nhds hp)).differentiableAt one_ne_zero)
    exact sub_eq_zero.mpr ((hasDerivAt_slice_time hdF₂).deriv.trans
      (hcomm.trans (hasDerivAt_slice_xi2 hdMn).deriv.symm))
  · have hcomm := TauCeti.fderiv_fderiv_apply_comm (hX.contDiffAt (hDr.mem_nhds hp)) (by simp)
      (0, 1, 0) (1, 0, 0)
    rw [(hev2 p hp).fderiv_eq, (hev1 p hp).fderiv_eq] at hcomm
    have hdF₂ := ((hF₂.contDiffAt (hDr.mem_nhds hp)).differentiableAt one_ne_zero)
    have hdF₁ := ((hF₁.contDiffAt (hDr.mem_nhds hp)).differentiableAt one_ne_zero)
    exact sub_eq_zero.mpr
      ((hasDerivAt_slice_xi1 hdF₂).deriv.trans (hcomm.trans (hasDerivAt_slice_xi2 hdF₁).deriv.symm))

private def coordProj1 : R3 →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
private def coordProj2 : R3 →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
private def coordProj3 : R3 →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

/-- **Integrability Equivalence for 3-D KCL**: on a convex open domain $\mathcal{D}_r$, $C^1$
fields $(g_1\mathbf{u}, g_2\mathbf{v}, m\mathbf{n})$ with orthonormal-compatible frames satisfy
both the 3-D KCL (Eq. (8.7)) and the geometrical solenoidal constraint (Eq. (8.9)) if and only if
there exists a $C^2$ 3-D ray-coordinate map $\mathbf{x} : \mathcal{D}_r \to \mathbb{R}^3$. -/
theorem kcl3D_and_solenoidal_iff_exists_spatialRayCoordMap {Dr : Set R3} (hDr : IsOpen Dr)
    (hconv : Convex ℝ Dr) {g₁ g₂ m : R3 → ℝ} {u v n : R3 → E3}
    (hF₁ : ContDiffOn ℝ 1 (fun p ↦ g₁ p • u p) Dr)
    (hF₂ : ContDiffOn ℝ 1 (fun p ↦ g₂ p • v p) Dr)
    (hMn : ContDiffOn ℝ 1 (fun p ↦ m p • n p) Dr)
    (hframe : ∀ p ∈ Dr, ‖u p‖ = 1 ∧ ‖v p‖ = 1 ∧ cross3 (u p) (v p) ≠ 0 ∧
      n p = spatialRayUnitNormal (u p) (v p)) :
    (SatisfiesKCL3DOn Dr g₁ g₂ m u v n ∧ SatisfiesGeometricalSolenoidalOn Dr g₁ g₂ u v) ↔
      ∃ X : R3 → E3, ContDiffOn ℝ 2 X Dr ∧ IsSpatialRayCoordMapOn Dr X g₁ g₂ m u v n := by
  constructor
  · rintro ⟨hkcl, hsol⟩
    set F₁ : R3 → E3 := fun p ↦ g₁ p • u p
    set F₂ : R3 → E3 := fun p ↦ g₂ p • v p
    set Mn : R3 → E3 := fun p ↦ m p • n p
    let smulL := ContinuousLinearMap.smulRightL ℝ R3 E3
    let α : R3 → (R3 →L[ℝ] E3) := fun p ↦
      smulL coordProj1 (F₁ p) + smulL coordProj2 (F₂ p) + smulL coordProj3 (Mn p)
    have hcα : ContDiffOn ℝ 1 α Dr :=
      (((smulL coordProj1).contDiff.comp_contDiffOn hF₁).add
        ((smulL coordProj2).contDiff.comp_contDiffOn hF₂)).add
        ((smulL coordProj3).contDiff.comp_contDiffOn hMn)
    have hα_symm : ∀ p ∈ Dr, ∀ w₁ w₂ : R3, fderiv ℝ α p w₁ w₂ = fderiv ℝ α p w₂ w₁ := by
      intro p hp w₁ w₂
      have hdF₁ := (hF₁.contDiffAt (hDr.mem_nhds hp)).differentiableAt one_ne_zero
      have hdF₂ := (hF₂.contDiffAt (hDr.mem_nhds hp)).differentiableAt one_ne_zero
      have hdMn := (hMn.contDiffAt (hDr.mem_nhds hp)).differentiableAt one_ne_zero
      have hdα : HasFDerivAt α
          (((smulL coordProj1).comp (fderiv ℝ F₁ p) +
            (smulL coordProj2).comp (fderiv ℝ F₂ p)) +
            (smulL coordProj3).comp (fderiv ℝ Mn p)) p :=
        (((smulL coordProj1).hasFDerivAt.comp p hdF₁.hasFDerivAt).add
          ((smulL coordProj2).hasFDerivAt.comp p hdF₂.hasFDerivAt)).add
          ((smulL coordProj3).hasFDerivAt.comp p hdMn.hasFDerivAt)
      have hw₁ : w₁ = w₁.1 • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
          w₁.2.1 • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) + w₁.2.2 • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      have hw₂ : w₂ = w₂.1 • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
          w₂.2.1 • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) + w₂.2.2 • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [hdα.fderiv]
      change w₂.1 • fderiv ℝ F₁ p w₁ + w₂.2.1 • fderiv ℝ F₂ p w₁ + w₂.2.2 • fderiv ℝ Mn p w₁ =
        w₁.1 • fderiv ℝ F₁ p w₂ + w₁.2.1 • fderiv ℝ F₂ p w₂ + w₁.2.2 • fderiv ℝ Mn p w₂
      conv_lhs => rw [hw₁]
      conv_rhs => rw [hw₂]
      have hk1 : deriv (fun s ↦ F₁ (p.1, p.2.1, s)) p.2.2 =
          deriv (fun s ↦ Mn (s, p.2.1, p.2.2)) p.1 := sub_eq_zero.mp (hkcl p hp).1
      have hk2 : deriv (fun s ↦ F₂ (p.1, p.2.1, s)) p.2.2 =
          deriv (fun s ↦ Mn (p.1, s, p.2.2)) p.2.1 := sub_eq_zero.mp (hkcl p hp).2
      have hs12 : deriv (fun s ↦ F₂ (s, p.2.1, p.2.2)) p.1 =
          deriv (fun s ↦ F₁ (p.1, s, p.2.2)) p.2.1 := sub_eq_zero.mp (hsol p hp)
      simp only [ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul,
        (hasDerivAt_slice_xi1 hdF₁).deriv.symm, (hasDerivAt_slice_xi2 hdF₁).deriv.symm,
        (hasDerivAt_slice_time hdF₁).deriv.symm, (hasDerivAt_slice_xi1 hdF₂).deriv.symm,
        (hasDerivAt_slice_xi2 hdF₂).deriv.symm, (hasDerivAt_slice_time hdF₂).deriv.symm,
        (hasDerivAt_slice_xi1 hdMn).deriv.symm, (hasDerivAt_slice_xi2 hdMn).deriv.symm,
        (hasDerivAt_slice_time hdMn).deriv.symm, hk1, hk2, hs12]
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    obtain ⟨X, hX⟩ := hconv.exists_forall_hasFDerivAt_of_fderiv_symmetric hDr
      (hcα.differentiableOn one_ne_zero) hα_symm
    have hX2 := (contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) hDr).mpr
      ⟨fun p hp ↦ (hX p hp).differentiableAt.differentiableWithinAt, fun h ↦ by simp at h,
        hcα.congr fun p hp ↦ (hX p hp).fderiv⟩
    refine ⟨X, hX2, fun p hp ↦ ⟨?_, ?_, ?_, hframe p hp⟩⟩
    · refine (HasFDerivAt.comp_hasDerivAt (l := X) (f := fun s ↦ (s, p.2.1, p.2.2)) p.1 (hX p hp)
        ((hasDerivAt_id' p.1).prodMk
          ((hasDerivAt_const p.1 p.2.1).prodMk (hasDerivAt_const p.1 p.2.2)))).congr_deriv ?_
      simp [α, smulL, coordProj1, coordProj2, coordProj3, F₁]
    · refine (HasFDerivAt.comp_hasDerivAt (l := X) (f := fun s ↦ (p.1, s, p.2.2)) p.2.1 (hX p hp)
        ((hasDerivAt_const p.2.1 p.1).prodMk
          ((hasDerivAt_id' p.2.1).prodMk (hasDerivAt_const p.2.1 p.2.2)))).congr_deriv ?_
      simp [α, smulL, coordProj1, coordProj2, coordProj3, F₂]
    · refine (HasFDerivAt.comp_hasDerivAt (l := X) (f := fun s ↦ (p.1, p.2.1, s)) p.2.2 (hX p hp)
        ((hasDerivAt_const p.2.2 p.1).prodMk
          ((hasDerivAt_const p.2.2 p.2.1).prodMk (hasDerivAt_id' p.2.2)))).congr_deriv ?_
      simp [α, smulL, coordProj1, coordProj2, coordProj3, Mn]
  · rintro ⟨X, hX, hray⟩
    exact spatialRayCoord_kcl3D_and_solenoidal hDr hX hF₁ hF₂ hMn hray

private def spatialRayJacobianInv (g₁ g₂ m : ℝ) (u v : E3) : E3 →L[ℝ] R3 :=
  let n := spatialRayUnitNormal u v
  let c := ‖cross3 u v‖
  ((g₁ * c)⁻¹ • innerSL ℝ (cross3 v n)).prod
    (((g₂ * c)⁻¹ • innerSL ℝ (cross3 n u)).prod (m⁻¹ • innerSL ℝ n))

private lemma spatialRayJacobianInv_left_inv {g₁ g₂ m : ℝ} {u v : E3}
    (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0) (hm : m ≠ 0) (hc : cross3 u v ≠ 0) (w : R3) :
    spatialRayJacobianInv g₁ g₂ m u v
      (w.1 • (g₁ • u) + w.2.1 • (g₂ • v) + w.2.2 • (m • spatialRayUnitNormal u v)) = w := by
  set n := spatialRayUnitNormal u v
  set c := ‖cross3 u v‖
  have hc0 : c ≠ 0 := norm_ne_zero_iff.mpr hc
  have htriple1 : ⟪cross3 v n, u⟫ = c := by
    have hn_eq : n = c⁻¹ • cross3 u v := rfl
    rw [hn_eq, cross3, inner_vec3_eq_coord]
    simp only [PiLp.smul_apply, smul_eq_mul, cross3_apply_zero, cross3_apply_one, cross3_apply_two,
      vec3_apply_zero, vec3_apply_one, vec3_apply_two]
    have hnorm_sq : (u 1 * v 2 - u 2 * v 1) ^ 2 +
        (u 2 * v 0 - u 0 * v 2) ^ 2 + (u 0 * v 1 - u 1 * v 0) ^ 2 = c ^ 2 := by
      simp [c, cross3]
    have hid :
        (v 1 * (c⁻¹ * (u 0 * v 1 - u 1 * v 0)) - v 2 * (c⁻¹ * (u 2 * v 0 - u 0 * v 2))) * u 0 +
        (v 2 * (c⁻¹ * (u 1 * v 2 - u 2 * v 1)) - v 0 * (c⁻¹ * (u 0 * v 1 - u 1 * v 0))) * u 1 +
        (v 0 * (c⁻¹ * (u 2 * v 0 - u 0 * v 2)) - v 1 * (c⁻¹ * (u 1 * v 2 - u 2 * v 1))) * u 2 =
        c⁻¹ * ((u 1 * v 2 - u 2 * v 1) ^ 2 + (u 2 * v 0 - u 0 * v 2) ^ 2 +
          (u 0 * v 1 - u 1 * v 0) ^ 2) := by ring
    rw [hid, hnorm_sq]; field_simp [hc0]
  have htriple2 : ⟪cross3 n u, v⟫ = c := by
    have hn_eq : n = c⁻¹ • cross3 u v := rfl
    rw [hn_eq, cross3, inner_vec3_eq_coord]
    simp only [PiLp.smul_apply, smul_eq_mul, cross3_apply_zero, cross3_apply_one, cross3_apply_two,
      vec3_apply_zero, vec3_apply_one, vec3_apply_two]
    have hnorm_sq : (u 1 * v 2 - u 2 * v 1) ^ 2 +
        (u 2 * v 0 - u 0 * v 2) ^ 2 + (u 0 * v 1 - u 1 * v 0) ^ 2 = c ^ 2 := by
      simp [c, cross3]
    have hid :
        ((c⁻¹ * (u 2 * v 0 - u 0 * v 2)) * u 2 - (c⁻¹ * (u 0 * v 1 - u 1 * v 0)) * u 1) * v 0 +
        ((c⁻¹ * (u 0 * v 1 - u 1 * v 0)) * u 0 - (c⁻¹ * (u 1 * v 2 - u 2 * v 1)) * u 2) * v 1 +
        ((c⁻¹ * (u 1 * v 2 - u 2 * v 1)) * u 1 - (c⁻¹ * (u 2 * v 0 - u 0 * v 2)) * u 0) * v 2 =
        c⁻¹ * ((u 1 * v 2 - u 2 * v 1) ^ 2 + (u 2 * v 0 - u 0 * v 2) ^ 2 +
          (u 0 * v 1 - u 1 * v 0) ^ 2) := by ring
    rw [hid, hnorm_sq]; field_simp [hc0]
  have hn_self : ⟪n, n⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_spatialRayUnitNormal hc, one_pow]
  have hnu : ⟪n, u⟫ = 0 := inner_spatialRayUnitNormal_left u v
  have hnv : ⟪n, v⟫ = 0 := inner_spatialRayUnitNormal_right u v
  ext
  · change (g₁ * c)⁻¹ * ⟪cross3 v n, w.1 • (g₁ • u) + w.2.1 • (g₂ • v) + w.2.2 • (m • n)⟫ = w.1
    simp only [inner_add_right, real_inner_smul_right, htriple1, inner_cross3_left,
      inner_cross3_right, mul_zero, add_zero]
    field_simp [hg₁, hc0]
  · change (g₂ * c)⁻¹ * ⟪cross3 n u, w.1 • (g₁ • u) + w.2.1 • (g₂ • v) + w.2.2 • (m • n)⟫ = w.2.1
    simp only [inner_add_right, real_inner_smul_right, htriple2, inner_cross3_left,
      inner_cross3_right, mul_zero, zero_add, add_zero]
    field_simp [hg₂, hc0]
  · change m⁻¹ * ⟪n, w.1 • (g₁ • u) + w.2.1 • (g₂ • v) + w.2.2 • (m • n)⟫ = w.2.2
    simp only [inner_add_right, real_inner_smul_right, hn_self, hnu, hnv,
      mul_zero, zero_add, mul_one]
    field_simp [hm]

private noncomputable def spatialRayJacobianLin (g₁ g₂ m : ℝ) (u v : E3) : R3 →ₗ[ℝ] E3 where
  toFun w := w.1 • (g₁ • u) + w.2.1 • (g₂ • v) + w.2.2 • (m • spatialRayUnitNormal u v)
  map_add' a b := by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
  map_smul' r a := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, mul_smul, smul_add]

private noncomputable def spatialRayJacobianEquiv {g₁ g₂ m : ℝ} {u v : E3}
    (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0) (hm : m ≠ 0) (hc : cross3 u v ≠ 0) : R3 ≃L[ℝ] E3 :=
  have hinj : Function.Injective (spatialRayJacobianLin g₁ g₂ m u v) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    have hw' : spatialRayJacobianLin g₁ g₂ m u v w = 0 := hw
    have h0 := congrArg (spatialRayJacobianInv g₁ g₂ m u v) hw'
    change spatialRayJacobianInv g₁ g₂ m u v
      (w.1 • (g₁ • u) + w.2.1 • (g₂ • v) + w.2.2 • (m • spatialRayUnitNormal u v)) =
      spatialRayJacobianInv g₁ g₂ m u v 0 at h0
    rw [spatialRayJacobianInv_left_inv hg₁ hg₂ hm hc, map_zero] at h0
    exact h0
  have hrange : LinearMap.range (spatialRayJacobianLin g₁ g₂ m u v) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearEquiv.finrank_eq (LinearEquiv.ofInjective _ hinj).symm,
      Module.finrank_prod, Module.finrank_prod, Module.finrank_self,
      finrank_euclideanSpace_fin]
  ((LinearEquiv.ofInjective (spatialRayJacobianLin g₁ g₂ m u v) hinj).trans
    (LinearEquiv.ofTop _ hrange)).toContinuousLinearEquiv

private lemma spatialRayJacobianEquiv_apply {g₁ g₂ m : ℝ} {u v : E3}
    (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0) (hm : m ≠ 0) (hc : cross3 u v ≠ 0) (w : R3) :
    spatialRayJacobianEquiv hg₁ hg₂ hm hc w =
      w.1 • (g₁ • u) + w.2.1 • (g₂ • v) + w.2.2 • (m • spatialRayUnitNormal u v) := rfl

/-- **3-D Eikonal and Characteristic Ray Recovery**: for an injective $C^2$ 3-D ray-coordinate map
$\mathbf{x}$ on open $\mathcal{D}_r$ with $g_1 > 0, g_2 > 0, m > 0$ and $C^1$ speed $m$, the
swept domain $\mathbf{x}(\mathcal{D}_r)$ is open with $C^2$ inverse $\Psi$, arrival-time
gradient $\nabla T(\mathbf{x}(p)) = m(p)^{-1}\mathbf{n}(p)$, eikonal solution
$\varphi(x, t) = T(x) - t$ with speed $M(x, t) = m(\Psi(x))$, and both 3-D characteristic ray
ODEs (Equations (8.2)–(8.3)) along $s \mapsto \mathbf{x}(\xi_1, \xi_2, s)$. -/
theorem spatialKCL_eikonal_and_ray_of_injOn {Dr : Set R3} (hDr : IsOpen Dr)
    {g₁ g₂ m : R3 → ℝ} {u v n : R3 → E3}
    (hm : ContDiffOn ℝ 1 m Dr)
    (hg₁_pos : ∀ p ∈ Dr, 0 < g₁ p) (hg₂_pos : ∀ p ∈ Dr, 0 < g₂ p) (hm_pos : ∀ p ∈ Dr, 0 < m p)
    {X : R3 → E3} (hX : ContDiffOn ℝ 2 X Dr) (hray : IsSpatialRayCoordMapOn Dr X g₁ g₂ m u v n)
    (hinj : InjOn X Dr) :
    IsOpen (X '' Dr) ∧ ∃ Ψ : E3 → R3, ContDiffOn ℝ 2 Ψ (X '' Dr) ∧
      (∀ p ∈ Dr, Ψ (X p) = p) ∧ (∀ x ∈ X '' Dr, Ψ x ∈ Dr ∧ X (Ψ x) = x) ∧
      (∀ p ∈ Dr, ∇ (fun x ↦ (Ψ x).2.2) (X p) = (m p)⁻¹ • n p) ∧
      let φ : E3 → ℝ → ℝ := fun x t ↦ (Ψ x).2.2 - t; let M : E3 → ℝ → ℝ := fun x _ ↦ m (Ψ x)
      SatisfiesSpatialEikonalOn (X '' Dr) univ φ M ∧
      (∀ p ∈ Dr, φ (X p) p.2.2 = 0 ∧ spatialLevelSetNormal φ (X p) p.2.2 = n p ∧
        spatialLevelSetSpeed φ (X p) p.2.2 = m p) ∧
      (∀ ξ₁ ξ₂ t, (ξ₁, ξ₂, t) ∈ Dr →
        HasDerivAt (fun s ↦ X (ξ₁, ξ₂, s)) (M (X (ξ₁, ξ₂, t)) t • n (ξ₁, ξ₂, t)) t ∧
          HasDerivAt (fun s ↦ n (ξ₁, ξ₂, s))
            (-spatialTangentialGrad (n (ξ₁, ξ₂, t)) (fun y ↦ M y t) (X (ξ₁, ξ₂, t))) t) := by
  let e : ∀ p ∈ Dr, R3 ≃L[ℝ] E3 := fun p hp ↦
    spatialRayJacobianEquiv (hg₁_pos p hp).ne' (hg₂_pos p hp).ne' (hm_pos p hp).ne'
      (hray p hp).2.2.2.2.2.1
  have he_eq : ∀ p (hp : p ∈ Dr), ((e p hp : R3 ≃L[ℝ] E3) : R3 →L[ℝ] E3) = fderiv ℝ X p := by
    intro p hp; apply ContinuousLinearMap.ext; intro w
    rw [fderiv_spatialRayCoordMap_apply hray hp
      ((hX.contDiffAt (hDr.mem_nhds hp)).differentiableAt (by norm_num)) w,
      ContinuousLinearEquiv.coe_coe, spatialRayJacobianEquiv_apply, ← (hray p hp).2.2.2.2.2.2]
  have hchart : ∀ p ∈ Dr, ∃ Θ : OpenPartialHomeomorph R3 E3, (Θ : R3 → E3) = X ∧
      p ∈ Θ.source ∧ Θ.source ⊆ Dr ∧ ContDiffOn ℝ 2 Θ.symm Θ.target := fun p hp ↦
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hX hDr hp (by norm_num) (he_eq p hp)
  have hopen_img : IsOpen (X '' Dr) := by
    rw [isOpen_iff_mem_nhds]; rintro _ ⟨p, hp, rfl⟩
    obtain ⟨Θ, hΘX, hpΘ, hΘDr, -⟩ := hchart p hp
    refine Filter.mem_of_superset (Θ.open_target.mem_nhds (hΘX ▸ Θ.map_source hpΘ)) fun y hy ↦
      ⟨Θ.symm y, hΘDr (Θ.map_target hy), by rw [← hΘX, Θ.right_inv hy]⟩
  let Ψ : E3 → R3 := Function.invFunOn X Dr
  have hΨ_left : ∀ p ∈ Dr, Ψ (X p) = p := fun p hp ↦ hinj.leftInvOn_invFunOn hp
  have hΨ_right : ∀ x ∈ X '' Dr, Ψ x ∈ Dr ∧ X (Ψ x) = x := by
    rintro _ ⟨p, hp, rfl⟩; exact ⟨(hΨ_left p hp).symm ▸ hp, by rw [hΨ_left p hp]⟩
  have hΨ_smooth : ContDiffOn ℝ 2 Ψ (X '' Dr) := by
    rintro _ ⟨p, hp, rfl⟩; obtain ⟨Θ, hΘX, hpΘ, hΘDr, hΘsymm⟩ := hchart p hp
    have hXp := Θ.open_target.mem_nhds (hΘX ▸ Θ.map_source hpΘ)
    refine ((hΘsymm.contDiffAt hXp).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hXp] with y hy
    have hy_eq : X (Θ.symm y) = y := by rw [← hΘX, Θ.right_inv hy]
    rw [← hy_eq, hΨ_left _ (hΘDr (Θ.map_target hy)), hy_eq]
  have hΨ_fderiv : ∀ p ∈ Dr,
      HasFDerivAt Ψ (spatialRayJacobianInv (g₁ p) (g₂ p) (m p) (u p) (v p)) (X p) := by
    intro p hp
    have hΨ_d := (hΨ_smooth.contDiffAt (hopen_img.mem_nhds ⟨p, hp, rfl⟩)).differentiableAt (by
      norm_num)
    have hX_d : HasFDerivAt X (e p hp : R3 →L[ℝ] E3) (Ψ (X p)) := by
      rw [hΨ_left p hp, he_eq p hp]
      exact ((hX.contDiffAt (hDr.mem_nhds hp)).differentiableAt (by norm_num)).hasFDerivAt
    have hid : X ∘ Ψ =ᶠ[𝓝 (X p)] id := by
      filter_upwards [hopen_img.mem_nhds ⟨p, hp, rfl⟩] with y hy using (hΨ_right y hy).2
    have h1 := ((HasFDerivAt.comp (X p) hX_d hΨ_d.hasFDerivAt).congr_of_eventuallyEq
      hid.symm).unique (hasFDerivAt_id (X p))
    have h2 : fderiv ℝ Ψ (X p) = spatialRayJacobianInv (g₁ p) (g₂ p) (m p) (u p) (v p) := by
      apply ContinuousLinearMap.ext; intro w
      have hw := congrArg (fun L ↦ (e p hp).symm (L w)) h1
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearMap.id_apply] at hw
      have hw' : w = (e p hp) (fderiv ℝ Ψ (X p) w) := by
        simpa using congrArg (e p hp) hw.symm
      have hlinv : ∀ y : R3,
          spatialRayJacobianInv (g₁ p) (g₂ p) (m p) (u p) (v p) ((e p hp) y) = y :=
        fun y ↦ spatialRayJacobianInv_left_inv (hg₁_pos p hp).ne' (hg₂_pos p hp).ne'
          (hm_pos p hp).ne' (hray p hp).2.2.2.2.2.1 y
      calc fderiv ℝ Ψ (X p) w
          = spatialRayJacobianInv (g₁ p) (g₂ p) (m p) (u p) (v p) ((e p hp) (fderiv ℝ Ψ (X p) w)) :=
            (hlinv (fderiv ℝ Ψ (X p) w)).symm
        _ = spatialRayJacobianInv (g₁ p) (g₂ p) (m p) (u p) (v p) w := by rw [← hw']
    exact h2 ▸ hΨ_d.hasFDerivAt
  have hgrad_φ : ∀ p ∈ Dr, ∀ t : ℝ, ∇ (fun x ↦ (Ψ x).2.2 - t) (X p) = (m p)⁻¹ • n p := by
    intro p hp t
    have hfd : HasFDerivAt (fun x ↦ (Ψ x).2.2 - t)
        (InnerProductSpace.toDual ℝ E3 ((m p)⁻¹ • n p)) (X p) := by
      refine ((HasFDerivAt.comp (g := fun q : R3 ↦ q.2.2) (X p)
        coordProj3.hasFDerivAt (hΨ_fderiv p hp)).sub_const t).congr_fderiv ?_
      ext w
      change (spatialRayJacobianInv (g₁ p) (g₂ p) (m p) (u p) (v p) w).2.2 = _
      simp [spatialRayJacobianInv, (hray p hp).2.2.2.2.2.2]
    exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient
  refine ⟨hopen_img, Ψ, hΨ_smooth, hΨ_left, hΨ_right, fun p hp ↦ by simpa using hgrad_φ p hp 0, ?_⟩
  intro φ M
  have hn_norm : ∀ p ∈ Dr, ‖n p‖ = 1 := fun p hp ↦ by
    rw [(hray p hp).2.2.2.2.2.2, norm_spatialRayUnitNormal (hray p hp).2.2.2.2.2.1]
  have hnorm_φ : ∀ p ∈ Dr, ∀ t : ℝ, ‖∇ (fun y ↦ φ y t) (X p)‖ = (m p)⁻¹ := fun p hp t ↦ by
    rw [hgrad_φ p hp t, norm_smul, hn_norm p hp, mul_one,
      Real.norm_of_nonneg (inv_nonneg.mpr (hm_pos p hp).le)]
  have hdt_φ : ∀ x t, deriv (fun s ↦ φ x s) t = -1 := fun x t ↦
    (((hasDerivAt_const t (Ψ x).2.2).sub (hasDerivAt_id t)).congr_deriv (by simp)).deriv
  have heik : SatisfiesSpatialEikonalOn (X '' Dr) univ φ M := by
    rintro _ ⟨p, hp, rfl⟩ t _
    rw [hdt_φ, hnorm_φ p hp t]; simp only [M, hΨ_left p hp, mul_inv_cancel₀ (hm_pos p hp).ne']; ring
  have hgeom : ∀ p ∈ Dr, φ (X p) p.2.2 = 0 ∧ spatialLevelSetNormal φ (X p) p.2.2 = n p ∧
      spatialLevelSetSpeed φ (X p) p.2.2 = m p := by
    intro p hp
    refine ⟨by simp [φ, hΨ_left p hp], ?_, ?_⟩
    · rw [spatialLevelSetNormal, hnorm_φ p hp p.2.2, hgrad_φ p hp p.2.2, inv_inv, smul_smul,
        mul_inv_cancel₀ (hm_pos p hp).ne', one_smul]
    · rw [spatialLevelSetSpeed, hdt_φ, hnorm_φ p hp p.2.2, neg_neg, div_inv_eq_mul, one_mul]
  refine ⟨heik, hgeom, ?_⟩
  intro ξ₁ ξ₂ t hp
  set p₀ : R3 := (ξ₁, ξ₂, t)
  have hray_ode : HasDerivAt (fun s ↦ X (ξ₁, ξ₂, s))
      (M (X (ξ₁, ξ₂, t)) t • n (ξ₁, ξ₂, t)) t := by
    dsimp only [M]
    rw [hΨ_left p₀ hp]
    exact (hray p₀ hp).2.2.1
  refine ⟨hray_ode, ?_⟩
  have hφ_cd : ContDiffOn ℝ 2 (Function.uncurry φ) ((X '' Dr) ×ˢ univ) := by
    have hΨ_fst : ContDiffOn ℝ 2 (fun q : E3 × ℝ ↦ Ψ q.1) ((X '' Dr) ×ˢ univ) :=
      hΨ_smooth.comp contDiff_fst.contDiffOn fun _ hq ↦ hq.1
    have hproj : ContDiff ℝ 2 (fun r : R3 ↦ r.2.2) := contDiff_snd.comp contDiff_snd
    exact (hproj.contDiffOn.comp hΨ_fst fun _ _ ↦ mem_univ _).sub contDiff_snd.contDiffOn
  have hM_cd : ContDiffOn ℝ 1 (Function.uncurry M) ((X '' Dr) ×ˢ univ) := by
    have hΨ_fst : ContDiffOn ℝ 1 (fun q : E3 × ℝ ↦ Ψ q.1) ((X '' Dr) ×ˢ univ) :=
      (hΨ_smooth.of_le one_le_two).comp contDiff_fst.contDiffOn fun _ hq ↦ hq.1
    exact hm.comp hΨ_fst fun _ hq ↦ (hΨ_right _ hq.1).1
  have hgrad_ne : ∇ (fun y ↦ φ y t) (X p₀) ≠ 0 := by
    intro h0
    have h1 := hnorm_φ p₀ hp t
    rw [h0, norm_zero] at h1
    exact (inv_ne_zero (hm_pos p₀ hp).ne') h1.symm
  have hnorm_ode := spatialEikonal_hasDerivAt_normal_along_ray (X := fun s ↦ X (ξ₁, ξ₂, s))
    hopen_img isOpen_univ hφ_cd hM_cd heik ⟨p₀, hp, rfl⟩ (mem_univ t) hgrad_ne
    (by
      have hg1 : spatialLevelSetNormal φ (X p₀) t = n p₀ := (hgeom p₀ hp).2.1
      have hg2 : M (X p₀) t = m p₀ := by dsimp only [M]; rw [hΨ_left p₀ hp]
      rw [hg1, hg2]
      exact (hray p₀ hp).2.2.1)
  rw [(hgeom p₀ hp).2.1] at hnorm_ode
  have hev_n : (fun s ↦ spatialLevelSetNormal φ (X (ξ₁, ξ₂, s)) s) =ᶠ[𝓝 t]
      fun s ↦ n (ξ₁, ξ₂, s) := by
    have hcont : ContinuousAt (fun s : ℝ ↦ (ξ₁, ξ₂, s)) t := by fun_prop
    filter_upwards [hcont.preimage_mem_nhds (hDr.mem_nhds hp)] with s hs
    exact (hgeom (ξ₁, ξ₂, s) hs).2.1
  exact hnorm_ode.congr_of_eventuallyEq hev_n.symm

/-- Three-dimensional ray-coordinate map of an expanding sphere of initial radius $R_0$ and
normal speed $m_0$: $\mathbf{x}(\xi_1, \xi_2, t) = (R_0 + m_0 t)(\sin\xi_1 \cos\xi_2,
\sin\xi_1 \sin\xi_2, \cos\xi_1)$. -/
@[expose]
def expandingSphereRayMap (R₀ m₀ : ℝ) (p : R3) : E3 :=
  vec3 ((R₀ + m₀ * p.2.2) * sin p.1 * cos p.2.1)
    ((R₀ + m₀ * p.2.2) * sin p.1 * sin p.2.1)
    ((R₀ + m₀ * p.2.2) * cos p.1)

theorem expandingSphereRayMap_def (R₀ m₀ : ℝ) (p : R3) :
    expandingSphereRayMap R₀ m₀ p =
      vec3 ((R₀ + m₀ * p.2.2) * sin p.1 * cos p.2.1)
        ((R₀ + m₀ * p.2.2) * sin p.1 * sin p.2.1)
        ((R₀ + m₀ * p.2.2) * cos p.1) := rfl

/-- Smoothness of `expandingSphereRayMap R₀ m₀` on $\mathbb{R}^3$. -/
theorem contDiff_expandingSphereRayMap (R₀ m₀ : ℝ) :
    ContDiff ℝ ∞ (expandingSphereRayMap R₀ m₀) := by
  rw [contDiff_euclidean]; intro i; fin_cases i
  · change ContDiff ℝ ∞ fun p : R3 ↦ (R₀ + m₀ * p.2.2) * sin p.1 * cos p.2.1; fun_prop
  · change ContDiff ℝ ∞ fun p : R3 ↦ (R₀ + m₀ * p.2.2) * sin p.1 * sin p.2.1; fun_prop
  · change ContDiff ℝ ∞ fun p : R3 ↦ (R₀ + m₀ * p.2.2) * cos p.1; fun_prop

/-- `expandingSphereRayMap R₀ m₀` satisfies `IsSpatialRayCoordMapOn` on
$\{(\xi_1, \xi_2, t) \mid \xi_1 \in (0, \pi),\, 0 < R_0 + m_0 t\}$ with $g_1 = R_0 + m_0 t$,
$g_2 = (R_0 + m_0 t)\sin\xi_1$, and $m = m_0$. -/
theorem isSpatialRayCoordMapOn_expandingSphere (R₀ m₀ : ℝ) :
    IsSpatialRayCoordMapOn {p : R3 | p.1 ∈ Ioo 0 Real.pi ∧ 0 < R₀ + m₀ * p.2.2}
      (expandingSphereRayMap R₀ m₀)
      (fun p ↦ R₀ + m₀ * p.2.2)
      (fun p ↦ (R₀ + m₀ * p.2.2) * sin p.1)
      (fun _ ↦ m₀)
      (fun p ↦ vec3 (cos p.1 * cos p.2.1) (cos p.1 * sin p.2.1) (-sin p.1))
      (fun p ↦ vec3 (-sin p.2.1) (cos p.2.1) 0)
      (fun p ↦ vec3 (sin p.1 * cos p.2.1) (sin p.1 * sin p.2.1) (cos p.1)) := by
  rintro ⟨ξ₁, ξ₂, t⟩ ⟨hξ₁, hr⟩
  have hu_norm : ‖vec3 (cos ξ₁ * cos ξ₂) (cos ξ₁ * sin ξ₂) (-sin ξ₁)‖ = 1 := by
    rw [norm_eq_sqrt_real_inner, inner_vec3]
    have h1 : (cos ξ₁ * cos ξ₂) * (cos ξ₁ * cos ξ₂) + (cos ξ₁ * sin ξ₂) * (cos ξ₁ * sin ξ₂) +
        (-sin ξ₁) * (-sin ξ₁) = 1 := by
      calc (cos ξ₁ * cos ξ₂) * (cos ξ₁ * cos ξ₂) + (cos ξ₁ * sin ξ₂) * (cos ξ₁ * sin ξ₂) +
            (-sin ξ₁) * (-sin ξ₁)
          = cos ξ₁ ^ 2 * (cos ξ₂ ^ 2 + sin ξ₂ ^ 2) + sin ξ₁ ^ 2 := by ring
        _ = cos ξ₁ ^ 2 * 1 + sin ξ₁ ^ 2 := by rw [Real.cos_sq_add_sin_sq]
        _ = 1 := by linear_combination Real.cos_sq_add_sin_sq ξ₁
    rw [h1, Real.sqrt_one]
  have hv_norm : ‖vec3 (-sin ξ₂) (cos ξ₂) 0‖ = 1 := by
    rw [norm_eq_sqrt_real_inner, inner_vec3]
    have h1 : (-sin ξ₂) * (-sin ξ₂) + cos ξ₂ * cos ξ₂ + 0 * 0 = 1 := by
      linear_combination Real.sin_sq_add_cos_sq ξ₂
    rw [h1, Real.sqrt_one]
  have hcross_eq : cross3 (vec3 (cos ξ₁ * cos ξ₂) (cos ξ₁ * sin ξ₂) (-sin ξ₁))
      (vec3 (-sin ξ₂) (cos ξ₂) 0) = vec3 (sin ξ₁ * cos ξ₂) (sin ξ₁ * sin ξ₂) (cos ξ₁) := by
    rw [cross3, vec3_ext_iff]
    refine ⟨by simp, by simp, ?_⟩
    simp only [vec3_apply_zero, vec3_apply_one]
    calc (cos ξ₁ * cos ξ₂) * cos ξ₂ - (cos ξ₁ * sin ξ₂) * (-sin ξ₂)
        = cos ξ₁ * (cos ξ₂ ^ 2 + sin ξ₂ ^ 2) := by ring
      _ = cos ξ₁ := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have hn_norm : ‖vec3 (sin ξ₁ * cos ξ₂) (sin ξ₁ * sin ξ₂) (cos ξ₁)‖ = 1 := by
    rw [norm_eq_sqrt_real_inner, inner_vec3]
    have h1 : (sin ξ₁ * cos ξ₂) * (sin ξ₁ * cos ξ₂) + (sin ξ₁ * sin ξ₂) * (sin ξ₁ * sin ξ₂) +
        cos ξ₁ * cos ξ₁ = 1 := by
      calc (sin ξ₁ * cos ξ₂) * (sin ξ₁ * cos ξ₂) + (sin ξ₁ * sin ξ₂) * (sin ξ₁ * sin ξ₂) +
            cos ξ₁ * cos ξ₁
          = sin ξ₁ ^ 2 * (cos ξ₂ ^ 2 + sin ξ₂ ^ 2) + cos ξ₁ ^ 2 := by ring
        _ = sin ξ₁ ^ 2 * 1 + cos ξ₁ ^ 2 := by rw [Real.cos_sq_add_sin_sq]
        _ = 1 := by linear_combination Real.sin_sq_add_cos_sq ξ₁
    rw [h1, Real.sqrt_one]
  have hcross_ne : cross3 (vec3 (cos ξ₁ * cos ξ₂) (cos ξ₁ * sin ξ₂) (-sin ξ₁))
      (vec3 (-sin ξ₂) (cos ξ₂) 0) ≠ 0 := by
    intro h0
    rw [hcross_eq] at h0
    rw [h0, norm_zero] at hn_norm
    norm_num at hn_norm
  refine ⟨?_, ?_, ?_, hu_norm, hv_norm, hcross_ne, ?_⟩
  · rw [vec3_smul, hasDerivAt_vec3_iff]
    exact ⟨(((Real.hasDerivAt_sin ξ₁).const_mul (R₀ + m₀ * t)).mul_const (cos ξ₂)).congr_deriv
        (by ring),
      (((Real.hasDerivAt_sin ξ₁).const_mul (R₀ + m₀ * t)).mul_const (sin ξ₂)).congr_deriv
        (by ring),
      ((Real.hasDerivAt_cos ξ₁).const_mul (R₀ + m₀ * t)).congr_deriv (by ring)⟩
  · rw [vec3_smul, hasDerivAt_vec3_iff]
    exact ⟨((Real.hasDerivAt_cos ξ₂).const_mul ((R₀ + m₀ * t) * sin ξ₁)).congr_deriv (by ring),
      ((Real.hasDerivAt_sin ξ₂).const_mul ((R₀ + m₀ * t) * sin ξ₁)).congr_deriv (by ring),
      (hasDerivAt_const ξ₂ ((R₀ + m₀ * t) * cos ξ₁)).congr_deriv (by ring)⟩
  · rw [vec3_smul, hasDerivAt_vec3_iff]
    exact ⟨(((((hasDerivAt_id' t).const_mul m₀).const_add R₀).mul_const (sin ξ₁)).mul_const
        (cos ξ₂)).congr_deriv (by ring),
      (((((hasDerivAt_id' t).const_mul m₀).const_add R₀).mul_const (sin ξ₁)).mul_const
        (sin ξ₂)).congr_deriv (by ring),
      ((((hasDerivAt_id' t).const_mul m₀).const_add R₀).mul_const (cos ξ₁)).congr_deriv
        (by ring)⟩
  · rw [spatialRayUnitNormal, hcross_eq, hn_norm, inv_one, one_smul]

/-- Expanding-sphere counterexample to the reversed boundary flux sign in Equations (8.5)–(8.6)
of `arXiv:2203.06857v1` ($g_1 = 1 + t$, $g_2 = (1 + t)\sin\xi_1$, $m = 1$). -/
theorem kcl3D_printed_eq_8_5_8_6_sign_counterexample :
    let I₁ := Ioo (0 : ℝ) Real.pi
    let I₂ := (univ : Set ℝ)
    let It := Ioo (-1 / 2 : ℝ) (1 / 2)
    let g₁ : R3 → ℝ := fun p ↦ 1 + p.2.2
    let g₂ : R3 → ℝ := fun p ↦ (1 + p.2.2) * sin p.1
    let m : R3 → ℝ := fun _ ↦ 1
    let u : R3 → E3 := fun p ↦ vec3 (cos p.1 * cos p.2.1) (cos p.1 * sin p.2.1) (-sin p.1)
    let v : R3 → E3 := fun p ↦ vec3 (-sin p.2.1) (cos p.2.1) 0
    let n : R3 → E3 := fun p ↦ vec3 (sin p.1 * cos p.2.1) (sin p.1 * sin p.2.1) (cos p.1)
    SatisfiesKCL3DOn (I₁ ×ˢ (I₂ ×ˢ It)) g₁ g₂ m u v n ∧
      SatisfiesGeometricalSolenoidalOn (I₁ ×ˢ (I₂ ×ˢ It)) g₁ g₂ u v ∧
      SatisfiesKCL3DIntegralOn I₁ I₂ It g₁ g₂ m u v n ∧
      deriv (fun τ ↦ ∫ s in (Real.pi / 4)..(Real.pi / 2), g₁ (s, 0, τ) • u (s, 0, τ)) 0 ≠
        m (Real.pi / 4, 0, 0) • n (Real.pi / 4, 0, 0) -
          m (Real.pi / 2, 0, 0) • n (Real.pi / 2, 0, 0) := by
  intro I₁ I₂ It g₁ g₂ m u v n
  have hDr : IsOpen (I₁ ×ˢ (I₂ ×ˢ It)) := isOpen_Ioo.prod (isOpen_univ.prod isOpen_Ioo)
  have hsub : I₁ ×ˢ (I₂ ×ˢ It) ⊆ {p : R3 | p.1 ∈ Ioo 0 Real.pi ∧ 0 < 1 + 1 * p.2.2} := by
    rintro ⟨ξ₁, ξ₂, t⟩ ⟨hξ₁, _, ht⟩
    exact ⟨hξ₁, by linarith [ht.1]⟩
  have hF₁ : ContDiffOn ℝ 1 (fun p ↦ g₁ p • u p) (I₁ ×ˢ (I₂ ×ˢ It)) := by
    rw [contDiffOn_euclidean]; intro i; fin_cases i
    · change ContDiffOn ℝ 1 (fun p : R3 ↦ (1 + p.2.2) * (cos p.1 * cos p.2.1)) _; fun_prop
    · change ContDiffOn ℝ 1 (fun p : R3 ↦ (1 + p.2.2) * (cos p.1 * sin p.2.1)) _; fun_prop
    · change ContDiffOn ℝ 1 (fun p : R3 ↦ (1 + p.2.2) * (-sin p.1)) _; fun_prop
  have hF₂ : ContDiffOn ℝ 1 (fun p ↦ g₂ p • v p) (I₁ ×ˢ (I₂ ×ˢ It)) := by
    rw [contDiffOn_euclidean]; intro i; fin_cases i
    · change ContDiffOn ℝ 1 (fun p : R3 ↦ (1 + p.2.2) * sin p.1 * (-sin p.2.1)) _; fun_prop
    · change ContDiffOn ℝ 1 (fun p : R3 ↦ (1 + p.2.2) * sin p.1 * cos p.2.1) _; fun_prop
    · change ContDiffOn ℝ 1 (fun p : R3 ↦ (1 + p.2.2) * sin p.1 * 0) _; fun_prop
  have hMn : ContDiffOn ℝ 1 (fun p ↦ m p • n p) (I₁ ×ˢ (I₂ ×ˢ It)) := by
    rw [contDiffOn_euclidean]; intro i; fin_cases i
    · change ContDiffOn ℝ 1 (fun p : R3 ↦ 1 * (sin p.1 * cos p.2.1)) _; fun_prop
    · change ContDiffOn ℝ 1 (fun p : R3 ↦ 1 * (sin p.1 * sin p.2.1)) _; fun_prop
    · change ContDiffOn ℝ 1 (fun p : R3 ↦ 1 * cos p.1) _; fun_prop
  have hray : IsSpatialRayCoordMapOn (I₁ ×ˢ (I₂ ×ˢ It)) (expandingSphereRayMap 1 1) g₁ g₂ m u v n :=
    fun p hp ↦ by
      simpa [g₁, g₂, m, u, v, n] using isSpatialRayCoordMapOn_expandingSphere 1 1 p (hsub hp)
  obtain ⟨hkcl, hsol⟩ := spatialRayCoord_kcl3D_and_solenoidal hDr
    ((contDiff_expandingSphereRayMap 1 1).contDiffOn.of_le (by simp)) hF₁ hF₂ hMn hray
  have hint : SatisfiesKCL3DIntegralOn I₁ I₂ It g₁ g₂ m u v n :=
    (satisfiesKCL3DIntegralOn_iff_kcl3D isOpen_Ioo isOpen_univ isOpen_Ioo hF₁ hF₂ hMn).mpr hkcl
  refine ⟨hkcl, hsol, hint, fun hbad ↦ ?_⟩
  have hpi4 : Real.pi / 4 ∈ I₁ := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hpi2 : Real.pi / 2 ∈ I₁ := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have huIcc : uIcc (Real.pi / 4) (Real.pi / 2) ⊆ I₁ :=
    (convex_Ioo (0 : ℝ) Real.pi).ordConnected.uIcc_subset hpi4 hpi2
  have h0It : (0 : ℝ) ∈ It := ⟨by norm_num, by norm_num⟩
  obtain ⟨_, hderiv⟩ := hint.1 (Real.pi / 4) hpi4 (Real.pi / 2) hpi2 huIcc 0 (mem_univ _) 0 h0It
  rw [hderiv.deriv] at hbad
  have h2 := congrArg (fun w : E3 ↦ w 2) hbad
  simp [m, n, Real.cos_pi_div_two, Real.cos_pi_div_four] at h2
  have hsq2 : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
  linarith

end Papers.arxiv_2203_06857
