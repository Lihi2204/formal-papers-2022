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
# Planar Kinematical Conservation Laws and Isotropic Ray Theory

Formalizes Sections 5–7 of K. R. Arun and Phoolan Prasad, *System of Kinematical Conservation Laws
(KCL): A Review Article* (`arXiv:2203.06857v1`), under standard Lean axioms on
`EuclideanSpace ℝ (Fin 2)`.
## Main declarations
* `vec2`, `vec2Equiv`, `planarZeroLevelSet`, `planarLevelSetSpeed`, `planarLevelSetNormal`,
  `planarRayVelocity`, `SatisfiesPlanarEikonalOn`, `planarRayMaterialDeriv`, `planarTangentialOp`,
  `planarEikonal_mem_zeroLevelSet_along_ray`.
* `planarEikonal_hasDerivAt_grad_along_ray`, `planarRay_hasDerivAt_normal_fst`,
  `planarEikonal_hasDerivAt_angle_along_ray`.
* `IsPlanarRayCoordMapOn`, `planarRayCoord_diffKCL`, `expandingCircleRayMap`,
  `kcl2DConservedDensity`, `kcl2DRayVelocity`, `SatisfiesKCL2DOn`, `SatisfiesKCL2DIntegralOn`,
  `satisfiesKCL2DIntegralOn_iff_kcl2D`, `satisfiesKCL2DOn_iff_diffKCL`,
  `kcl2D_iff_exists_planarRayCoordMap`, `planarKCL_eikonal_and_ray_of_injOn`.
## Source correspondence
* Sections 5–7 (Eqs. (5.1)–(5.17), Eqs. (6.1)–(6.3), Eqs. (7.1)–(7.2), and Section 7
  equivalence theorem) of `arXiv:2203.06857v1`.
## Formalization Notes
* Equation (5.12) omits the minus sign from differentiating $\cos\theta = n_1$;
  repaired in `planarEikonal_hasDerivAt_angle_along_ray` (counterexample
  `planarEikonal_printed_eq_5_12_counterexample`).
* Equation (6.1) reverses the boundary difference (and prints `\xi_ell`); repaired
  in `SatisfiesKCL2DIntegralOn` and `satisfiesKCL2DIntegralOn_iff_kcl2D` (counterexample
  `kcl2D_printed_eq_6_1_sign_counterexample`).
* `planarKCL_eikonal_and_ray_of_injOn` makes explicit the standard regularity ($C^1$/$C^2$ on
  open $\mathcal{D}_r$), metric positivity ($g > 0$, $m > 0$), and one-to-one mapping (`InjOn X Dr`)
  hypotheses assumed in Sections 5 and 7.
-/

public section
noncomputable section
namespace Papers.arxiv_2203_06857
open Filter MeasureTheory Metric Set
open Real (cos sin)
open scoped ContDiff Gradient Interval RealInnerProductSpace Topology
local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-! ### Two-Dimensional Euclidean Vector Interface -/
/-- Two-dimensional Euclidean vector $(x, y) \in \mathbb{R}^2$ in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose]
def vec2 (x y : ℝ) : E2 := WithLp.toLp 2 ![x, y]
theorem vec2_def (x y : ℝ) : vec2 x y = WithLp.toLp 2 ![x, y] := rfl
@[simp, grind =] theorem vec2_apply_zero (x y : ℝ) : vec2 x y 0 = x := rfl
@[simp, grind =] theorem vec2_apply_one (x y : ℝ) : vec2 x y 1 = y := rfl
@[simp] theorem vec2_eta (v : E2) : vec2 (v 0) (v 1) = v := by ext i; fin_cases i <;> rfl
@[simp, grind =] theorem vec2_ext_iff {a b c d : ℝ} : vec2 a b = vec2 c d ↔ a = c ∧ b = d :=
  ⟨fun h ↦ ⟨congrArg (· 0) h, congrArg (· 1) h⟩, fun ⟨hx, hy⟩ ↦ hx ▸ hy ▸ rfl⟩
@[simp, grind =] theorem vec2_zero : vec2 0 0 = 0 := by ext i; fin_cases i <;> rfl
@[simp, grind =] theorem vec2_add (a b c d : ℝ) : vec2 a b + vec2 c d = vec2 (a + c) (b + d) := by
  ext i; fin_cases i <;> rfl
@[simp, grind =] theorem vec2_sub (a b c d : ℝ) : vec2 a b - vec2 c d = vec2 (a - c) (b - d) := by
  ext i; fin_cases i <;> rfl
@[simp, grind =] theorem vec2_neg (x y : ℝ) : -vec2 x y = vec2 (-x) (-y) := by
  ext i; fin_cases i <;> rfl
@[simp, grind =] theorem vec2_smul (c x y : ℝ) : c • vec2 x y = vec2 (c * x) (c * y) := by
  ext i; fin_cases i <;> rfl
@[simp, grind =] theorem inner_vec2 (a b c d : ℝ) : ⟪vec2 a b, vec2 c d⟫ = a * c + b * d := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
private lemma inner_eq_coord (u v : E2) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  conv_lhs => rw [← vec2_eta u, ← vec2_eta v]; exact inner_vec2 (u 0) (u 1) (v 0) (v 1)
@[simp, grind =] theorem norm_sq_vec2 (x y : ℝ) : ‖vec2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_vec2]; ring
/-- Euclidean norm of `vec2 x y` in terms of its Cartesian coordinates. -/
theorem norm_vec2 (x y : ℝ) : ‖vec2 x y‖ = √(x ^ 2 + y ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_vec2]
/-- Continuous linear equivalence between `ℝ × ℝ` and `EuclideanSpace ℝ (Fin 2)` via `vec2`. -/
@[expose]
def vec2Equiv : (ℝ × ℝ) ≃L[ℝ] E2 := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun p ↦ vec2 p.1 p.2, invFun := fun v ↦ (v 0, v 1), left_inv := fun _ ↦ rfl,
    map_add' := fun p q ↦ (vec2_add p.1 p.2 q.1 q.2).symm, right_inv := vec2_eta,
    map_smul' := fun c p ↦ (vec2_smul c p.1 p.2).symm }
@[simp, grind =] theorem vec2Equiv_apply (p : ℝ × ℝ) : vec2Equiv p = vec2 p.1 p.2 := rfl
@[simp, grind =] theorem vec2Equiv_symm_apply (v : E2) : vec2Equiv.symm v = (v 0, v 1) := rfl
private lemma hasFDerivAt_coord_zero (x : E2) : HasFDerivAt (· 0)
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (vec2Equiv.symm : E2 →L[ℝ] ℝ × ℝ)) x :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (vec2Equiv.symm : E2 →L[ℝ] ℝ × ℝ)).hasFDerivAt
private lemma hasFDerivAt_coord_one (x : E2) : HasFDerivAt (· 1)
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (vec2Equiv.symm : E2 →L[ℝ] ℝ × ℝ)) x :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (vec2Equiv.symm : E2 →L[ℝ] ℝ × ℝ)).hasFDerivAt
private lemma hasDerivAt_coord_zero {γ : ℝ → E2} {v : E2} {t : ℝ} (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun s ↦ γ s 0) (v 0) t := by
  simpa [Function.comp_def] using (hasFDerivAt_coord_zero (γ t)).comp_hasDerivAt t hγ
private lemma hasDerivAt_coord_one {γ : ℝ → E2} {v : E2} {t : ℝ} (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun s ↦ γ s 1) (v 1) t := by
  simpa [Function.comp_def] using (hasFDerivAt_coord_one (γ t)).comp_hasDerivAt t hγ
private lemma gradient_linear_vec2 (a b c : ℝ) (x : E2) : ∇ (fun y : E2 ↦ a * y 0 + b * y 1 + c) x
    = vec2 a b := by
  have hfd : HasFDerivAt (fun y : E2 ↦ a * y 0 + b * y 1 + c) (InnerProductSpace.toDual ℝ E2 (vec2
    a b)) x := by
    refine ((((hasFDerivAt_coord_zero x).const_mul a).add ((hasFDerivAt_coord_one x).const_mul
      b)).add_const c).congr_fderiv ?_
    ext v; change a * v 0 + b * v 1 = ⟪vec2 a b, v⟫; rw [inner_eq_coord]; rfl
  exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient
/-- Componentwise Fréchet derivative rule for maps into `EuclideanSpace ℝ (Fin 2)` via `vec2`. -/
theorem hasFDerivAt_vec2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ}
    {f' g' : E →L[ℝ] ℝ} {x : E} (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) : HasFDerivAt
    (fun z ↦ vec2 (f z) (g z)) ((vec2Equiv : (ℝ × ℝ) →L[ℝ] E2).comp (f'.prod g')) x :=
  (vec2Equiv : (ℝ × ℝ) →L[ℝ] E2).hasFDerivAt.comp x (hf.prodMk hg)
/-- Componentwise one-variable derivative rule for curves `s ↦ vec2 (f s) (g s)`. -/
theorem hasDerivAt_vec2 {f g : ℝ → ℝ} {f' g' t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) : HasDerivAt (fun s ↦ vec2 (f s) (g s)) (vec2 f' g') t :=
  (vec2Equiv : (ℝ × ℝ) →L[ℝ] E2).hasFDerivAt.comp_hasDerivAt t (hf.prodMk hg)
@[simp, grind =] theorem hasDerivAt_vec2_iff {γ : ℝ → E2} {x' y' t : ℝ} : HasDerivAt γ (vec2 x' y')
    t ↔ HasDerivAt (fun s ↦ γ s 0) x' t ∧ HasDerivAt (fun s ↦ γ s 1) y' t :=
  ⟨fun h ↦ ⟨hasDerivAt_coord_zero h, hasDerivAt_coord_one h⟩,
    fun ⟨h0, h1⟩ ↦ by simpa [vec2_eta] using hasDerivAt_vec2 h0 h1⟩
/-- First coordinate of the Euclidean gradient equals `fderiv ℝ f x (vec2 1 0)`. -/
theorem planarGradient_apply_zero (f : E2 → ℝ) (x : E2) : ∇ f x 0 = fderiv ℝ f x (vec2 1 0) := by
  have h := inner_gradient_left (𝕜 := ℝ) (f := f) (x := x) (y := vec2 1 0)
  rw [inner_eq_coord] at h; simpa using h
/-- Second coordinate of the Euclidean gradient equals `fderiv ℝ f x (vec2 0 1)`. -/
theorem planarGradient_apply_one (f : E2 → ℝ) (x : E2) : ∇ f x 1 = fderiv ℝ f x (vec2 0 1) := by
  have h := inner_gradient_left (𝕜 := ℝ) (f := f) (x := x) (y := vec2 0 1)
  rw [inner_eq_coord] at h; simpa using h
private lemma hasDerivAt_slice_fst {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : ℝ × ℝ → F} {p : ℝ × ℝ} (hG : DifferentiableAt ℝ G p) : HasDerivAt (fun ξ ↦ G (ξ, p.2))
    (fderiv ℝ G p (1, 0)) p.1 :=
  HasFDerivAt.comp_hasDerivAt (l := G) (f := fun ξ ↦ (ξ, p.2)) p.1 hG.hasFDerivAt
    ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))
private lemma hasDerivAt_slice_snd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : ℝ × ℝ → F} {p : ℝ × ℝ} (hG : DifferentiableAt ℝ G p) : HasDerivAt (fun t ↦ G (p.1, t))
    (fderiv ℝ G p (0, 1)) p.2 :=
  HasFDerivAt.comp_hasDerivAt (l := G) (f := fun t ↦ (p.1, t)) p.2 hG.hasFDerivAt
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))
private lemma diffAt_fst {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : ℝ × ℝ → F}
    {Dr : Set (ℝ × ℝ)} (hDr : IsOpen Dr) (hG : ContDiffOn ℝ 1 G Dr) {p : ℝ × ℝ} (hp : p ∈ Dr) :
    DifferentiableAt ℝ (fun ξ ↦ G (ξ, p.2)) p.1 :=
  (hasDerivAt_slice_fst
    ((hG.contDiffAt (hDr.mem_nhds hp)).differentiableAt one_ne_zero)).differentiableAt
private lemma diffAt_snd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : ℝ × ℝ → F}
    {Dr : Set (ℝ × ℝ)} (hDr : IsOpen Dr) (hG : ContDiffOn ℝ 1 G Dr) {p : ℝ × ℝ} (hp : p ∈ Dr) :
    DifferentiableAt ℝ (fun t ↦ G (p.1, t)) p.2 :=
  (hasDerivAt_slice_snd
    ((hG.contDiffAt (hDr.mem_nhds hp)).differentiableAt one_ne_zero)).differentiableAt

/-! ### Section 5: Isotropic Planar Curve Evolution and Eikonal Equation -/
/-- Zero level set $\Omega_t = \{x \in \mathbb{R}^2 \mid \varphi(x, t) = 0\}$ at time $t$. -/
@[expose]
def planarZeroLevelSet (φ : E2 → ℝ → ℝ) (t : ℝ) : Set E2 := {x | φ x t = 0}
theorem planarZeroLevelSet_def (φ t) : planarZeroLevelSet φ t = {x | φ x t = 0} := rfl
@[simp, grind =] theorem mem_planarZeroLevelSet_iff {φ t x} :
    x ∈ planarZeroLevelSet φ t ↔ φ x t = 0 := Iff.rfl
/-- Normal propagation speed $C \equiv m = -\varphi_t / \|\nabla \varphi\|$ of $\varphi$. -/
@[expose]
def planarLevelSetSpeed (φ : E2 → ℝ → ℝ) (x : E2) (t : ℝ) : ℝ :=
  -deriv (fun s ↦ φ x s) t / ‖∇ (fun y ↦ φ y t) x‖
theorem planarLevelSetSpeed_def (φ x t) :
    planarLevelSetSpeed φ x t = -deriv (fun s ↦ φ x s) t / ‖∇ (fun y ↦ φ y t) x‖ := rfl
/-- Unit normal vector $\mathbf{n} = \nabla\varphi / \|\nabla\varphi\|$ to $\varphi(\cdot, t)$. -/
@[expose]
def planarLevelSetNormal (φ : E2 → ℝ → ℝ) (x : E2) (t : ℝ) : E2 :=
  (‖∇ (fun y ↦ φ y t) x‖)⁻¹ • ∇ (fun y ↦ φ y t) x
theorem planarLevelSetNormal_def (φ x t) :
    planarLevelSetNormal φ x t = (‖∇ (fun y ↦ φ y t) x‖)⁻¹ • ∇ (fun y ↦ φ y t) x := rfl
/-- Wherever $\nabla \varphi(x, t) \neq 0$, `planarLevelSetNormal φ x t` has Euclidean norm $1$. -/
@[simp] theorem norm_planarLevelSetNormal {φ : E2 → ℝ → ℝ} {x : E2} {t : ℝ}
    (hgrad : ∇ (fun y ↦ φ y t) x ≠ 0) : ‖planarLevelSetNormal φ x t‖ = 1 := by
  rw [planarLevelSetNormal, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hgrad)]
/-- Isotropic ray velocity vector $\boldsymbol{\chi} = m \mathbf{n}$ in the normal direction. -/
@[expose]
def planarRayVelocity (n : E2) (m : ℝ) : E2 := m • n
theorem planarRayVelocity_def (n m) : planarRayVelocity n m = m • n := rfl
@[simp, grind =] theorem planarRayVelocity_apply (n m i) : planarRayVelocity n m i = m * n i := rfl
/-- Two-dimensional eikonal equation $\varphi_t + m \|\nabla \varphi\| = 0$ on $U \times I_t$. -/
@[expose]
def SatisfiesPlanarEikonalOn (U : Set E2) (It : Set ℝ) (φ m : E2 → ℝ → ℝ) : Prop :=
  ∀ x ∈ U, ∀ t ∈ It, deriv (fun s ↦ φ x s) t + m x t * ‖∇ (fun y ↦ φ y t) x‖ = 0
theorem satisfiesPlanarEikonalOn_def (U It φ m) : SatisfiesPlanarEikonalOn U It φ m ↔
    ∀ x ∈ U, ∀ t ∈ It, deriv (fun s ↦ φ x s) t + m x t * ‖∇ (fun y ↦ φ y t) x‖ = 0 := Iff.rfl
/-- Pointwise equivalence between $\varphi_t + m \|\nabla \varphi\| = 0$ and `planarLevelSetSpeed φ
x t = m x t` when $\nabla \varphi(x, t) \neq 0$. -/
theorem planarEikonal_pointwise_iff_levelSetSpeed_eq {φ m : E2 → ℝ → ℝ} {x : E2} {t : ℝ}
    (hgrad : ∇ (fun y ↦ φ y t) x ≠ 0) : deriv (fun s ↦ φ x s) t + m x t * ‖∇ (fun y ↦ φ y t) x‖ = 0
    ↔ planarLevelSetSpeed φ x t = m x t := by
  rw [planarLevelSetSpeed, div_eq_iff (norm_ne_zero_iff.mpr hgrad)]
  constructor <;> intro h <;> linarith
/-- `SatisfiesPlanarEikonalOn` iff `planarLevelSetSpeed = m` when $\nabla\varphi \neq 0$. -/
theorem satisfiesPlanarEikonalOn_iff_levelSetSpeed_eq {U : Set E2} {It : Set ℝ} {φ m : E2 → ℝ → ℝ}
    (hgrad : ∀ x ∈ U, ∀ t ∈ It, ∇ (fun y ↦ φ y t) x ≠ 0) : SatisfiesPlanarEikonalOn U It φ m ↔ ∀ x
    ∈ U, ∀ t ∈ It, planarLevelSetSpeed φ x t = m x t :=
  ⟨fun h x hx t ht ↦ (planarEikonal_pointwise_iff_levelSetSpeed_eq (hgrad x hx t ht)).mp
    (h x hx t ht), fun h x hx t ht ↦
    (planarEikonal_pointwise_iff_levelSetSpeed_eq (hgrad x hx t ht)).mpr (h x hx t ht)⟩
private lemma hasDerivAt_uncurry_along_curve {F : E2 → ℝ → ℝ} {X : ℝ → E2} {v : E2} {t : ℝ}
    (hF : DifferentiableAt ℝ (Function.uncurry F) (X t, t)) (hX : HasDerivAt X v t) : HasDerivAt
    (fun s ↦ F (X s) s) (deriv (fun s ↦ F (X t) s) t + ⟪v, ∇ (fun y ↦ F y t) (X t)⟫) t := by
  have htime : HasDerivAt (fun s ↦ F (X t) s) (fderiv ℝ (Function.uncurry F) (X t, t) (0, 1)) t :=
    hF.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t (X t)).prodMk (hasDerivAt_id' t))
  have hspace : HasFDerivAt (fun y ↦ F y t) ((fderiv ℝ (Function.uncurry F) (X t, t)).comp
    (ContinuousLinearMap.inl ℝ E2 ℝ)) (X t) := HasFDerivAt.comp (g := Function.uncurry F) (X t)
    hF.hasFDerivAt (hasFDerivAt_prodMk_left (𝕜 := ℝ) (X t) t)
  have hcomp : HasDerivAt (fun s ↦ F (X s) s) (fderiv ℝ (Function.uncurry F) (X t, t) (v, 1)) t :=
    HasFDerivAt.comp_hasDerivAt (l := Function.uncurry F) (f := fun s ↦ (X s, s)) t hF.hasFDerivAt
    (hX.prodMk (hasDerivAt_id' t))
  refine hcomp.congr_deriv ?_; have hsplit : (v, (1 : ℝ)) = (0, 1) + (v, 0) := by simp
  rw [hsplit, ContinuousLinearMap.map_add, ← htime.deriv]; congr 1
  have hv : fderiv ℝ (Function.uncurry F) (X t, t) (v, 0) = fderiv ℝ (fun y ↦ F y t) (X t) v := by
    rw [hspace.fderiv]; rfl
  rw [hv, real_inner_comm, inner_gradient_left (𝕜 := ℝ)]
/-- Along any characteristic ray $X(t)$, $s \mapsto \varphi(X(s), s)$ has zero time derivative. -/
theorem planarEikonal_hasDerivAt_zero_along_ray {U : Set E2} {It : Set ℝ} {φ m : E2 → ℝ → ℝ}
    {X : ℝ → E2} {t : ℝ} (heik : SatisfiesPlanarEikonalOn U It φ m) (hxU : X t ∈ U) (ht : t ∈ It)
    (hφ : DifferentiableAt ℝ (Function.uncurry φ) (X t, t))
    (hX : HasDerivAt X (m (X t) t • planarLevelSetNormal φ (X t) t) t) : HasDerivAt
    (fun s ↦ φ (X s) s) 0 t := by
  refine (hasDerivAt_uncurry_along_curve hφ hX).congr_deriv ?_; set G := ∇ (fun y ↦ φ y t) (X t)
  have hinner : ⟪m (X t) t • planarLevelSetNormal φ (X t) t, G⟫ = m (X t) t * ‖G‖ := by
    rw [planarLevelSetNormal, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    change m (X t) t * (‖G‖⁻¹ * ‖G‖ ^ 2) = m (X t) t * ‖G‖
    by_cases hG : ‖G‖ = 0 <;> [simp [hG]; skip]
    field_simp [hG]
  rw [hinner]; exact heik (X t) hxU t ht
/-- On convex $I_t$, a characteristic ray starting on $\Omega_{t_0}$ stays on $\Omega_t$. -/
theorem planarEikonal_mem_zeroLevelSet_along_ray {U : Set E2} {It : Set ℝ} (hIt : Convex ℝ It)
    {φ m : E2 → ℝ → ℝ} {X : ℝ → E2} {t₀ : ℝ} (heik : SatisfiesPlanarEikonalOn U It φ m)
    (ht₀ : t₀ ∈ It) (hx₀ : X t₀ ∈ planarZeroLevelSet φ t₀) (hxU : ∀ t ∈ It, X t ∈ U)
    (hφ : ∀ t ∈ It, DifferentiableAt ℝ (Function.uncurry φ) (X t, t))
    (hX : ∀ t ∈ It, HasDerivAt X (m (X t) t • planarLevelSetNormal φ (X t) t) t) : ∀ t ∈ It, X t ∈
    planarZeroLevelSet φ t := by
  intro t ht
  have hle := hIt.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s ↦ φ (X s) s) (f' := fun _
    ↦ (0 : ℝ)) (C := 0) (fun s hs ↦ (planarEikonal_hasDerivAt_zero_along_ray heik (hxU s hs) hs (hφ
    s hs) (hX s hs)).hasDerivWithinAt) (fun _ _ ↦ by simp) ht₀ ht
  simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  rw [mem_planarZeroLevelSet_iff, hle]; exact hx₀
/-! ### Angular Frame and Directional Derivative Operators -/
/-- Unit normal vector $(\cos\theta, \sin\theta)$ making angle $\theta$ with the $x$-axis. -/
@[expose]
def planarUnitNormal (θ : ℝ) : E2 := vec2 (cos θ) (sin θ)
theorem planarUnitNormal_def (θ : ℝ) : planarUnitNormal θ = vec2 (cos θ) (sin θ) := rfl
@[simp, grind =] theorem planarUnitNormal_apply_zero (θ : ℝ) : planarUnitNormal θ 0 = cos θ := rfl
@[simp, grind =] theorem planarUnitNormal_apply_one (θ : ℝ) : planarUnitNormal θ 1 = sin θ := rfl
/-- Unit tangent vector $(-\sin\theta, \cos\theta)$ perpendicular to `planarUnitNormal θ`. -/
@[expose]
def planarUnitTangent (θ : ℝ) : E2 := vec2 (-sin θ) (cos θ)
theorem planarUnitTangent_def (θ : ℝ) : planarUnitTangent θ = vec2 (-sin θ) (cos θ) := rfl
@[simp, grind =] theorem planarUnitTangent_apply_zero (θ) : planarUnitTangent θ 0 = -sin θ := rfl
@[simp, grind =] theorem planarUnitTangent_apply_one (θ : ℝ) : planarUnitTangent θ 1 = cos θ := rfl
@[simp, grind =] theorem norm_planarUnitNormal (θ : ℝ) : ‖planarUnitNormal θ‖ = 1 := by
  rw [planarUnitNormal, norm_vec2, Real.cos_sq_add_sin_sq, Real.sqrt_one]
@[simp, grind =] theorem norm_planarUnitTangent (θ : ℝ) : ‖planarUnitTangent θ‖ = 1 := by
  have h : (-sin θ) ^ 2 + cos θ ^ 2 = 1 := by nlinarith [Real.cos_sq_add_sin_sq θ]
  rw [planarUnitTangent, norm_vec2, h, Real.sqrt_one]
@[grind =] theorem inner_planarUnitNormal_self (θ : ℝ) :
    ⟪planarUnitNormal θ, planarUnitNormal θ⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_planarUnitNormal, one_pow]
@[grind =] theorem inner_planarUnitTangent_self (θ : ℝ) :
    ⟪planarUnitTangent θ, planarUnitTangent θ⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_planarUnitTangent, one_pow]
@[simp, grind =] theorem inner_planarUnitNormal_tangent (θ : ℝ) :
    ⟪planarUnitNormal θ, planarUnitTangent θ⟫ = 0 := by
  rw [planarUnitNormal, planarUnitTangent, inner_vec2]; ring
@[simp, grind =] theorem inner_planarUnitTangent_normal (θ : ℝ) :
    ⟪planarUnitTangent θ, planarUnitNormal θ⟫ = 0 := by
  rw [real_inner_comm, inner_planarUnitNormal_tangent]
/-- Orthogonal decomposition along `planarUnitNormal θ` and `planarUnitTangent θ`. -/
theorem planar_orthonormal_decomp (θ : ℝ) (v : E2) : ⟪planarUnitNormal θ, v⟫ • planarUnitNormal θ +
    ⟪planarUnitTangent θ, v⟫ • planarUnitTangent θ = v := by
  conv_rhs => rw [← vec2_eta v]
  rw [planarUnitNormal, planarUnitTangent, ← vec2_eta v, inner_vec2, inner_vec2, vec2_smul,
    vec2_smul, vec2_add, vec2_ext_iff]; simp only [vec2_apply_zero, vec2_apply_one]
  exact ⟨by linear_combination v 0 * Real.cos_sq_add_sin_sq θ,
    by linear_combination v 1 * Real.cos_sq_add_sin_sq θ⟩
/-- Angular derivative $\frac{d}{d\theta}(\cos\theta, \sin\theta) = (-\sin\theta, \cos\theta)$. -/
theorem planarHasDerivAt_unitNormal (θ) : HasDerivAt planarUnitNormal (planarUnitTangent θ) θ :=
  hasDerivAt_vec2 (Real.hasDerivAt_cos θ) (Real.hasDerivAt_sin θ)
/-- Angular derivative $\frac{d}{d\theta}(-\sin\theta, \cos\theta) = -(\cos\theta, \sin\theta)$. -/
theorem planarHasDerivAt_unitTangent (θ) :
    HasDerivAt planarUnitTangent (-planarUnitNormal θ) θ := by
  simpa [planarUnitNormal] using hasDerivAt_vec2 (Real.hasDerivAt_sin θ).neg (Real.hasDerivAt_cos θ)
/-- Ray material derivative $\partial_t + m(\cos\theta\,\partial_x + \sin\theta\,\partial_y)$. -/
@[expose]
def planarRayMaterialDeriv (m θ : ℝ) (F : E2 → ℝ → ℝ) (x : E2) (t : ℝ) : ℝ :=
  deriv (fun s ↦ F x s) t + m * ⟪planarUnitNormal θ, ∇ (fun y ↦ F y t) x⟫
theorem planarRayMaterialDeriv_def (m θ : ℝ) (F : E2 → ℝ → ℝ) (x : E2) (t : ℝ) :
    planarRayMaterialDeriv m θ F x t = deriv (fun s ↦ F x s) t + m *
    ⟪planarUnitNormal θ, ∇ (fun y ↦ F y t) x⟫ := rfl
/-- Coordinate expansion of `planarRayMaterialDeriv` matching Equation (5.6). -/
theorem planarRayMaterialDeriv_eq_coord (m θ : ℝ) (F : E2 → ℝ → ℝ) (x : E2) (t : ℝ) :
    planarRayMaterialDeriv m θ F x t = deriv (fun s ↦ F x s) t + m *
    (cos θ * ∇ (fun y ↦ F y t) x 0 + sin θ * ∇ (fun y ↦ F y t) x 1) := by
  rw [planarRayMaterialDeriv, inner_eq_coord]; rfl
/-- Chain-rule agreement of `planarRayMaterialDeriv` with $\frac{d}{ds} F(X(s), s)$ along a ray. -/
theorem planarRayMaterialDeriv_hasDerivAt_along_ray {F : E2 → ℝ → ℝ} {X : ℝ → E2} {m θ t : ℝ}
    (hF : DifferentiableAt ℝ (Function.uncurry F) (X t, t))
    (hX : HasDerivAt X (m • planarUnitNormal θ) t) : HasDerivAt (fun s ↦ F (X s) s)
    (planarRayMaterialDeriv m θ F (X t) t) t := by
  refine (hasDerivAt_uncurry_along_curve hF hX).congr_deriv ?_
  rw [planarRayMaterialDeriv, real_inner_smul_left]
/-- Tangential operator $(-\sin\theta\,\partial_x + \cos\theta\,\partial_y) f$ along $\Omega_t$. -/
@[expose]
def planarTangentialOp (θ : ℝ) (f : E2 → ℝ) (x : E2) : ℝ := ⟪planarUnitTangent θ, ∇ f x⟫
theorem planarTangentialOp_def (θ f x) :
    planarTangentialOp θ f x = ⟪planarUnitTangent θ, ∇ f x⟫ := rfl
/-- Coordinate expansion of `planarTangentialOp` matching Equation (5.7). -/
theorem planarTangentialOp_eq_coord (θ : ℝ) (f : E2 → ℝ) (x : E2) : planarTangentialOp θ f x = -sin
    θ * ∇ f x 0 + cos θ * ∇ f x 1 := by
  rw [planarTangentialOp, inner_eq_coord]; rfl
/-- Along $\gamma(\xi)$ with velocity $g\,\boldsymbol{\tau}(\theta)$ ($g \neq 0$),
$\frac{1}{g}\partial_\xi(f \circ \gamma)$ equals `planarTangentialOp θ f (γ ξ)`. -/
theorem planarTangentialOp_eq_inv_metric_mul_deriv {f : E2 → ℝ} {γ : ℝ → E2} {g θ ξ : ℝ}
    (hf : DifferentiableAt ℝ f (γ ξ)) (hγ : HasDerivAt γ (g • planarUnitTangent θ) ξ) (hg : g ≠ 0)
    : g⁻¹ * deriv (f ∘ γ) ξ = planarTangentialOp θ f (γ ξ) := by
  have hcomp : HasDerivAt (f ∘ γ) (fderiv ℝ f (γ ξ) (g • planarUnitTangent θ)) ξ :=
    hf.hasFDerivAt.comp_hasDerivAt ξ hγ
  rw [hcomp.deriv, map_smul, smul_eq_mul, ← inner_gradient_left (𝕜 := ℝ), real_inner_comm,
    planarTangentialOp, inv_mul_cancel_left₀ hg]
/-! ### Characteristic ODEs of the Planar Eikonal Equation -/
private lemma hasFDerivAt_norm_of_ne_zero {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f : E → H} {f' : E →L[ℝ] H} {x : E}
    (hf : HasFDerivAt f f' x) (h0 : f x ≠ 0) : HasFDerivAt (fun y ↦ ‖f y‖)
    (‖f x‖⁻¹ • (innerSL ℝ (f x)).comp f') x := by
  have h1 := hf.norm_sq.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr h0))
  have heq : (fun y ↦ √(‖f y‖ ^ 2)) = fun y ↦ ‖f y‖ := funext fun y ↦ Real.sqrt_sq (norm_nonneg _)
  rw [heq, Real.sqrt_sq (norm_nonneg (f x))] at h1; refine h1.congr_fderiv ?_
  ext v; simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]; ring
private lemma hasDerivAt_unitNormalize {G : ℝ → E2} {G' : E2} {t : ℝ} (hG : HasDerivAt G G' t)
    (h0 : G t ≠ 0) : HasDerivAt (fun s ↦ (‖G s‖)⁻¹ • G s)
    ((‖G t‖)⁻¹ • G' - ((‖G t‖ ^ 3)⁻¹ * ⟪G t, G'⟫) • G t) t := by
  have hnorm : HasDerivAt (fun s ↦ ‖G s‖) (‖G t‖⁻¹ * ⟪G t, G'⟫) t := by
    simpa using (hasFDerivAt_norm_of_ne_zero hG.hasFDerivAt h0).hasDerivAt
  have hnz : ‖G t‖ ≠ 0 := norm_ne_zero_iff.mpr h0; refine ((hnorm.inv hnz).smul hG).congr_deriv ?_
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, Pi.inv_apply, smul_eq_mul]
  field_simp [hnz]; ring
section CharacteristicODEs
variable {U : Set E2} {It : Set ℝ} (hU : IsOpen U) (hIt : IsOpen It) {φ m : E2 → ℝ → ℝ}
  (hφ : ContDiffOn ℝ 2 (Function.uncurry φ) (U ×ˢ It))
  (hm : ContDiffOn ℝ 1 (Function.uncurry m) (U ×ˢ It)) (heik : SatisfiesPlanarEikonalOn U It φ m)
  {X : ℝ → E2} {t : ℝ} (hxU : X t ∈ U) (ht : t ∈ It) (hgrad : ∇ (fun y ↦ φ y t) (X t) ≠ 0)
  (hX : HasDerivAt X (m (X t) t • planarLevelSetNormal φ (X t) t) t)
include hU hIt hφ hm heik hxU ht hgrad hX
/-- Characteristic ODE $\frac{d}{dt}\nabla\varphi(X(t), t) = -\|\nabla\varphi\|\nabla m$. -/
theorem planarEikonal_hasDerivAt_grad_along_ray : HasDerivAt (fun s ↦ ∇ (fun y ↦ φ y s) (X s))
    (-‖∇ (fun y ↦ φ y t) (X t)‖ • ∇ (fun y ↦ m y t) (X t)) t := by
  set Φ : E2 × ℝ → ℝ := Function.uncurry φ; set inlE := ContinuousLinearMap.inl ℝ E2 ℝ
  set dualSymm : StrongDual ℝ E2 →L[ℝ] E2 := (InnerProductSpace.toDual ℝ
    E2).symm.toLinearIsometry.toContinuousLinearMap
  have hopen : IsOpen (U ×ˢ It) := hU.prod hIt; have hmem : (X t, t) ∈ U ×ˢ It := ⟨hxU, ht⟩
  have hΦ2 : ContDiffAt ℝ 2 Φ (X t, t) := hφ.contDiffAt (hopen.mem_nhds hmem)
  have hm_d : DifferentiableAt ℝ (fun y ↦ m y t) (X t) :=
    (HasFDerivAt.comp (g := Function.uncurry m) (X t) ((hm.contDiffAt (hopen.mem_nhds
      hmem)).differentiableAt one_ne_zero).hasFDerivAt
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) (X t) t)).differentiableAt
  set G : E2 × ℝ → E2 := fun p ↦ ∇ (fun y ↦ φ y p.2) p.1
  have hG_eq : ∀ᶠ p in 𝓝 (X t, t), G p = dualSymm ((fderiv ℝ Φ p).comp inlE) := by
    filter_upwards [hopen.mem_nhds hmem] with p hp
    have hpΦ := (hφ.contDiffAt (hopen.mem_nhds hp)).differentiableAt (by norm_num)
    have hsp : HasFDerivAt (fun y ↦ φ y p.2) ((fderiv ℝ Φ p).comp inlE) p.1 := HasFDerivAt.comp (g
      := Φ) p.1 hpΦ.hasFDerivAt (hasFDerivAt_prodMk_left (𝕜 := ℝ) p.1 p.2)
    simp only [G, gradient, hsp.fderiv, dualSymm]; rfl
  set preInl : (E2 × ℝ →L[ℝ] ℝ) →L[ℝ] (E2 →L[ℝ] ℝ) := ContinuousLinearMap.precomp ℝ inlE
  have hDG : HasFDerivAt G (dualSymm.comp (preInl.comp (fderiv ℝ (fderiv ℝ Φ) (X t, t)))) (X t, t)
    := (dualSymm.hasFDerivAt.comp _ (preInl.hasFDerivAt.comp _ (hΦ2.hasFDerivAt_fderiv
    le_rfl))).congr_of_eventuallyEq hG_eq
  set vX := m (X t) t • planarLevelSetNormal φ (X t) t
  refine (HasFDerivAt.comp_hasDerivAt (l := G) (f := fun s ↦ (X s, s)) t hDG (hX.prodMk
    (hasDerivAt_id' t))).congr_deriv ?_
  have hdual : ∀ (L : E2 × ℝ →L[ℝ] ℝ) (u : E2), ⟪dualSymm (preInl L), u⟫ = L (u, 0) := fun L u ↦ by
    change ⟪(InnerProductSpace.toDual ℝ E2).symm (L.comp inlE), u⟫ = _
    rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), LinearIsometryEquiv.apply_symm_apply]; rfl
  apply ext_inner_right ℝ; intro w
  have hsymm : fderiv ℝ (fderiv ℝ Φ) (X t, t) (vX, 1) (w, 0) = fderiv ℝ (fderiv ℝ Φ) (X t, t) (w,
    0) (vX, 0) + fderiv ℝ (fderiv ℝ Φ) (X t, t) (w, 0) (0, 1) := by
    rw [(hΦ2.isSymmSndFDerivAt (by simp)).eq (vX, 1) (w, 0)]
    have hsplit : (vX, (1 : ℝ)) = (vX, 0) + (0, 1) := by simp
    rw [hsplit, ContinuousLinearMap.map_add]
  have htime_eq : ∀ᶠ y in 𝓝 (X t), deriv (fun s ↦ φ y s) t = fderiv ℝ Φ (y, t) (0, 1) := by
    filter_upwards [hU.mem_nhds hxU] with y hy
    exact (((hφ.contDiffAt (hopen.mem_nhds ⟨hy, ht⟩)).differentiableAt (by
      norm_num)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t y).prodMk (hasDerivAt_id'
      t))).deriv
  have htime_fderiv : HasFDerivAt (fun y ↦ deriv (fun s ↦ φ y s) t)
      (((fderiv ℝ (fderiv ℝ Φ) (X t, t)).flip (0, 1)).comp inlE) (X t) :=
    (HasFDerivAt.comp (g := fun p ↦ fderiv ℝ Φ p (0, 1)) (X t)
      (hΦ2.hasFDerivAt_fderiv_apply le_rfl (0, 1))
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) (X t) t)).congr_of_eventuallyEq htime_eq
  have hG_slice : HasFDerivAt (fun y ↦ G (y, t)) ((dualSymm.comp (preInl.comp (fderiv ℝ (fderiv ℝ
    Φ) (X t, t)))).comp inlE) (X t) := HasFDerivAt.comp (g := G) (X t) hDG (hasFDerivAt_prodMk_left
    (𝕜 := ℝ) (X t) t)
  have hprod := htime_fderiv.add (hm_d.hasFDerivAt.mul (hasFDerivAt_norm_of_ne_zero hG_slice hgrad))
  have heik_zero : (fun y ↦ deriv (fun s ↦ φ y s) t + m y t * ‖G (y, t)‖) =ᶠ[𝓝 (X t)] fun _ ↦ (0 :
    ℝ) := by filter_upwards [hU.mem_nhds hxU] with y hy using heik y hy t ht
  have hzero_w := congrArg (fun L : E2 →L[ℝ] ℝ ↦ L w) (hprod.unique ((hasFDerivAt_const (0 : ℝ) (X
    t)).congr_of_eventuallyEq heik_zero))
  have hvX_term : m (X t) t * (‖G (X t, t)‖⁻¹ * fderiv ℝ (fderiv ℝ Φ) (X t, t) (w, 0) (G (X t, t),
      0)) = fderiv ℝ (fderiv ℝ Φ) (X t, t) (w, 0) (vX, 0) := by
    rw [show (vX, (0 : ℝ)) = (m (X t) t * ‖G (X t, t)‖⁻¹) • (G (X t, t), (0 : ℝ)) by
      simp [vX, planarLevelSetNormal, G, smul_smul], ContinuousLinearMap.map_smul, smul_eq_mul,
      mul_assoc]
  have hinlw : inlE w = (w, 0) := rfl
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, smul_apply,
    zero_apply, innerSL_apply_apply, smul_eq_mul, hinlw] at hzero_w
  rw [real_inner_comm _ (G (X t, t)), hdual, hvX_term] at hzero_w
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hdual, hsymm]
  change _ = ⟪-‖G (X t, t)‖ • ∇ (fun y ↦ m y t) (X t), w⟫
  rw [real_inner_smul_left, inner_gradient_left (𝕜 := ℝ)]; linarith
/-- First coordinate of gradient ODE: $\frac{d\varphi_x}{dt} = -\|\nabla\varphi\|\,m_x$. -/
theorem planarEikonal_hasDerivAt_grad_fst_along_ray : HasDerivAt (fun s ↦ ∇ (fun y ↦ φ y s) (X s) 0)
    (-‖∇ (fun y ↦ φ y t) (X t)‖ * ∇ (fun y ↦ m y t) (X t) 0) t := by
  simpa using hasDerivAt_coord_zero
    (planarEikonal_hasDerivAt_grad_along_ray hU hIt hφ hm heik hxU ht hgrad hX)
/-- Second coordinate of gradient ODE: $\frac{d\varphi_y}{dt} = -\|\nabla\varphi\|\,m_y$. -/
theorem planarEikonal_hasDerivAt_grad_snd_along_ray : HasDerivAt (fun s ↦ ∇ (fun y ↦ φ y s) (X s) 1)
    (-‖∇ (fun y ↦ φ y t) (X t)‖ * ∇ (fun y ↦ m y t) (X t) 1) t := by
  simpa using hasDerivAt_coord_one
    (planarEikonal_hasDerivAt_grad_along_ray hU hIt hφ hm heik hxU ht hgrad hX)
/-- Characteristic ODE $\frac{d\theta}{dt} = -(-\sin\theta\partial_x m + \cos\theta\partial_y m)$
along a ray (repairing the omitted minus sign in Equation (5.12) of `arXiv:2203.06857v1`). -/
theorem planarEikonal_hasDerivAt_angle_along_ray {θ : ℝ → ℝ} (hθ : DifferentiableAt ℝ θ t)
    (hnormal : (fun s ↦ planarLevelSetNormal φ (X s) s) =ᶠ[𝓝 t] fun s ↦ planarUnitNormal (θ s)) :
    HasDerivAt θ (-planarTangentialOp (θ t) (fun y ↦ m y t) (X t)) t := by
  have hG := planarEikonal_hasDerivAt_grad_along_ray hU hIt hφ hm heik hxU ht hgrad hX
  have hn_deriv := (hasDerivAt_unitNormalize hG hgrad).congr_of_eventuallyEq hnormal.symm
  have hθ_vec : HasDerivAt (fun s ↦ planarUnitNormal (θ s)) (deriv θ t • planarUnitTangent (θ t)) t
    := by
    simpa [Function.comp_def] using (planarHasDerivAt_unitNormal (θ t)).scomp t hθ.hasDerivAt
  have hnt : planarLevelSetNormal φ (X t) t = planarUnitNormal (θ t) := hnormal.self_of_nhds
  have htau := congrArg (fun v ↦ ⟪planarUnitTangent (θ t), v⟫) (hθ_vec.unique hn_deriv)
  simp only [real_inner_smul_right, inner_planarUnitTangent_self, mul_one, inner_sub_right] at htau
  set G₀ := ∇ (fun y ↦ φ y t) (X t); have hnz : ‖G₀‖ ≠ 0 := norm_ne_zero_iff.mpr hgrad
  have hG₀_eq : G₀ = ‖G₀‖ • planarUnitNormal (θ t) := by
    rw [← hnt, planarLevelSetNormal, smul_smul, mul_inv_cancel₀ hnz, one_smul]
  have htau_G₀ : ⟪planarUnitTangent (θ t), G₀⟫ = 0 := by
    rw [hG₀_eq, real_inner_smul_right, inner_planarUnitTangent_normal, mul_zero]
  rw [htau_G₀, mul_zero, sub_zero, ← planarTangentialOp] at htau
  have htau' : deriv θ t = -planarTangentialOp (θ t) (fun y ↦ m y t) (X t) := by
    rw [htau]; field_simp [hnz]
  exact htau' ▸ hθ.hasDerivAt
end CharacteristicODEs
/-- Derivative of $n_1 = G_1 / \|G\|$ for a normalized nonvanishing planar curve $G(s)$:
$\frac{dn_1}{dt} = \frac{n_2}{\|G\|}\left(n_2 \frac{dG_1}{dt} - n_1 \frac{dG_2}{dt}\right)$. -/
theorem planarRay_hasDerivAt_normal_fst {G : ℝ → E2} {t : ℝ}
    (hG : DifferentiableAt ℝ G t) (h0 : G t ≠ 0) :
    let n : ℝ → E2 := fun s ↦ (‖G s‖)⁻¹ • G s
    HasDerivAt (fun s ↦ n s 0) ((n t 1 / ‖G t‖) *
      (n t 1 * deriv (fun s ↦ G s 0) t - n t 0 * deriv (fun s ↦ G s 1) t)) t := by
  intro n; have hG0 := hasDerivAt_coord_zero hG.hasDerivAt
  have hG1 := hasDerivAt_coord_one hG.hasDerivAt
  refine (hasDerivAt_coord_zero (hasDerivAt_unitNormalize hG.hasDerivAt h0)).congr_deriv ?_
  have hnz : ‖G t‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  simp only [n, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, inner_eq_coord, hG0.deriv, hG1.deriv]
  have hnorm_sq : (G t 0) ^ 2 + (G t 1) ^ 2 = ‖G t‖ ^ 2 := by
    conv_rhs => rw [← vec2_eta (G t), norm_sq_vec2]
  field_simp [hnz]; linear_combination -(deriv G t 0) * hnorm_sq
/-- Smooth counterexample showing that the unnegated sign in Equation (5.12) of
`arXiv:2203.06857v1` fails on a smooth positive-speed rotating eikonal wavefront. -/
theorem planarEikonal_printed_eq_5_12_counterexample :
    let φ : E2 → ℝ → ℝ := fun x t ↦ cos t * x 0 + (-sin t) * x 1 + 0
    let m : E2 → ℝ → ℝ := fun x t ↦ sin t * x 0 + cos t * x 1 + 0
    let X : ℝ → E2 := fun t ↦ vec2 (2 * sin t) (2 * cos t); let θ : ℝ → ℝ := fun t ↦ -t
    ContDiff ℝ ∞ (Function.uncurry φ) ∧ ContDiff ℝ ∞ (Function.uncurry m) ∧
      SatisfiesPlanarEikonalOn univ univ φ m ∧ (∀ t, 0 < m (X t) t) ∧
      (∀ t, ∇ (fun y ↦ φ y t) (X t) ≠ 0) ∧ (∀ t, X t ∈ planarZeroLevelSet φ t) ∧
      (∀ t, HasDerivAt X (m (X t) t • planarLevelSetNormal φ (X t) t) t) ∧
      (∀ t, planarLevelSetNormal φ (X t) t = planarUnitNormal (θ t)) ∧
      deriv θ 0 ≠ planarTangentialOp (θ 0) (fun y ↦ m y 0) (X 0) := by
  intro φ m X θ
  have hgrad_φ : ∀ x t, ∇ (fun y ↦ φ y t) x = planarUnitNormal (-t) := fun x t ↦ by
    simpa [φ, planarUnitNormal, Real.cos_neg, Real.sin_neg] using gradient_linear_vec2 (cos t)
      (-sin t) 0 x
  have hnormal_φ : ∀ x t, planarLevelSetNormal φ x t = planarUnitNormal (-t) := fun x t ↦ by
    rw [planarLevelSetNormal, hgrad_φ, norm_planarUnitNormal, inv_one, one_smul]
  have hmX : ∀ t, m (X t) t = 2 := fun t ↦ by
    simp only [m, X, vec2_apply_zero, vec2_apply_one, add_zero]
    linear_combination 2 * Real.sin_sq_add_cos_sq t
  refine ⟨?_, ?_, fun x _ t _ ↦ ?_, fun t ↦ by rw [hmX]; norm_num, fun t h0 ↦ ?_,
    fun t ↦ by rw [mem_planarZeroLevelSet_iff]; dsimp [φ, X]; ring, fun t ↦ ?_,
    fun t ↦ hnormal_φ (X t) t, ?_⟩
  · change ContDiff ℝ ∞ fun p : E2 × ℝ ↦ cos p.2 * p.1 0 + (-sin p.2) * p.1 1 + 0; fun_prop
  · change ContDiff ℝ ∞ fun p : E2 × ℝ ↦ sin p.2 * p.1 0 + cos p.2 * p.1 1 + 0; fun_prop
  · have hdt : HasDerivAt (fun s ↦ φ x s) (-sin t * x 0 - cos t * x 1) t :=
      ((((Real.hasDerivAt_cos t).mul_const (x 0)).add
        ((Real.hasDerivAt_sin t).neg.mul_const (x 1))).add_const 0).congr_deriv (by ring)
    rw [hdt.deriv, hgrad_φ, norm_planarUnitNormal]; dsimp [m]; ring
  · have h1 := norm_planarUnitNormal (-t)
    rw [← hgrad_φ (X t) t, h0, norm_zero] at h1; norm_num at h1
  · rw [hmX, hnormal_φ, planarUnitNormal, vec2_smul, hasDerivAt_vec2_iff]
    exact ⟨((Real.hasDerivAt_sin t).const_mul 2).congr_deriv (by simp), ((Real.hasDerivAt_cos
      t).const_mul 2).congr_deriv (by simp)⟩
  · have hgm : ∇ (fun y ↦ m y 0) (X 0) = vec2 0 1 := by
      simpa [m] using gradient_linear_vec2 0 1 0 (X 0)
    rw [show deriv θ 0 = -1 from ((hasDerivAt_id (0 : ℝ)).neg).deriv, planarTangentialOp, hgm]
    simp only [θ, neg_zero, planarUnitTangent, Real.sin_zero, Real.cos_zero, inner_vec2, mul_zero,
      mul_one, zero_add]; norm_num
/-! ### Ray Coordinates and the Expanding Circle Verification -/
/-- Ray-coordinate map $X : \mathcal{D}_r \to \mathbb{R}^2$ with $X_t = m\,\mathbf{n}(\theta)$ and
$X_\xi = g\,\boldsymbol{\tau}(\theta)$ on $\mathcal{D}_r$. -/
@[expose]
def IsPlanarRayCoordMapOn (Dr : Set (ℝ × ℝ)) (X : ℝ × ℝ → E2) (g θ m : ℝ × ℝ → ℝ) : Prop :=
  ∀ p ∈ Dr, HasDerivAt (fun t ↦ X (p.1, t)) (m p • planarUnitNormal (θ p)) p.2 ∧
    HasDerivAt (fun ξ ↦ X (ξ, p.2)) (g p • planarUnitTangent (θ p)) p.1
theorem isPlanarRayCoordMapOn_def (Dr : Set (ℝ × ℝ)) (X : ℝ × ℝ → E2) (g θ m : ℝ × ℝ → ℝ) :
    IsPlanarRayCoordMapOn Dr X g θ m ↔ ∀ p ∈ Dr, HasDerivAt (fun t ↦ X (p.1, t))
    (m p • planarUnitNormal (θ p)) p.2 ∧ HasDerivAt (fun ξ ↦ X (ξ, p.2))
    (g p • planarUnitTangent (θ p)) p.1 := Iff.rfl
/-- Metric identity $g^2 = x_\xi^2 + y_\xi^2$ for a planar ray-coordinate map. -/
theorem IsPlanarRayCoordMapOn.metric_sq_eq {Dr : Set (ℝ × ℝ)} {X : ℝ × ℝ → E2} {g θ m : ℝ × ℝ → ℝ}
    (hray : IsPlanarRayCoordMapOn Dr X g θ m) {p : ℝ × ℝ} (hp : p ∈ Dr) : (g p) ^ 2 =
    (deriv (fun ξ ↦ X (ξ, p.2) 0) p.1) ^ 2 + (deriv (fun ξ ↦ X (ξ, p.2) 1) p.1) ^ 2 := by
  rw [(hasDerivAt_coord_zero (hray p hp).2).deriv, (hasDerivAt_coord_one (hray p hp).2).deriv]
  simp only [PiLp.smul_apply, smul_eq_mul, planarUnitTangent_apply_zero,
    planarUnitTangent_apply_one]; linear_combination -(g p) ^ 2 * Real.cos_sq_add_sin_sq (θ p)
section RayCoordHelpers
variable {Dr : Set (ℝ × ℝ)}
private lemma fderiv_planarRayCoordMap_apply {X : ℝ × ℝ → E2} {g θ m : ℝ × ℝ → ℝ}
    (hray : IsPlanarRayCoordMapOn Dr X g θ m) {p : ℝ × ℝ} (hp : p ∈ Dr)
    (hdiff : DifferentiableAt ℝ X p) (v : ℝ × ℝ) : fderiv ℝ X p v = v.1 •
    (g p • planarUnitTangent (θ p)) + v.2 • (m p • planarUnitNormal (θ p)) := by
  have hξ := (hasDerivAt_slice_fst hdiff).unique (hray p hp).2
  have ht := (hasDerivAt_slice_snd hdiff).unique (hray p hp).1
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [hv]
  rw [ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul, hξ,
    ht]
private lemma contDiffOn_smul_unitTangent {g θ : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g Dr)
    (hθ : ContDiffOn ℝ 1 θ Dr) : ContDiffOn ℝ 1 (fun q ↦ g q • planarUnitTangent (θ q)) Dr := by
  rw [contDiffOn_euclidean]; intro i; fin_cases i
  · simpa [planarUnitTangent] using hg.mul (Real.contDiff_sin.comp_contDiffOn hθ).neg
  · simpa [planarUnitTangent] using hg.mul (Real.contDiff_cos.comp_contDiffOn hθ)
private lemma contDiffOn_smul_unitNormal {m θ : ℝ × ℝ → ℝ} (hm : ContDiffOn ℝ 1 m Dr)
    (hθ : ContDiffOn ℝ 1 θ Dr) : ContDiffOn ℝ 1 (fun q ↦ m q • planarUnitNormal (θ q)) Dr := by
  rw [contDiffOn_euclidean]; intro i; fin_cases i
  · simpa [planarUnitNormal] using hm.mul (Real.contDiff_cos.comp_contDiffOn hθ)
  · simpa [planarUnitNormal] using hm.mul (Real.contDiff_sin.comp_contDiffOn hθ)
private lemma hasDerivAt_tangent_density (hDr : IsOpen Dr) {g θ : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g
    Dr) (hθ : ContDiffOn ℝ 1 θ Dr) {p : ℝ × ℝ} (hp : p ∈ Dr) : HasDerivAt (fun t ↦ g (p.1, t) •
    planarUnitTangent (θ (p.1, t))) (deriv (fun t ↦ g (p.1, t)) p.2 • planarUnitTangent (θ p) - (g
    p * deriv (fun t ↦ θ (p.1, t)) p.2) • planarUnitNormal (θ p)) p.2 := by
  have hτ_d : HasDerivAt (fun t ↦ planarUnitTangent (θ (p.1, t))) (deriv (fun t ↦ θ (p.1, t)) p.2 •
    (-planarUnitNormal (θ p))) p.2 := by
    simpa [Function.comp_def] using (planarHasDerivAt_unitTangent (θ p)).scomp p.2 (diffAt_snd hDr
      hθ hp).hasDerivAt
  refine ((diffAt_snd hDr hg hp).hasDerivAt.smul hτ_d).congr_deriv ?_
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
  ring
private lemma hasDerivAt_normal_velocity (hDr : IsOpen Dr) {θ m : ℝ × ℝ → ℝ} (hθ : ContDiffOn ℝ 1 θ
    Dr) (hm : ContDiffOn ℝ 1 m Dr) {p : ℝ × ℝ} (hp : p ∈ Dr) : HasDerivAt (fun ξ ↦ m (ξ, p.2) •
    planarUnitNormal (θ (ξ, p.2))) (deriv (fun ξ ↦ m (ξ, p.2)) p.1 • planarUnitNormal (θ p) + (m p
    * deriv (fun ξ ↦ θ (ξ, p.2)) p.1) • planarUnitTangent (θ p)) p.1 := by
  have hn_d : HasDerivAt (fun ξ ↦ planarUnitNormal (θ (ξ, p.2))) (deriv (fun ξ ↦ θ (ξ, p.2)) p.1 •
    planarUnitTangent (θ p)) p.1 := by
    simpa [Function.comp_def] using (planarHasDerivAt_unitNormal (θ p)).scomp p.1 (diffAt_fst hDr
      hθ hp).hasDerivAt
  refine ((diffAt_fst hDr hm hp).hasDerivAt.smul hn_d).congr_deriv ?_
  ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
private lemma planarRayCoord_mixed_vec_eq (hDr : IsOpen Dr) {X : ℝ × ℝ → E2} {g θ m : ℝ × ℝ → ℝ}
    (hX : ContDiffOn ℝ 2 X Dr) (hg : ContDiffOn ℝ 1 g Dr) (hθ : ContDiffOn ℝ 1 θ Dr)
    (hm : ContDiffOn ℝ 1 m Dr) (hray : IsPlanarRayCoordMapOn Dr X g θ m) {p : ℝ × ℝ} (hp : p ∈ Dr)
    : deriv (fun t ↦ g (p.1, t) • planarUnitTangent (θ (p.1, t))) p.2 = deriv
    (fun ξ ↦ m (ξ, p.2) • planarUnitNormal (θ (ξ, p.2))) p.1 := by
  have hcomm := TauCeti.fderiv_fderiv_apply_comm (hX.contDiffAt (hDr.mem_nhds hp)) (by simp) (1, 0)
    (0, 1)
  have hev1 : (fun q ↦ fderiv ℝ X q (1, 0)) =ᶠ[𝓝 p] fun q ↦ g q • planarUnitTangent (θ q) := by
    filter_upwards [hDr.mem_nhds hp] with q hq; simpa using fderiv_planarRayCoordMap_apply hray hq
      ((hX.contDiffAt (hDr.mem_nhds hq)).differentiableAt (by norm_num)) (1, 0)
  have hev2 : (fun q ↦ fderiv ℝ X q (0, 1)) =ᶠ[𝓝 p] fun q ↦ m q • planarUnitNormal (θ q) := by
    filter_upwards [hDr.mem_nhds hp] with q hq; simpa using fderiv_planarRayCoordMap_apply hray hq
      ((hX.contDiffAt (hDr.mem_nhds hq)).differentiableAt (by norm_num)) (0, 1)
  rw [hev1.fderiv_eq, hev2.fderiv_eq] at hcomm
  have hdH := ((contDiffOn_smul_unitTangent hg hθ).contDiffAt (hDr.mem_nhds hp)).differentiableAt
    one_ne_zero
  have hdV := ((contDiffOn_smul_unitNormal hm hθ).contDiffAt (hDr.mem_nhds hp)).differentiableAt
    one_ne_zero
  exact (hasDerivAt_slice_snd hdH).deriv.trans (hcomm.trans (hasDerivAt_slice_fst hdV).deriv.symm)
private lemma orthonormal_frame_eq_iff (θ a₁ b₁ b₂ a₂ : ℝ) :
    a₁ • planarUnitTangent θ - b₁ • planarUnitNormal θ =
      b₂ • planarUnitNormal θ + a₂ • planarUnitTangent θ ↔ a₁ = a₂ ∧ b₁ = -b₂ := by
  constructor
  · intro h
    have htau := congrArg (⟪planarUnitTangent θ, ·⟫) h
    have hn := congrArg (⟪planarUnitNormal θ, ·⟫) h
    simp only [inner_sub_right, inner_add_right, real_inner_smul_right,
      inner_planarUnitTangent_self, inner_planarUnitTangent_normal, inner_planarUnitNormal_self,
      inner_planarUnitNormal_tangent, mul_one, mul_zero, sub_zero, zero_sub, zero_add, add_zero]
      at htau hn
    exact ⟨htau, by linarith⟩
  · rintro ⟨rfl, rfl⟩; ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
/-- Differential KCL $g_t = m \theta_\xi$ and $g \theta_t = -m_\xi$ ($\theta_t = -(1/g) m_\xi$ for
$g \neq 0$) derived from a $C^2$ ray-coordinate map $X$. -/
theorem planarRayCoord_diffKCL (hDr : IsOpen Dr) {X : ℝ × ℝ → E2} {g θ m : ℝ × ℝ → ℝ}
    (hX : ContDiffOn ℝ 2 X Dr) (hg : ContDiffOn ℝ 1 g Dr) (hθ : ContDiffOn ℝ 1 θ Dr)
    (hm : ContDiffOn ℝ 1 m Dr) (hray : IsPlanarRayCoordMapOn Dr X g θ m) {p : ℝ × ℝ} (hp : p ∈ Dr)
    : deriv (fun t ↦ g (p.1, t)) p.2 = m p * deriv (fun ξ ↦ θ (ξ, p.2)) p.1 ∧ g p * deriv
    (fun t ↦ θ (p.1, t)) p.2 = -deriv (fun ξ ↦ m (ξ, p.2)) p.1 ∧
    (g p ≠ 0 → deriv (fun t ↦ θ (p.1, t)) p.2 = -(1 / g p) * deriv (fun ξ ↦ m (ξ, p.2)) p.1) := by
  have hvec := planarRayCoord_mixed_vec_eq hDr hX hg hθ hm hray hp
  rw [(hasDerivAt_tangent_density hDr hg hθ hp).deriv, (hasDerivAt_normal_velocity hDr hθ hm
    hp).deriv, orthonormal_frame_eq_iff] at hvec
  exact ⟨hvec.1, hvec.2, fun hgp ↦ by field_simp [hgp]; linarith [hvec.2]⟩
end RayCoordHelpers
/-- Ray-coordinate map $X(\xi, t) = ((R_0 + m_0 t)\cos\xi, (R_0 + m_0 t)\sin\xi)$ of an expanding
circle. -/
@[expose]
def expandingCircleRayMap (R₀ m₀ : ℝ) (p : ℝ × ℝ) : E2 :=
  vec2 ((R₀ + m₀ * p.2) * cos p.1) ((R₀ + m₀ * p.2) * sin p.1)
theorem expandingCircleRayMap_def (R₀ m₀ : ℝ) (p : ℝ × ℝ) : expandingCircleRayMap R₀ m₀ p = vec2
    ((R₀ + m₀ * p.2) * cos p.1) ((R₀ + m₀ * p.2) * sin p.1) := rfl
@[simp, grind =] theorem expandingCircleRayMap_apply_zero (R₀ m₀ : ℝ) (p : ℝ × ℝ) :
    expandingCircleRayMap R₀ m₀ p 0 = (R₀ + m₀ * p.2) * cos p.1 := rfl
@[simp, grind =] theorem expandingCircleRayMap_apply_one (R₀ m₀ : ℝ) (p : ℝ × ℝ) :
    expandingCircleRayMap R₀ m₀ p 1 = (R₀ + m₀ * p.2) * sin p.1 := rfl
@[simp, grind =] theorem norm_sq_expandingCircleRayMap (R₀ m₀ : ℝ) (p : ℝ × ℝ) :
    ‖expandingCircleRayMap R₀ m₀ p‖ ^ 2 = (R₀ + m₀ * p.2) ^ 2 := by
  rw [expandingCircleRayMap, norm_sq_vec2]
  linear_combination (R₀ + m₀ * p.2) ^ 2 * Real.cos_sq_add_sin_sq p.1
/-- Smoothness of `expandingCircleRayMap R₀ m₀` on $\mathbb{R}^2$. -/
theorem contDiff_expandingCircleRayMap (R₀ m₀) : ContDiff ℝ ∞ (expandingCircleRayMap R₀ m₀) := by
  rw [contDiff_euclidean]; intro i; fin_cases i
  · change ContDiff ℝ ∞ fun p : ℝ × ℝ ↦ (R₀ + m₀ * p.2) * cos p.1; fun_prop
  · change ContDiff ℝ ∞ fun p : ℝ × ℝ ↦ (R₀ + m₀ * p.2) * sin p.1; fun_prop
/-- `expandingCircleRayMap R₀ m₀` satisfies `IsPlanarRayCoordMapOn` globally with $g = R_0 + m_0
t$, $\theta = \xi$, and $m = m_0$. -/
theorem isPlanarRayCoordMapOn_expandingCircle (R₀ m₀ : ℝ) : IsPlanarRayCoordMapOn univ
    (expandingCircleRayMap R₀ m₀) (fun p ↦ R₀ + m₀ * p.2) Prod.fst (fun _ ↦ m₀) := fun p _ ↦
  ⟨by rw [planarUnitNormal, vec2_smul, hasDerivAt_vec2_iff]
      exact ⟨((((hasDerivAt_id p.2).const_mul m₀).const_add R₀).mul_const (cos p.1)).congr_deriv
        (by simp), ((((hasDerivAt_id p.2).const_mul m₀).const_add R₀).mul_const (sin
        p.1)).congr_deriv (by simp)⟩,
   by rw [planarUnitTangent, vec2_smul, hasDerivAt_vec2_iff]
      exact ⟨((Real.hasDerivAt_cos p.1).const_mul (R₀ + m₀ * p.2)).congr_deriv (by ring),
        ((Real.hasDerivAt_sin p.1).const_mul (R₀ + m₀ * p.2)).congr_deriv (by ring)⟩⟩
/-- Along each straight ray of the expanding circle, $\theta_t = 0$ and $g_t = m_0$. -/
theorem expandingCircle_kinematical_rates (R₀ m₀ ξ t : ℝ) : HasDerivAt (fun s ↦ (ξ, s).1) 0 t ∧
    HasDerivAt (fun s ↦ R₀ + m₀ * s) m₀ t :=
  ⟨hasDerivAt_const t ξ, (((hasDerivAt_id t).const_mul m₀).const_add R₀).congr_deriv (by simp)⟩
/-- Strict monotonicity of expanding-circle arc length $\int_{\xi_\ell}^{\xi_r}(R_0+m_0 t)\,d\xi$
for $\xi_\ell < \xi_r$ and $m_0 > 0$. -/
theorem expandingCircle_arcLength_strictMono {R₀ m₀ ξℓ ξr : ℝ} (hξ : ξℓ < ξr) (hm₀ : 0 < m₀) :
    StrictMono (fun t ↦ ∫ _ξ in ξℓ..ξr, (R₀ + m₀ * t)) := fun _ _ ht ↦ by
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  exact mul_lt_mul_of_pos_left (by nlinarith) (sub_pos.mpr hξ)
/-- Injectivity of `expandingCircleRayMap R₀ m₀` on $\{(\xi, t) \mid \xi \in (0, \pi),\, R_0 + m_0
t > 0\}$ whenever $m_0 \neq 0$. -/
theorem expandingCircleRayMap_injOn {R₀ m₀ : ℝ} (hm₀ : m₀ ≠ 0) : InjOn
    (expandingCircleRayMap R₀ m₀) {p : ℝ × ℝ | p.1 ∈ Ioo 0 Real.pi ∧ 0 < R₀ + m₀ * p.2} := by
  intro p hp q hq hpq
  have hsq : (R₀ + m₀ * p.2) ^ 2 = (R₀ + m₀ * q.2) ^ 2 := by
    rw [← norm_sq_expandingCircleRayMap R₀ m₀ p, hpq, norm_sq_expandingCircleRayMap]
  have hr : R₀ + m₀ * p.2 = R₀ + m₀ * q.2 := by nlinarith [hp.2, hq.2]
  have ht : p.2 = q.2 := mul_left_cancel₀ hm₀ (by linarith)
  have h0 := congrArg (fun v : E2 ↦ v 0) hpq; simp only [expandingCircleRayMap_apply_zero, hr] at h0
  exact Prod.ext (Real.injOn_cos (Ioo_subset_Icc_self hp.1) (Ioo_subset_Icc_self hq.1)
    (mul_left_cancel₀ hq.2.ne' h0)) ht
/-! ### Section 6: Two-Dimensional System of Kinematical Conservation Laws -/
/-- Conserved tangential density vector $(-g\sin\theta, g\cos\theta)$ of 2-D KCL. -/
@[expose]
def kcl2DConservedDensity (g θ : ℝ) : E2 := vec2 (-g * sin θ) (g * cos θ)
theorem kcl2DConservedDensity_def (g θ) :
    kcl2DConservedDensity g θ = vec2 (-g * sin θ) (g * cos θ) := rfl
@[simp, grind =]
theorem kcl2DConservedDensity_apply_zero (g θ) : kcl2DConservedDensity g θ 0 = -g * sin θ := rfl
@[simp, grind =]
theorem kcl2DConservedDensity_apply_one (g θ) : kcl2DConservedDensity g θ 1 = g * cos θ := rfl
/-- Identification of `kcl2DConservedDensity g θ` with $g\,\boldsymbol{\tau}(\theta)$. -/
theorem kcl2DConservedDensity_eq_smul_unitTangent (g θ) :
    kcl2DConservedDensity g θ = g • planarUnitTangent θ := by
  ext i; fin_cases i <;> simp [kcl2DConservedDensity, planarUnitTangent]
/-- Ray velocity vector $(m\cos\theta, m\sin\theta)$ of 2-D KCL. -/
@[expose]
def kcl2DRayVelocity (m θ : ℝ) : E2 := vec2 (m * cos θ) (m * sin θ)
theorem kcl2DRayVelocity_def (m θ) : kcl2DRayVelocity m θ = vec2 (m * cos θ) (m * sin θ) := rfl
@[simp, grind =]
theorem kcl2DRayVelocity_apply_zero (m θ) : kcl2DRayVelocity m θ 0 = m * cos θ := rfl
@[simp, grind =]
theorem kcl2DRayVelocity_apply_one (m θ) : kcl2DRayVelocity m θ 1 = m * sin θ := rfl
/-- Identification of `kcl2DRayVelocity m θ` with $m\,\mathbf{n}(\theta)$. -/
theorem kcl2DRayVelocity_eq_smul_unitNormal (m θ) : kcl2DRayVelocity m θ = m • planarUnitNormal θ :=
  by ext i; fin_cases i <;> rfl
/-- Symbolic 2-D KCL $(g\sin\theta)_t + (m\cos\theta)_\xi = 0$ and $(g\cos\theta)_t -
(m\sin\theta)_\xi = 0$ on $\mathcal{D}_r$. -/
@[expose]
def SatisfiesKCL2DOn (Dr : Set (ℝ × ℝ)) (g θ m : ℝ × ℝ → ℝ) : Prop :=
  ∀ p ∈ Dr, deriv (fun t ↦ g (p.1, t) * sin (θ (p.1, t))) p.2 +
      deriv (fun ξ ↦ m (ξ, p.2) * cos (θ (ξ, p.2))) p.1 = 0 ∧
    deriv (fun t ↦ g (p.1, t) * cos (θ (p.1, t))) p.2 -
      deriv (fun ξ ↦ m (ξ, p.2) * sin (θ (ξ, p.2))) p.1 = 0
theorem satisfiesKCL2DOn_def (Dr : Set (ℝ × ℝ)) (g θ m : ℝ × ℝ → ℝ) : SatisfiesKCL2DOn Dr g θ m ↔ ∀
    p ∈ Dr, deriv (fun t ↦ g (p.1, t) * sin (θ (p.1, t))) p.2 + deriv
    (fun ξ ↦ m (ξ, p.2) * cos (θ (ξ, p.2))) p.1 = 0 ∧ deriv (fun t ↦ g (p.1, t) * cos (θ (p.1, t)))
    p.2 - deriv (fun ξ ↦ m (ξ, p.2) * sin (θ (ξ, p.2))) p.1 = 0 := Iff.rfl
/-- Integral 2-D KCL on $I_\xi \times I_t$, repairing the boundary flux sign in Equation (6.1) of
`arXiv:2203.06857v1`: RHS $(m\cos\theta, m\sin\theta)(\xi_r, t) - (m\cos\theta,
m\sin\theta)(\xi_\ell, t)$. -/
@[expose]
def SatisfiesKCL2DIntegralOn (Iξ It : Set ℝ) (g θ m : ℝ × ℝ → ℝ) : Prop :=
  ∀ ξℓ ∈ Iξ, ∀ ξr ∈ Iξ, uIcc ξℓ ξr ⊆ Iξ → ∀ t ∈ It,
    IntervalIntegrable (fun ξ ↦ kcl2DConservedDensity (g (ξ, t)) (θ (ξ, t))) volume ξℓ ξr ∧
      HasDerivAt (fun s ↦ ∫ ξ in ξℓ..ξr, kcl2DConservedDensity (g (ξ, s)) (θ (ξ, s)))
        (kcl2DRayVelocity (m (ξr, t)) (θ (ξr, t)) - kcl2DRayVelocity (m (ξℓ, t)) (θ (ξℓ, t))) t
theorem satisfiesKCL2DIntegralOn_def (Iξ It : Set ℝ) (g θ m : ℝ × ℝ → ℝ) : SatisfiesKCL2DIntegralOn
    Iξ It g θ m ↔ ∀ ξℓ ∈ Iξ, ∀ ξr ∈ Iξ, uIcc ξℓ ξr ⊆ Iξ → ∀ t ∈ It, IntervalIntegrable
    (fun ξ ↦ kcl2DConservedDensity (g (ξ, t)) (θ (ξ, t))) volume ξℓ ξr ∧ HasDerivAt
    (fun s ↦ ∫ ξ in ξℓ..ξr, kcl2DConservedDensity (g (ξ, s)) (θ (ξ, s)))
    (kcl2DRayVelocity (m (ξr, t)) (θ (ξr, t)) - kcl2DRayVelocity (m (ξℓ, t)) (θ (ξℓ, t))) t :=
    Iff.rfl
private lemma kcl2DOn_iff_vec_deriv_eq {Dr : Set (ℝ × ℝ)} (hDr : IsOpen Dr) {g θ m : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g Dr) (hθ : ContDiffOn ℝ 1 θ Dr) (hm : ContDiffOn ℝ 1 m Dr) :
    SatisfiesKCL2DOn Dr g θ m ↔ ∀ p ∈ Dr, deriv
    (fun t ↦ kcl2DConservedDensity (g (p.1, t)) (θ (p.1, t))) p.2 = deriv
    (fun ξ ↦ kcl2DRayVelocity (m (ξ, p.2)) (θ (ξ, p.2))) p.1 := by
  refine forall₂_congr fun p hp ↦ ?_
  have hdH : DifferentiableAt ℝ (fun t ↦ kcl2DConservedDensity (g (p.1, t)) (θ (p.1, t))) p.2 := by
    simpa [kcl2DConservedDensity_eq_smul_unitTangent] using (hasDerivAt_tangent_density hDr hg hθ
      hp).differentiableAt
  have hdV : DifferentiableAt ℝ (fun ξ ↦ kcl2DRayVelocity (m (ξ, p.2)) (θ (ξ, p.2))) p.1 := by
    simpa [kcl2DRayVelocity_eq_smul_unitNormal] using (hasDerivAt_normal_velocity hDr hθ hm
      hp).differentiableAt
  have h0eq : (fun s ↦ -g (p.1, s) * sin (θ (p.1, s))) = -fun s ↦ g (p.1, s) * sin (θ (p.1, s)) :=
    funext fun _ ↦ neg_mul _ _
  rw [← vec2_eta (deriv _ p.2), ← vec2_eta (deriv _ p.1), vec2_ext_iff,
    ← (hasDerivAt_coord_zero hdH.hasDerivAt).deriv, ← (hasDerivAt_coord_one hdH.hasDerivAt).deriv,
    ← (hasDerivAt_coord_zero hdV.hasDerivAt).deriv, ← (hasDerivAt_coord_one hdV.hasDerivAt).deriv]
  simp only [kcl2DConservedDensity_apply_zero, kcl2DConservedDensity_apply_one,
    kcl2DRayVelocity_apply_zero, kcl2DRayVelocity_apply_one, h0eq, deriv.neg']
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
/-- Equivalence of `SatisfiesKCL2DIntegralOn` and `SatisfiesKCL2DOn` for $C^1$ fields on open
$I_\xi \times I_t$. -/
theorem satisfiesKCL2DIntegralOn_iff_kcl2D {Iξ It : Set ℝ} (hIξ : IsOpen Iξ) (hIt : IsOpen It)
    {g θ m : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Iξ ×ˢ It)) (hθ : ContDiffOn ℝ 1 θ (Iξ ×ˢ It))
    (hm : ContDiffOn ℝ 1 m (Iξ ×ˢ It)) : SatisfiesKCL2DIntegralOn Iξ It g θ m ↔ SatisfiesKCL2DOn
    (Iξ ×ˢ It) g θ m := by
  have hopen : IsOpen (Iξ ×ˢ It) := hIξ.prod hIt; rw [kcl2DOn_iff_vec_deriv_eq hopen hg hθ hm]
  set H : ℝ × ℝ → E2 := fun p ↦ kcl2DConservedDensity (g p) (θ p)
  set V : ℝ × ℝ → E2 := fun p ↦ kcl2DRayVelocity (m p) (θ p)
  have hcH : ContDiffOn ℝ 1 H (Iξ ×ˢ It) := (contDiffOn_smul_unitTangent hg hθ).congr fun _ _ ↦
    kcl2DConservedDensity_eq_smul_unitTangent _ _
  have hcV : ContDiffOn ℝ 1 V (Iξ ×ˢ It) :=
    (contDiffOn_smul_unitNormal hm hθ).congr fun _ _ ↦ kcl2DRayVelocity_eq_smul_unitNormal _ _
  let G : ℝ × ℝ → E2 := fun q ↦ H (q.2, q.1)
  have hcG : ContDiffOn ℝ 1 G (It ×ˢ Iξ) := hcH.comp (ContinuousLinearEquiv.prodComm ℝ ℝ
    ℝ).contDiff.contDiffOn fun q hq ↦ ⟨hq.2, hq.1⟩
  have hG_deriv : ∀ ξ ∈ Iξ, ∀ t ∈ It, fderiv ℝ G (t, ξ) (1, 0) = deriv (fun s ↦ H (ξ, s)) t := fun
    ξ hξ t ht ↦ (hasDerivAt_slice_fst ((hcG.contDiffAt ((hIt.prod hIξ).mem_nhds ⟨ht,
    hξ⟩)).differentiableAt one_ne_zero)).deriv.symm
  constructor
  · intro hint p ⟨hξ₀, ht₀⟩; obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hIξ p.1 hξ₀
    have hsub_ball : ∀ ξ ∈ ball p.1 δ, uIcc p.1 ξ ⊆ Iξ := fun ξ hξ ↦ ((convex_ball p.1
      δ).ordConnected.uIcc_subset (mem_ball_self hδ) hξ).trans hball
    have heq_int : (fun ξ ↦ ∫ η in p.1..ξ, fderiv ℝ G (p.2, η) (1, 0)) =ᶠ[𝓝 p.1] fun ξ ↦ V (ξ, p.2)
      - V (p.1, p.2) := by
      filter_upwards [ball_mem_nhds p.1 hδ] with ξ hξ
      exact (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn (hIt.prod hIξ) hcG (x₀ := p.2) (a :=
        p.1) (b := ξ) fun q hq ↦ ⟨hq.1 ▸ ht₀, hsub_ball ξ hξ hq.2⟩).2.unique (hint p.1 hξ₀ ξ (hball
        hξ) (hsub_ball ξ hξ) p.2 ht₀).2
    have hcont_G' : ContinuousOn (fun η ↦ fderiv ℝ G (p.2, η) (1, 0)) Iξ :=
      ((hcG.continuousOn_fderiv_of_isOpen (hIt.prod hIξ) le_rfl).clm_apply continuousOn_const).comp
      (continuous_const.prodMk continuous_id).continuousOn fun η hη ↦ ⟨ht₀, hη⟩
    have hftc := (intervalIntegral.integral_hasStrictDerivAt_right ((hcont_G'.mono (hsub_ball p.1
      (mem_ball_self hδ))).intervalIntegrable) (hcont_G'.stronglyMeasurableAtFilter hIξ p.1 hξ₀)
      (hcont_G'.continuousAt (hIξ.mem_nhds hξ₀))).hasDerivAt
    rw [← hG_deriv p.1 hξ₀ p.2 ht₀]
    exact (hftc.congr_of_eventuallyEq heq_int.symm).unique ((diffAt_fst hopen hcV ⟨hξ₀,
      ht₀⟩).hasDerivAt.sub_const (V (p.1, p.2)))
  · intro hkcl ξℓ _ ξr _ hsub t ht
    have hIntH : IntervalIntegrable (fun ξ ↦ H (ξ, t)) volume ξℓ ξr := (hcH.continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn fun ξ hξ ↦ ⟨hsub hξ,
      ht⟩).intervalIntegrable
    have hparam := TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn (hIt.prod hIξ) hcG (x₀ := t)
      (a := ξℓ) (b := ξr) fun q hq ↦ ⟨hq.1 ▸ ht, hsub hq.2⟩
    refine ⟨hIntH, hparam.2.congr_deriv ?_⟩
    have hcongr : EqOn (fun ξ ↦ fderiv ℝ G (t, ξ) (1, 0)) (fun ξ ↦ deriv (fun η ↦ V (η, t)) ξ)
      (uIcc ξℓ ξr) := fun ξ hξ ↦ (hG_deriv ξ (hsub hξ) t ht).trans (hkcl (ξ, t) ⟨hsub hξ, ht⟩)
    rw [intervalIntegral.integral_congr hcongr]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun η ↦ V (η, t)) (fun ξ hξ ↦
      (diffAt_fst hopen hcV (p := (ξ, t)) ⟨hsub hξ, ht⟩).hasDerivAt) (hparam.1.congr fun ξ hξ ↦
      hcongr (uIoc_subset_uIcc hξ))
/-- Conservation of $\int_{\xi_\ell}^{\xi_r} (-g\sin\theta, g\cos\theta)\,d\xi$ on convex $I_t$
when $m$ and $\theta$ match at $\xi_\ell, \xi_r$. -/
theorem kcl2D_integral_const_of_spatially_uniform {Iξ It : Set ℝ} (hIt : Convex ℝ It)
    {g θ m : ℝ × ℝ → ℝ} (hint : SatisfiesKCL2DIntegralOn Iξ It g θ m) {ξℓ ξr : ℝ} (hξℓ : ξℓ ∈ Iξ)
    (hξr : ξr ∈ Iξ) (hsub : uIcc ξℓ ξr ⊆ Iξ) (hm_eq : ∀ t ∈ It, m (ξℓ, t) = m (ξr, t))
    (hθ_eq : ∀ t ∈ It, θ (ξℓ, t) = θ (ξr, t)) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ It) (ht₂ : t₂ ∈ It) :
    (∫ ξ in ξℓ..ξr, kcl2DConservedDensity (g (ξ, t₁)) (θ (ξ, t₁))) = ∫ ξ in ξℓ..ξr,
    kcl2DConservedDensity (g (ξ, t₂)) (θ (ξ, t₂)) := by
  have h0 : ∀ t ∈ It, HasDerivWithinAt (fun s ↦ ∫ ξ in ξℓ..ξr, kcl2DConservedDensity (g (ξ, s)) (θ
    (ξ, s))) 0 It t := fun t ht ↦ by
    have hd := (hint ξℓ hξℓ ξr hξr hsub t ht).2.hasDerivWithinAt (s := It)
    rwa [hm_eq t ht, hθ_eq t ht, sub_self] at hd
  simpa [sub_eq_zero] using hIt.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) h0 (fun _ _ ↦
    by simp) ht₂ ht₁
/-- Equivalence of `SatisfiesKCL2DOn` with $g_t = m\theta_\xi$ and $\theta_t = -(1/g)m_\xi$ for
$C^1$ fields on open $\mathcal{D}_r$ with $g \neq 0$. -/
theorem satisfiesKCL2DOn_iff_diffKCL {Dr : Set (ℝ × ℝ)} (hDr : IsOpen Dr) {g θ m : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g Dr) (hθ : ContDiffOn ℝ 1 θ Dr) (hm : ContDiffOn ℝ 1 m Dr)
    (hg_ne : ∀ p ∈ Dr, g p ≠ 0) : SatisfiesKCL2DOn Dr g θ m ↔ ∀ p ∈ Dr, deriv (fun t ↦ g (p.1, t))
    p.2 = m p * deriv (fun ξ ↦ θ (ξ, p.2)) p.1 ∧ deriv (fun t ↦ θ (p.1, t)) p.2 = -(1 / g p) *
    deriv (fun ξ ↦ m (ξ, p.2)) p.1 := by
  rw [kcl2DOn_iff_vec_deriv_eq hDr hg hθ hm]; refine forall₂_congr fun p hp ↦ ?_
  simp only [kcl2DConservedDensity_eq_smul_unitTangent, kcl2DRayVelocity_eq_smul_unitNormal,
    (hasDerivAt_tangent_density hDr hg hθ hp).deriv, (hasDerivAt_normal_velocity hDr hθ hm
    hp).deriv, orthonormal_frame_eq_iff]
  have hgp := hg_ne p hp
  exact and_congr_right' ⟨fun h ↦ by field_simp [hgp]; linarith, fun h ↦ by rw [h]; field_simp
    [hgp]⟩
/-! ### Section 7: Equivalence of 2-D KCL and Ray Equations for Smooth $\Omega_t$ -/
/-- **Courant–John Integrability Equivalence**: on convex open $\mathcal{D}_r$, $C^1$ fields
$g, \theta, m$ satisfy `SatisfiesKCL2DOn` iff there exists a $C^2$ ray-coordinate map $X$. -/
theorem kcl2D_iff_exists_planarRayCoordMap {Dr : Set (ℝ × ℝ)} (hDr : IsOpen Dr)
    (hconv : Convex ℝ Dr) {g θ m : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g Dr) (hθ : ContDiffOn ℝ 1 θ Dr)
    (hm : ContDiffOn ℝ 1 m Dr) : SatisfiesKCL2DOn Dr g θ m ↔ ∃ X : ℝ × ℝ → E2, ContDiffOn ℝ 2 X Dr
    ∧ IsPlanarRayCoordMapOn Dr X g θ m := by
  rw [kcl2DOn_iff_vec_deriv_eq hDr hg hθ hm]; constructor
  · intro hkcl
    set H : ℝ × ℝ → E2 := fun p ↦ kcl2DConservedDensity (g p) (θ p)
    set V : ℝ × ℝ → E2 := fun p ↦ kcl2DRayVelocity (m p) (θ p)
    have hcH : ContDiffOn ℝ 1 H Dr := (contDiffOn_smul_unitTangent hg hθ).congr fun _ _ ↦
      kcl2DConservedDensity_eq_smul_unitTangent _ _
    have hcV : ContDiffOn ℝ 1 V Dr := (contDiffOn_smul_unitNormal hm hθ).congr fun _ _ ↦
      kcl2DRayVelocity_eq_smul_unitNormal _ _
    let smulL := ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) E2
    let α : ℝ × ℝ → (ℝ × ℝ →L[ℝ] E2) := fun p ↦ smulL (ContinuousLinearMap.fst ℝ ℝ ℝ) (H p) + smulL
      (ContinuousLinearMap.snd ℝ ℝ ℝ) (V p)
    have hcα : ContDiffOn ℝ 1 α Dr := ((smulL (ContinuousLinearMap.fst ℝ ℝ
      ℝ)).contDiff.comp_contDiffOn hcH).add ((smulL (ContinuousLinearMap.snd ℝ ℝ
      ℝ)).contDiff.comp_contDiffOn hcV)
    have hα_symm : ∀ p ∈ Dr, ∀ u v : ℝ × ℝ, fderiv ℝ α p u v = fderiv ℝ α p v u := by
      intro p hp u v; have hdH := (hcH.contDiffAt (hDr.mem_nhds hp)).differentiableAt one_ne_zero
      have hdV := (hcV.contDiffAt (hDr.mem_nhds hp)).differentiableAt one_ne_zero
      have hdα : HasFDerivAt α ((smulL (ContinuousLinearMap.fst ℝ ℝ ℝ)).comp (fderiv ℝ H p) +
        (smulL (ContinuousLinearMap.snd ℝ ℝ ℝ)).comp (fderiv ℝ V p)) p := ((smulL
        (ContinuousLinearMap.fst ℝ ℝ ℝ)).hasFDerivAt.comp p hdH.hasFDerivAt).add ((smulL
        (ContinuousLinearMap.snd ℝ ℝ ℝ)).hasFDerivAt.comp p hdV.hasFDerivAt)
      have hu : u = u.1 • ((1 : ℝ), (0 : ℝ)) + u.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      rw [hdα.fderiv]; change v.1 • fderiv ℝ H p u + v.2 • fderiv ℝ V p u = u.1 • fderiv ℝ H p v +
        u.2 • fderiv ℝ V p v
      conv_lhs => rw [hu]
      conv_rhs => rw [hv]
      have hkcl_p : deriv (fun t ↦ H (p.1, t)) p.2 = deriv (fun ξ ↦ V (ξ, p.2)) p.1 := hkcl p hp
      simp only [ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul, (hasDerivAt_slice_snd
        hdH).deriv.symm, (hasDerivAt_slice_fst hdV).deriv.symm, hkcl_p]
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    obtain ⟨X, hX⟩ := hconv.exists_forall_hasFDerivAt_of_fderiv_symmetric hDr (hcα.differentiableOn
      one_ne_zero) hα_symm
    have hX2 := (contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) hDr).mpr ⟨fun p hp ↦ (hX p
      hp).differentiableAt.differentiableWithinAt, fun h ↦ by simp at h, hcα.congr fun p hp ↦ (hX p
      hp).fderiv⟩
    refine ⟨X, hX2, fun p hp ↦ ⟨?_, ?_⟩⟩
    · refine (HasFDerivAt.comp_hasDerivAt (l := X) (f := fun t ↦ (p.1, t)) p.2 (hX p hp)
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))).congr_deriv ?_
      simp [α, smulL, V, kcl2DRayVelocity_eq_smul_unitNormal]
    · refine (HasFDerivAt.comp_hasDerivAt (l := X) (f := fun ξ ↦ (ξ, p.2)) p.1 (hX p hp)
        ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))).congr_deriv ?_
      simp [α, smulL, H, kcl2DConservedDensity_eq_smul_unitTangent]
  · rintro ⟨X, hX, hray⟩ p hp
    simpa [kcl2DConservedDensity_eq_smul_unitTangent, kcl2DRayVelocity_eq_smul_unitNormal] using
      planarRayCoord_mixed_vec_eq hDr hX hg hθ hm hray hp
/-- Expanding-circle counterexample to the reversed boundary sign in Equation (6.1) of
`arXiv:2203.06857v1` ($g(\xi, t) = 1 + t$, $\theta(\xi, t) = \xi$, $m(\xi, t) = 1$). -/
theorem kcl2D_printed_eq_6_1_sign_counterexample :
    let g : ℝ × ℝ → ℝ := fun p ↦ 1 + p.2; let θ : ℝ × ℝ → ℝ := Prod.fst
    let m : ℝ × ℝ → ℝ := fun _ ↦ 1
    SatisfiesKCL2DOn univ g θ m ∧ SatisfiesKCL2DIntegralOn univ univ g θ m ∧
      deriv (fun s ↦ ∫ ξ in (0 : ℝ)..(Real.pi / 2), kcl2DConservedDensity (g (ξ, s)) (θ (ξ, s))) 0 ≠
        kcl2DRayVelocity (m (0, 0)) (θ (0, 0)) -
          kcl2DRayVelocity (m (Real.pi / 2, 0)) (θ (Real.pi / 2, 0)) := by
  intro g θ m; have hg : ContDiffOn ℝ 1 g univ := (contDiff_const.add contDiff_snd).contDiffOn
  have hθ : ContDiffOn ℝ 1 θ univ := contDiff_fst.contDiffOn
  have hm : ContDiffOn ℝ 1 m univ := contDiff_const.contDiffOn
  have hkcl : SatisfiesKCL2DOn univ g θ m := (kcl2D_iff_exists_planarRayCoordMap isOpen_univ
    convex_univ hg hθ hm).mpr ⟨expandingCircleRayMap 1 1, (contDiff_expandingCircleRayMap 1
    1).contDiffOn.of_le (by simp), by simpa [g] using isPlanarRayCoordMapOn_expandingCircle 1 1⟩
  have hint : SatisfiesKCL2DIntegralOn univ univ g θ m := (satisfiesKCL2DIntegralOn_iff_kcl2D
    isOpen_univ isOpen_univ (by simpa using hg) (by simpa using hθ) (by simpa using hm)).mpr (by
    simpa using hkcl)
  refine ⟨hkcl, hint, fun hbad ↦ ?_⟩
  rw [(hint 0 (mem_univ _) (Real.pi / 2) (mem_univ _) (subset_univ _) 0 (mem_univ _)).2.deriv]
    at hbad
  have h0 := congrArg (fun v : E2 ↦ v 0) hbad; simp [kcl2DRayVelocity, m, θ] at h0; linarith
private def planarRayJacobianInv (g θ m : ℝ) : E2 →L[ℝ] ℝ × ℝ :=
  (g⁻¹ • innerSL ℝ (planarUnitTangent θ)).prod (m⁻¹ • innerSL ℝ (planarUnitNormal θ))
private def planarRayJacobianEquiv (g θ m : ℝ) (hg : g ≠ 0) (hm : m ≠ 0) : (ℝ × ℝ) ≃L[ℝ] E2 :=
  ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (g • planarUnitTangent θ) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (m • planarUnitNormal θ))
    (planarRayJacobianInv g θ m)
    (fun ⟨u, v⟩ ↦ by
      change (g⁻¹ * ⟪planarUnitTangent θ, u • (g • planarUnitTangent θ) + v • (m • planarUnitNormal
        θ)⟫, m⁻¹ * ⟪planarUnitNormal θ, u • (g • planarUnitTangent θ) + v • (m • planarUnitNormal
        θ)⟫) = (u, v)
      ext <;> simp only [inner_add_right, real_inner_smul_right, inner_planarUnitTangent_self,
        inner_planarUnitTangent_normal, inner_planarUnitNormal_self, inner_planarUnitNormal_tangent,
        mul_one, mul_zero, add_zero, zero_add] <;> field_simp [hg, hm])
    (fun w ↦ by
      change (g⁻¹ * ⟪planarUnitTangent θ, w⟫) • (g • planarUnitTangent θ) + (m⁻¹ *
        ⟪planarUnitNormal θ, w⟫) • (m • planarUnitNormal θ) = w
      have hc1 : g⁻¹ * ⟪planarUnitTangent θ, w⟫ * g = ⟪planarUnitTangent θ, w⟫ := by field_simp [hg]
      have hc2 : m⁻¹ * ⟪planarUnitNormal θ, w⟫ * m = ⟪planarUnitNormal θ, w⟫ := by field_simp [hm]
      rw [smul_smul, hc1, smul_smul, hc2, add_comm]; exact planar_orthonormal_decomp θ w)
/-- **Physical Eikonal and Characteristic Ray Recovery**: for an injective $C^2$ ray-coordinate map
$X$ on open $\mathcal{D}_r$ with $C^1$ fields $g > 0$, $\theta$, $m > 0$, the swept domain
$X(\mathcal{D}_r)$ is open with $C^2$ inverse $\Psi$, arrival-time gradient $\nabla T(X(p)) =
m(p)^{-1}\mathbf{n}(\theta(p))$, eikonal solution $\varphi(x, t) = T(x) - t$ with speed $M(x, t) =
m(\Psi(x))$, and both characteristic ray ODEs along $s \mapsto X(\xi, s)$. -/
theorem planarKCL_eikonal_and_ray_of_injOn {Dr : Set (ℝ × ℝ)} (hDr : IsOpen Dr)
    {g θ m : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g Dr) (hθ : ContDiffOn ℝ 1 θ Dr)
    (hm : ContDiffOn ℝ 1 m Dr) (hg_pos : ∀ p ∈ Dr, 0 < g p) (hm_pos : ∀ p ∈ Dr, 0 < m p)
    {X : ℝ × ℝ → E2} (hX : ContDiffOn ℝ 2 X Dr) (hray : IsPlanarRayCoordMapOn Dr X g θ m)
    (hinj : InjOn X Dr) :
    IsOpen (X '' Dr) ∧ ∃ Ψ : E2 → ℝ × ℝ, ContDiffOn ℝ 2 Ψ (X '' Dr) ∧
      (∀ p ∈ Dr, Ψ (X p) = p) ∧ (∀ x ∈ X '' Dr, Ψ x ∈ Dr ∧ X (Ψ x) = x) ∧
      (∀ p ∈ Dr, ∇ (fun x ↦ (Ψ x).2) (X p) = (m p)⁻¹ • planarUnitNormal (θ p)) ∧
      let φ : E2 → ℝ → ℝ := fun x t ↦ (Ψ x).2 - t; let M : E2 → ℝ → ℝ := fun x _ ↦ m (Ψ x)
      SatisfiesPlanarEikonalOn (X '' Dr) univ φ M ∧
      (∀ p ∈ Dr, φ (X p) p.2 = 0 ∧ planarLevelSetNormal φ (X p) p.2 = planarUnitNormal (θ p) ∧
        planarLevelSetSpeed φ (X p) p.2 = m p) ∧
      (∀ ξ t, (ξ, t) ∈ Dr →
        HasDerivAt (fun s ↦ X (ξ, s)) (M (X (ξ, t)) t • planarUnitNormal (θ (ξ, t))) t ∧
          HasDerivAt (fun s ↦ θ (ξ, s))
            (-planarTangentialOp (θ (ξ, t)) (fun y ↦ M y t) (X (ξ, t))) t) := by
  let e : ∀ p ∈ Dr, (ℝ × ℝ) ≃L[ℝ] E2 := fun p hp ↦ planarRayJacobianEquiv (g p) (θ p) (m p) (hg_pos
    p hp).ne' (hm_pos p hp).ne'
  have he_eq : ∀ p (hp : p ∈ Dr),
      ((e p hp : (ℝ × ℝ) ≃L[ℝ] E2) : ℝ × ℝ →L[ℝ] E2) = fderiv ℝ X p := by
    intro p hp; apply ContinuousLinearMap.ext; intro v
    rw [fderiv_planarRayCoordMap_apply hray hp ((hX.contDiffAt (hDr.mem_nhds hp)).differentiableAt
      (by norm_num)) v]; rfl
  have hchart : ∀ p ∈ Dr, ∃ Θ : OpenPartialHomeomorph (ℝ × ℝ) E2, (Θ : ℝ × ℝ → E2) = X ∧ p ∈
    Θ.source ∧ Θ.source ⊆ Dr ∧ ContDiffOn ℝ 2 Θ.symm Θ.target := fun p hp ↦
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hX hDr hp (by norm_num) (he_eq p hp)
  have hopen_img : IsOpen (X '' Dr) := by
    rw [isOpen_iff_mem_nhds]; rintro _ ⟨p, hp, rfl⟩; obtain ⟨Θ, hΘX, hpΘ, hΘDr, -⟩ := hchart p hp
    refine Filter.mem_of_superset (Θ.open_target.mem_nhds (hΘX ▸ Θ.map_source hpΘ)) fun y hy ↦
      ⟨Θ.symm y, hΘDr (Θ.map_target hy), by rw [← hΘX, Θ.right_inv hy]⟩
  let Ψ : E2 → ℝ × ℝ := Function.invFunOn X Dr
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
  have hΨ_fderiv : ∀ p ∈ Dr, HasFDerivAt Ψ (planarRayJacobianInv (g p) (θ p) (m p)) (X p) := by
    intro p hp
    have hΨ_d := (hΨ_smooth.contDiffAt (hopen_img.mem_nhds ⟨p, hp, rfl⟩)).differentiableAt (by
      norm_num)
    have hX_d : HasFDerivAt X (e p hp : ℝ × ℝ →L[ℝ] E2) (Ψ (X p)) := by
      rw [hΨ_left p hp, he_eq p hp]
      exact ((hX.contDiffAt (hDr.mem_nhds hp)).differentiableAt (by norm_num)).hasFDerivAt
    have hid : X ∘ Ψ =ᶠ[𝓝 (X p)] id := by
      filter_upwards [hopen_img.mem_nhds ⟨p, hp, rfl⟩] with y hy using (hΨ_right y hy).2
    have h1 := ((HasFDerivAt.comp (X p) hX_d hΨ_d.hasFDerivAt).congr_of_eventuallyEq
      hid.symm).unique (hasFDerivAt_id (X p))
    have h2 : fderiv ℝ Ψ (X p) = planarRayJacobianInv (g p) (θ p) (m p) := by
      apply ContinuousLinearMap.ext; intro w; have hw := congrArg (fun L ↦ (e p hp).symm (L w)) h1
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearMap.id_apply] at hw
      exact hw
    exact h2 ▸ hΨ_d.hasFDerivAt
  have hgrad_φ : ∀ p ∈ Dr, ∀ t : ℝ,
      ∇ (fun x ↦ (Ψ x).2 - t) (X p) = (m p)⁻¹ • planarUnitNormal (θ p) := fun p hp t ↦ by
    have hfd : HasFDerivAt (fun x ↦ (Ψ x).2 - t)
        (InnerProductSpace.toDual ℝ E2 ((m p)⁻¹ • planarUnitNormal (θ p))) (X p) := by
      refine ((HasFDerivAt.comp (g := Prod.snd) (X p) (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
        (hΨ_fderiv p hp)).sub_const t).congr_fderiv ?_
      ext w; change (planarRayJacobianInv (g p) (θ p) (m p) w).2 = _; simp [planarRayJacobianInv]
    exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient
  refine ⟨hopen_img, Ψ, hΨ_smooth, hΨ_left, hΨ_right, fun p hp ↦ by simpa using hgrad_φ p hp 0, ?_⟩
  intro φ M
  have hnorm_φ : ∀ p ∈ Dr, ∀ t : ℝ, ‖∇ (fun y ↦ φ y t) (X p)‖ = (m p)⁻¹ := fun p hp t ↦ by
    rw [hgrad_φ p hp t, norm_smul, norm_planarUnitNormal, mul_one,
      Real.norm_of_nonneg (inv_nonneg.mpr (hm_pos p hp).le)]
  have hdt_φ : ∀ x t, deriv (fun s ↦ φ x s) t = -1 := fun x t ↦ (((hasDerivAt_const t (Ψ x).2).sub
    (hasDerivAt_id t)).congr_deriv (by simp)).deriv
  refine ⟨?_, fun p hp ↦ ⟨by simp [φ, hΨ_left p hp], ?_, ?_⟩, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩ t _
    rw [hdt_φ, hnorm_φ p hp t]; simp only [M, hΨ_left p hp, mul_inv_cancel₀ (hm_pos p hp).ne']; ring
  · rw [planarLevelSetNormal, hnorm_φ p hp p.2, hgrad_φ p hp p.2, inv_inv, smul_smul,
      mul_inv_cancel₀ (hm_pos p hp).ne', one_smul]
  · rw [planarLevelSetSpeed, hdt_φ, hnorm_φ p hp p.2, neg_neg, div_inv_eq_mul, one_mul]
  · intro ξ t hp; set p₀ : ℝ × ℝ := (ξ, t)
    refine ⟨by simpa [M, hΨ_left p₀ hp] using (hray p₀ hp).1, ?_⟩
    have hm_d := (hm.contDiffAt (hDr.mem_nhds hp)).differentiableAt one_ne_zero
    have hM_fd : HasFDerivAt (fun y ↦ M y t) ((fderiv ℝ m p₀).comp (planarRayJacobianInv (g p₀) (θ
      p₀) (m p₀))) (X p₀) := HasFDerivAt.comp (g := m) (X p₀)
      (by rw [hΨ_left p₀ hp]; exact hm_d.hasFDerivAt) (hΨ_fderiv p₀ hp)
    have htang : planarTangentialOp (θ p₀) (fun y ↦ M y t) (X p₀) = (g p₀)⁻¹ * deriv (fun η ↦ m (η,
      t)) ξ := by
      rw [planarTangentialOp, real_inner_comm, inner_gradient_left (𝕜 := ℝ), hM_fd.fderiv,
        ContinuousLinearMap.comp_apply, show planarRayJacobianInv (g p₀) (θ p₀) (m p₀)
          (planarUnitTangent (θ p₀)) = (g p₀)⁻¹ • ((1 : ℝ), (0 : ℝ)) by simp [planarRayJacobianInv],
        ContinuousLinearMap.map_smul, smul_eq_mul, (hasDerivAt_slice_fst hm_d).deriv]
    have hθ_t := (planarRayCoord_diffKCL hDr hX hg hθ hm hray hp).2.2 (hg_pos p₀ hp).ne'
    rw [one_div, neg_mul, ← htang] at hθ_t; exact hθ_t ▸ (diffAt_snd hDr hθ hp).hasDerivAt
end Papers.arxiv_2203_06857
