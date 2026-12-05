module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mykhaylo Zayats, Małgorzata J. Zimoń, Kyongmin Yeo, and Sergiy Zhuk, "Super Resolution for
Turbulent Flows in 2D: Stabilized Physics Informed Neural Networks", arXiv:2204.07413 (v1),
https://arxiv.org/abs/2204.07413. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Analysis.PDE.IncompressibleFluid
public import PaperLib.Dynamics.InfiniteDimensional.DeterminingModes
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Mathematical Preliminaries for Stabilized PINNs on 2D Incompressible Flows

Continuous-time mathematical preliminaries, subdomain spatial-average observation operators, and
Luenberger data-assimilation foundations for 2D viscous incompressible flows from Mykhaylo Zayats,
Małgorzata J. Zimoń, Kyongmin Yeo, and Sergiy Zhuk, *Super Resolution for Turbulent Flows in 2D:
Stabilized Physics Informed Neural Networks* (`arXiv:2204.07413v1`).

## Main declarations

* `Papers.arxiv_2204_07413.Vec2`, `Papers.arxiv_2204_07413.domainInner`,
  `Papers.arxiv_2204_07413.inner_lp_eq_domainInner`: planar Euclidean carrier $\mathbb{R}^2$ and
  the $L^2(\Omega)$ inner-product integral pairing.
* `Papers.arxiv_2204_07413.partialX1`, `Papers.arxiv_2204_07413.partialX2`,
  `Papers.arxiv_2204_07413.partialX1Sq`, `Papers.arxiv_2204_07413.partialX2Sq`,
  `Papers.arxiv_2204_07413.IsClassicalNavierStokes2DSystem`,
  `Papers.arxiv_2204_07413.isClassicalNavierStokes2DSystem_iff_isClassicalNavierStokesOn`,
  `Papers.arxiv_2204_07413.IsNoSlipOn`, `Papers.arxiv_2204_07413.HasInitialVelocity`: coordinate
  partial derivatives, the scalar 2D Navier–Stokes system, its equivalence with
  `TauCeti.PDE.IsClassicalNavierStokesOn` on open domains, and no-slip and initial-velocity
  conditions.
* `Papers.arxiv_2204_07413.squareDomain2Pi`, `Papers.arxiv_2204_07413.noSlipVortexVel`,
  `Papers.arxiv_2204_07413.noSlipVortexForcing`,
  `Papers.arxiv_2204_07413.noSlipVortexVel_intendedDomain_spec`: open bounded domain $(0, 2\pi)^2$
  and an explicit nontrivial classical 2D Navier–Stokes solution satisfying the no-slip boundary
  condition with uniformly bounded body forcing.
* `Papers.arxiv_2204_07413.linearObservation`, `Papers.arxiv_2204_07413.luenbergerInnovation`,
  `Papers.arxiv_2204_07413.normalizedCellIndicator`,
  `Papers.arxiv_2204_07413.normalizedCellIndicatorL2`, `Papers.arxiv_2204_07413.spatialAvgObsCLM`,
  `Papers.arxiv_2204_07413.adjoint_spatialAvgObsCLM_apply`,
  `Papers.arxiv_2204_07413.luenbergerInnovation_spatialAvgObsCLM_eq`,
  `Papers.arxiv_2204_07413.uniformSquareCell`, `Papers.arxiv_2204_07413.uniformSquareCellFamily`:
  Hilbert-space linear observations, adjoint Luenberger innovation, subdomain spatial averages on
  $L^2(\Omega)$, exact Hilbert adjoint expansion, cell innovation formula, and uniform $M \times M$
  square cells on $(0, 2\pi)^2$.
* `Papers.arxiv_2204_07413.IsClassicalLuenbergerObserverOn`, `Papers.arxiv_2204_07413.cellAvgProj`,
  `Papers.arxiv_2204_07413.tendsto_zero_of_spatialAvg_luenberger_nudging`,
  `Papers.arxiv_2204_07413.norm_sq_le_of_spatialAvg_luenberger_nudging_noisy`: classical
  continuous-time Luenberger observer, self-adjoint idempotent cell-average projection, and
  exponential and bounded-noise synchronization via Azouani–Olson–Titi data assimilation.

## Source correspondence

* Section II (`preliminaries.tex:1–5`): `Papers.arxiv_2204_07413.Vec2`,
  `Papers.arxiv_2204_07413.domainInner`, `Papers.arxiv_2204_07413.inner_lp_eq_domainInner`.
* Section II (`preliminaries.tex:6–30`, Eqs. (1)–(6)):
  `Papers.arxiv_2204_07413.IsClassicalNavierStokes2DSystem`,
  `Papers.arxiv_2204_07413.isClassicalNavierStokes2DSystem_iff_isClassicalNavierStokesOn`,
  `Papers.arxiv_2204_07413.IsNoSlipOn`, `Papers.arxiv_2204_07413.HasInitialVelocity`,
  `Papers.arxiv_2204_07413.squareDomain2Pi`, `Papers.arxiv_2204_07413.noSlipVortexVel`,
  `Papers.arxiv_2204_07413.noSlipVortexForcing`.
* Section II (`preliminaries.tex:31–51`, Eqs. (7)–(9)):
  `Papers.arxiv_2204_07413.linearObservation`, `Papers.arxiv_2204_07413.luenbergerInnovation`,
  `Papers.arxiv_2204_07413.IsClassicalLuenbergerObserverOn`,
  `Papers.arxiv_2204_07413.isClassicalLuenbergerObserverOn_of_exact`.
* Section III (`problem_statement.tex:5–14`, Eq. (10)) and Section IV
  (`network_design.tex:3–18`, Eq. (11)):
  `Papers.arxiv_2204_07413.normalizedCellIndicator`,
  `Papers.arxiv_2204_07413.normalizedCellIndicatorL2`,
  `Papers.arxiv_2204_07413.inner_normalizedCellIndicatorL2_eq_setAverage`,
  `Papers.arxiv_2204_07413.spatialAvgObsCLM`,
  `Papers.arxiv_2204_07413.adjoint_spatialAvgObsCLM_apply`,
  `Papers.arxiv_2204_07413.luenbergerInnovation_spatialAvgObsCLM_eq`,
  `Papers.arxiv_2204_07413.uniformSquareCell`, `Papers.arxiv_2204_07413.cellAvgProj`,
  `Papers.arxiv_2204_07413.tendsto_zero_of_spatialAvg_luenberger_nudging`,
  `Papers.arxiv_2204_07413.norm_sq_le_of_spatialAvg_luenberger_nudging_noisy`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2204_07413

open Function InnerProductSpace Laplacian MeasureTheory Set Filter
open scoped ContDiff ENNReal Gradient InnerProductSpace Topology

/-! ### 1. Planar Euclidean carrier and $L^2(\Omega)$ integral pairing -/

/-- Planar Euclidean space $\mathbb{R}^2$ equipped with its standard $L^2$ norm and inner
product. -/
abbrev Vec2 := EuclideanSpace ℝ (Fin 2)

/-- Integral pairing $(f, g)_\Omega = \int_\Omega f(x)\,g(x)\,dx$ on $\Omega \subseteq
\mathbb{R}^2$. -/
def domainInner (Ω : Set Vec2) (f g : Vec2 → ℝ) : ℝ := ∫ x in Ω, f x * g x
/-- Definitional formula for `domainInner`. -/
theorem domainInner_def (Ω : Set Vec2) (f g : Vec2 → ℝ) :
    domainInner Ω f g = ∫ x in Ω, f x * g x := rfl
/-- Evaluation formula for `domainInner`. -/
@[simp, grind =]
theorem domainInner_apply (Ω : Set Vec2) (f g : Vec2 → ℝ) :
    domainInner Ω f g = ∫ x in Ω, f x * g x := rfl

/-- Symmetry $(f, g)_\Omega = (g, f)_\Omega$ of `domainInner`. -/
theorem domainInner_comm (Ω : Set Vec2) (f g : Vec2 → ℝ) :
    domainInner Ω f g = domainInner Ω g f := by simp_rw [domainInner_apply, mul_comm]

/-- Left zero annihilation for `domainInner`. -/
theorem domainInner_zero_left (Ω : Set Vec2) (g : Vec2 → ℝ) : domainInner Ω 0 g = 0 := by simp

/-- Right zero annihilation for `domainInner`. -/
theorem domainInner_zero_right (Ω : Set Vec2) (f : Vec2 → ℝ) : domainInner Ω f 0 = 0 := by simp

/-- Left scalar homogeneity $(c f, g)_\Omega = c (f, g)_\Omega$. -/
theorem domainInner_smul_left (Ω : Set Vec2) (c : ℝ) (f g : Vec2 → ℝ) :
    domainInner Ω (c • f) g = c * domainInner Ω f g := by
  simp_rw [domainInner_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

/-- Right scalar homogeneity $(f, c g)_\Omega = c (f, g)_\Omega$. -/
theorem domainInner_smul_right (Ω : Set Vec2) (c : ℝ) (f g : Vec2 → ℝ) :
    domainInner Ω f (c • g) = c * domainInner Ω f g := by
  rw [domainInner_comm, domainInner_smul_left, domainInner_comm]

/-- Left additivity of `domainInner` for integrable products on $\Omega$. -/
theorem domainInner_add_left {Ω : Set Vec2} {f₁ f₂ g : Vec2 → ℝ}
    (hf₁ : IntegrableOn (fun x ↦ f₁ x * g x) Ω) (hf₂ : IntegrableOn (fun x ↦ f₂ x * g x) Ω) :
    domainInner Ω (f₁ + f₂) g = domainInner Ω f₁ g + domainInner Ω f₂ g := by
  simp_rw [domainInner_apply, Pi.add_apply, add_mul]; exact integral_add hf₁ hf₂

/-- Right additivity of `domainInner` for integrable products on $\Omega$. -/
theorem domainInner_add_right {Ω : Set Vec2} {f g₁ g₂ : Vec2 → ℝ}
    (hg₁ : IntegrableOn (fun x ↦ f x * g₁ x) Ω) (hg₂ : IntegrableOn (fun x ↦ f x * g₂ x) Ω) :
    domainInner Ω f (g₁ + g₂) = domainInner Ω f g₁ + domainInner Ω f g₂ := by
  simp_rw [domainInner_apply, Pi.add_apply, mul_add]; exact integral_add hg₁ hg₂

/-- Left subtractivity of `domainInner` for integrable products on $\Omega$. -/
theorem domainInner_sub_left {Ω : Set Vec2} {f₁ f₂ g : Vec2 → ℝ}
    (hf₁ : IntegrableOn (fun x ↦ f₁ x * g x) Ω) (hf₂ : IntegrableOn (fun x ↦ f₂ x * g x) Ω) :
    domainInner Ω (f₁ - f₂) g = domainInner Ω f₁ g - domainInner Ω f₂ g := by
  simp_rw [domainInner_apply, Pi.sub_apply, sub_mul]; exact integral_sub hf₁ hf₂

/-- Right subtractivity of `domainInner` for integrable products on $\Omega$. -/
theorem domainInner_sub_right {Ω : Set Vec2} {f g₁ g₂ : Vec2 → ℝ}
    (hg₁ : IntegrableOn (fun x ↦ f x * g₁ x) Ω) (hg₂ : IntegrableOn (fun x ↦ f x * g₂ x) Ω) :
    domainInner Ω f (g₁ - g₂) = domainInner Ω f g₁ - domainInner Ω f g₂ := by
  simp_rw [domainInner_apply, Pi.sub_apply, mul_sub]; exact integral_sub hg₁ hg₂

/-- Nonnegativity $(f, f)_\Omega \ge 0$ of the self-pairing on any planar set $\Omega$. -/
theorem domainInner_self_nonneg (Ω : Set Vec2) (f : Vec2 → ℝ) : 0 ≤ domainInner Ω f f := by
  rw [domainInner_apply]; exact integral_nonneg fun x ↦ mul_self_nonneg (f x)

/-- Hilbert $L^2(\Omega)$ inner product agrees with `domainInner`:
$\langle f, g \rangle_{L^2(\Omega)} = \int_\Omega f(x)\,g(x)\,dx$. -/
theorem inner_lp_eq_domainInner {Ω : Set Vec2} (f g : Lp ℝ 2 (volume.restrict Ω)) :
    ⟪f, g⟫_ℝ = domainInner Ω f g := by
  rw [L2.inner_def, domainInner_apply]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [mul_comm])

/-- Compatibility between `MemLp.toLp` inner products on $L^2(\Omega)$ and `domainInner`. -/
theorem inner_toLp_eq_domainInner {Ω : Set Vec2} {f g : Vec2 → ℝ}
    (hf : MemLp f 2 (volume.restrict Ω)) (hg : MemLp g 2 (volume.restrict Ω)) :
    ⟪hf.toLp f, hg.toLp g⟫_ℝ = domainInner Ω f g := by
  rw [L2.inner_def, domainInner_apply]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
  rw [hfx, hgx]; simp [mul_comm]

/-! ### 2. Coordinate partial derivatives and 2D Navier–Stokes equivalence -/

/-- First coordinate partial derivative $\partial_{x_1} g(x)$ on $\mathbb{R}^2$. -/
def partialX1 (g : Vec2 → ℝ) (x : Vec2) : ℝ := fderiv ℝ g x (EuclideanSpace.single 0 1)
/-- Definitional formula for `partialX1`. -/
theorem partialX1_def (g : Vec2 → ℝ) (x : Vec2) :
    partialX1 g x = fderiv ℝ g x (EuclideanSpace.single 0 1) := rfl
/-- Evaluation formula for `partialX1`. -/
@[simp, grind =]
theorem partialX1_apply (g : Vec2 → ℝ) (x : Vec2) :
    partialX1 g x = fderiv ℝ g x (EuclideanSpace.single 0 1) := rfl

/-- Second coordinate partial derivative $\partial_{x_2} g(x)$ on $\mathbb{R}^2$. -/
def partialX2 (g : Vec2 → ℝ) (x : Vec2) : ℝ := fderiv ℝ g x (EuclideanSpace.single 1 1)
/-- Definitional formula for `partialX2`. -/
theorem partialX2_def (g : Vec2 → ℝ) (x : Vec2) :
    partialX2 g x = fderiv ℝ g x (EuclideanSpace.single 1 1) := rfl
/-- Evaluation formula for `partialX2`. -/
@[simp, grind =]
theorem partialX2_apply (g : Vec2 → ℝ) (x : Vec2) :
    partialX2 g x = fderiv ℝ g x (EuclideanSpace.single 1 1) := rfl

/-- Iterated second partial derivative $\partial_{x_1}^2 g(x)$ on $\mathbb{R}^2$. -/
def partialX1Sq (g : Vec2 → ℝ) (x : Vec2) : ℝ := partialX1 (partialX1 g) x
/-- Definitional formula for `partialX1Sq`. -/
theorem partialX1Sq_def (g : Vec2 → ℝ) (x : Vec2) : partialX1Sq g x = partialX1 (partialX1 g) x :=
  rfl
/-- Evaluation formula for `partialX1Sq`. -/
@[simp, grind =]
theorem partialX1Sq_apply (g : Vec2 → ℝ) (x : Vec2) :
    partialX1Sq g x =
      fderiv ℝ (fun y ↦ fderiv ℝ g y (EuclideanSpace.single 0 1)) x (EuclideanSpace.single 0 1) :=
  rfl

/-- Iterated second partial derivative $\partial_{x_2}^2 g(x)$ on $\mathbb{R}^2$. -/
def partialX2Sq (g : Vec2 → ℝ) (x : Vec2) : ℝ := partialX2 (partialX2 g) x
/-- Definitional formula for `partialX2Sq`. -/
theorem partialX2Sq_def (g : Vec2 → ℝ) (x : Vec2) : partialX2Sq g x = partialX2 (partialX2 g) x :=
  rfl
/-- Evaluation formula for `partialX2Sq`. -/
@[simp, grind =]
theorem partialX2Sq_apply (g : Vec2 → ℝ) (x : Vec2) :
    partialX2Sq g x =
      fderiv ℝ (fun y ↦ fderiv ℝ g y (EuclideanSpace.single 1 1)) x (EuclideanSpace.single 1 1) :=
  rfl

private theorem fderiv_coord_apply {v : Vec2 → Vec2} {x w : Vec2}
    (hv : DifferentiableAt ℝ v x) (i : Fin 2) :
    fderiv ℝ (fun y ↦ v y i) x w = (fderiv ℝ v x w) i := by
  have hcomp : (fun y ↦ v y i) = (EuclideanSpace.proj (𝕜 := ℝ) i) ∘ v := rfl
  rw [hcomp, ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hv.hasFDerivAt).fderiv]; rfl

private theorem vec2_eq_smul_basis (w : Vec2) :
    w = w 0 • EuclideanSpace.single 0 1 + w 1 • EuclideanSpace.single 1 1 := by
  ext i; fin_cases i <;> simp

/-- On $\mathbb{R}^2$, $\mathrm{tr}(D v(x)) = \partial_{x_1} v_1(x) + \partial_{x_2} v_2(x)$ when
$v$ is differentiable at $x$. -/
theorem pointwiseDiv_eq_partialX1_add_partialX2 {v : Vec2 → Vec2} {x : Vec2}
    (hv : DifferentiableAt ℝ v x) :
    TauCeti.PDE.pointwiseDiv v x =
      partialX1 (fun y ↦ v y 0) x + partialX2 (fun y ↦ v y 1) x := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [TauCeti.PDE.pointwiseDiv_apply, LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace,
    Fin.sum_univ_two]
  have hb0 : b 0 = EuclideanSpace.single 0 1 := by simp [b]
  have hb1 : b 1 = EuclideanSpace.single 1 1 := by simp [b]
  simp only [LinearMap.toMatrix_apply, Matrix.diag_apply, ContinuousLinearMap.coe_coe, hb0, hb1]
  have hr0 : (b.repr ((fderiv ℝ v x) (EuclideanSpace.single 0 1))) 0 =
      (fderiv ℝ v x (EuclideanSpace.single 0 1)) 0 := by simp [b]
  have hr1 : (b.repr ((fderiv ℝ v x) (EuclideanSpace.single 1 1))) 1 =
      (fderiv ℝ v x (EuclideanSpace.single 1 1)) 1 := by simp [b]
  rw [hr0, hr1, partialX1_apply, partialX2_apply, fderiv_coord_apply hv 0, fderiv_coord_apply hv 1]

/-- Coordinate evaluation of directional convection $(u \cdot \nabla) v(x)$ on $\mathbb{R}^2$. -/
theorem directionalConvection_apply_coord (u : Vec2 → Vec2) {v : Vec2 → Vec2} {x : Vec2}
    (hv : DifferentiableAt ℝ v x) (i : Fin 2) :
    TauCeti.PDE.directionalConvection u v x i =
      u x 0 * partialX1 (fun y ↦ v y i) x + u x 1 * partialX2 (fun y ↦ v y i) x := by
  rw [TauCeti.PDE.directionalConvection_apply]
  conv_lhs => rw [vec2_eq_smul_basis (u x)]
  rw [map_add, map_smul, map_smul, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
    smul_eq_mul, smul_eq_mul, partialX1_apply, partialX2_apply,
    fderiv_coord_apply hv i, fderiv_coord_apply hv i]

/-- Scalar Laplacian $\Delta g(x) = \partial_{x_1}^2 g(x) + \partial_{x_2}^2 g(x)$ for $g$ of class
$C^2$ at $x \in \mathbb{R}^2$. -/
theorem laplacian_scalar_eq_partialX1Sq_add_partialX2Sq {g : Vec2 → ℝ} {x : Vec2}
    (hg : ContDiffAt ℝ 2 g x) : Δ g x = partialX1Sq g x + partialX2Sq g x := by
  have hg' : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ) hg',
    Fin.sum_univ_two]
  simp [EuclideanSpace.basisFun_apply]

/-- Coordinate evaluation of the vector Laplacian $\Delta v(x)$ on $\mathbb{R}^2$ for $v$ of class
$C^2$ at $x$. -/
theorem laplacian_vec2_apply {v : Vec2 → Vec2} {x : Vec2} (hv : ContDiffAt ℝ 2 v x) (i : Fin 2) :
    (Δ v x) i = partialX1Sq (fun y ↦ v y i) x + partialX2Sq (fun y ↦ v y i) x := by
  have hproj : (Δ v x) i = Δ ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ v) x :=
    (hv.laplacian_CLM_comp_left (l := EuclideanSpace.proj (𝕜 := ℝ) i)).symm
  rw [hproj]
  exact laplacian_scalar_eq_partialX1Sq_add_partialX2Sq
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp x hv)

/-- First coordinate of the Euclidean gradient $\nabla q(x)$ on $\mathbb{R}^2$. -/
theorem gradient_apply_zero (q : Vec2 → ℝ) (x : Vec2) : (∇ q x) 0 = partialX1 q x := by
  have h : ⟪∇ q x, EuclideanSpace.single 0 1⟫_ℝ = fderiv ℝ q x (EuclideanSpace.single 0 1) :=
    inner_gradient_left
  rw [EuclideanSpace.inner_single_right, one_mul] at h; exact h

/-- Second coordinate of the Euclidean gradient $\nabla q(x)$ on $\mathbb{R}^2$. -/
theorem gradient_apply_one (q : Vec2 → ℝ) (x : Vec2) : (∇ q x) 1 = partialX2 q x := by
  have h : ⟪∇ q x, EuclideanSpace.single 1 1⟫_ℝ = fderiv ℝ q x (EuclideanSpace.single 1 1) :=
    inner_gradient_left
  rw [EuclideanSpace.inner_single_right, one_mul] at h; exact h

private theorem differentiableAt_vec2_iff {g : ℝ → Vec2} {t : ℝ} :
    DifferentiableAt ℝ g t ↔
      DifferentiableAt ℝ (fun s ↦ g s 0) t ∧ DifferentiableAt ℝ (fun s ↦ g s 1) t := by
  refine ⟨fun hg ↦ ⟨(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt.comp t hg,
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt.comp t hg⟩, fun ⟨h0, h1⟩ ↦ ?_⟩
  have heq : g = fun s ↦ g s 0 • EuclideanSpace.single 0 1 + g s 1 • EuclideanSpace.single 1 1 :=
    funext fun s ↦ vec2_eq_smul_basis (g s)
  rw [heq]; exact (h0.smul_const _).add (h1.smul_const _)

private theorem deriv_vec2_apply {g : ℝ → Vec2} {t : ℝ} (hg : DifferentiableAt ℝ g t) (i : Fin 2) :
    (deriv g t) i = deriv (fun s ↦ g s i) t :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hg.hasDerivAt).deriv.symm

/-- Classical scalar-component 2D incompressible Navier–Stokes system on
$I \times \Omega \subseteq \mathbb{R} \times \mathbb{R}^2$. -/
def IsClassicalNavierStokes2DSystem
    (ν : ℝ) (f : ℝ × Vec2 → Vec2) (I : Set ℝ) (Ω : Set Vec2)
    (u : ℝ × Vec2 → Vec2) (p : ℝ × Vec2 → ℝ) : Prop :=
  ∀ t ∈ I, ContDiffOn ℝ 2 (fun x ↦ u (t, x)) Ω ∧ DifferentiableOn ℝ (fun x ↦ p (t, x)) Ω ∧
    (∀ x ∈ Ω, partialX1 (fun y ↦ u (t, y) 0) x + partialX2 (fun y ↦ u (t, y) 1) x = 0) ∧
    ∀ x ∈ Ω, DifferentiableAt ℝ (fun s ↦ u (s, x) 0) t ∧
      DifferentiableAt ℝ (fun s ↦ u (s, x) 1) t ∧
      deriv (fun s ↦ u (s, x) 0) t -
          ν * (partialX1Sq (fun y ↦ u (t, y) 0) x + partialX2Sq (fun y ↦ u (t, y) 0) x) +
          (u (t, x) 0 * partialX1 (fun y ↦ u (t, y) 0) x +
            u (t, x) 1 * partialX2 (fun y ↦ u (t, y) 0) x) +
          partialX1 (fun y ↦ p (t, y)) x = f (t, x) 0 ∧
      deriv (fun s ↦ u (s, x) 1) t -
          ν * (partialX1Sq (fun y ↦ u (t, y) 1) x + partialX2Sq (fun y ↦ u (t, y) 1) x) +
          (u (t, x) 0 * partialX1 (fun y ↦ u (t, y) 1) x +
            u (t, x) 1 * partialX2 (fun y ↦ u (t, y) 1) x) +
          partialX2 (fun y ↦ p (t, y)) x = f (t, x) 1

/-- Definitional equation for `IsClassicalNavierStokes2DSystem`. -/
theorem isClassicalNavierStokes2DSystem_def :
    IsClassicalNavierStokes2DSystem = fun ν f I Ω u p ↦
      ∀ t ∈ I, ContDiffOn ℝ 2 (fun x ↦ u (t, x)) Ω ∧ DifferentiableOn ℝ (fun x ↦ p (t, x)) Ω ∧
        (∀ x ∈ Ω, partialX1 (fun y ↦ u (t, y) 0) x + partialX2 (fun y ↦ u (t, y) 1) x = 0) ∧
        ∀ x ∈ Ω, DifferentiableAt ℝ (fun s ↦ u (s, x) 0) t ∧
          DifferentiableAt ℝ (fun s ↦ u (s, x) 1) t ∧
          deriv (fun s ↦ u (s, x) 0) t -
              ν * (partialX1Sq (fun y ↦ u (t, y) 0) x + partialX2Sq (fun y ↦ u (t, y) 0) x) +
              (u (t, x) 0 * partialX1 (fun y ↦ u (t, y) 0) x +
                u (t, x) 1 * partialX2 (fun y ↦ u (t, y) 0) x) +
              partialX1 (fun y ↦ p (t, y)) x = f (t, x) 0 ∧
          deriv (fun s ↦ u (s, x) 1) t -
              ν * (partialX1Sq (fun y ↦ u (t, y) 1) x + partialX2Sq (fun y ↦ u (t, y) 1) x) +
              (u (t, x) 0 * partialX1 (fun y ↦ u (t, y) 1) x +
                u (t, x) 1 * partialX2 (fun y ↦ u (t, y) 1) x) +
              partialX2 (fun y ↦ p (t, y)) x = f (t, x) 1 := rfl

/-- Unfolding equivalence for `IsClassicalNavierStokes2DSystem`. -/
@[simp, grind =]
theorem isClassicalNavierStokes2DSystem_iff
    {ν : ℝ} {f : ℝ × Vec2 → Vec2} {I : Set ℝ} {Ω : Set Vec2}
    {u : ℝ × Vec2 → Vec2} {p : ℝ × Vec2 → ℝ} :
    IsClassicalNavierStokes2DSystem ν f I Ω u p ↔
      ∀ t ∈ I, ContDiffOn ℝ 2 (fun x ↦ u (t, x)) Ω ∧ DifferentiableOn ℝ (fun x ↦ p (t, x)) Ω ∧
        (∀ x ∈ Ω, partialX1 (fun y ↦ u (t, y) 0) x + partialX2 (fun y ↦ u (t, y) 1) x = 0) ∧
        ∀ x ∈ Ω, DifferentiableAt ℝ (fun s ↦ u (s, x) 0) t ∧
          DifferentiableAt ℝ (fun s ↦ u (s, x) 1) t ∧
          deriv (fun s ↦ u (s, x) 0) t -
              ν * (partialX1Sq (fun y ↦ u (t, y) 0) x + partialX2Sq (fun y ↦ u (t, y) 0) x) +
              (u (t, x) 0 * partialX1 (fun y ↦ u (t, y) 0) x +
                u (t, x) 1 * partialX2 (fun y ↦ u (t, y) 0) x) +
              partialX1 (fun y ↦ p (t, y)) x = f (t, x) 0 ∧
          deriv (fun s ↦ u (s, x) 1) t -
              ν * (partialX1Sq (fun y ↦ u (t, y) 1) x + partialX2Sq (fun y ↦ u (t, y) 1) x) +
              (u (t, x) 0 * partialX1 (fun y ↦ u (t, y) 1) x +
                u (t, x) 1 * partialX2 (fun y ↦ u (t, y) 1) x) +
              partialX2 (fun y ↦ p (t, y)) x = f (t, x) 1 := Iff.rfl

/-- Equivalence between `IsClassicalNavierStokes2DSystem` and
`TauCeti.PDE.IsClassicalNavierStokesOn` on any open domain $\Omega \subseteq \mathbb{R}^2$. -/
theorem isClassicalNavierStokes2DSystem_iff_isClassicalNavierStokesOn
    {ν : ℝ} {f : ℝ × Vec2 → Vec2} {I : Set ℝ} {Ω : Set Vec2} (hΩ : IsOpen Ω)
    {u : ℝ × Vec2 → Vec2} {p : ℝ × Vec2 → ℝ} :
    IsClassicalNavierStokes2DSystem ν f I Ω u p ↔
      TauCeti.PDE.IsClassicalNavierStokesOn ν f I Ω u p := by
  rw [isClassicalNavierStokes2DSystem_iff, TauCeti.PDE.isClassicalNavierStokesOn_iff]
  refine forall₂_congr fun t _ ↦ ⟨?_, ?_⟩
  · rintro ⟨hu_c2, hp_diff, hdiv, hmom⟩
    have hu_diff : DifferentiableOn ℝ (fun x ↦ u (t, x)) Ω := hu_c2.differentiableOn (by simp)
    refine ⟨hu_c2, TauCeti.PDE.isClassicalDivergenceFreeOn_iff.mpr ⟨hu_diff, fun x hx ↦ ?_⟩,
      hp_diff, fun x hx ↦ ?_⟩
    · rw [pointwiseDiv_eq_partialX1_add_partialX2 (hu_diff.differentiableAt (hΩ.mem_nhds hx))]
      exact hdiv x hx
    · obtain ⟨hdt0, hdt1, hm0, hm1⟩ := hmom x hx
      have hdt := differentiableAt_vec2_iff.mpr ⟨hdt0, hdt1⟩
      have hvc2 : ContDiffAt ℝ 2 (fun y ↦ u (t, y)) x := hu_c2.contDiffAt (hΩ.mem_nhds hx)
      have hvx : DifferentiableAt ℝ (fun y ↦ u (t, y)) x := hvc2.differentiableAt (by simp)
      refine ⟨hdt, ?_⟩
      ext i; fin_cases i
      · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          deriv_vec2_apply hdt 0, directionalConvection_apply_coord _ hvx 0,
          laplacian_vec2_apply hvc2 0, gradient_apply_zero]
        linarith [hm0]
      · simp only [Fin.mk_one, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          deriv_vec2_apply hdt 1, directionalConvection_apply_coord _ hvx 1,
          laplacian_vec2_apply hvc2 1, gradient_apply_one]
        linarith [hm1]
  · rintro ⟨hu_c2, hdiv_vec, hp_diff, hmom⟩
    rw [TauCeti.PDE.isClassicalDivergenceFreeOn_iff] at hdiv_vec
    refine ⟨hu_c2, hp_diff, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [← pointwiseDiv_eq_partialX1_add_partialX2 (hdiv_vec.1.differentiableAt (hΩ.mem_nhds hx))]
      exact hdiv_vec.2 x hx
    · obtain ⟨hdt, heq⟩ := hmom x hx
      obtain ⟨hdt0, hdt1⟩ := differentiableAt_vec2_iff.mp hdt
      have hvc2 : ContDiffAt ℝ 2 (fun y ↦ u (t, y)) x := hu_c2.contDiffAt (hΩ.mem_nhds hx)
      have hvx : DifferentiableAt ℝ (fun y ↦ u (t, y)) x := hvc2.differentiableAt (by simp)
      have heq0 := congrArg (fun w : Vec2 ↦ w 0) heq
      have heq1 := congrArg (fun w : Vec2 ↦ w 1) heq
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        deriv_vec2_apply hdt 0, deriv_vec2_apply hdt 1,
        directionalConvection_apply_coord _ hvx 0, directionalConvection_apply_coord _ hvx 1,
        laplacian_vec2_apply hvc2 0, laplacian_vec2_apply hvc2 1,
        gradient_apply_zero, gradient_apply_one] at heq0 heq1
      exact ⟨hdt0, hdt1, by linarith [heq0], by linarith [heq1]⟩

/-- No-slip Dirichlet boundary condition $u(t, x) = 0$ for $t \in I$ and $x \in \partial \Omega$. -/
def IsNoSlipOn (I : Set ℝ) (Ω : Set Vec2) (u : ℝ × Vec2 → Vec2) : Prop :=
  ∀ t ∈ I, ∀ x ∈ frontier Ω, u (t, x) = 0
/-- Definitional characterization of `IsNoSlipOn`. -/
theorem isNoSlipOn_def (I : Set ℝ) (Ω : Set Vec2) (u : ℝ × Vec2 → Vec2) :
    IsNoSlipOn I Ω u ↔ ∀ t ∈ I, ∀ x ∈ frontier Ω, u (t, x) = 0 := Iff.rfl
/-- Unfolding equivalence for `IsNoSlipOn`. -/
@[simp, grind =]
theorem isNoSlipOn_iff {I : Set ℝ} {Ω : Set Vec2} {u : ℝ × Vec2 → Vec2} :
    IsNoSlipOn I Ω u ↔ ∀ t ∈ I, ∀ x ∈ frontier Ω, u (t, x) = 0 := Iff.rfl

/-- Initial velocity condition $u(0, x) = u_0(x)$ for all $x \in \Omega$. -/
def HasInitialVelocity (Ω : Set Vec2) (u₀ : Vec2 → Vec2) (u : ℝ × Vec2 → Vec2) : Prop :=
  ∀ x ∈ Ω, u (0, x) = u₀ x
/-- Definitional characterization of `HasInitialVelocity`. -/
theorem hasInitialVelocity_def (Ω : Set Vec2) (u₀ : Vec2 → Vec2) (u : ℝ × Vec2 → Vec2) :
    HasInitialVelocity Ω u₀ u ↔ ∀ x ∈ Ω, u (0, x) = u₀ x := Iff.rfl
/-- Unfolding equivalence for `HasInitialVelocity`. -/
@[simp, grind =]
theorem hasInitialVelocity_iff {Ω : Set Vec2} {u₀ : Vec2 → Vec2} {u : ℝ × Vec2 → Vec2} :
    HasInitialVelocity Ω u₀ u ↔ ∀ x ∈ Ω, u (0, x) = u₀ x := Iff.rfl

/-! ### 3. Open bounded domain $(0, 2\pi)^2$ and classical no-slip Navier–Stokes witness -/

/-- Open planar square domain $(0, 2\pi)^2 \subseteq \mathbb{R}^2$. -/
def squareDomain2Pi : Set Vec2 :=
  {x : Vec2 | x 0 ∈ Ioo 0 (2 * Real.pi) ∧ x 1 ∈ Ioo 0 (2 * Real.pi)}
/-- Definitional formula for `squareDomain2Pi`. -/
theorem squareDomain2Pi_def :
    squareDomain2Pi = {x : Vec2 | x 0 ∈ Ioo 0 (2 * Real.pi) ∧ x 1 ∈ Ioo 0 (2 * Real.pi)} := rfl
/-- Coordinate membership criterion for `squareDomain2Pi`. -/
@[simp, grind =]
theorem mem_squareDomain2Pi {x : Vec2} :
    x ∈ squareDomain2Pi ↔ x 0 ∈ Ioo 0 (2 * Real.pi) ∧ x 1 ∈ Ioo 0 (2 * Real.pi) := Iff.rfl

/-- The square domain $(0, 2\pi)^2$ is open in $\mathbb{R}^2$. -/
theorem isOpen_squareDomain2Pi : IsOpen squareDomain2Pi :=
  (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)

/-- The square domain $(0, 2\pi)^2$ is bounded in $\mathbb{R}^2$. -/
theorem isBounded_squareDomain2Pi : Bornology.IsBounded squareDomain2Pi := by
  refine Metric.isBounded_closedBall (x := (0 : Vec2)) (r := 4 * Real.pi) |>.subset fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  obtain ⟨⟨hx0_l, hx0_u⟩, ⟨hx1_l, hx1_u⟩⟩ := mem_squareDomain2Pi.mp hx
  have hsq : ‖x‖ ^ 2 ≤ (4 * Real.pi) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs]
    nlinarith [Real.pi_pos]
  nlinarith [norm_nonneg x, Real.pi_pos]

/-- The square domain $(0, 2\pi)^2$ is nonempty. -/
theorem nonempty_squareDomain2Pi : squareDomain2Pi.Nonempty := by
  let x₀ : Vec2 := Real.pi • EuclideanSpace.single 0 1 + Real.pi • EuclideanSpace.single 1 1
  have hx0 : x₀ 0 = Real.pi := by simp [x₀]
  have hx1 : x₀ 1 = Real.pi := by simp [x₀]
  refine ⟨x₀, ?_⟩
  rw [mem_squareDomain2Pi, hx0, hx1, mem_Ioo]
  exact ⟨⟨Real.pi_pos, by linarith [Real.pi_pos]⟩, ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩⟩

/-- Every boundary point $x \in \partial((0, 2\pi)^2)$ lies on $x_0 \in \{0, 2\pi\}$ or
$x_1 \in \{0, 2\pi\}$. -/
theorem eq_zero_or_two_pi_of_mem_frontier_squareDomain2Pi {x : Vec2}
    (hx : x ∈ frontier squareDomain2Pi) :
    x 0 = 0 ∨ x 0 = 2 * Real.pi ∨ x 1 = 0 ∨ x 1 = 2 * Real.pi := by
  let box : Set Vec2 := {y : Vec2 | y 0 ∈ Icc 0 (2 * Real.pi) ∧ y 1 ∈ Icc 0 (2 * Real.pi)}
  have hclosed : IsClosed box :=
    (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
  have hsub : squareDomain2Pi ⊆ box := fun y hy ↦
    ⟨Ioo_subset_Icc_self hy.1, Ioo_subset_Icc_self hy.2⟩
  have hcl : x ∈ box := closure_minimal hsub hclosed hx.1
  have hnot : x ∉ squareDomain2Pi := by simpa [isOpen_squareDomain2Pi.interior_eq] using hx.2
  rw [mem_squareDomain2Pi, mem_Ioo, mem_Ioo] at hnot
  rcases hcl.1.1.lt_or_eq with h0l | h0l
  · rcases hcl.1.2.lt_or_eq with h0u | h0u
    · rcases hcl.2.1.lt_or_eq with h1l | h1l
      · rcases hcl.2.2.lt_or_eq with h1u | h1u
        · exact False.elim (hnot ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩)
        · exact Or.inr (Or.inr (Or.inr h1u))
      · exact Or.inr (Or.inr (Or.inl h1l.symm))
    · exact Or.inr (Or.inl h0u)
  · exact Or.inl h0l.symm

/-- Smooth cellular solenoidal velocity field on $\mathbb{R} \times \mathbb{R}^2$ vanishing on
$\partial((0, 2\pi)^2)$. -/
def noSlipVortexVel (ν : ℝ) (tx : ℝ × Vec2) : Vec2 :=
  (Real.exp (-2 * ν * tx.1) * (1 - Real.cos (tx.2 0)) * Real.sin (tx.2 1)) •
      EuclideanSpace.single 0 1 +
    (-Real.exp (-2 * ν * tx.1) * Real.sin (tx.2 0) * (1 - Real.cos (tx.2 1))) •
      EuclideanSpace.single 1 1
/-- Definitional formula for `noSlipVortexVel`. -/
theorem noSlipVortexVel_def (ν : ℝ) (tx : ℝ × Vec2) :
    noSlipVortexVel ν tx =
      (Real.exp (-2 * ν * tx.1) * (1 - Real.cos (tx.2 0)) * Real.sin (tx.2 1)) •
          EuclideanSpace.single 0 1 +
        (-Real.exp (-2 * ν * tx.1) * Real.sin (tx.2 0) * (1 - Real.cos (tx.2 1))) •
          EuclideanSpace.single 1 1 := rfl
/-- First component of `noSlipVortexVel`. -/
@[simp, grind =]
theorem noSlipVortexVel_apply_zero (ν : ℝ) (tx : ℝ × Vec2) :
    noSlipVortexVel ν tx 0 =
      Real.exp (-2 * ν * tx.1) * (1 - Real.cos (tx.2 0)) * Real.sin (tx.2 1) := by
  simp [noSlipVortexVel_def]
/-- Second component of `noSlipVortexVel`. -/
@[simp, grind =]
theorem noSlipVortexVel_apply_one (ν : ℝ) (tx : ℝ × Vec2) :
    noSlipVortexVel ν tx 1 =
      -Real.exp (-2 * ν * tx.1) * Real.sin (tx.2 0) * (1 - Real.cos (tx.2 1)) := by
  simp [noSlipVortexVel_def]

/-- Explicit smooth body force balancing `noSlipVortexVel ν` with zero pressure. -/
def noSlipVortexForcing (ν : ℝ) (tx : ℝ × Vec2) : Vec2 :=
  (-ν * Real.exp (-2 * ν * tx.1) * Real.sin (tx.2 1) + Real.exp (-2 * ν * tx.1) ^ 2 *
      Real.sin (tx.2 0) * (1 - Real.cos (tx.2 0)) * (1 - Real.cos (tx.2 1))) •
      EuclideanSpace.single 0 1 +
    (ν * Real.exp (-2 * ν * tx.1) * Real.sin (tx.2 0) + Real.exp (-2 * ν * tx.1) ^ 2 *
      Real.sin (tx.2 1) * (1 - Real.cos (tx.2 0)) * (1 - Real.cos (tx.2 1))) •
      EuclideanSpace.single 1 1
/-- Definitional formula for `noSlipVortexForcing`. -/
theorem noSlipVortexForcing_def (ν : ℝ) (tx : ℝ × Vec2) :
    noSlipVortexForcing ν tx =
      (-ν * Real.exp (-2 * ν * tx.1) * Real.sin (tx.2 1) + Real.exp (-2 * ν * tx.1) ^ 2 *
          Real.sin (tx.2 0) * (1 - Real.cos (tx.2 0)) * (1 - Real.cos (tx.2 1))) •
          EuclideanSpace.single 0 1 +
        (ν * Real.exp (-2 * ν * tx.1) * Real.sin (tx.2 0) + Real.exp (-2 * ν * tx.1) ^ 2 *
          Real.sin (tx.2 1) * (1 - Real.cos (tx.2 0)) * (1 - Real.cos (tx.2 1))) •
          EuclideanSpace.single 1 1 := rfl
/-- First component of `noSlipVortexForcing`. -/
@[simp, grind =]
theorem noSlipVortexForcing_apply_zero (ν : ℝ) (tx : ℝ × Vec2) :
    noSlipVortexForcing ν tx 0 =
      -ν * Real.exp (-2 * ν * tx.1) * Real.sin (tx.2 1) +
        Real.exp (-2 * ν * tx.1) ^ 2 * Real.sin (tx.2 0) *
          (1 - Real.cos (tx.2 0)) * (1 - Real.cos (tx.2 1)) := by simp [noSlipVortexForcing_def]
/-- Second component of `noSlipVortexForcing`. -/
@[simp, grind =]
theorem noSlipVortexForcing_apply_one (ν : ℝ) (tx : ℝ × Vec2) :
    noSlipVortexForcing ν tx 1 =
      ν * Real.exp (-2 * ν * tx.1) * Real.sin (tx.2 0) +
        Real.exp (-2 * ν * tx.1) ^ 2 * Real.sin (tx.2 1) *
          (1 - Real.cos (tx.2 0)) * (1 - Real.cos (tx.2 1)) := by simp [noSlipVortexForcing_def]

private theorem partialX1_sep {φ ψ : ℝ → ℝ} (hφ : Differentiable ℝ φ) (hψ : Differentiable ℝ ψ)
    (x : Vec2) : partialX1 (fun y : Vec2 ↦ φ (y 0) * ψ (y 1)) x = deriv φ (x 0) * ψ (x 1) := by
  have hd0 : HasFDerivAt (fun y : Vec2 ↦ φ (y 0))
      (deriv φ (x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
    (hφ (x 0)).hasDerivAt.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hd1 : HasFDerivAt (fun y : Vec2 ↦ ψ (y 1))
      (deriv ψ (x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x :=
    (hψ (x 1)).hasDerivAt.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  rw [partialX1_apply]
  change fderiv ℝ ((fun y : Vec2 ↦ φ (y 0)) * fun y : Vec2 ↦ ψ (y 1)) x _ = _
  rw [(hd0.mul hd1).fderiv]; simp; ring

private theorem partialX2_sep {φ ψ : ℝ → ℝ} (hφ : Differentiable ℝ φ) (hψ : Differentiable ℝ ψ)
    (x : Vec2) : partialX2 (fun y : Vec2 ↦ φ (y 0) * ψ (y 1)) x = φ (x 0) * deriv ψ (x 1) := by
  have hd0 : HasFDerivAt (fun y : Vec2 ↦ φ (y 0))
      (deriv φ (x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
    (hφ (x 0)).hasDerivAt.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hd1 : HasFDerivAt (fun y : Vec2 ↦ ψ (y 1))
      (deriv ψ (x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x :=
    (hψ (x 1)).hasDerivAt.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  rw [partialX2_apply]
  change fderiv ℝ ((fun y : Vec2 ↦ φ (y 0)) * fun y : Vec2 ↦ ψ (y 1)) x _ = _
  rw [(hd0.mul hd1).fderiv]; simp

private theorem partialX1Sq_sep {φ ψ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hψ : ContDiff ℝ 2 ψ)
    (x : Vec2) :
    partialX1Sq (fun y : Vec2 ↦ φ (y 0) * ψ (y 1)) x = deriv (deriv φ) (x 0) * ψ (x 1) := by
  have h1 : partialX1 (fun y : Vec2 ↦ φ (y 0) * ψ (y 1)) = fun y ↦ deriv φ (y 0) * ψ (y 1) :=
    funext fun y ↦ partialX1_sep (hφ.differentiable (by simp)) (hψ.differentiable (by simp)) y
  rw [partialX1Sq_def, h1]
  exact partialX1_sep (hφ.deriv'.differentiable one_ne_zero) (hψ.differentiable (by simp)) x

private theorem partialX2Sq_sep {φ ψ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hψ : ContDiff ℝ 2 ψ)
    (x : Vec2) :
    partialX2Sq (fun y : Vec2 ↦ φ (y 0) * ψ (y 1)) x = φ (x 0) * deriv (deriv ψ) (x 1) := by
  have h1 : partialX2 (fun y : Vec2 ↦ φ (y 0) * ψ (y 1)) = fun y ↦ φ (y 0) * deriv ψ (y 1) :=
    funext fun y ↦ partialX2_sep (hφ.differentiable (by simp)) (hψ.differentiable (by simp)) y
  rw [partialX2Sq_def, h1]
  exact partialX2_sep (hφ.differentiable (by simp)) (hψ.deriv'.differentiable one_ne_zero) x

/-- Joint $C^\infty$ smoothness of `noSlipVortexVel ν`. -/
theorem contDiff_noSlipVortexVel (ν : ℝ) : ContDiff ℝ ∞ (noSlipVortexVel ν) := by
  have hx0 : ContDiff ℝ ∞ (fun tx : ℝ × Vec2 ↦ tx.2 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd
  have hx1 : ContDiff ℝ ∞ (fun tx : ℝ × Vec2 ↦ tx.2 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd
  have hexp : ContDiff ℝ ∞ (fun tx : ℝ × Vec2 ↦ Real.exp (-2 * ν * tx.1)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)
  exact (((hexp.mul (contDiff_const.sub (Real.contDiff_cos.comp hx0))).mul
      (Real.contDiff_sin.comp hx1)).smul contDiff_const).add
    ((((hexp.neg.mul (Real.contDiff_sin.comp hx0)).mul
      (contDiff_const.sub (Real.contDiff_cos.comp hx1))).smul contDiff_const))

private theorem deriv_one_sub_cos : deriv (fun r : ℝ ↦ 1 - Real.cos r) = Real.sin := by ext r; simp
private theorem deriv_const_mul_sin (c : ℝ) :
    deriv (fun r : ℝ ↦ c * Real.sin r) = fun r ↦ c * Real.cos r := by
  ext r; exact ((Real.hasDerivAt_sin r).const_mul c).deriv
private theorem deriv_const_mul_cos (c : ℝ) :
    deriv (fun r : ℝ ↦ c * Real.cos r) = fun r ↦ -c * Real.sin r := by
  ext r; rw [((Real.hasDerivAt_cos r).const_mul c).deriv]; ring

/-- `(noSlipVortexVel ν, 0)` solves the 2D scalar Navier–Stokes system on
$[0, \infty) \times (0, 2\pi)^2$ with body force `noSlipVortexForcing ν`. -/
theorem isClassicalNavierStokes2DSystem_noSlipVortexVel (ν : ℝ) :
    IsClassicalNavierStokes2DSystem ν (noSlipVortexForcing ν) (Ici 0) squareDomain2Pi
      (noSlipVortexVel ν) (fun _ ↦ 0) := by
  rw [isClassicalNavierStokes2DSystem_iff]; intro t _
  let E : ℝ := Real.exp (-2 * ν * t)
  let φ₀ : ℝ → ℝ := fun r ↦ E * (1 - Real.cos r)
  let ψ₀ : ℝ → ℝ := Real.sin
  let φ₁ : ℝ → ℝ := fun r ↦ -E * Real.sin r
  let ψ₁ : ℝ → ℝ := fun r ↦ 1 - Real.cos r
  have hφ₀_cd : ContDiff ℝ 2 φ₀ := contDiff_const.mul (contDiff_const.sub Real.contDiff_cos)
  have hψ₀_cd : ContDiff ℝ 2 ψ₀ := Real.contDiff_sin
  have hφ₁_cd : ContDiff ℝ 2 φ₁ := contDiff_const.mul Real.contDiff_sin
  have hψ₁_cd : ContDiff ℝ 2 ψ₁ := contDiff_const.sub Real.contDiff_cos
  have hd_φ₀ : deriv φ₀ = fun r ↦ E * Real.sin r := by ext r; simp [φ₀]
  have hdd_φ₀ : deriv (deriv φ₀) = fun r ↦ E * Real.cos r := by rw [hd_φ₀, deriv_const_mul_sin]
  have hd_ψ₀ : deriv ψ₀ = Real.cos := Real.deriv_sin
  have hdd_ψ₀ : deriv (deriv ψ₀) = fun r ↦ -Real.sin r := by rw [hd_ψ₀, Real.deriv_cos']
  have hd_φ₁ : deriv φ₁ = fun r ↦ -E * Real.cos r := by ext r; simp [φ₁]
  have hdd_φ₁ : deriv (deriv φ₁) = fun r ↦ E * Real.sin r := by
    rw [hd_φ₁, deriv_const_mul_cos]; ext r; ring
  have hd_ψ₁ : deriv ψ₁ = Real.sin := deriv_one_sub_cos
  have hdd_ψ₁ : deriv (deriv ψ₁) = Real.cos := by rw [hd_ψ₁, Real.deriv_sin]
  have hu0_eq : (fun y : Vec2 ↦ noSlipVortexVel ν (t, y) 0) = fun y ↦ φ₀ (y 0) * ψ₀ (y 1) := by
    ext y; simp [φ₀, ψ₀, E]
  have hu1_eq : (fun y : Vec2 ↦ noSlipVortexVel ν (t, y) 1) = fun y ↦ φ₁ (y 0) * ψ₁ (y 1) := by
    ext y; simp [φ₁, ψ₁, E]
  have hslice_cd : ContDiff ℝ 2 (fun x : Vec2 ↦ noSlipVortexVel ν (t, x)) :=
    ((contDiff_noSlipVortexVel ν).comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  refine ⟨hslice_cd.contDiffOn, differentiableOn_const 0, fun x _ ↦ ?_, fun x _ ↦ ?_⟩
  · rw [hu0_eq, hu1_eq,
      partialX1_sep (hφ₀_cd.differentiable (by simp)) (hψ₀_cd.differentiable (by simp)) x,
      partialX2_sep (hφ₁_cd.differentiable (by simp)) (hψ₁_cd.differentiable (by simp)) x,
      hd_φ₀, hd_ψ₁]
    dsimp [ψ₀, φ₁]; ring
  · have hexp_dt : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * ν * s)) (-2 * ν * E) t := by
      simpa [E, mul_comm, mul_left_comm, mul_assoc] using
        (((hasDerivAt_id t).const_mul (-2 * ν)).exp)
    have hdt0 : HasDerivAt (fun s : ℝ ↦ noSlipVortexVel ν (s, x) 0)
        ((-2 * ν * E) * ((1 - Real.cos (x 0)) * Real.sin (x 1))) t := by
      simpa [mul_assoc] using hexp_dt.mul_const ((1 - Real.cos (x 0)) * Real.sin (x 1))
    have hdt1 : HasDerivAt (fun s : ℝ ↦ noSlipVortexVel ν (s, x) 1)
        (-((-2 * ν * E) * (Real.sin (x 0) * (1 - Real.cos (x 1))))) t := by
      have hsub : (fun s : ℝ ↦ noSlipVortexVel ν (s, x) 1) =
          fun s ↦ -(Real.exp (-2 * ν * s) * (Real.sin (x 0) * (1 - Real.cos (x 1)))) := by
        ext s; simp [mul_assoc]
      rw [hsub]; exact (hexp_dt.mul_const (Real.sin (x 0) * (1 - Real.cos (x 1)))).neg
    have hp0 : partialX1 (fun _ : Vec2 ↦ (0 : ℝ)) x = 0 := by simp
    have hp1 : partialX2 (fun _ : Vec2 ↦ (0 : ℝ)) x = 0 := by simp
    refine ⟨hdt0.differentiableAt, hdt1.differentiableAt, ?_, ?_⟩
    · rw [hdt0.deriv, hu0_eq,
        partialX1Sq_sep hφ₀_cd hψ₀_cd x, partialX2Sq_sep hφ₀_cd hψ₀_cd x,
        partialX1_sep (hφ₀_cd.differentiable (by simp)) (hψ₀_cd.differentiable (by simp)) x,
        partialX2_sep (hφ₀_cd.differentiable (by simp)) (hψ₀_cd.differentiable (by simp)) x,
        hdd_φ₀, hdd_ψ₀, hd_φ₀, hd_ψ₀, hp0, noSlipVortexVel_apply_zero, noSlipVortexVel_apply_one,
        noSlipVortexForcing_apply_zero]
      dsimp [φ₀, ψ₀, E]
      calc _ = (-ν * E * Real.sin (x 1) +
            E ^ 2 * Real.sin (x 0) * (1 - Real.cos (x 0)) * (1 - Real.cos (x 1))) +
            (E ^ 2 * Real.sin (x 0) * (1 - Real.cos (x 0))) *
              (Real.sin (x 1) ^ 2 + Real.cos (x 1) ^ 2 - 1) := by ring
        _ = _ := by rw [Real.sin_sq_add_cos_sq, sub_self, mul_zero, add_zero]
    · rw [hdt1.deriv, hu1_eq,
        partialX1Sq_sep hφ₁_cd hψ₁_cd x, partialX2Sq_sep hφ₁_cd hψ₁_cd x,
        partialX1_sep (hφ₁_cd.differentiable (by simp)) (hψ₁_cd.differentiable (by simp)) x,
        partialX2_sep (hφ₁_cd.differentiable (by simp)) (hψ₁_cd.differentiable (by simp)) x,
        hdd_φ₁, hdd_ψ₁, hd_φ₁, hd_ψ₁, hp1, noSlipVortexVel_apply_zero, noSlipVortexVel_apply_one,
        noSlipVortexForcing_apply_one]
      dsimp [φ₁, ψ₁, E]
      calc _ = (ν * E * Real.sin (x 0) +
            E ^ 2 * Real.sin (x 1) * (1 - Real.cos (x 0)) * (1 - Real.cos (x 1))) +
            (E ^ 2 * Real.sin (x 1) * (1 - Real.cos (x 1))) *
              (Real.sin (x 0) ^ 2 + Real.cos (x 0) ^ 2 - 1) := by ring
        _ = _ := by rw [Real.sin_sq_add_cos_sq, sub_self, mul_zero, add_zero]

/-- Vector-form Navier–Stokes solution certificate for `(noSlipVortexVel ν, 0)` on
$[0, \infty) \times (0, 2\pi)^2$. -/
theorem isClassicalNavierStokesOn_noSlipVortexVel (ν : ℝ) :
    TauCeti.PDE.IsClassicalNavierStokesOn ν (noSlipVortexForcing ν) (Ici 0) squareDomain2Pi
      (noSlipVortexVel ν) (fun _ ↦ 0) :=
  (isClassicalNavierStokes2DSystem_iff_isClassicalNavierStokesOn isOpen_squareDomain2Pi).mp
    (isClassicalNavierStokes2DSystem_noSlipVortexVel ν)

/-- `noSlipVortexVel ν` satisfies the no-slip boundary condition on
$[0, \infty) \times \partial((0, 2\pi)^2)$. -/
theorem isNoSlipOn_noSlipVortexVel (ν : ℝ) :
    IsNoSlipOn (Ici 0) squareDomain2Pi (noSlipVortexVel ν) := by
  rw [isNoSlipOn_iff]; intro t _ x hx
  have hedge := eq_zero_or_two_pi_of_mem_frontier_squareDomain2Pi hx
  ext i; fin_cases i
  · simp only [Fin.zero_eta, noSlipVortexVel_apply_zero, PiLp.zero_apply]
    rcases hedge with h | h | h | h <;> simp [h]
  · simp only [Fin.mk_one, noSlipVortexVel_apply_one, PiLp.zero_apply]
    rcases hedge with h | h | h | h <;> simp [h]

/-- `noSlipVortexVel ν` attains its initial velocity profile on $(0, 2\pi)^2$. -/
theorem hasInitialVelocity_noSlipVortexVel (ν : ℝ) :
    HasInitialVelocity squareDomain2Pi (fun x ↦ noSlipVortexVel ν (0, x)) (noSlipVortexVel ν) :=
  fun _ _ ↦ rfl

/-- Nontriviality of `noSlipVortexVel ν (0, ·)` inside $(0, 2\pi)^2$. -/
theorem exists_mem_squareDomain2Pi_noSlipVortexVel_ne_zero (ν : ℝ) :
    ∃ x ∈ squareDomain2Pi, noSlipVortexVel ν (0, x) ≠ 0 := by
  let x₀ : Vec2 :=
    (Real.pi / 2) • EuclideanSpace.single 0 1 + (Real.pi / 2) • EuclideanSpace.single 1 1
  have hx₀0 : x₀ 0 = Real.pi / 2 := by simp [x₀]
  have hx₀1 : x₀ 1 = Real.pi / 2 := by simp [x₀]
  refine ⟨x₀, ?_, fun hzero ↦ ?_⟩
  · rw [mem_squareDomain2Pi, hx₀0, hx₀1, mem_Ioo]
    exact ⟨⟨by positivity, by linarith [Real.pi_pos]⟩, ⟨by positivity, by linarith [Real.pi_pos]⟩⟩
  · have hc := congrArg (fun w : Vec2 ↦ w 0) hzero; simp [hx₀0, hx₀1] at hc

private theorem abs_vortex_forcing_term_le {ν E : ℝ} (hν : 0 ≤ ν) (hE0 : 0 ≤ E) (hE1 : E ≤ 1)
    (a b c : ℝ) :
    |ν * E * Real.sin a| ≤ ν ∧
      |E ^ 2 * Real.sin b * (1 - Real.cos a) * (1 - Real.cos c)| ≤ 4 := by
  have hEsin : E * |Real.sin a| ≤ 1 := by nlinarith [Real.abs_sin_le_one a, abs_nonneg (Real.sin a)]
  have h1 : |ν * E * Real.sin a| ≤ ν := by
    rw [abs_mul, abs_mul, abs_of_nonneg hν, abs_of_nonneg hE0, mul_assoc]
    exact mul_le_of_le_one_right hν hEsin
  have hp1 : E ^ 2 * |Real.sin b| ≤ 1 := by
    have hE2 : E ^ 2 ≤ 1 := by nlinarith
    nlinarith [Real.abs_sin_le_one b, abs_nonneg (Real.sin b)]
  have hca : |1 - Real.cos a| ≤ 2 := by
    rw [abs_of_nonneg (by linarith [Real.cos_le_one a])]; linarith [Real.neg_one_le_cos a]
  have hcc : |1 - Real.cos c| ≤ 2 := by
    rw [abs_of_nonneg (by linarith [Real.cos_le_one c])]; linarith [Real.neg_one_le_cos c]
  have hp2 : |1 - Real.cos a| * |1 - Real.cos c| ≤ 4 := by
    nlinarith [abs_nonneg (1 - Real.cos a), abs_nonneg (1 - Real.cos c)]
  refine ⟨h1, ?_⟩
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg E), mul_assoc]
  exact (mul_le_mul hp1 hp2 (by positivity) zero_le_one).trans_eq (by ring)

/-- Explicit uniform Euclidean norm bound on `noSlipVortexForcing ν` for $\nu \ge 0$ and
$t \ge 0$. -/
theorem norm_noSlipVortexForcing_le {ν : ℝ} (hν : 0 ≤ ν) {tx : ℝ × Vec2} (ht : 0 ≤ tx.1) :
    ‖noSlipVortexForcing ν tx‖ ≤ 2 * (ν + 4) := by
  let E : ℝ := Real.exp (-2 * ν * tx.1)
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hE1 : E ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hb0 : |noSlipVortexForcing ν tx 0| ≤ ν + 4 := by
    obtain ⟨h1, h2⟩ := abs_vortex_forcing_term_le hν hE0 hE1 (tx.2 1) (tx.2 0) (tx.2 0)
    rw [noSlipVortexForcing_apply_zero]; refine (abs_add_le _ _).trans ?_
    have h1' : |-ν * E * Real.sin (tx.2 1)| = |ν * E * Real.sin (tx.2 1)| := by
      rw [← abs_neg]; ring_nf
    have h2' : |E ^ 2 * Real.sin (tx.2 0) * (1 - Real.cos (tx.2 0)) * (1 - Real.cos (tx.2 1))| =
        |E ^ 2 * Real.sin (tx.2 0) * (1 - Real.cos (tx.2 1)) * (1 - Real.cos (tx.2 0))| := by
      ring_nf
    linarith
  have hb1 : |noSlipVortexForcing ν tx 1| ≤ ν + 4 := by
    obtain ⟨h1, h2⟩ := abs_vortex_forcing_term_le hν hE0 hE1 (tx.2 0) (tx.2 1) (tx.2 1)
    rw [noSlipVortexForcing_apply_one]; exact (abs_add_le _ _).trans (by linarith)
  calc ‖noSlipVortexForcing ν tx‖
      = ‖noSlipVortexForcing ν tx 0 • (EuclideanSpace.single 0 1 : Vec2) +
          noSlipVortexForcing ν tx 1 • (EuclideanSpace.single 1 1 : Vec2)‖ := by
        rw [← vec2_eq_smul_basis (noSlipVortexForcing ν tx)]
    _ ≤ ‖noSlipVortexForcing ν tx 0 • (EuclideanSpace.single 0 1 : Vec2)‖ +
          ‖noSlipVortexForcing ν tx 1 • (EuclideanSpace.single 1 1 : Vec2)‖ := norm_add_le _ _
    _ = |noSlipVortexForcing ν tx 0| + |noSlipVortexForcing ν tx 1| := by
        simp [norm_smul, PiLp.norm_single]
    _ ≤ 2 * (ν + 4) := by linarith

/-- Uniform boundedness of `noSlipVortexForcing ν` on $[0, \infty) \times (0, 2\pi)^2$ for
$\nu > 0$. -/
theorem isBounded_image_noSlipVortexForcing {ν : ℝ} (hν : 0 < ν) :
    Bornology.IsBounded (noSlipVortexForcing ν '' (Ici 0 ×ˢ squareDomain2Pi)) := by
  refine Metric.isBounded_closedBall (x := (0 : Vec2)) (r := 2 * (ν + 4)) |>.subset ?_
  rintro _ ⟨tx, htx, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_noSlipVortexForcing_le hν.le htx.1

/-- Combined intended-domain non-vacuity witness on $(0, 2\pi)^2$ for every $\nu > 0$. -/
theorem noSlipVortexVel_intendedDomain_spec {ν : ℝ} (hν : 0 < ν) :
    TauCeti.PDE.IsClassicalNavierStokesOn ν (noSlipVortexForcing ν) (Ici 0) squareDomain2Pi
      (noSlipVortexVel ν) (fun _ ↦ 0) ∧
    IsClassicalNavierStokes2DSystem ν (noSlipVortexForcing ν) (Ici 0) squareDomain2Pi
      (noSlipVortexVel ν) (fun _ ↦ 0) ∧
    IsNoSlipOn (Ici 0) squareDomain2Pi (noSlipVortexVel ν) ∧
    HasInitialVelocity squareDomain2Pi (fun x ↦ noSlipVortexVel ν (0, x)) (noSlipVortexVel ν) ∧
    (∃ x ∈ squareDomain2Pi, noSlipVortexVel ν (0, x) ≠ 0) ∧
    Bornology.IsBounded (noSlipVortexForcing ν '' (Ici 0 ×ˢ squareDomain2Pi)) :=
  ⟨isClassicalNavierStokesOn_noSlipVortexVel ν, isClassicalNavierStokes2DSystem_noSlipVortexVel ν,
    isNoSlipOn_noSlipVortexVel ν, hasInitialVelocity_noSlipVortexVel ν,
    exists_mem_squareDomain2Pi_noSlipVortexVel_ne_zero ν, isBounded_image_noSlipVortexForcing hν⟩

/-! ### 4. Hilbert-space observation operator, subdomain spatial averages, and adjoint innovation -/

section LinearObservation
variable {H Y : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Noisy continuous linear observation $y = C u + \eta$. -/
def linearObservation (C : H →L[ℝ] Y) (u : H) (η : Y) : Y := C u + η
/-- Definitional formula for `linearObservation`. -/
theorem linearObservation_def (C : H →L[ℝ] Y) (u : H) (η : Y) :
    linearObservation C u η = C u + η := rfl
/-- Evaluation formula for `linearObservation`. -/
@[grind =]
theorem linearObservation_apply (C : H →L[ℝ] Y) (u : H) (η : Y) :
    linearObservation C u η = C u + η := rfl
/-- Zero-noise evaluation `linearObservation C u 0 = C u`. -/
@[simp]
theorem linearObservation_zero_noise (C : H →L[ℝ] Y) (u : H) : linearObservation C u 0 = C u := by
  simp [linearObservation_apply]

end LinearObservation

section LuenbergerInnovation
variable {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Hilbert-space Luenberger innovation term $F = \gamma\,C^*(y - C z)$. -/
def luenbergerInnovation (γ : ℝ) (C : H →L[ℝ] Y) (y : Y) (z : H) : H := γ • C.adjoint (y - C z)
/-- Definitional formula for `luenbergerInnovation`. -/
theorem luenbergerInnovation_def (γ : ℝ) (C : H →L[ℝ] Y) (y : Y) (z : H) :
    luenbergerInnovation γ C y z = γ • C.adjoint (y - C z) := rfl
/-- Evaluation formula for `luenbergerInnovation`. -/
@[grind =]
theorem luenbergerInnovation_apply (γ : ℝ) (C : H →L[ℝ] Y) (y : Y) (z : H) :
    luenbergerInnovation γ C y z = γ • C.adjoint (y - C z) := rfl
/-- With zero gain $\gamma = 0$, the Luenberger innovation vanishes. -/
@[simp]
theorem luenbergerInnovation_zero_gain (C : H →L[ℝ] Y) (y : Y) (z : H) :
    luenbergerInnovation 0 C y z = 0 := by simp [luenbergerInnovation_apply]
/-- When the observation agrees with $C z$, the Luenberger innovation vanishes. -/
@[simp]
theorem luenbergerInnovation_apply_self (γ : ℝ) (C : H →L[ℝ] Y) (z : H) :
    luenbergerInnovation γ C (C z) z = 0 := by simp [luenbergerInnovation_apply]

/-- At the true state $z = u$ with zero measurement noise $\eta = 0$, the innovation vanishes. -/
theorem luenbergerInnovation_linearObservation_zero_self (γ : ℝ) (C : H →L[ℝ] Y) (u : H) :
    luenbergerInnovation γ C (linearObservation C u 0) u = 0 := by simp

/-- Error representation $\gamma C^*((C u + \eta) - C z) = \gamma C^*(C(u - z) + \eta)$. -/
theorem luenbergerInnovation_linearObservation (γ : ℝ) (C : H →L[ℝ] Y) (u : H) (η : Y) (z : H) :
    luenbergerInnovation γ C (linearObservation C u η) z =
      γ • C.adjoint (C (u - z) + η) := by
  rw [luenbergerInnovation_apply, linearObservation_apply]
  have hsub : C u + η - C z = C (u - z) + η := by rw [map_sub]; abel
  rw [hsub]

/-- Dissipative Hilbert inner-product identity for the Luenberger innovation against $u - z$. -/
theorem inner_luenbergerInnovation_linearObservation
    (γ : ℝ) (C : H →L[ℝ] Y) (u : H) (η : Y) (z : H) :
    ⟪luenbergerInnovation γ C (linearObservation C u η) z, u - z⟫_ℝ =
      γ * ‖C (u - z)‖ ^ 2 + γ * ⟪η, C (u - z)⟫_ℝ := by
  rw [luenbergerInnovation_linearObservation, real_inner_smul_left,
    ContinuousLinearMap.adjoint_inner_left, inner_add_left, real_inner_self_eq_norm_sq]
  ring

/-- Noise-free dissipative identity $\langle \gamma C^*(C u - C z), u - z \rangle =
\gamma \|C(u - z)\|^2$. -/
theorem inner_luenbergerInnovation_linearObservation_zero
    (γ : ℝ) (C : H →L[ℝ] Y) (u z : H) :
    ⟪luenbergerInnovation γ C (linearObservation C u 0) z, u - z⟫_ℝ = γ * ‖C (u - z)‖ ^ 2 := by
  simpa using inner_luenbergerInnovation_linearObservation γ C u 0 z

/-- Nonnegativity $0 \le \langle \gamma C^*(C u - C z), u - z \rangle$ for $\gamma \ge 0$. -/
theorem inner_luenbergerInnovation_linearObservation_zero_nonneg
    {γ : ℝ} (hγ : 0 ≤ γ) (C : H →L[ℝ] Y) (u z : H) :
    0 ≤ ⟪luenbergerInnovation γ C (linearObservation C u 0) z, u - z⟫_ℝ := by
  rw [inner_luenbergerInnovation_linearObservation_zero]; positivity

end LuenbergerInnovation

/-- Normalized indicator function $b_S = |S|^{-1} \mathbf{1}_S$ of $S \subseteq \mathbb{R}^2$. -/
def normalizedCellIndicator (S : Set Vec2) : Vec2 → ℝ := S.indicator fun _ ↦ (volume.real S)⁻¹
/-- Definitional formula for `normalizedCellIndicator`. -/
theorem normalizedCellIndicator_def (S : Set Vec2) :
    normalizedCellIndicator S = S.indicator fun _ ↦ (volume.real S)⁻¹ := rfl
/-- Pointwise evaluation of `normalizedCellIndicator`. -/
@[simp, grind =]
theorem normalizedCellIndicator_apply (S : Set Vec2) (x : Vec2) :
    normalizedCellIndicator S x = S.indicator (fun _ ↦ (volume.real S)⁻¹) x := rfl
/-- Value of `normalizedCellIndicator S` at $x \in S$. -/
theorem normalizedCellIndicator_of_mem {S : Set Vec2} {x : Vec2} (hx : x ∈ S) :
    normalizedCellIndicator S x = (volume.real S)⁻¹ := indicator_of_mem hx _
/-- Value of `normalizedCellIndicator S` at $x \notin S$. -/
theorem normalizedCellIndicator_of_notMem {S : Set Vec2} {x : Vec2} (hx : x ∉ S) :
    normalizedCellIndicator S x = 0 := indicator_of_notMem hx _

/-- Element of $L^2(\Omega)$ representing $|S|^{-1} \mathbf{1}_S$ for finite-measure measurable
$S \subseteq \mathbb{R}^2$. -/
def normalizedCellIndicatorL2 (Ω S : Set Vec2) (hS : MeasurableSet S) (hfin : volume S ≠ ⊤) :
    Lp ℝ 2 (volume.restrict Ω) :=
  indicatorConstLp 2 hS (ne_top_of_le_ne_top hfin (Measure.restrict_apply_le Ω S))
    (volume.real S)⁻¹
/-- Definitional formula for `normalizedCellIndicatorL2`. -/
theorem normalizedCellIndicatorL2_def (Ω S : Set Vec2) (hS : MeasurableSet S)
    (hfin : volume S ≠ ⊤) :
    normalizedCellIndicatorL2 Ω S hS hfin =
      indicatorConstLp 2 hS (ne_top_of_le_ne_top hfin (Measure.restrict_apply_le Ω S))
        (volume.real S)⁻¹ := rfl

/-- Almost-everywhere representation of `normalizedCellIndicatorL2` on $\Omega$. -/
theorem coeFn_normalizedCellIndicatorL2 (Ω S : Set Vec2) (hS : MeasurableSet S)
    (hfin : volume S ≠ ⊤) :
    ⇑(normalizedCellIndicatorL2 Ω S hS hfin) =ᵐ[volume.restrict Ω] normalizedCellIndicator S :=
  indicatorConstLp_coeFn

/-- Pairing $u \in L^2(\Omega)$ with `normalizedCellIndicatorL2 Ω S` ($S \subseteq \Omega$) yields
the spatial cell average $|S|^{-1} \int_S u(x)\,dx$. -/
theorem inner_normalizedCellIndicatorL2_eq_setAverage {Ω S : Set Vec2}
    (hS : MeasurableSet S) (hfin : volume S ≠ ⊤) (hsub : S ⊆ Ω)
    (u : Lp ℝ 2 (volume.restrict Ω)) :
    ⟪u, normalizedCellIndicatorL2 Ω S hS hfin⟫_ℝ = (volume.real S)⁻¹ * ∫ x in S, u x := by
  rw [real_inner_comm, normalizedCellIndicatorL2_def,
    L2.inner_indicatorConstLp_eq_setIntegral_inner]
  have hres : (volume.restrict Ω).restrict S = volume.restrict S := by
    rw [Measure.restrict_restrict hS, inter_eq_left.mpr hsub]
  rw [hres]
  calc ∫ x in S, ⟪(volume.real S)⁻¹, u x⟫_ℝ
      = ∫ x in S, (volume.real S)⁻¹ * u x :=
        integral_congr_ae (Eventually.of_forall fun x ↦ by simp [mul_comm])
    _ = (volume.real S)⁻¹ * ∫ x in S, u x := integral_const_mul _ _

/-- Normalized cell indicators of disjoint measurable subdomains are orthogonal in $L^2(\Omega)$. -/
theorem inner_normalizedCellIndicatorL2_of_disjoint {Ω S₁ S₂ : Set Vec2}
    (hS₁ : MeasurableSet S₁) (hfin₁ : volume S₁ ≠ ⊤)
    (hS₂ : MeasurableSet S₂) (hfin₂ : volume S₂ ≠ ⊤) (hdisj : Disjoint S₁ S₂) :
    ⟪normalizedCellIndicatorL2 Ω S₁ hS₁ hfin₁,
      normalizedCellIndicatorL2 Ω S₂ hS₂ hfin₂⟫_ℝ = 0 := by
  rw [L2.inner_def]
  have hae : (fun x ↦ ⟪(normalizedCellIndicatorL2 Ω S₁ hS₁ hfin₁) x,
      (normalizedCellIndicatorL2 Ω S₂ hS₂ hfin₂) x⟫_ℝ) =ᵐ[volume.restrict Ω] 0 := by
    filter_upwards [coeFn_normalizedCellIndicatorL2 Ω S₁ hS₁ hfin₁,
      coeFn_normalizedCellIndicatorL2 Ω S₂ hS₂ hfin₂] with x hx1 hx2
    rw [hx1, hx2]
    by_cases h1 : x ∈ S₁
    · rw [normalizedCellIndicator_of_notMem (hdisj.notMem_of_mem_left h1), inner_zero_right]; rfl
    · rw [normalizedCellIndicator_of_notMem h1, inner_zero_left]; rfl
  rw [integral_congr_ae hae]; simp

/-- Self-inner-product $\langle b_S, b_S \rangle_{L^2(\Omega)} = |S|^{-1}$ for $S \subseteq \Omega$
of positive finite Lebesgue measure. -/
theorem inner_normalizedCellIndicatorL2_self {Ω S : Set Vec2}
    (hS : MeasurableSet S) (hfin : volume S ≠ ⊤) (hsub : S ⊆ Ω) (hpos : 0 < volume.real S) :
    ⟪normalizedCellIndicatorL2 Ω S hS hfin, normalizedCellIndicatorL2 Ω S hS hfin⟫_ℝ =
      (volume.real S)⁻¹ := by
  rw [inner_normalizedCellIndicatorL2_eq_setAverage hS hfin hsub]
  have hae_S : ⇑(normalizedCellIndicatorL2 Ω S hS hfin) =ᵐ[volume.restrict S]
      fun _ ↦ (volume.real S)⁻¹ := by
    have hle : volume.restrict S ≤ volume.restrict Ω := Measure.restrict_mono hsub le_rfl
    filter_upwards [ae_mono hle (coeFn_normalizedCellIndicatorL2 Ω S hS hfin),
      ae_restrict_mem hS] with x hx hxS
    rw [hx, normalizedCellIndicator_of_mem hxS]
  rw [integral_congr_ae hae_S, setIntegral_const, smul_eq_mul, mul_inv_cancel₀ hpos.ne', mul_one]

/-- Continuous linear spatial-average observation operator
$C : L^2(\Omega) \to \mathbb{R}^N$, $(C u)_j = \langle u, b_j \rangle_{L^2(\Omega)}$. -/
def spatialAvgObsCLM {Ω : Set Vec2} {N : ℕ} (b : Fin N → Lp ℝ 2 (volume.restrict Ω)) :
    Lp ℝ 2 (volume.restrict Ω) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j ↦ innerSLFlip ℝ (b j))
/-- Definitional formula for `spatialAvgObsCLM`. -/
theorem spatialAvgObsCLM_def {Ω : Set Vec2} {N : ℕ} (b : Fin N → Lp ℝ 2 (volume.restrict Ω)) :
    spatialAvgObsCLM b =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun j ↦ innerSLFlip ℝ (b j)) := rfl
/-- Evaluation of `spatialAvgObsCLM` as a Euclidean `Fin N`-tuple. -/
theorem spatialAvgObsCLM_apply {Ω : Set Vec2} {N : ℕ}
    (b : Fin N → Lp ℝ 2 (volume.restrict Ω)) (u : Lp ℝ 2 (volume.restrict Ω)) :
    spatialAvgObsCLM b u = WithLp.toLp 2 (fun j ↦ ⟪u, b j⟫_ℝ) := rfl
/-- Coordinate evaluation `(spatialAvgObsCLM b u) j = ⟪u, b j⟫_ℝ`. -/
@[simp, grind =]
theorem spatialAvgObsCLM_apply_coord {Ω : Set Vec2} {N : ℕ}
    (b : Fin N → Lp ℝ 2 (volume.restrict Ω)) (u : Lp ℝ 2 (volume.restrict Ω)) (j : Fin N) :
    spatialAvgObsCLM b u j = ⟪u, b j⟫_ℝ := rfl

/-- Exact Hilbert-adjoint formula $C^* w = \sum_{j=1}^N w_j\,b_j$ in $L^2(\Omega)$. -/
@[simp, grind =]
theorem adjoint_spatialAvgObsCLM_apply {Ω : Set Vec2} {N : ℕ}
    (b : Fin N → Lp ℝ 2 (volume.restrict Ω)) (w : EuclideanSpace ℝ (Fin N)) :
    (spatialAvgObsCLM b).adjoint w = ∑ j : Fin N, w j • b j := by
  refine ext_inner_left ℝ fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, inner_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [real_inner_smul_right]

/-- Exact derivation of the finite-sum spatial-average Luenberger innovation formula:
$\gamma C_b^*(Y - C_b z) = \gamma \sum_{j=1}^N (Y_j - \langle z, b_j \rangle)\,b_j$. -/
theorem luenbergerInnovation_spatialAvgObsCLM_eq {Ω : Set Vec2} {N : ℕ} (γ : ℝ)
    (b : Fin N → Lp ℝ 2 (volume.restrict Ω))
    (Y : EuclideanSpace ℝ (Fin N)) (z : Lp ℝ 2 (volume.restrict Ω)) :
    luenbergerInnovation γ (spatialAvgObsCLM b) Y z =
      γ • ∑ j : Fin N, (Y j - ⟪z, b j⟫_ℝ) • b j := by
  simp [luenbergerInnovation_apply]

/-- Open uniform $M \times M$ rectangular subdomain cell on $(0, 2\pi)^2$ with mesh width
$h = 2\pi / M$. -/
def uniformSquareCell (M : ℕ) (idx : Fin M × Fin M) : Set Vec2 :=
  {x : Vec2 |
    x 0 ∈ Ioo ((idx.1 : ℝ) * (2 * Real.pi / M)) (((idx.1 : ℝ) + 1) * (2 * Real.pi / M)) ∧
    x 1 ∈ Ioo ((idx.2 : ℝ) * (2 * Real.pi / M)) (((idx.2 : ℝ) + 1) * (2 * Real.pi / M))}
/-- Definitional formula for `uniformSquareCell`. -/
theorem uniformSquareCell_def (M : ℕ) (idx : Fin M × Fin M) :
    uniformSquareCell M idx =
      {x : Vec2 |
        x 0 ∈ Ioo ((idx.1 : ℝ) * (2 * Real.pi / M)) (((idx.1 : ℝ) + 1) * (2 * Real.pi / M)) ∧
        x 1 ∈ Ioo ((idx.2 : ℝ) * (2 * Real.pi / M)) (((idx.2 : ℝ) + 1) * (2 * Real.pi / M))} := rfl
/-- Coordinate membership criterion for `uniformSquareCell`. -/
@[simp, grind =]
theorem mem_uniformSquareCell {M : ℕ} {idx : Fin M × Fin M} {x : Vec2} :
    x ∈ uniformSquareCell M idx ↔
      x 0 ∈ Ioo ((idx.1 : ℝ) * (2 * Real.pi / M)) (((idx.1 : ℝ) + 1) * (2 * Real.pi / M)) ∧
      x 1 ∈ Ioo ((idx.2 : ℝ) * (2 * Real.pi / M)) (((idx.2 : ℝ) + 1) * (2 * Real.pi / M)) := Iff.rfl

/-- Every uniform square cell is open in $\mathbb{R}^2$. -/
theorem isOpen_uniformSquareCell (M : ℕ) (idx : Fin M × Fin M) :
    IsOpen (uniformSquareCell M idx) :=
  (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)

/-- Every uniform square cell is Lebesgue measurable in $\mathbb{R}^2$. -/
theorem measurableSet_uniformSquareCell (M : ℕ) (idx : Fin M × Fin M) :
    MeasurableSet (uniformSquareCell M idx) := (isOpen_uniformSquareCell M idx).measurableSet

/-- Every uniform square cell lies inside $(0, 2\pi)^2$. -/
theorem uniformSquareCell_subset_squareDomain2Pi (M : ℕ) (idx : Fin M × Fin M) :
    uniformSquareCell M idx ⊆ squareDomain2Pi := by
  intro x hx
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ idx.1))
  have hh : 0 < 2 * Real.pi / (M : ℝ) := div_pos (by positivity) hM
  have hi1 : ((idx.1 : ℝ) + 1) ≤ M := by exact_mod_cast Nat.succ_le_of_lt idx.1.isLt
  have hi2 : ((idx.2 : ℝ) + 1) ≤ M := by exact_mod_cast Nat.succ_le_of_lt idx.2.isLt
  have hu1 : ((idx.1 : ℝ) + 1) * (2 * Real.pi / M) ≤ 2 * Real.pi :=
    (mul_le_mul_of_nonneg_right hi1 hh.le).trans_eq (mul_div_cancel₀ _ hM.ne')
  have hu2 : ((idx.2 : ℝ) + 1) * (2 * Real.pi / M) ≤ 2 * Real.pi :=
    (mul_le_mul_of_nonneg_right hi2 hh.le).trans_eq (mul_div_cancel₀ _ hM.ne')
  rw [mem_uniformSquareCell] at hx; rw [mem_squareDomain2Pi]
  exact ⟨⟨lt_of_le_of_lt (mul_nonneg idx.1.val.cast_nonneg hh.le) hx.1.1, hx.1.2.trans_le hu1⟩,
    ⟨lt_of_le_of_lt (mul_nonneg idx.2.val.cast_nonneg hh.le) hx.2.1, hx.2.2.trans_le hu2⟩⟩

/-- Distinct uniform square cells are pairwise disjoint. -/
theorem pairwise_disjoint_uniformSquareCell (M : ℕ) :
    Pairwise (Disjoint on uniformSquareCell M) := by
  intro idx₁ idx₂ hne; simp only [Function.onFun, Set.disjoint_left]; intro x hx1 hx2
  rw [mem_uniformSquareCell] at hx1 hx2
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ idx₁.1))
  have hh : 0 ≤ 2 * Real.pi / (M : ℝ) := div_nonneg (by positivity) hM.le
  by_cases h1 : idx₁.1 = idx₂.1
  · rcases lt_or_gt_of_ne (fun h2 ↦ hne (Prod.ext h1 h2)) with hlt | hgt
    · have hle : ((idx₁.2 : ℝ) + 1) ≤ idx₂.2 := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith [mul_le_mul_of_nonneg_right hle hh, hx1.2.2, hx2.2.1]
    · have hle : ((idx₂.2 : ℝ) + 1) ≤ idx₁.2 := by exact_mod_cast Nat.succ_le_of_lt hgt
      linarith [mul_le_mul_of_nonneg_right hle hh, hx2.2.2, hx1.2.1]
  · rcases lt_or_gt_of_ne h1 with hlt | hgt
    · have hle : ((idx₁.1 : ℝ) + 1) ≤ idx₂.1 := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith [mul_le_mul_of_nonneg_right hle hh, hx1.1.2, hx2.1.1]
    · have hle : ((idx₂.1 : ℝ) + 1) ≤ idx₁.1 := by exact_mod_cast Nat.succ_le_of_lt hgt
      linarith [mul_le_mul_of_nonneg_right hle hh, hx2.1.2, hx1.1.1]

private theorem volume_openRect (a₀ b₀ a₁ b₁ : ℝ) :
    volume {x : Vec2 | x 0 ∈ Ioo a₀ b₀ ∧ x 1 ∈ Ioo a₁ b₁} =
      ENNReal.ofReal (b₀ - a₀) * ENNReal.ofReal (b₁ - a₁) := by
  let R : Set Vec2 := {x : Vec2 | x 0 ∈ Ioo a₀ b₀ ∧ x 1 ∈ Ioo a₁ b₁}
  have hR : MeasurableSet R :=
    ((isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)).measurableSet
  rw [← (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage hR.nullMeasurableSet]
  have hpre : WithLp.toLp 2 ⁻¹' R = Set.univ.pi ![Ioo a₀ b₀, Ioo a₁ b₁] := by
    ext f; simp [R, Set.mem_pi, Fin.forall_fin_two]
  rw [hpre, volume_pi_pi, Fin.prod_univ_two]; simp [Real.volume_Ioo]

/-- Exact `ℝ≥0∞` Lebesgue volume of each uniform $M \times M$ square cell. -/
theorem volume_uniformSquareCell (M : ℕ) (idx : Fin M × Fin M) :
    volume (uniformSquareCell M idx) = ENNReal.ofReal ((2 * Real.pi / M) ^ 2) := by
  rw [uniformSquareCell_def, volume_openRect]
  have hd1 : ((idx.1 : ℝ) + 1) * (2 * Real.pi / M) - (idx.1 : ℝ) * (2 * Real.pi / M) =
      2 * Real.pi / M := by ring
  have hd2 : ((idx.2 : ℝ) + 1) * (2 * Real.pi / M) - (idx.2 : ℝ) * (2 * Real.pi / M) =
      2 * Real.pi / M := by ring
  rw [hd1, hd2, ← ENNReal.ofReal_mul (by positivity), sq]

/-- Every uniform square cell has finite Lebesgue measure. -/
theorem volume_uniformSquareCell_ne_top (M : ℕ) (idx : Fin M × Fin M) :
    volume (uniformSquareCell M idx) ≠ ⊤ := by
  rw [volume_uniformSquareCell]; exact ENNReal.ofReal_ne_top

/-- Exact real area $|Q_{\mathrm{idx}}| = (2\pi / M)^2$ of each uniform square cell. -/
theorem volume_real_uniformSquareCell (M : ℕ) (idx : Fin M × Fin M) :
    volume.real (uniformSquareCell M idx) = (2 * Real.pi / M) ^ 2 := by
  rw [measureReal_def, volume_uniformSquareCell, ENNReal.toReal_ofReal (by positivity)]

/-- For $0 < M$, every uniform square cell has strictly positive real area $(2\pi / M)^2 > 0$. -/
theorem volume_real_uniformSquareCell_pos {M : ℕ} (hM : 0 < M) (idx : Fin M × Fin M) :
    0 < volume.real (uniformSquareCell M idx) := by
  rw [volume_real_uniformSquareCell]
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM; positivity

/-- For $0 < M$, the closures of the $M \times M$ uniform square cells cover $[0, 2\pi]^2$. -/
theorem iUnion_closure_uniformSquareCell {M : ℕ} (hM : 0 < M) :
    (⋃ idx : Fin M × Fin M, closure (uniformSquareCell M idx)) =
      {x : Vec2 | x 0 ∈ Icc 0 (2 * Real.pi) ∧ x 1 ∈ Icc 0 (2 * Real.pi)} := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let h : ℝ := 2 * Real.pi / M
  have hh : 0 < h := div_pos (by positivity) hMr
  refine Subset.antisymm (iUnion_subset fun idx ↦ ?_) fun x hx ↦ ?_
  · refine closure_minimal (fun x hx ↦ ?_)
      ((isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
        (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous))
    have hx' := uniformSquareCell_subset_squareDomain2Pi M idx hx
    exact ⟨Ioo_subset_Icc_self hx'.1, Ioo_subset_Icc_self hx'.2⟩
  · have hcoord : ∀ r ∈ Icc 0 (2 * Real.pi), ∃ k : Fin M,
        r ∈ Icc ((k : ℝ) * h) (((k : ℝ) + 1) * h) := fun r hr ↦ by
      let k₀ : ℕ := min ⌊r / h⌋₊ (M - 1)
      have hk₀_lt : k₀ < M := lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hM zero_lt_one)
      refine ⟨⟨k₀, hk₀_lt⟩, ?_, ?_⟩
      · dsimp only
        exact (le_div_iff₀ hh).mp
          ((Nat.cast_le.mpr (Nat.min_le_left _ _)).trans (Nat.floor_le (div_nonneg hr.1 hh.le)))
      · dsimp only
        by_cases hmin : ⌊r / h⌋₊ ≤ M - 1
        · rw [show k₀ = ⌊r / h⌋₊ from Nat.min_eq_left hmin]
          exact ((div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (r / h))).le
        · have hk1 : ((k₀ : ℝ) + 1) = M := by
            rw [show k₀ = M - 1 from Nat.min_eq_right (le_of_not_ge hmin)]
            exact_mod_cast Nat.sub_add_cancel (Nat.succ_le_of_lt hM)
          rw [hk1]; simpa [h, mul_div_cancel₀ _ hMr.ne'] using hr.2
    obtain ⟨k0, hk0⟩ := hcoord (x 0) hx.1; obtain ⟨k1, hk1⟩ := hcoord (x 1) hx.2
    refine mem_iUnion.mpr ⟨(k0, k1), Metric.mem_closure_iff.mpr fun ε hε ↦ ?_⟩
    let c : Vec2 := (((k0 : ℝ) + 1 / 2) * h) • EuclideanSpace.single 0 1 +
      (((k1 : ℝ) + 1 / 2) * h) • EuclideanSpace.single 1 1
    have hc0 : c 0 = ((k0 : ℝ) + 1 / 2) * h := by simp [c]
    have hc1 : c 1 = ((k1 : ℝ) + 1 / 2) * h := by simp [c]
    let θ : ℝ := min (1 / 2) (ε / (2 * (‖x - c‖ + 1)))
    have hθ_pos : 0 < θ := lt_min (by norm_num) (by positivity)
    have hθ_lt : θ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    refine ⟨(1 - θ) • x + θ • c, ?_, ?_⟩
    · rw [mem_uniformSquareCell]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hc0, hc1, mem_Ioo]
      exact ⟨⟨by nlinarith [hk0.1], by nlinarith [hk0.2]⟩,
        ⟨by nlinarith [hk1.1], by nlinarith [hk1.2]⟩⟩
    · have hdiff : x - ((1 - θ) • x + θ • c) = θ • (x - c) := by module
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg hθ_pos.le]
      have hmul := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (ε / (2 * (‖x - c‖ + 1))))
        (norm_nonneg (x - c))
      have hfrac : ε / (2 * (‖x - c‖ + 1)) * ‖x - c‖ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg (x - c)]
      exact hmul.trans_lt hfrac

/-- Family of $M^2$ normalized cell indicators in $L^2((0, 2\pi)^2)$ indexed by `Fin (M * M)`. -/
def uniformSquareCellFamily (M : ℕ) (j : Fin (M * M)) :
    Lp ℝ 2 (volume.restrict squareDomain2Pi) :=
  normalizedCellIndicatorL2 squareDomain2Pi (uniformSquareCell M (finProdFinEquiv.symm j))
    (measurableSet_uniformSquareCell M _) (volume_uniformSquareCell_ne_top M _)
/-- Definitional formula for `uniformSquareCellFamily`. -/
theorem uniformSquareCellFamily_def (M : ℕ) (j : Fin (M * M)) :
    uniformSquareCellFamily M j =
      normalizedCellIndicatorL2 squareDomain2Pi (uniformSquareCell M (finProdFinEquiv.symm j))
        (measurableSet_uniformSquareCell M _) (volume_uniformSquareCell_ne_top M _) := rfl

/-- Exact Gram matrix $\langle b_j, b_k \rangle = ((2\pi / M)^2)^{-1} \delta_{j k}$ of
`uniformSquareCellFamily M` in $L^2((0, 2\pi)^2)$ for $0 < M$. -/
theorem inner_uniformSquareCellFamily {M : ℕ} (hM : 0 < M) (j k : Fin (M * M)) :
    ⟪uniformSquareCellFamily M j, uniformSquareCellFamily M k⟫_ℝ =
      if j = k then ((2 * Real.pi / M) ^ 2)⁻¹ else 0 := by
  split_ifs with hjk
  · subst hjk
    rw [uniformSquareCellFamily_def,
      inner_normalizedCellIndicatorL2_self (measurableSet_uniformSquareCell M _)
        (volume_uniformSquareCell_ne_top M _) (uniformSquareCell_subset_squareDomain2Pi M _)
        (volume_real_uniformSquareCell_pos hM _),
      volume_real_uniformSquareCell]
  · rw [uniformSquareCellFamily_def, uniformSquareCellFamily_def]
    exact inner_normalizedCellIndicatorL2_of_disjoint _ _ _ _
      (pairwise_disjoint_uniformSquareCell M (finProdFinEquiv.symm.injective.ne hjk))

/-! ### 5. Continuous-time Luenberger observer and data-assimilation synchronization -/

/-- Classical continuous-time Luenberger observer $(z, p_{\mathrm{obs}})$ on
$I \times \Omega \subseteq \mathbb{R} \times \mathbb{R}^2$ driven by forcing guess $g$, innovation
field $F$, and initial velocity guess $h_0$. -/
def IsClassicalLuenbergerObserverOn
    (ν : ℝ) (g F : ℝ × Vec2 → Vec2) (I : Set ℝ) (Ω : Set Vec2)
    (z : ℝ × Vec2 → Vec2) (p_obs : ℝ × Vec2 → ℝ) (h₀ : Vec2 → Vec2) : Prop :=
  TauCeti.PDE.IsClassicalNavierStokesOn ν (g + F) I Ω z p_obs ∧ HasInitialVelocity Ω h₀ z
/-- Definitional characterization of `IsClassicalLuenbergerObserverOn`. -/
theorem isClassicalLuenbergerObserverOn_def
    (ν : ℝ) (g F : ℝ × Vec2 → Vec2) (I : Set ℝ) (Ω : Set Vec2)
    (z : ℝ × Vec2 → Vec2) (p_obs : ℝ × Vec2 → ℝ) (h₀ : Vec2 → Vec2) :
    IsClassicalLuenbergerObserverOn ν g F I Ω z p_obs h₀ ↔
      TauCeti.PDE.IsClassicalNavierStokesOn ν (g + F) I Ω z p_obs ∧ HasInitialVelocity Ω h₀ z :=
  Iff.rfl
/-- Unfolding equivalence for `IsClassicalLuenbergerObserverOn`. -/
@[simp, grind =]
theorem isClassicalLuenbergerObserverOn_iff
    {ν : ℝ} {g F : ℝ × Vec2 → Vec2} {I : Set ℝ} {Ω : Set Vec2}
    {z : ℝ × Vec2 → Vec2} {p_obs : ℝ × Vec2 → ℝ} {h₀ : Vec2 → Vec2} :
    IsClassicalLuenbergerObserverOn ν g F I Ω z p_obs h₀ ↔
      TauCeti.PDE.IsClassicalNavierStokesOn ν (g + F) I Ω z p_obs ∧ HasInitialVelocity Ω h₀ z :=
  Iff.rfl

/-- Exact-solution consistency: if $(u, p)$ solves the classical Navier–Stokes equations with body
force $f$ and initial velocity $u_0$, then $(u, p)$ solves `IsClassicalLuenbergerObserverOn` with
$g = f$, $F = 0$, and $h_0 = u_0$. -/
theorem isClassicalLuenbergerObserverOn_of_exact
    {ν : ℝ} {f : ℝ × Vec2 → Vec2} {I : Set ℝ} {Ω : Set Vec2}
    {u : ℝ × Vec2 → Vec2} {p : ℝ × Vec2 → ℝ} {u₀ : Vec2 → Vec2}
    (hu : TauCeti.PDE.IsClassicalNavierStokesOn ν f I Ω u p)
    (hu₀ : HasInitialVelocity Ω u₀ u) :
    IsClassicalLuenbergerObserverOn ν f 0 I Ω u p u₀ := by
  rw [isClassicalLuenbergerObserverOn_iff, add_zero]; exact ⟨hu, hu₀⟩

/-- Concrete inhabitation of `IsClassicalLuenbergerObserverOn` on $[0, \infty) \times (0, 2\pi)^2$
by `noSlipVortexVel ν`. -/
theorem isClassicalLuenbergerObserverOn_noSlipVortexVel (ν : ℝ) :
    IsClassicalLuenbergerObserverOn ν (noSlipVortexForcing ν) 0 (Ici 0) squareDomain2Pi
      (noSlipVortexVel ν) (fun _ ↦ 0) (fun x ↦ noSlipVortexVel ν (0, x)) :=
  isClassicalLuenbergerObserverOn_of_exact (isClassicalNavierStokesOn_noSlipVortexVel ν)
    (hasInitialVelocity_noSlipVortexVel ν)

section AbstractCellProj
variable {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

private theorem inner_smul_adjoint_comp_self (c : ℝ) (C : H →L[ℝ] Y) (u v : H) :
    ⟪(c • C.adjoint.comp C) u, v⟫_ℝ = ⟪u, (c • C.adjoint.comp C) v⟫_ℝ := by
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    real_inner_smul_left, real_inner_smul_right, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_right]

private theorem adjoint_smul_adjoint_comp (c : ℝ) (C : H →L[ℝ] Y) :
    (c • C.adjoint.comp C).adjoint = c • C.adjoint.comp C := by
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_left ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, inner_smul_adjoint_comp_self]

private theorem comp_self_smul_adjoint_comp {c : ℝ} (hc : c ≠ 0) {C : H →L[ℝ] Y}
    (hC : ∀ w : Y, C (C.adjoint w) = c⁻¹ • w) :
    (c • C.adjoint.comp C).comp (c • C.adjoint.comp C) = c • C.adjoint.comp C := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, smul_apply, map_smul, hC, ← mul_smul]
  congr 1; field_simp [hc]

private theorem luenbergerInnovation_eq_div_smul_proj {c : ℝ} (hc : c ≠ 0) (γ : ℝ)
    (C : H →L[ℝ] Y) (u z : H) :
    luenbergerInnovation γ C (C u) z = (γ / c) • (c • C.adjoint.comp C) (u - z) := by
  simp only [luenbergerInnovation_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ← map_sub, ← mul_smul, div_mul_cancel₀ _ hc]

private theorem inner_luenbergerInnovation_linearObs_eq_proj {c : ℝ} (hc : c ≠ 0) (γ : ℝ)
    (C : H →L[ℝ] Y) (u z : H) (η : Y) :
    ⟪luenbergerInnovation γ C (linearObservation C u η) z, u - z⟫_ℝ =
      (γ / c) * ⟪(c • C.adjoint.comp C) (u - z) + c • C.adjoint η, u - z⟫_ℝ := by
  rw [luenbergerInnovation_linearObservation, map_add, smul_add, smul_apply,
    ContinuousLinearMap.comp_apply, ← real_inner_smul_left, smul_add,
    ← mul_smul, ← mul_smul, div_mul_cancel₀ _ hc]

end AbstractCellProj

/-- Continuous linear cell-average operator
$P_{c, b} u = c_{\mathrm{area}}\,C_b^*(C_b u) =
c_{\mathrm{area}} \sum_{j=1}^N \langle u, b_j \rangle b_j$ on $L^2(\Omega)$. -/
def cellAvgProj {Ω : Set Vec2} {N : ℕ} (c_area : ℝ)
    (b : Fin N → Lp ℝ 2 (volume.restrict Ω)) :
    Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume.restrict Ω) :=
  c_area • (spatialAvgObsCLM b).adjoint.comp (spatialAvgObsCLM b)
/-- Definitional formula for `cellAvgProj`. -/
theorem cellAvgProj_def {Ω : Set Vec2} {N : ℕ} (c_area : ℝ)
    (b : Fin N → Lp ℝ 2 (volume.restrict Ω)) :
    cellAvgProj c_area b = c_area • (spatialAvgObsCLM b).adjoint.comp (spatialAvgObsCLM b) := rfl
/-- Pointwise evaluation formula for `cellAvgProj`. -/
@[simp, grind =]
theorem cellAvgProj_apply {Ω : Set Vec2} {N : ℕ} (c_area : ℝ)
    (b : Fin N → Lp ℝ 2 (volume.restrict Ω)) (u : Lp ℝ 2 (volume.restrict Ω)) :
    cellAvgProj c_area b u = c_area • (spatialAvgObsCLM b).adjoint (spatialAvgObsCLM b u) := rfl

/-- Explicit finite-rank expansion of `cellAvgProj`. -/
theorem cellAvgProj_apply_eq_sum {Ω : Set Vec2} {N : ℕ} (c_area : ℝ)
    (b : Fin N → Lp ℝ 2 (volume.restrict Ω)) (u : Lp ℝ 2 (volume.restrict Ω)) :
    cellAvgProj c_area b u = c_area • ∑ j : Fin N, ⟪u, b j⟫_ℝ • b j := by simp

/-- Symmetry $\langle P u, v \rangle = \langle u, P v \rangle$ of `cellAvgProj` on $L^2(\Omega)$. -/
theorem inner_cellAvgProj_left {Ω : Set Vec2} {N : ℕ} (c_area : ℝ)
    (b : Fin N → Lp ℝ 2 (volume.restrict Ω)) (u v : Lp ℝ 2 (volume.restrict Ω)) :
    ⟪cellAvgProj c_area b u, v⟫_ℝ = ⟪u, cellAvgProj c_area b v⟫_ℝ :=
  inner_smul_adjoint_comp_self c_area (spatialAvgObsCLM b) u v

/-- Self-adjointness $(P_{c, b})^* = P_{c, b}$ of `cellAvgProj` on $L^2(\Omega)$. -/
theorem adjoint_cellAvgProj {Ω : Set Vec2} {N : ℕ} (c_area : ℝ)
    (b : Fin N → Lp ℝ 2 (volume.restrict Ω)) :
    (cellAvgProj c_area b).adjoint = cellAvgProj c_area b :=
  adjoint_smul_adjoint_comp c_area (spatialAvgObsCLM b)

/-- Composition identity $C_b (C_b^* w) = c_{\mathrm{area}}^{-1} w$ when
$\langle b_j, b_k \rangle = c_{\mathrm{area}}^{-1} \delta_{j k}$. -/
theorem spatialAvgObsCLM_adjoint_apply {Ω : Set Vec2} {N : ℕ} {c_area : ℝ}
    {b : Fin N → Lp ℝ 2 (volume.restrict Ω)}
    (hb : ∀ j k : Fin N, ⟪b j, b k⟫_ℝ = if j = k then c_area⁻¹ else 0)
    (w : EuclideanSpace ℝ (Fin N)) :
    spatialAvgObsCLM b ((spatialAvgObsCLM b).adjoint w) = c_area⁻¹ • w := by
  ext k
  rw [spatialAvgObsCLM_apply_coord, adjoint_spatialAvgObsCLM_apply, sum_inner, PiLp.smul_apply,
    smul_eq_mul]
  simp_rw [real_inner_smul_left, hb]; simp [mul_comm]

/-- Operator idempotence $P^2 = P$ of `cellAvgProj c_area b` when $c_{\mathrm{area}} \ne 0$ and
$\langle b_j, b_k \rangle = c_{\mathrm{area}}^{-1} \delta_{j k}$. -/
theorem cellAvgProj_comp_self {Ω : Set Vec2} {N : ℕ} {c_area : ℝ} (hc : c_area ≠ 0)
    {b : Fin N → Lp ℝ 2 (volume.restrict Ω)}
    (hb : ∀ j k : Fin N, ⟪b j, b k⟫_ℝ = if j = k then c_area⁻¹ else 0) :
    (cellAvgProj c_area b).comp (cellAvgProj c_area b) = cellAvgProj c_area b :=
  comp_self_smul_adjoint_comp hc (spatialAvgObsCLM_adjoint_apply hb)

/-- Pointwise idempotence $P(P u) = P u$ of `cellAvgProj c_area b`. -/
theorem cellAvgProj_idem {Ω : Set Vec2} {N : ℕ} {c_area : ℝ} (hc : c_area ≠ 0)
    {b : Fin N → Lp ℝ 2 (volume.restrict Ω)}
    (hb : ∀ j k : Fin N, ⟪b j, b k⟫_ℝ = if j = k then c_area⁻¹ else 0)
    (u : Lp ℝ 2 (volume.restrict Ω)) :
    cellAvgProj c_area b (cellAvgProj c_area b u) = cellAvgProj c_area b u :=
  DFunLike.congr_fun (cellAvgProj_comp_self hc hb) u

/-- Orthogonal-projection energy identity $\langle P u, u \rangle = \|P u\|^2$ for `cellAvgProj`. -/
theorem inner_cellAvgProj_self_eq_norm_sq {Ω : Set Vec2} {N : ℕ} {c_area : ℝ} (hc : c_area ≠ 0)
    {b : Fin N → Lp ℝ 2 (volume.restrict Ω)}
    (hb : ∀ j k : Fin N, ⟪b j, b k⟫_ℝ = if j = k then c_area⁻¹ else 0)
    (u : Lp ℝ 2 (volume.restrict Ω)) :
    ⟪cellAvgProj c_area b u, u⟫_ℝ = ‖cellAvgProj c_area b u‖ ^ 2 := by
  conv_lhs => rw [← cellAvgProj_idem hc hb u]
  rw [inner_cellAvgProj_left, real_inner_self_eq_norm_sq]

/-- Exact $L^2(\Omega)$ norm-square identity $\|C_b^* \eta\|^2 = c_{\mathrm{area}}^{-1} \|\eta\|^2$
for equal-area orthogonal cell indicators. -/
theorem norm_adjoint_spatialAvgObsCLM_sq {Ω : Set Vec2} {N : ℕ} {c_area : ℝ}
    {b : Fin N → Lp ℝ 2 (volume.restrict Ω)}
    (hb : ∀ j k : Fin N, ⟪b j, b k⟫_ℝ = if j = k then c_area⁻¹ else 0)
    (η : EuclideanSpace ℝ (Fin N)) :
    ‖(spatialAvgObsCLM b).adjoint η‖ ^ 2 = c_area⁻¹ * ‖η‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, (spatialAvgObsCLM b).adjoint_inner_left,
    spatialAvgObsCLM_adjoint_apply hb, real_inner_smul_right, real_inner_self_eq_norm_sq]

/-- Operator representation $\gamma C_b^*(C_b u - C_b z) = (\gamma / c_{\mathrm{area}})\,P(u - z)$
of the noiseless spatial-average Luenberger innovation. -/
theorem luenbergerInnovation_spatialAvgObsCLM_noiseless_eq {Ω : Set Vec2} {N : ℕ}
    {c_area : ℝ} (hc : c_area ≠ 0) (γ : ℝ)
    (b : Fin N → Lp ℝ 2 (volume.restrict Ω)) (u z : Lp ℝ 2 (volume.restrict Ω)) :
    luenbergerInnovation γ (spatialAvgObsCLM b) (spatialAvgObsCLM b u) z =
      (γ / c_area) • cellAvgProj c_area b (u - z) :=
  luenbergerInnovation_eq_div_smul_proj hc γ (spatialAvgObsCLM b) u z

/-- Inner-product bridge $\langle \gamma C_b^*(C_b u - C_b z), u - z \rangle =
(\gamma / c_{\mathrm{area}})\,\langle P(u - z), u - z \rangle$. -/
theorem inner_luenbergerInnovation_spatialAvgObsCLM_eq_cellAvgProj {Ω : Set Vec2} {N : ℕ}
    {c_area : ℝ} (hc : c_area ≠ 0) (γ : ℝ)
    (b : Fin N → Lp ℝ 2 (volume.restrict Ω)) (u z : Lp ℝ 2 (volume.restrict Ω)) :
    ⟪luenbergerInnovation γ (spatialAvgObsCLM b) (spatialAvgObsCLM b u) z, u - z⟫_ℝ =
      (γ / c_area) * ⟪cellAvgProj c_area b (u - z), u - z⟫_ℝ := by
  rw [luenbergerInnovation_spatialAvgObsCLM_noiseless_eq hc, real_inner_smul_left]

/-- Inner-product bridge under noisy linear observations $Y = C_b u + \eta$. -/
theorem inner_luenbergerInnovation_spatialAvgObsCLM_linearObservation_eq {Ω : Set Vec2} {N : ℕ}
    {c_area : ℝ} (hc : c_area ≠ 0) (γ : ℝ)
    (b : Fin N → Lp ℝ 2 (volume.restrict Ω)) (u z : Lp ℝ 2 (volume.restrict Ω))
    (η : EuclideanSpace ℝ (Fin N)) :
    ⟪luenbergerInnovation γ (spatialAvgObsCLM b)
        (linearObservation (spatialAvgObsCLM b) u η) z, u - z⟫_ℝ =
      (γ / c_area) *
        ⟪cellAvgProj c_area b (u - z) + c_area • (spatialAvgObsCLM b).adjoint η, u - z⟫_ℝ :=
  inner_luenbergerInnovation_linearObs_eq_proj hc γ (spatialAvgObsCLM b) u z η

/-- Continuous-time noise-free exponential decay bound for the spatial-average Luenberger observer
when `cellAvgProj c_area b` is a Type-I approximating interpolant relative to $(D, c_h)$. -/
theorem norm_sq_le_of_spatialAvg_luenberger_nudging {Ω : Set Vec2} {N : ℕ}
    {D : Lp ℝ 2 (volume.restrict Ω) → ℝ} {c_area c_h ν β γ t₀ : ℝ}
    {b : Fin N → Lp ℝ 2 (volume.restrict Ω)}
    {u z : ℝ → Lp ℝ 2 (volume.restrict Ω)} {E' : ℝ → ℝ}
    (hc : 0 < c_area) (hγ : 0 ≤ γ) (hγc : (γ / c_area) * c_h ^ 2 ≤ 2 * ν)
    (hI : Dynamics.Semigroup.IsTypeOneInterpolant D c_h (cellAvgProj c_area b))
    (hderiv : ∀ s ≥ t₀, HasDerivAt (fun τ ↦ ‖u τ - z τ‖ ^ 2) (E' s) s)
    (hineq : ∀ s ≥ t₀, 1 / 2 * E' s + ν * D (u s - z s) ^ 2 ≤
      β / 2 * ‖u s - z s‖ ^ 2 -
        ⟪luenbergerInnovation γ (spatialAvgObsCLM b) (spatialAvgObsCLM b (u s)) (z s),
          u s - z s⟫_ℝ)
    {t : ℝ} (ht : t₀ ≤ t) :
    ‖u t - z t‖ ^ 2 ≤ Real.exp (-(γ / c_area - β) * (t - t₀)) * ‖u t₀ - z t₀‖ ^ 2 := by
  refine Dynamics.Semigroup.norm_sq_le_of_aot_nudging hI (div_nonneg hγ hc.le) hγc hderiv
    (fun s hs ↦ ?_) ht
  simpa only [inner_luenbergerInnovation_spatialAvgObsCLM_eq_cellAvgProj hc.ne'] using hineq s hs

/-- Continuous-time global exponential synchronization $\lim_{t \to +\infty} (u(t) - z(t)) = 0$ in
$L^2(\Omega)$ for the noise-free spatial-average Luenberger observer. -/
theorem tendsto_zero_of_spatialAvg_luenberger_nudging {Ω : Set Vec2} {N : ℕ}
    {D : Lp ℝ 2 (volume.restrict Ω) → ℝ} {c_area c_h ν β γ t₀ : ℝ}
    {b : Fin N → Lp ℝ 2 (volume.restrict Ω)}
    {u z : ℝ → Lp ℝ 2 (volume.restrict Ω)} {E' : ℝ → ℝ}
    (hc : 0 < c_area) (hγ : 0 ≤ γ) (hβγ : β < γ / c_area)
    (hγc : (γ / c_area) * c_h ^ 2 ≤ 2 * ν)
    (hI : Dynamics.Semigroup.IsTypeOneInterpolant D c_h (cellAvgProj c_area b))
    (hderiv : ∀ s ≥ t₀, HasDerivAt (fun τ ↦ ‖u τ - z τ‖ ^ 2) (E' s) s)
    (hineq : ∀ s ≥ t₀, 1 / 2 * E' s + ν * D (u s - z s) ^ 2 ≤
      β / 2 * ‖u s - z s‖ ^ 2 -
        ⟪luenbergerInnovation γ (spatialAvgObsCLM b) (spatialAvgObsCLM b (u s)) (z s),
          u s - z s⟫_ℝ) :
    Tendsto (fun t ↦ u t - z t) atTop (𝓝 0) := by
  refine Dynamics.Semigroup.tendsto_zero_of_aot_nudging hI hβγ (div_nonneg hγ hc.le) hγc hderiv
    fun s hs ↦ ?_
  simpa only [inner_luenbergerInnovation_spatialAvgObsCLM_eq_cellAvgProj hc.ne'] using hineq s hs

/-- Continuous-time bounded-noise synchronization bound for the spatial-average Luenberger
observer under bounded measurement error $\|\eta(s)\| \le \varepsilon$ on $[t_0, \infty)$ and
equal-area orthogonal cells $\langle b_j, b_k \rangle = c_{\mathrm{area}}^{-1} \delta_{j k}$. -/
theorem norm_sq_le_of_spatialAvg_luenberger_nudging_noisy {Ω : Set Vec2} {N : ℕ}
    {D : Lp ℝ 2 (volume.restrict Ω) → ℝ} {c_area c_h ν β γ ε t₀ : ℝ}
    {b : Fin N → Lp ℝ 2 (volume.restrict Ω)}
    {u z : ℝ → Lp ℝ 2 (volume.restrict Ω)} {η : ℝ → EuclideanSpace ℝ (Fin N)} {E' : ℝ → ℝ}
    (hc : 0 < c_area) (hγ : 0 ≤ γ) (hβγ : β < γ / c_area)
    (hγc : (γ / c_area) * c_h ^ 2 ≤ 2 * ν)
    (hb : ∀ j k : Fin N, ⟪b j, b k⟫_ℝ = if j = k then c_area⁻¹ else 0)
    (hI : Dynamics.Semigroup.IsTypeOneInterpolant D c_h (cellAvgProj c_area b))
    (hderiv : ∀ s ≥ t₀, HasDerivAt (fun τ ↦ ‖u τ - z τ‖ ^ 2) (E' s) s)
    (hineq : ∀ s ≥ t₀, 1 / 2 * E' s + ν * D (u s - z s) ^ 2 ≤
      β / 2 * ‖u s - z s‖ ^ 2 -
        ⟪luenbergerInnovation γ (spatialAvgObsCLM b)
          (linearObservation (spatialAvgObsCLM b) (u s) (η s)) (z s), u s - z s⟫_ℝ)
    (hη : ∀ s ≥ t₀, ‖η s‖ ≤ ε) {t : ℝ} (ht : t₀ ≤ t) :
    ‖u t - z t‖ ^ 2 ≤ Real.exp (-((γ / c_area - β) / 2) * (t - t₀)) * ‖u t₀ - z t₀‖ ^ 2 +
      4 * (γ / c_area) ^ 2 / (γ / c_area - β) ^ 2 * (c_area * ε ^ 2) := by
  have hε : 0 ≤ ε := (norm_nonneg (η t₀)).trans (hη t₀ le_rfl)
  have hlift_bound : ∀ s ≥ t₀,
      ‖c_area • (spatialAvgObsCLM b).adjoint (η s)‖ ≤ Real.sqrt c_area * ε := fun s hs ↦ by
    have hsq : ‖c_area • (spatialAvgObsCLM b).adjoint (η s)‖ ^ 2 ≤
        (Real.sqrt c_area * ε) ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg hc.le, mul_pow, norm_adjoint_spatialAvgObsCLM_sq hb,
        mul_pow, Real.sq_sqrt hc.le]
      have hca : c_area ^ 2 * (c_area⁻¹ * ‖η s‖ ^ 2) = c_area * ‖η s‖ ^ 2 := by
        field_simp [hc.ne']
      rw [hca]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hη s hs) 2) hc.le
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  have hmain := Dynamics.Semigroup.norm_sq_le_of_aot_nudging_noisy
    (η := fun s ↦ c_area • (spatialAvgObsCLM b).adjoint (η s))
    (ε := Real.sqrt c_area * ε)
    hI hβγ (div_nonneg hγ hc.le) hγc hderiv
    (fun s hs ↦ by
      simpa only [inner_luenbergerInnovation_spatialAvgObsCLM_linearObservation_eq hc.ne'] using
        hineq s hs)
    hlift_bound ht
  simpa only [mul_pow, Real.sq_sqrt hc.le] using hmain

end Papers.arxiv_2204_07413
